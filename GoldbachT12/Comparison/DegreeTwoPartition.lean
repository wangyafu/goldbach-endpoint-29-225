import GoldbachT12.Comparison.DegreeTwoCells

/-! Checking and summing a chain of adjacent degree-two cells. -/

open MeasureTheory Set

namespace GoldbachT12.T12

private theorem degreeTwoLevel_null (b : ℝ) :
    volume {x : Fin 1 → ℝ | x 0 = b} = 0 := by
  let l : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  refine addHaar_linearLevelSet volume l ?_ b
  intro h
  have he := LinearMap.congr_fun h (fun _ ↦ (1 : ℝ))
  norm_num [l] at he

private theorem degreeTwoIntegral_split {a b c : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c < 1) :
    (∫ x in degreeTwoInterval a c, degreeTwoDensity x) =
      (∫ x in degreeTwoInterval a b, degreeTwoDensity x) +
      (∫ x in degreeTwoInterval b c, degreeTwoDensity x) := by
  have he : degreeTwoInterval a c = degreeTwoInterval a b ∪ degreeTwoInterval b c := by
    ext x
    change (a ≤ x 0 ∧ x 0 ≤ c) ↔ (a ≤ x 0 ∧ x 0 ≤ b) ∨ (b ≤ x 0 ∧ x 0 ≤ c)
    constructor
    · intro hx
      rcases le_total (x 0) b with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨h, hx.2⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨h₁, h₂.trans hbc⟩
      · exact ⟨hab.trans h₁, h₂⟩
  have hnull : AEDisjoint volume (degreeTwoInterval a b) (degreeTwoInterval b c) :=
    measure_mono_null (fun _ h ↦ le_antisymm h.1.2 h.2.1) (degreeTwoLevel_null b)
  have hm : MeasurableSet (degreeTwoInterval b c) :=
    measurableSet_Icc.preimage (continuous_apply 0).measurable
  rw [he, setIntegral_union₀ hnull hm.nullMeasurableSet
    (degreeTwoInterval_integrable ha (hbc.trans_lt hc))
    (degreeTwoInterval_integrable (ha.trans_le hab) hc)]

def degreeTwoPartitionReplay (a : ℚ) : List ℚ → Option (ℤ × ℤ)
  | [] => some (0, 0)
  | b :: bs => do
    let cell ← degreeTwoReplay a b
    let tail ← degreeTwoPartitionReplay b bs
    return (cell.1+tail.1, cell.2+tail.2)

def checkDegreeTwoRows (a : ℚ) : List (ℚ × (ℤ × ℤ)) → Bool
  | [] => true
  | (b, bounds) :: rows => decide (degreeTwoReplay a b = some bounds) && checkDegreeTwoRows b rows

theorem checkDegreeTwoRows_sound (a : ℚ) (rows : List (ℚ × (ℤ × ℤ)))
    (h : checkDegreeTwoRows a rows = true) :
    degreeTwoPartitionReplay a (rows.map Prod.fst) =
      some ((rows.map fun r ↦ r.2.1).sum, (rows.map fun r ↦ r.2.2).sum) := by
  induction rows generalizing a with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨b, bounds⟩
    simp only [checkDegreeTwoRows, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [degreeTwoPartitionReplay, h.1, ih b h.2]

theorem degreeTwoPartitionReplay_sound (a : ℚ) (bs : List ℚ) (ha : 0 < a) (ha' : a < 1)
    {bounds : ℤ × ℤ} (h : degreeTwoPartitionReplay a bs = some bounds) :
    let b := bs.getLastD a
    a ≤ b ∧ b < 1 ∧
    (bounds.1 : ℝ)/(10^26) ≤ (∫ x in degreeTwoInterval a b, degreeTwoDensity x) ∧
    (∫ x in degreeTwoInterval a b, degreeTwoDensity x) ≤ (bounds.2 : ℝ)/(10^26) := by
  induction bs generalizing a bounds with
  | nil =>
    have hb : bounds = (0, 0) := by simpa [degreeTwoPartitionReplay] using h.symm
    have hzero : (∫ x in degreeTwoInterval a a, degreeTwoDensity x) = 0 :=
      setIntegral_measure_zero _ <|
        measure_mono_null (fun _ hx ↦ le_antisymm hx.2 hx.1) (degreeTwoLevel_null a)
    simp [hb, ha', hzero]
  | cons b bs ih =>
    rw [degreeTwoPartitionReplay] at h
    obtain ⟨cell, hcell, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, htail, he⟩ := Option.bind_eq_some_iff.mp hrest
    have he' : (cell.1 + tail.1, cell.2 + tail.2) = bounds := Option.some.inj he
    subst bounds
    obtain ⟨⟨_, hab, hb'⟩, hlo, hup⟩ := degreeTwoReplay_sound hcell
    obtain ⟨hbc, hc', htl, htu⟩ := ih b (ha.trans hab) hb' htail
    dsimp only
    rw [List.getLastD_cons, degreeTwoIntegral_split (b := (b : ℝ))
      (by exact_mod_cast ha) (by exact_mod_cast hab.le) (by exact_mod_cast hbc) (by exact_mod_cast hc')]
    simp only [Int.cast_add, add_div]
    exact ⟨hab.le.trans hbc, hc', add_le_add hlo htl, add_le_add hup htu⟩

#print axioms checkDegreeTwoRows_sound
#print axioms degreeTwoPartitionReplay_sound

end GoldbachT12.T12
