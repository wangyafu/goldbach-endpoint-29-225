import GoldbachT12.Comparison.ArchivedPrice

/-! The four Lichtman inequalities reduce to integer tests on two grouped intervals. -/

namespace GoldbachT12.T12

structure LM3Column where
  name : String
  uCells : List ℕ
  vCells : List ℕ
  cap : ℕ

def lm3Unit : ℕ := 1140000000

def lm3Upper (uLo uHi vLo vHi cap a b : ℕ) : ℕ :=
  min (a*uHi+b*vHi) (if b ≤ a then b*cap+(a-b)*min uHi (cap-vLo)
    else a*cap+(b-a)*min vHi (cap-uLo))

theorem lm3Upper_sound {uLo uHi vLo vHi cap a b : ℕ} {u v : ℝ}
    (hul : (uLo:ℝ) ≤ u) (huh : u ≤ uHi) (hvl : (vLo:ℝ) ≤ v) (hvh : v ≤ vHi)
    (hc : u+v ≤ cap) : (a:ℝ)*u+(b:ℝ)*v ≤ (lm3Upper uLo uHi vLo vHi cap a b:ℝ) := by
  unfold lm3Upper
  rw [Nat.cast_min]
  refine le_min (by push_cast; gcongr) ?_
  split
  · rename_i hab
    have hu0 : 0 ≤ u := (Nat.cast_nonneg _).trans hul
    have hcap : vLo ≤ cap := by exact_mod_cast (show (vLo:ℝ) ≤ cap by linarith)
    push_cast [Nat.cast_sub hab, Nat.cast_sub hcap, Nat.cast_min]
    have hu : u ≤ min (uHi:ℝ) (cap-vLo) := le_min huh (by linarith)
    have hab' : (b:ℝ) ≤ a := by exact_mod_cast hab
    have h₁ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) b)
    have h₂ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hab')
    linarith only [h₁,h₂]
  · rename_i hba
    have hab : a ≤ b := le_of_lt (lt_of_not_ge hba)
    have hv0 : 0 ≤ v := (Nat.cast_nonneg _).trans hvl
    have hcap : uLo ≤ cap := by exact_mod_cast (show (uLo:ℝ) ≤ cap by linarith)
    push_cast [Nat.cast_sub hab, Nat.cast_sub hcap, Nat.cast_min]
    have hv : v ≤ min (vHi:ℝ) (cap-uLo) := le_min hvh (by linarith)
    have hba' : (a:ℝ) ≤ b := by exact_mod_cast hab
    have h₁ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) a)
    have h₂ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hba')
    linarith only [h₁,h₂]

def lm3Side (edges cells : List ℕ) (offset : ℕ) : ℕ :=
  (cells.map (fun i ↦ edges[i+offset]?.getD 0)).sum

def lm3Check (edges : List ℕ) (col : LM3Column) : Bool :=
  let bound := lm3Upper (lm3Side edges col.uCells 0) (lm3Side edges col.uCells 1)
    (lm3Side edges col.vCells 0) (lm3Side edges col.vCells 1) col.cap
  !(col.uCells.isEmpty || col.vCells.isEmpty) &&
    (col.uCells ++ col.vCells).all (fun i ↦ decide (i+1 < edges.length)) &&
    decide (bound 2 1 ≤ lm3Unit-1140) &&
    decide (bound 2 5 ≤ (lm3Unit * 1446609)/800000 - 1140) &&
    decide (bound 39 73 ≤ 32*lm3Unit-16*1140) &&
    decide (bound 4 5 ≤ 3*lm3Unit-1140)

theorem lm3Check_sound {edges : List ℕ} {col : LM3Column} (h : lm3Check edges col = true)
    {u v : ℝ} (hul : lm3Side edges col.uCells 0 ≤ u*lm3Unit)
    (huh : u*lm3Unit ≤ lm3Side edges col.uCells 1)
    (hvl : lm3Side edges col.vCells 0 ≤ v*lm3Unit)
    (hvh : v*lm3Unit ≤ lm3Side edges col.vCells 1)
    (hcap : u*lm3Unit+v*lm3Unit ≤ col.cap) :
    2*u+v ≤ 1-1/1000000 ∧
    2*u+5*v ≤ 2-(1-(3087/25000))*(7/32)-1/1000000 ∧
    (2+2*(7/32))*u+(5-2*(7/32))*v ≤ 2-1/1000000 ∧
    4*u+5*v ≤ 3-1/1000000 := by
  simp only [lm3Check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := h
  have cert (a b m : ℕ) (hm : lm3Upper (lm3Side edges col.uCells 0) (lm3Side edges col.uCells 1)
      (lm3Side edges col.vCells 0) (lm3Side edges col.vCells 1) col.cap a b ≤ m) :
      (a:ℝ)*(u*lm3Unit)+(b:ℝ)*(v*lm3Unit) ≤ m :=
    (lm3Upper_sound hul huh hvl hvh hcap).trans (by exact_mod_cast hm)
  have h₁ := cert 2 1 _ h₁
  have h₂ := cert 2 5 _ h₂
  have h₃ := cert 39 73 _ h₃
  have h₄ := cert 4 5 _ h₄
  norm_num [lm3Unit] at h₁ h₂ h₃ h₄
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃],by linarith only [h₄]⟩

/-- A list of exponents in the corresponding cells, retaining repeated cell indices. -/
def LM3CellValues (edges cells : List ℕ) (x : List ℝ) : Prop :=
  List.Forall₂ (fun i t ↦ ((edges[i]?.getD 0 : ℕ):ℝ) ≤ t*lm3Unit ∧
    t*lm3Unit ≤ ((edges[i+1]?.getD 0 : ℕ):ℝ)) cells x

theorem lm3Side_sum {edges cells : List ℕ} {x : List ℝ} (h : LM3CellValues edges cells x) :
    (lm3Side edges cells 0:ℝ) ≤ x.sum*lm3Unit ∧ x.sum*lm3Unit ≤ (lm3Side edges cells 1:ℝ) := by
  induction h with
  | nil => simp [lm3Side]
  | cons hd _ ih =>
    rw [List.sum_cons, add_mul]
    simpa only [lm3Side, List.map_cons, List.sum_cons, Nat.cast_add, Nat.add_zero] using
      And.intro (add_le_add hd.1 ih.1) (add_le_add hd.2 ih.2)

theorem lm3Check_sound_on_cells {edges : List ℕ} {col : LM3Column} (h : lm3Check edges col = true)
    {u v : List ℝ} (hu : LM3CellValues edges col.uCells u) (hv : LM3CellValues edges col.vCells v)
    (hc : (u.sum+v.sum)*lm3Unit ≤ col.cap) :
    2*u.sum+v.sum ≤ 1-1/1000000 ∧
    2*u.sum+5*v.sum ≤ 2-(1-(3087/25000))*(7/32)-1/1000000 ∧
    (2+2*(7/32))*u.sum+(5-2*(7/32))*v.sum ≤ 2-1/1000000 ∧
    4*u.sum+5*v.sum ≤ 3-1/1000000 := by
  obtain ⟨hul,huh⟩ := lm3Side_sum hu
  obtain ⟨hvl,hvh⟩ := lm3Side_sum hv
  exact lm3Check_sound h hul huh hvl hvh (by simpa only [add_mul] using hc)

#print axioms lm3Upper_sound
#print axioms lm3Check_sound
#print axioms lm3Side_sum
#print axioms lm3Check_sound_on_cells

end GoldbachT12.T12
