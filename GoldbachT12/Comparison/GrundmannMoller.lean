import GoldbachT12.Comparison.SimplexCubature

/-! The archive's Grundmann–Möller rules as executable rational nodes. -/

open scoped BigOperators

namespace GoldbachT12.T12

def grundmannMollerLayer (n s j : ℕ) : List (RationalSimplexNode n) :=
  let denominator := n+1+2*(s-j)
  (List.Nat.antidiagonalTuple (n+1) (s-j)).map (fun b ↦
    ⟨(fun i ↦ (2*(b i.succ:ℚ)+1)/denominator),
      (-1:ℚ)^j*n.factorial*(denominator:ℚ)^(2*s+1) /
        ((4:ℚ)^s*j.factorial*(n+1+2*s-j).factorial)⟩)

def grundmannMollerNodes (n s : ℕ) : List (RationalSimplexNode n) :=
  (List.range (s+1)).flatMap (grundmannMollerLayer n s)

theorem grundmannMoller_nodes_inside (n s : ℕ) : checkSimplexNodes (grundmannMollerNodes n s) = true := by
  unfold checkSimplexNodes grundmannMollerNodes
  refine List.all_eq_true.mpr fun node hn ↦ ?_
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hn
  obtain ⟨a,ha,heq⟩ := List.mem_map.mp hj
  subst node
  have ha' := List.Nat.mem_antidiagonalTuple.mp ha
  rw [Fin.sum_univ_succ] at ha'
  have ht : (∑ i : Fin n, a i.succ) ≤ s-j := by omega
  have ht' : (∑ i : Fin n, (a i.succ:ℚ)) ≤ ((s-j:ℕ):ℚ) := by exact_mod_cast ht
  have hd : (0:ℚ) < (↑(n+1+2*(s-j)):ℚ) := by positivity
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr (fun i _ ↦ decide_eq_true (by dsimp; positivity)),decide_eq_true ?_⟩
  dsimp
  rw [← Finset.sum_div]
  apply (div_le_one hd).mpr
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [ht']

theorem grundmannMoller_degree3_dim1 : checkSimplexMoments (grundmannMollerNodes 1 1) 3 = true := by decide +kernel

#print axioms grundmannMoller_nodes_inside
#print axioms grundmannMoller_degree3_dim1

end GoldbachT12.T12
