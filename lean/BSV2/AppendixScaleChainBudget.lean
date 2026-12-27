import BSV2.AppendixScaleChainBatch

/-! Include descriptor dispatch and both packed relayouts in the
charged Dense chain. The empty selected set bypasses the group loop. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit
variable {b U G A₀ k ell q : ℕ}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)}
variable {E : Type}
variable {P : Bank.Plan b} {α : ℝ} {ts : List (Ticket I E)}

def adjustedKernel (P : Bank.Plan b) (j : ℕ) := P.unitTime j+291*2^j
def adjustedRate (b U A₀ : ℕ) := max (factor b U+80) (A₀+291)

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem adjusted_law (hp : Bank.Paid P A₀ α) (ha : 0≤α) :
    KernelLaw G (adjustedRate b U A₀) α (adjustedKernel P) := by
  intro j hj
  have h := hp.law G j hj
  have hpow : 1≤((j:ℝ)+1)^α := Real.one_le_rpow (by simp) ha
  have ha' := mul_le_mul_of_nonneg_left hpow (show 0≤291*(2:ℝ)^j by positivity)
  have hm : ((A₀+291:ℕ):ℝ)≤(adjustedRate b U A₀:ℝ) := by
    exact_mod_cast (show A₀+291≤adjustedRate b U A₀ from le_max_right ..)
  have hm' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (show 0≤(2:ℝ)^j by positivity)) (show 0≤((j:ℝ)+1)^α by positivity)
  unfold adjustedKernel
  push_cast at hm' ⊢
  nlinarith only [h,ha',hm']

theorem shear_adjusted (Q : Pairs I) (hs : eligible S J) :
    shearWork U (adjustedKernel P) Q J S =
      shearWork U P.unitTime Q J S+291*(U*S.card) := by
  have hv := cube_volume (hs (restrict Q J) (restrict_confined Q J))
  unfold shearWork adjustedKernel
  rw [sum_add_distrib,← mul_sum,hv]
  ring

theorem ticket_charge (x : Ticket I E) (hs : eligible S J) (hU : 0<U) (hS : 0<S.card) :
    66+x.cost P U J S ≤
      stageWork U (adjustedKernel P) J S (countStage U (adjustedRate b U A₀) x.piece) := by
  have hV : 1≤U*S.card := Nat.mul_pos hU hS
  cases x with
  | mono M t p =>
    simp only [Ticket.cost,Ticket.piece,countStage,stageWork,Bool.false_eq_true,ite_false,
      sum_const,nsmul_eq_mul]
    have hA : factor b U+80≤adjustedRate b U A₀ := le_max_left ..
    have hA' := Nat.mul_le_mul_right (U*S.card) hA
    nlinarith only [hV,hA']
  | shear Q o =>
    simp only [Ticket.cost,Ticket.piece,countStage,stageWork,ite_true]
    rw [shear_adjusted (P:=P) (U:=U) Q hs]
    nlinarith only [hV]

theorem walk_dense (hs : eligible S J) (hU : 0<U) (hS : 0<S.card) :
    walkTime P U J S ts ≤ 3+denseReplay U (adjustedKernel P) J S
      (ts.map fun x => countStage U (adjustedRate b U A₀) x.piece) := by
  unfold walkTime denseReplay
  rw [List.map_map]
  exact Nat.add_le_add_left (List.sum_le_sum fun x _ => ticket_charge x hs hU hS) _

theorem walk_cap (hp : Bank.Paid P A₀ α) (hα : 0≤α) (hs : eligible S J)
    (hU : 0<U) (hS : 0<S.card) (hcost : ts.length*adjustedRate b U A₀≤ell^q) :
    walkTime P U J S ts ≤ 3+denseCap U ell q α S.card J.card := by
  apply (walk_dense (A₀:=A₀) hs hU hS).trans
  apply Nat.add_le_add_left
  apply denseReplay_le_cap (adjusted_law hp hα) hα hs
  · intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    exact stage_local U _ p.piece
  · rwa [List.length_map]

theorem active_walk_cap (hp : Bank.Paid P A₀ α) (hα : 0≤α) (hs : eligible S J)
    (hU : 0<U) (hcost : ts.length*adjustedRate b U A₀≤ell^q) :
    activeWalkTime P U J S ts k ≤ 5+k*(36+denseCap U ell q α S.card J.card) := by
  by_cases he : S.card=0
  · rw [activeWalkTime,ite_eq_left he]
    omega
  · rw [activeWalkTime,ite_eq_right he]
    have hh := walk_cap hp hα hs hU (Nat.pos_of_ne_zero he) hcost
    have he' : k*(33+walkTime P U J S ts)≤k*(36+denseCap U ell q α S.card J.card) := by
      simpa only [← Nat.add_assoc] using Nat.mul_le_mul_left k (Nat.add_le_add_left hh 33)
    unfold manyWalkTime
    omega

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain
