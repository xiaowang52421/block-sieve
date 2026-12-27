import BSV2.Dense

/-! The unconditional shear bound. -/
namespace BSV2.Tensor
open Finset SparseCount
variable {R : Type} [CommRing R] {t : ℕ}

def aboveOn (J : Finset (Fin t)) (y x : BoolGrid t) :=
  (∀ i, y i ≤ x i) ∧ (∀ i, i ∉ J → y i=x i)
instance (J : Finset (Fin t)) (y x : BoolGrid t) : Decidable (aboveOn J y x) := by
  unfold aboveOn; infer_instance

def zeta (J : Finset (Fin t)) (v : BoolGrid t → R) (y : BoolGrid t) :=
  ∑ x, if aboveOn J y x then v x else 0

def raiseBit (i : Fin t) (y : BoolGrid t) := Function.update y i (1:Fin 2)

def oneBit (i : Fin t) (v : BoolGrid t → R) (y : BoolGrid t) :=
  v y + if y i=0 then v (raiseBit i y) else 0

theorem oneBit_cost (i : Fin t) :
    Feasible (R:=R) (oneBit i) (Fintype.card (BoolGrid t)) := by
  let g (y : BoolGrid t) : Gate R (BoolGrid t) :=
    ⟨1,some y,1,if y i=0 then some (raiseBit i y) else none⟩
  apply (Feasible.layer g).congr
  intro v y
  by_cases h : y i = 0 <;> simp [oneBit,g,Gate.run,h]

theorem insert_info {J : Finset (Fin t)} {i : Fin t} (_hi : i ∉ J) (x y : BoolGrid t) :
    aboveOn (insert i J) y x ↔
      aboveOn J y x ∨ (y i=0 ∧ aboveOn J (raiseBit i y) x) := by
  constructor
  · rintro ⟨ha,hb⟩
    by_cases he : y i = x i
    · left
      refine ⟨ha,fun j hj => ?_⟩
      by_cases h : j=i
      · subst j;exact he
      · exact hb _ (by simp [h,hj])
    · have hz := ha i
      have h0 : y i=0 := by omega
      have h1 : x i=1 := by omega
      right
      refine ⟨h0,fun j => ?_,fun j hj => ?_⟩
      · by_cases h : j=i
        · subst j; simp [raiseBit,h1]
        · simpa [raiseBit,h] using ha j
      · by_cases h : j=i
        · subst j; simp [raiseBit,h1]
        · rw [raiseBit,Function.update_of_ne h]
          exact hb _ (by simp [h,hj])
  · rintro (⟨ha,hb⟩ | ⟨h0,ha,hb⟩)
    · exact ⟨ha,fun j hj => hb _ (fun h => hj (mem_insert_of_mem h))⟩
    · constructor
      · intro j
        by_cases h : j=i
        · subst j;rw [h0]; exact Fin.zero_le _
        · have h' := ha j
          rwa [raiseBit,Function.update_of_ne h] at h'
      · intro j hj
        have h : j≠i := fun h => hj (by rw [h];simp)
        have h' := hb j (fun hh => hj (mem_insert_of_mem hh))
        rwa [raiseBit,Function.update_of_ne h] at h'

theorem zeta_step {J : Finset (Fin t)} {i : Fin t} (hi : i ∉ J)
    (v : BoolGrid t → R) (y : BoolGrid t) : oneBit i (zeta J v) y = zeta (insert i J) v y := by
  by_cases h : y i=0
  · rw [oneBit,ite_eq_left h,zeta,zeta,zeta, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hx : aboveOn J y x → ¬ aboveOn J (raiseBit i y) x := by
      intro h1 h2
      have a := h1.2 i hi
      have b := h2.2 i hi
      rw [raiseBit,Function.update_self] at b
      omega
    simp only [insert_info hi,h,true_and]
    by_cases he : aboveOn J y x
    · simp [he,hx he]
    · simp [he]
  · simp only [oneBit,h,ite_false,add_zero,zeta,insert_info hi,false_and,or_false]

theorem zeta_cost (J : Finset (Fin t)) :
    Feasible (R:=R) (zeta J) (J.card*Fintype.card (BoolGrid t)) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul]
    apply (Feasible.permute id).congr
    intro v y
    have he : ∀ x, aboveOn ∅ y x ↔ y=x := by
      intro x
      refine ⟨fun h => funext (fun i => h.2 i (notMem_empty _)),?_⟩
      rintro rfl
      exact ⟨fun _ => le_rfl,fun _ _ => rfl⟩
    simp [zeta,he]
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_mul]
    exact (ih.seq (oneBit_cost i)).congr (zeta_step hi)

theorem shear_classical (t : ℕ) :
    Feasible (R:=R) (shearPower t) (t*2^t) := by
  have h := zeta_cost (R:=R) (univ : Finset (Fin t))
  rw [card_univ,Fintype.card_fin, show Fintype.card (BoolGrid t)=2^t from by simp [BoolGrid]] at h
  exact h.congr (fun v y => by simp [zeta,aboveOn,shearPower])

theorem classical_law (G : ℕ) : KernelLaw G 1 1 (fun t => t*2^t) := by
  intro j _
  push_cast
  rw [Real.rpow_one]
  nlinarith [show (0:ℝ) ≤ 2^j by positivity]

end BSV2.Tensor

