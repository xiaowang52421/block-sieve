import BSV2.OddAxis

/-! Parallel fibres borrow from groups of 16 to 31 fibres. -/
namespace BSV2.Sync
open Finset Function
variable {E X Y J W : Type} [CommRing E] {c d : ℕ}

def fibre (i : J) : X ↪ J × X := ⟨fun x => (i,x),fun _ _ h => congrArg Prod.snd h⟩

def onRows [DecidableEq J] (S : Finset J) (f : Endo E X) : Endo E (J × X) :=
  fun x i => if i.1 ∈ S then copies f x i else x i

omit [CommRing E] in
theorem row_add [DecidableEq J] {S : Finset J} {i : J} (hi : i ∉ S) (f : Endo E X) :
    onEmbed (fibre i) f ∘ onRows S f = onRows (insert i S) f := by
  funext x p
  obtain ⟨j,y⟩ := p
  rw [Function.comp_apply]
  by_cases h : j=i
  · subst j
    change onEmbed (fibre i) f _ (fibre i y) = _
    rw [embed_at]
    have he : onRows S f x ∘ (fibre i) = fun y => x (i,y) := by
      funext z
      change onRows S f x (i,z) = _
      simp [onRows,hi]
    rw [he]
    simp [onRows,copies]
  · rw [embed_off (fibre i) _ _ (w:=(j,y))
      (fun z he => h (congrArg Prod.fst he).symm)]
    simp [onRows,h]

section Many
variable [Fintype X] [Fintype J] {f : Endo E X}

theorem small_copies (hf : Space d c f) (h : c ≤ Fintype.card J*Fintype.card X) :
    Depth (Fintype.card J*d) (copies (X:=J) f) := by
  classical
  have hrow (S : Finset J) : Depth (S.card*d) (onRows S f) := by
    induction S using Finset.induction_on with
    | empty =>
      apply (Depth.idle _).congr
      intro x i
      simp [onRows]
    | @insert i S hi ih =>
      have ha := hf (J × X) (by rw [Fintype.card_prod];exact h) (fibre i)
      rw [card_insert_of_notMem hi,Nat.succ_mul,← row_add hi f]
      exact ih.seq ha
  have hh := hrow univ
  rw [card_univ] at hh
  exact hh.congr (fun _ _ => by simp [onRows])

def packCount (m : ℕ) := m/16
def groupCount (m : ℕ) (i : Fin (packCount m)) := 16 + if i.val=0 then m%16 else 0

theorem group_sizes (m : ℕ) (i : Fin (packCount m)) :
    16 ≤ groupCount m i ∧ groupCount m i ≤ 31 := by unfold groupCount; split <;> omega

theorem sum_groups {m : ℕ} (h : 16 ≤ m) :
    ∑ i, groupCount m i = m := by
  have ht : 0 < packCount m := Nat.div_pos h (by decide)
  let z : Fin (packCount m) := ⟨0,ht⟩
  have he (i : Fin (packCount m)) : i.val=0 ↔ z=i := by
    rw [Fin.ext_iff]; exact eq_comm
  simp only [groupCount,he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [sum_ite_eq_of_mem _ _ (fun _ => m%16) (mem_univ z),Nat.mul_comm]
  exact Nat.div_add_mod m _

abbrev Groups (m : ℕ) := Σ i : Fin (packCount m), Fin (groupCount m i)

theorem group_order {m : ℕ} (h : 16 ≤ m) : Fintype.card (Groups m) = m := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin] using sum_groups h

def redistribute {β : J → Type} (X : Type) :
    (Σ j : J, (β j × X)) ≃ (Sigma β × X) where
  toFun p := (⟨p.1,p.2.1⟩,p.2.2)
  invFun p := ⟨p.1.1,p.1.2,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem all_copies (hf : Space d (16*Fintype.card X) f) (h : 16 ≤ Fintype.card J) :
    Depth (31*d) (copies (X:=J) f) := by
  let m := Fintype.card J
  have hc : Fintype.card (Groups m) = Fintype.card J := group_order h
  let e := Fintype.equivOfCardEq hc
  have hs (i : Fin (packCount m)) :
      Depth (31*d) (copies (X:=Fin (groupCount m i)) f) := by
    have h₁ : 16 ≤ Fintype.card (Fin (groupCount m i)) := by
      rw [Fintype.card_fin];exact (group_sizes ..).1
    have h₂ : Fintype.card (Fin (groupCount m i)) ≤ 31 := by
      rw [Fintype.card_fin];exact (group_sizes ..).2
    exact (small_copies hf (Nat.mul_le_mul_right _ h₁)).mono (Nat.mul_le_mul_right _ h₂)
  have hp := (Depth.parallel (I:=fun i => Fin (groupCount m i) × X)
    (f:=fun i => copies (X:=Fin (groupCount m i)) f) hs).transport
      (redistribute (β:=fun i => Fin (groupCount m i)) X)
  have ht := hp.transport (Equiv.prodCongr e (Equiv.refl X))
  refine ht.congr ?_
  intro x j
  obtain ⟨j,y⟩ := j
  obtain ⟨⟨i,t⟩,rfl⟩ := e.surjective j
  simp only [along,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,Equiv.symm_apply_apply,
    Equiv.refl_symm,Equiv.refl_apply]
  rfl

end Many
end BSV2.Sync

