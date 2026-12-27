import BSV2.CRTPhase

namespace BSV2.Axis
open Tensor SparseCount Sync Finset
variable {t G N d : ℕ} {E : Type} [CommRing E]

structure Partition (t G : ℕ) where
  group : Fin t → Fin G
  size : ∀ j, 3 ≤ Fintype.card {i // group i = j} ∧ Fintype.card {i // group i = j} ≤ 6

def distribute (ht : 3*G ≤ t) (hu : t < 6*G) : Partition t G where
  group i := ⟨i.val%G,Nat.mod_lt _ (by omega)⟩
  size j := by
    let g (i : Fin t) : Fin G := ⟨i.val%G,Nat.mod_lt _ (by omega)⟩
    have hg : 0 < G := by omega
    let idx (i : Fin 3) : Fin t := ⟨j.val+G*i.val,by
      have he := Nat.mul_le_mul_left G (show i.val+1 ≤ 3 from i.isLt)
      rw [Nat.mul_succ] at he;omega⟩
    have hi (i : Fin 3) : g (idx i) = j := Fin.ext
      ((Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt j.isLt))
    let f (i : Fin 3) : {i // g i=j} := ⟨idx i,hi i⟩
    let h (i : {i // g i=j}) : Fin 6 := ⟨i.val.val/G,(Nat.div_lt_iff_lt_mul hg).mpr
      (i.val.isLt.trans hu)⟩
    have h1 : Function.Injective f := by
      intro x y he
      have hz : j.val+G*x.val = j.val+G*y.val := congrArg (fun i => i.val.val) he
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hg (Nat.add_left_cancel hz))
    have h2 : Function.Injective h := by
      intro x y he
      have hd : x.val.val/G=y.val.val/G := congrArg Fin.val he
      have hm : x.val.val%G=y.val.val%G := congrArg Fin.val (x.property.trans y.property.symm)
      exact Subtype.ext (Fin.ext (by rw [← Nat.mod_add_div x.val.val G,hd,hm,Nat.mod_add_div]))
    exact ⟨(Fintype.card_fin 3).symm.trans_le (Fintype.card_le_of_injective f h1),
      (Fintype.card_le_of_injective h h2).trans_eq (Fintype.card_fin _)⟩

def count (t : ℕ) := 2^(Nat.log 2 (t/3))

theorem count_bounds (ht : 3 ≤ t) : 3*count t ≤ t ∧ t < 6*count t := by
  have h : 0 < t/3 := by omega
  have h1 := Nat.pow_log_le_self 2 h.ne'
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t/3)
  rw [pow_succ] at h2
  unfold count;omega

def groupBy (ht : 3 ≤ t) := distribute (count_bounds ht).1 (count_bounds ht).2

namespace Partition

variable (A : Partition t G) (Q : Moduli (Fin t) N)

abbrev In (j : Fin G) := {i // A.group i = j}
abbrev Block (j : Fin G) := (i : A.In j) → Fin (Q.q i.val)

def combine : Q.Index ≃ Address (A.Block Q) :=
  (Equiv.piCongrLeft (fun i => Fin (Q.q i)) (Equiv.sigmaFiberEquiv A.group)).symm.trans
    (Equiv.piCurry (fun j (i : A.In j) => Fin (Q.q i.val)))

theorem combine_apply (x : Q.Index) (j : Fin G) (i : A.In j) :
    A.combine Q x j i = x i.val := rfl

noncomputable def label : Fin N ≃ Address (A.Block Q) := Q.crt.trans (A.combine Q)

noncomputable def pieces (F : Phase E N) (j : Fin G) : Matrix (A.Block Q j) (A.Block Q j) E :=
  axisProduct (J:=A.In j) (I:=fun i => Fin (Q.q i.val))
    (fun i => (Q.axisPhase F i.val).forwardMatrix) univ

theorem group_identity (F : Phase E N) (x y : Fin N) :
    product (A.pieces Q F) (A.label Q y) (A.label Q x) = F.forwardMatrix y x := by
  rw [product_apply, ← Q.decompose F x y]
  simp only [pieces, axis_all]
  exact Fintype.prod_fiberwise A.group
    (fun i => (Q.axisPhase F i).forwardMatrix (Q.crt y i) (Q.crt x i))

theorem group_depth (F : Phase E N) (hd : ∀ i, Space d (16*Q.q i)
    (Q.axisPhase F i).forwardMatrix.mulVec) (j : Fin G) :
    Depth (186*d) (A.pieces Q F j).mulVec := by
  let I (i : A.In j) := Fin (Q.q i.val)
  have h (i : A.In j) : 4 ≤ Fintype.card (I i) := by
    rw [show Fintype.card (I i) = Q.q i.val from Fintype.card_fin _]
    exact le_trans (by decide) (Q.large _)
  have hw (i : A.In j) : Space d (16*Fintype.card (I i))
      (Q.axisPhase F i.val).forwardMatrix.mulVec := by
    rw [show Fintype.card (I i) = Q.q i.val from Fintype.card_fin _]
    exact hd i.val
  have hu := parallel_group (I:=I) (fun i => (Q.axisPhase F i.val).forwardMatrix)
    hw h (A.size j).1 univ
  apply hu.mono
  rw [card_univ]
  have hle : Fintype.card (A.In j) ≤ 6 := (A.size j).2
  exact (Nat.mul_le_mul_right _ hle).trans_eq (by ring)

theorem joint (F : Phase E N) (hd : ∀ i,
    Space d (16*Q.q i) (Q.axisPhase F i).forwardMatrix.mulVec) :
    ∃ ps : List (Piece (A.Block Q) E), ps.length=372*d ∧ ∀ x y : Fin N,
      product (chain ps) (A.label Q y) (A.label Q x) = F.forwardMatrix y x := by
  obtain ⟨ps,hps,hc⟩ := synchronize_matrices _ (A.group_depth Q F hd)
  exact ⟨ps,hps.trans (by ring),fun x y => by rw [hc];exact A.group_identity Q F x y⟩

end Partition
end BSV2.Axis

