import BSV2.LocalProduct

/-! Specialization followed by transposition can reuse a fixed reverse tape.
The input-dependent values occur only at the product layer. -/
namespace BSV2
open Finset
variable {R I J O K : Type} [CommRing R]

theorem pairing_swap [Fintype I] (x y : I → R) : pairing x y = pairing y x := by
  simp only [pairing,mul_comm]

namespace BiNet

def batch (P : BiNet R I J O) (K : Type) : BiNet (K → R) I J O where
  nodes := P.nodes
  finite := P.finite
  left := P.left.specialize Net.broadcast
  right := P.right.specialize Net.broadcast
  finish := P.finish.specialize Net.broadcast

theorem batch_size (P : BiNet R I J O) (K : Type) : (P.batch K).size = P.size := by
  simp only [size,batch,Net.size_specialize]
  rfl

theorem batch_single (P : BiNet R I J O) (x : I → K → R) (y : J → K → R) (o : O) (k : K) :
    (P.batch K).run x y o k = P.run (fun i => x i k) (fun j => y j k) o := by
  simp only [batch,run,Net.run_broadcast,Pi.mul_apply]

variable [Fintype O]

noncomputable def back (P : BiNet R I J O) (x : I → R) (w : O → R) :=
  P.right.transpose.run (fun i => P.left.run x i * P.finish.transpose.run w i)

theorem back_pair [Fintype J] (P : BiNet R I J O) (x : I → R) (y : J → R) (w : O → R) :
    pairing (P.run x y) w = pairing y (P.back x w) := by
  rw [run,Net.transpose_pair,back,← P.right.transpose_pair]
  unfold pairing
  exact sum_congr rfl fun _ _ => by dsimp only; ac_rfl

noncomputable def backSize (P : BiNet R I J O) :=
  P.left.size + P.finish.transpose.size + Fintype.card P.nodes + P.right.transpose.size

theorem back_bound (P : BiNet R I J O) :
    P.backSize ≤ 2*P.size + Fintype.card O := by
  rw [backSize,Net.transpose_size,Net.transpose_size,size]
  omega

theorem back_bilinear (P : BiNet R I J O) :
    Bilinear P.back P.backSize :=
  ⟨⟨P.nodes,P.finite,P.left,P.finish.transpose,P.right.transpose⟩,rfl,le_rfl⟩

noncomputable def backNet (P : BiNet R I J O) : BiNet R I O J :=
  ⟨P.nodes,P.finite,P.left,P.finish.transpose,P.right.transpose⟩

theorem backNet_run (P : BiNet R I J O) (x : I → R) (w : O → R) :
    P.backNet.run x w = P.back x w := rfl

end BiNet

namespace PowerVec
open FourierData
variable {E : Type} [CommRing E] [Algebra R E] {s e : ℕ} (B : PowerVec R E e)

def prolong (x : Fin s × Fin e → R) (i : Fin (2*s) × Fin e) :=
  if h : i.1.val < s then x (⟨i.1.val,h⟩,i.2) else 0

def crop (y : Fin (2*s) × Fin e → R) (i : Fin s × Fin e) :=
  y (⟨i.1.val,by omega⟩,i.2)

theorem extend_pair (x : Fin s × Fin e → R) (y : Fin (2*s) × Fin e → R) :
    pairing (prolong x) y = pairing x (crop y) := by
  let f (i : Fin s × Fin e) : Fin (2*s) × Fin e := (⟨i.1.val,by omega⟩,i.2)
  let I := (univ : Finset (Fin (2*s) × Fin e)).filter (fun i => i.1.val < s)
  have h : Set.InjOn f ↑(univ : Finset (Fin s × Fin e)) := by
    intro i _ j _ hij
    simp only [f, Prod.mk.injEq,Fin.ext_iff] at hij
    exact Prod.ext (Fin.ext hij.1) (Fin.ext hij.2)
  have he : univ.image f = I := by
    ext i
    simp only [I,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      exact j.1.isLt
    · intro hi; exact ⟨(⟨i.1.val,hi⟩,i.2),rfl⟩
  unfold pairing
  have hz : ∀ i ∈ univ, i ∉ I → prolong x i * y i = 0 := by
    intro i _ hi
    simp only [I,mem_filter,mem_univ,true_and] at hi
    simp [prolong,hi]
  rw [← sum_subset (subset_univ I) hz, ← he, sum_image h]
  refine sum_congr rfl fun i _ => ?_
  simp [prolong,crop,f]

theorem pack_pad (z : Fin s × Fin e → R) :
    B.pack (pad (B.unpack z)) = prolong z := by
  funext i
  unfold prolong
  split
  next h =>
    have he := congrFun (B.pack_unpack z) (⟨i.1.val,h⟩,i.2)
    rw [pack,pad,sample,coefficient_lt _ h]
    exact he
  next h => simp [pack,pad,sample,coefficient,h,encode]

theorem extend_cost (s e : ℕ) :
    Feasible (R:=R) (I:=Fin s × Fin e) (prolong (s:=s) (e:=e)) 0 := by
  let f (i : Fin (2*s) × Fin e) : Option (Fin s × Fin e) :=
    if h : i.1.val < s then some (⟨i.1.val,h⟩,i.2) else none
  refine (Feasible.copy f).congr ?_
  intro x i
  unfold wires prolong f
  split <;> rfl

end PowerVec
end BSV2

