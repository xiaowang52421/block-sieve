import BSV2.SmallRoot

/-! In the auxiliary ring, every T^i has support at most two.
This gives a concrete reduction circuit including moves by arbitrary powers. -/
namespace BSV2.PowerVec
open Finset
variable {R E I : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {c t l : ℕ} (B : PowerVec R E c)

def Sparse : Prop :=
  ∀ i : ℕ, ∃ j k : Fin c, ∃ a b : R,
    B.T^i = algebraMap R E a * B.T^j.val + algebraMap R E b * B.T^k.val

theorem sparse_of_relation {k : ℕ} (hl : l=2 ∨ l=3) (he : c=(l-1)*l^k)
    (hr : Short.law l (l^k) B.T) (hu : IsUnit (l:E)) : B.Sparse := by
  have h := (Short.phase_law hl _ hr hu).1
  have hpos : 0 < l^k := Nat.pow_pos (by omega)
  intro i
  let j := i%(l^(k+1))
  have hj : j < l^(k+1) := Nat.mod_lt _ (Nat.pow_pos (by omega))
  rw [Short.power_mod h i]
  change ∃ a b : Fin c, ∃ s t : R, B.T^j = _
  by_cases hc : j < c
  · exact ⟨⟨j,hc⟩,⟨j,hc⟩,1,0,by simp⟩
  rw [pow_succ] at hj
  rcases hl with rfl|rfl
  · rw [show c = 2^k by simpa using he] at hc
    simp only [Short.law,ite_true] at hr
    have h1 : B.T^(2^k) = -1 := eq_neg_of_add_eq_zero_left hr
    have h2 : j-2^k < c := by simp at he; omega
    refine ⟨⟨_,h2⟩,⟨_,h2⟩,-1,0,?_⟩
    simp only [map_neg,map_one,map_zero,zero_mul,add_zero]
    calc
      _ = B.T^(2^k + (j-2^k)) := by rw [Nat.add_sub_of_le (not_lt.mp hc)]
      _ = _ := by rw [pow_add,h1]
  · simp only [Nat.reduceSub] at he
    simp only [Short.law,show ¬(3:ℕ)=2 by decide,ite_false] at hr
    have h1 : B.T^c = -(B.T^(3^k)+1) := (congrArg (B.T^·) he).trans (eq_neg_of_add_eq_zero_left hr)
    have h2 : 3^k+(j-c) < c := by omega
    have h3 : j-c < c := by omega
    refine ⟨⟨_,h2⟩,⟨_,h3⟩,-1,-1,?_⟩
    simp only [map_neg,map_one]
    calc
      _ = B.T^(c + (j-c)) := by rw [Nat.add_sub_of_le (not_lt.mp hc)]
      _ = _ := by rw [pow_add,h1,pow_add];ring

theorem decode_gather [Fintype I] (s : I → Fin c) (u x : I → R) :
    B.decode (gather (some ∘ s) u x) = ∑ i, algebraMap R E (u i*x i) * B.T^(s i).val := by
  unfold decode gather
  simp only [Function.comp_apply,Option.some.injEq,map_sum,sum_mul,apply_ite (algebraMap R E),
    map_zero,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def evalPowers [Fintype I] (a : I → ℕ) (x : I → R) : E :=
  ∑ i, algebraMap R E (x i) * B.T^(a i)

theorem reduce_powers [Fintype I] (hs : B.Sparse) (a : I → ℕ) :
    Feasible (fun x => B.encode (B.evalPowers a x)) (6*Fintype.card I+c) := by
  choose j k u v h using hs
  have h1 := gather_feasible (some ∘ j ∘ a) (u ∘ a)
  have h2 := gather_feasible (some ∘ k ∘ a) (v ∘ a)
  have hh := h1.add h2
  refine (hh.mono (by rw [Fintype.card_fin]; omega)).congr ?_
  intro x
  suffices (fun o => gather (some ∘ j ∘ a) (u ∘ a) x o +
      gather (some ∘ k ∘ a) (v ∘ a) x o) = B.encode (B.evalPowers a x) from congrFun this
  apply B.decode_injective
  rw [B.decode_add,B.decode_encode,B.decode_gather,B.decode_gather,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply,map_mul]
  rw [h (a i)]
  ring

theorem cheap_shift (hs : B.Sparse) (d : ℕ) :
    Feasible (fun x => B.encode (B.T^d * B.decode x)) (7*c) := by
  have h := B.reduce_powers hs (fun i : Fin c => d+i.val)
  rw [Fintype.card_fin] at h
  refine (h.mono (by omega)).congr ?_
  intro x i
  have h1 : B.evalPowers (fun j : Fin c => d+j.val) x = B.T^d * B.decode x := by
    unfold evalPowers decode
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    ac_rfl
  rw [h1]

theorem cheap_diagonal [Fintype I] (hs : B.Sparse) (d : I → ℕ) :
    B.cheap (fun x i => B.T^(d i) * x i) (7 * Fintype.card I * c) := by
  have h := Feasible.blocks
    (fun i (x : I × Fin c → R) => B.encode (B.T^(d i)*B.unpack x i))
    (fun _ => 7*c)
    (fun i => (B.cheap_shift hs (d i)).input (fun j => (i,j)))
  exact h.mono (by simp only [sum_const,card_univ,smul_eq_mul]; exact le_of_eq (by ring))

end BSV2.PowerVec

