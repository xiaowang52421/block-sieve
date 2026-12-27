import BSV2.Kronecker
import BSV2.Prepare
import BSV2.FrequencyCost

namespace BSV2
open Finset
variable {E R : Type} [CommRing E] [CommRing R] [Algebra R E] {n S u v k : ℕ}

/-- Zero extension of a finite vector, including its coefficients above degree 2u-1. -/
theorem full_product (x y : Fin u → E) :
    coefficient (2*u) (linearProduct u x y) = plusMul (coefficient u x) (coefficient u y) := by
  have hx : coefficient u x = collect univ Fin.val x := coefficient_eq_collect _ _
  have hy : coefficient u y = collect univ Fin.val y := coefficient_eq_collect _ _
  rw [hx,hy,collect_product]
  funext i
  unfold collect
  rw [sum_product]
  by_cases hi : i < 2*u
  · rw [coefficient_lt _ hi]
    rfl
  · rw [coefficient,dite_eq_right hi]
    symm
    exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => ite_eq_right (by dsimp; omega)

def sample (u : ℕ) (x : ℕ → E) (i : Fin u) := x i.val

def pad (x : Fin u → E) : Fin (2*u) → E := sample (2*u) (coefficient u x)

theorem coeff_sample {x : ℕ → E} (h : ∀ i, u ≤ i → x i = 0) :
    coefficient u (sample u x) = x := by
  funext i
  by_cases hi : i<u
  · rw [coefficient_lt _ hi];rfl
  · rw [coefficient,dite_eq_right hi,h _ (not_lt.mp hi)]

theorem coeff_pad (x : Fin u → E) : coefficient (2*u) (pad x) = coefficient u x := by
  apply coeff_sample
  intro i hi
  exact dite_eq_right (by omega : ¬i<u)

theorem zero_after_collect {I : Type} (T : Finset I) (a : I → ℕ) (f : I → E)
    (h : ∀ i ∈ T, a i < u) :
    ∀ v, u ≤ v → collect T a f v = 0 := by
  intro v hv
  unfold collect
  exact sum_eq_zero (fun i hi => ite_eq_right ((h _ hi).trans_le hv).ne)

theorem triple_product (x y z : Fin u → E) :
    coefficient (2*(2*u)) (linearProduct (2*u) (linearProduct u x y) (pad z)) =
      plusMul (plusMul (coefficient u x) (coefficient u y)) (coefficient u z) := by
  rw [full_product,full_product,coeff_pad]

namespace FourierData
variable {P : Layout S} (D : FourierData R E P)
noncomputable section

abbrev Slots (P : Layout S) (n : ℕ) := Fin (P.len n) × Fin P.e
abbrev Wide (P : Layout S) (n : ℕ) := Fin (2*(2*P.len n)) × Fin P.e

def series (n : ℕ) (A : ℕ → ℕ) (f : ℕ → R) (k : ℕ) :=
  sample (P.len n) (D.wave (initial n.sqrt) A f k)

theorem series_congr (hs : 0 < S) (A : ℕ → ℕ) (f : ℕ → R) (k : ℕ)
    (h : ∀ i ∈ initial n.sqrt, A i/S ≤ H n + 2) :
    coefficient (P.len n) (D.series n A f k) = D.wave (initial n.sqrt) A f k := by
  unfold series
  apply coeff_sample
  rw [D.wave_eq hs]
  exact zero_after_collect _ _ _ (fun _ hi => P.lane_lt (h _ hi))

def weight (n k : ℕ) (i : Wide P n) : R :=
  if i.1.val < 3*P.len n then D.prepared n k i.1.val i.2.val else 0

def triple (n : ℕ) (x y z : Slots P n → R) : Wide P n → R :=
  let B := PowerVec.ofData D
  B.bilift (linearProduct (2*P.len n)) (B.bilift (linearProduct (P.len n)) x y)
    (B.pack (pad (B.unpack z)))

def weighed (n k : ℕ) (x y z : Slots P n → R) :=
  pairing (D.weight n k) (D.triple n x y z)

def scanWord (n : ℕ) (A : ℕ → ℕ) (f : ℕ → R) (k : ℕ) :=
  (PowerVec.ofData D).pack (D.series n A f k)

theorem weight_spec (hs : 0 < S) (hn : P.N < 2^H n) (hk : k < P.N)
    (x : Fin (2*(2*P.len n)) → E) :
    pairing (D.weight n k) ((PowerVec.ofData D).pack x) =
    ∑ w ∈ range (3*P.len n), D.functional n k w (coefficient (2*(2*P.len n)) x w) := by
  have he (i : Fin (2*(2*P.len n))) :
      (∑ a : Fin P.e, D.weight n k (i,a) * (PowerVec.ofData D).pack x (i,a)) =
        if i.val < 3*P.len n then D.functional n k i.val
          (coefficient (2*(2*P.len n)) x i.val) else 0 := by
    by_cases hi : i.val < 3*P.len n
    · rw [ite_eq_left hi,coefficient_lt _ i.isLt,D.prepared_eq hs hn hk,
        ← Fin.sum_univ_eq_sum_range]
      simp only [weight,ite_eq_left hi,PowerVec.pack,PowerVec.encode,PowerVec.ofData]
    · simp [weight,hi]
  rw [pairing,Fintype.sum_prod_type]
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 3*P.len n then
    D.functional n k i (coefficient (2*(2*P.len n)) x i) else 0),← sum_filter]
  have hh : (range (2*(2*P.len n))).filter (· < 3*P.len n) = range (3*P.len n) := by
    ext i; simp only [mem_filter,mem_range];omega
  rw [hh]

theorem local_correct (L : Labels n S) (f g z : ℕ → R) (hn : P.N < 2^H n) (hk : k < P.N) :
    D.weighed n k (D.scanWord n L.A f k) (D.scanWord n L.A g k) (D.scanWord n L.C z k) =
      D.frequency L f g z k := by
  simp only [weighed,triple,scanWord,PowerVec.bilift,PowerVec.unpack_pack]
  rw [D.weight_spec L.posS hn hk,triple_product,
    D.series_congr L.posS _ _ _ (fun _ hi => L.high_A hi),
    D.series_congr L.posS _ _ _ (fun _ hi => L.high_A hi),
    D.series_congr L.posS _ _ _ (fun _ hi => L.high_C hi)]
  rfl

end
end FourierData
end BSV2

