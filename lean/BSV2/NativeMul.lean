import BSV2.Radix

namespace BSV2.PowerVec
open Finset
variable {E R : Type} [CommRing E] [CommRing R] [Algebra R E]
variable {n c g k : ℕ}

variable (B : PowerVec R E c)

def internalMul (x y : Fin c → R) := B.encode (B.decode x * B.decode y)

theorem internal_eq (x y : Fin c → R) :
    B.evalPowers (fun i : Fin (2*c) => i.val) (linearProduct c x y) =
      B.decode x * B.decode y := by
  unfold evalPowers decode linearProduct
  simp only [map_sum, map_mul, apply_ite (algebraMap R E), map_zero]
  rw [sum_mul]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  let t := destination (i,j)
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · rw [ite_eq_left (show i.val+j.val=t.val from rfl)]
    change _ * B.T^(i.val+j.val) = _
    rw [pow_add]
    ac_rfl
  · intro a _ ha
    have h : ¬ i.val+j.val=a.val := fun e => ha (Fin.ext e.symm)
    rw [ite_eq_right h,zero_mul]

theorem internal_bilinear (hs : B.Sparse) (hg : Bilinear (R:=R) (linearProduct c) g) :
    Bilinear B.internalMul (g+13*c) := by
  have h := B.reduce_powers hs (fun i : Fin (2*c) => i.val)
  rw [Fintype.card_fin] at h
  refine ((hg.post h).mono (by omega)).congr ?_
  intro x y o
  rw [internal_eq]
  rfl

def frequencyMul (F : Phase E n) (x y : Fin n → E) :=
  F.idft (fun k => dft n F.root x k * dft n F.root y k)

def bilift {I J O : Type} (f : (I → E) → (J → E) → O → E) (x : I × Fin c → R)
    (y : J × Fin c → R) :=
  B.pack (f (B.unpack x) (B.unpack y))

theorem cyclic_bilinear (F : Phase E n)
    (hf : B.cheap (dft n F.root) k) (hi : B.cheap F.idft (k+n*c))
    (h : Bilinear B.internalMul g) :
    Bilinear (B.bilift (frequencyMul F)) (n*g+3*k+n*c) := by
  have hr := h.independent (K:=Fin n)
  rw [Fintype.card_fin] at hr
  refine ((hr.sandwich hf hf hi).mono (by omega)).congr ?_
  intro x y o
  let X := dft n F.root (B.unpack x)
  let Y := dft n F.root (B.unpack y)
  have he : (fun i : Fin n × Fin c => B.internalMul
      (fun j => B.pack X (i.1,j)) (fun j => B.pack Y (i.1,j)) i.2) =
      B.pack (fun i => X i*Y i) := by
    funext i
    simp only [internalMul, pack, decode_encode]
  unfold lift
  rw [he, B.unpack_pack]
  rfl

end BSV2.PowerVec

namespace BSV2.Phase
open Finset
variable {E I J : Type} [CommRing E] {n : ℕ} (F : Phase E n)

theorem idft_sum [Fintype I] (f : I → Fin n → E) (t : Fin n) :
    F.idft (fun k => ∑ i, f i k) t = ∑ i, F.idft (f i) t := by
  unfold idft
  simp only [mul_sum]
  rw [sum_comm]

theorem idft_term (t : Fin n) (j : ℕ) (hj : j < n) (x : E) :
    F.idft (fun k => F.χ k j * x) t = if j=t.val then x else 0 := by
  have h := congrArg (· * x) (F.orth_fin t ⟨j,hj⟩)
  simpa only [idft,ite_mul,one_mul,zero_mul,mul_sum,sum_mul,mul_assoc,
    Fin.ext_iff,eq_comm (a:=j)] using h

theorem reconstruct [Fintype I] [Fintype J] (t : Fin n)
    (a : I → ℕ) (b : J → ℕ) (x : I → E) (y : J → E)
    (h : ∀ i j, a i + b j < n) :
    F.idft (fun k =>
      (∑ i, F.χ k (a i) * x i) * (∑ j, F.χ k (b j) * y j)) t =
      ∑ i, ∑ j, if a i + b j = t.val then x i * y j else 0 := by
  simp only [sum_mul]
  simp only [mul_sum]
  rw [F.idft_sum (fun i k => ∑ j, F.χ k (a i)*x i*(F.χ k (b j)*y j))]
  refine sum_congr rfl fun i _ => ?_
  rw [F.idft_sum (fun j k => F.χ k (a i)*x i*(F.χ k (b j)*y j))]
  refine sum_congr rfl fun j _ => ?_
  have he : (fun k : Fin n => F.χ k (a i)*x i*(F.χ k (b j)*y j)) =
      (fun k : Fin n => F.χ k (a i + b j)*(x i*y j)) := by
    funext k; rw [F.χ_add]; ac_rfl
  rw [he,F.idft_term _ _ (h i j)]

end BSV2.Phase

