import BSV2.AppendixProductDigits

/-! One descent and one ascent operate on whole arrays of independent
products. The same stage routine is used in both directions. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a A : ℕ}

def convolve (u : ℕ) (X Y : Grid R) (p d : ℕ) :=
  ∑ i ∈ range u, if i≤d then X p i * pad u (Y p) (d-i) else 0

theorem convolve_eq (u : ℕ) (X Y : Grid R) (p : ℕ) (d : Fin (2*u)) :
    convolve u X Y p d.val = linearProduct u (takeAt u (X p)) (takeAt u (Y p)) d := by
  unfold convolve linearProduct
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ≤ d.val
  · rw [ite_eq_left hi,pad]
    split
    next hj =>
      let j : Fin u := ⟨d.val-i.val,hj⟩
      have he (k : Fin u) : i.val+k.val=d.val ↔ k=j := by
        rw [Fin.ext_iff]
        change _ ↔ _=d.val-i.val
        omega
      simp [he,j,takeAt]
    next hj =>
      have he (k : Fin u) : i.val+k.val ≠ d.val := by have := k.isLt;omega
      simp [he]
  have he (k : Fin u) : i.val+k.val ≠ d.val := by omega
  simp [he,hi]

def down (u w n c l k : ℕ) (X : Grid R) := waves n c l (expand u w n X) k
def cyclic (n c : ℕ) (Z : Grid R) (i : ℕ) := reduce n c (Z i)
def reverseRows (n : ℕ) (z : R) (Z : Grid R) (p i d : ℕ) :=
  z * Z (p*n+(n-i)%n) d
def up (w n c l k : ℕ) (z : R) (Z : Grid R) (p : ℕ) :=
  collapse n c w (reverseRows n z (waves n c l (cyclic n c Z) k) p)

namespace Auxiliary
variable {B : PowerVec R E c} (h : Auxiliary l n c B)
include h

theorem down_eq (H : Short.Room u w n c) (hn : n=l^k) (X : Grid R)
    (p : ℕ) (i : Fin n) :
    value B (down u w n c l k X) (p*n+i.val) =
      dft n B.T (B.unpack (H.input (takeAt u (X p)))) i := by
  rw [down,h.dft_eq _ p hn]
  congr 1
  funext i
  exact congrArg B.decode (funext (fun d => expand_input H X p i d))

theorem cyclic_eq (X Y : Grid R) (i : ℕ) :
    value B (cyclic n c (convolve c X Y)) i = value B X i * value B Y i := by
  rw [value,cyclic,h.reduce_eq]
  unfold poly
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [convolve_eq]
  exact B.internal_eq _ _

theorem reverse_eq (F : Phase E n) (hf : F.root=B.T) (z : R)
    (hz : F.inv=algebraMap R E z) (hn : n=l^k) (Z : Grid R) (p : ℕ) (i : Fin n) (d : Fin c) :
    reverseRows n z (waves n c l Z k) p i.val d.val =
      B.encode (F.idft (fun j => value B Z (p*n+j.val)) i) d := by
  rw [F.inverse_dft,hf,hz,B.encode_scale,← h.dft_eq Z p hn,value,B.encode_decode]
  rfl

theorem up_eq (H : Short.Room u w n c) (hw : c≤2*w)
    (F : Phase E n) (hf : F.root=B.T) (z : R)
    (hz : F.inv=algebraMap R E z) (hn : n=l^k) (X Y : Grid R) (p : ℕ) (i : Fin (2*u)) :
    up w n c l k z (convolve c (down u w n c l k X) (down u w n c l k Y)) p i.val =
      convolve u X Y p i.val := by
  rw [convolve_eq,← H.output_correct B F,up,collapse_output H.width hw]
  refine congrArg (fun z => Short.Room.output (R:=R) (n:=n) (c:=c) u w z i) ?_
  funext d
  obtain ⟨j,a⟩ := d
  rw [h.reverse_eq F hf z hz hn _ p j a]
  simp only [h.cyclic_eq,h.down_eq H hn,PowerVec.bilift,PowerVec.pack,
    PowerVec.frequencyMul,hf]

end Auxiliary

end BSV2.Appendix.Product
