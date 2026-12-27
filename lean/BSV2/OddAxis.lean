import BSV2.PairedAxis

/-! Short in-place transforms on odd axes, without a clean ancilla. -/
namespace BSV2.Sync
open Matrix
variable {E X Y : Type} [CommRing E] {a b c n m k l : ℕ}

omit [CommRing E] in
theorem either_comp (f f' : Endo E X) (g g' : Endo E Y) :
    either f' g' ∘ either f g = either (f' ∘ f) (g' ∘ g) := by
  funext x i
  cases i <;> rfl

theorem pair_sequence [Fintype X] [Fintype Y] {A A' : Matrix X X E} {B B' : Matrix Y Y E}
    (h : Space a c (either A.mulVec B.mulVec))
    (g : Space b c (either A'.mulVec B'.mulVec)) :
    Space (a+b) c (either (A'*A).mulVec (B'*B).mulVec) := by
  have he (Z : Type) [Fintype Z] (P Q : Matrix Z Z E) :
      P.mulVec ∘ Q.mulVec = (P*Q).mulVec := by
    funext v; exact Matrix.mulVec_mulVec _ _ _
  have hfg := h.seq g
  rwa [either_comp,he,he] at hfg

theorem depth_diag [Fintype X] [DecidableEq X] (s : X → E) :
    Depth 1 (Matrix.diagonal s).mulVec := by
  exact (Depth.scale s).congr (fun x i => (Matrix.mulVec_diagonal ..).symm)

theorem paired_scale [Fintype X] [DecidableEq X] (s : X → E) (c : ℕ) :
    Space 1 c (either (Matrix.diagonal s).mulVec (1:Matrix X X E).mulVec) := by
  have hh : Depth 1 (1:Matrix X X E).mulVec :=
    (Depth.idle _).congr (fun x i => congrFun (one_mulVec x).symm i)
  exact ((depth_diag s).join hh).inplace _

theorem remove_pair (F : Phase E n) (ho : n%2=1) (hc : n+n ≤ c)
    (hf : Adder a c F.forwardMatrix) (hi : Adder a c F.backwardMatrix) :
    Space (6*a+9) c F.forwardMatrix.mulVec := by
  have h1 := diagonal_pair hf hi F.product_inverse F.inverse_product
  have h2 := diagonal_pair hi hf F.inverse_product F.product_inverse
  have hd : Space 1 c (either F.D.mulVec (1:Matrix (Fin n) (Fin n) E).mulVec) := paired_scale _ c
  have hg : Space 1 c (either (F.normalize • F.D).mulVec
      (1:Matrix (Fin n) (Fin n) E).mulVec) := by
    unfold Phase.D
    rw [← Matrix.diagonal_smul]
    exact paired_scale _ _
  have h := pair_sequence (pair_sequence (pair_sequence (pair_sequence hd h1) hd) h2) hg
  have he : (F.normalize • F.D)*(F.backwardMatrix*(F.D*(F.forwardMatrix*F.D))) =
      F.forwardMatrix := by simpa only [mul_assoc] using F.synthesize ho
  simp only [he,mul_one,one_mul,F.product_inverse] at h
  have hu : (1:Matrix (Fin n) (Fin n) E).mulVec = id := funext one_mulVec
  rw [hu] at h
  exact (spare_release h (by simpa using hc)).mono (by omega) le_rfl

/-- A local circuit of logarithmic depth on every odd q. All auxiliary
registers are restituted, independent of their initial contents. -/
theorem odd_axis (F : Phase E n) (A : Phase E m) (hE : Local E) (ho : n%2=1)
    (hl : l=2 ∨ l=3) (hm : m=l^k) (hs : 2*n ≤ m) (hu : m < 6*n) :
    Space (1920*k+489) (16*n) F.forwardMatrix.mulVec := by
  have hf := forward_adder F A hE ho hl hm hs hu
  have hi := backward_adder F A hE ho hl hm hs hu
  exact (remove_pair F ho (by omega) hf hi).mono (by omega) le_rfl

end BSV2.Sync

