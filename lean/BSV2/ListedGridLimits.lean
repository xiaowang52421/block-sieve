import BSV2.ListedGridBuild
import BSV2.RAMScale

/-! Instantiate the abstract control and word parameters with the paper's local polynomial and one logarithmic word size. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit Appendix.Product.Tape.Fixed SparseCount Tensor
open Polynomial AdjoinRoot
variable {b l G e : ℕ} {z : ZMod b} {I : Fin G → Type} [∀ i, Fintype (I i)]
  {A : Type} {Γ : Scope A} {g n k t M R F : A → ℕ}
  {J : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (J x i)]
  {U : ∀ x, Radix.Letters (J x)} {h : Atlas Γ U}
  {Q : A → Polynomial (ZMod b)} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Sync.Tick (AdjoinRoot (Q x)) (J x i)}

open Grid Bank Coding VDense
noncomputable section
variable {α : ℝ} [Fact (1<b)] [∀ x i, DecidableEq (J x i)]
  {d L : A → ℕ} {ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x)))}
  {axes : ∀ x, Finset (Fin (g x))} {sel : ∀ x, Fin (d x) ≃ ↥(axes x)}
  {W : UniformShear b α} {u : ℕ}

open Cost

def LocalBase (n e L : ℕ) := H n*e*L

def Listed (W : UniformShear b α) (E : Ext Γ Q) (U : ∀ x, Radix.Letters (J x))
    (ps : ∀ x, List (Piece (J x) (AdjoinRoot (Q x))))
    (sel : ∀ x, Fin (d x) ≃ ↥(axes x)) (k n z L t : A → ℕ) (u : ℕ) :=
  ∃ (q : Cmd) (r c : ℕ), 0<c ∧ ∀ x, ∃ w len,
    let R := LocalBase (z x) (Q x).natDegree (L x)
    Cmd.Runs (Γ.mem x) (Γ.regs x) (2^wordBits (z x) c - 1)
      (volume (J x) (sel x)*R^r) w q ∧
    Kept (Γ.mem x) (t x) w ∧ len ≤ volume (J x) (sel x)*R^r ∧
    Output W (E.basis x) (U x) (ps x) (sel x) (k x) (n x) u (ell (z x)) (t x) len w

theorem Builds.listed {z : A → ℕ} {c r : ℕ}
    (h : Builds W E U ps sel k n (fun x => ell (z x)) t u)
    (hw : ∀ x, Γ.words x ≤ (z x+2)^c)
    (ht : ∀ x, Γ.control x ≤ LocalBase (z x) (Q x).natDegree (L x)^r) :
    Listed W E U ps sel k n z L t u := by
  obtain ⟨q,j,hq⟩ := h
  refine ⟨q,r*j,c*j+1,by omega,fun x => ?_⟩
  obtain ⟨w,len,H,hk,hl,ho⟩ := hq x
  have hm : Γ.words x^j ≤ 2^wordBits (z x) (c*j+1)-1 := by
    apply le_trans (Nat.pow_le_pow_left (hw x) j)
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (Nat.le_succ (c*j))).trans
      (Nat.le_sub_one_of_lt (word_fits _ (by omega)))
  have hb := Nat.mul_le_mul_left (volume (J x) (sel x)) (Nat.pow_le_pow_left (ht x) j)
  rw [← pow_mul] at hb
  exact ⟨w,len,(raisePeak H hm).mono hb,hk,hl.trans hb,ho⟩

end

end BSV2.RAM.Gen.ListedGrid
