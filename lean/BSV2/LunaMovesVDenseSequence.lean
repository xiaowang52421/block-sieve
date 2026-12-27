import BSV2.Synchronize
import BSV2.Combinators

/-! Sequential execution of the expanded synchronized layers. -/
namespace BSV2.RAM.Gen.ListedGrid
open Finset SparseCount Tensor
noncomputable section
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
  {G e : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  (W : PowerVec R E e) (T : ∀ i, ℕ → Sync.Tick E (I i))

def tickOp (k : ℕ) :=
  W.expandMatrix (product (chain [.mono (fun i => (T i k).asMono),
    .shear (fun i => (T i k).combine.paired)]))

theorem synchronized_step (n : ℕ) :
    W.expandMatrix (product (chain (Sync.synchronize T (n+1)))) =
      tickOp W T n * W.expandMatrix (product (chain (Sync.synchronize T n))) := by
  have h : chain (Sync.synchronize T (n+1)) =
      fun i => chain [.mono (fun i => (T i n).asMono),
        .shear (fun i => (T i n).combine.paired)] i * chain (Sync.synchronize T n) i := by
    funext i
    exact Sync.chain_append _ _ i
  rw [h,product_mul,PowerVec.expand_mul]
  rfl

theorem tickOp_eq (k : ℕ) :
    tickOp W T k =
      W.expandMatrix (product (factors (.shear (fun i => (T i k).combine.paired)))) *
      W.expandMatrix (product (factors (.mono (fun i => (T i k).asMono)))) := by
  have h : chain [.mono (fun i => (T i k).asMono),.shear (fun i => (T i k).combine.paired)] =
      fun i => factors (.shear (fun j => (T j k).combine.paired)) i *
        factors (.mono (fun j => (T j k).asMono)) i := by
    funext i
    simp only [chain,one_mul]
  rw [tickOp,h,product_mul,PowerVec.expand_mul]

theorem two_step (k : ℕ) :
    (W.expandMatrix (product (factors (.shear (fun i => (T i k).combine.paired))))).mulVec ∘
      (W.expandMatrix (product (factors (.mono (fun i => (T i k).asMono))))).mulVec =
      (tickOp W T k).mulVec := by
  funext x
  rw [Function.comp_apply,Matrix.mulVec_mulVec,← tickOp_eq]

def play {V : Type} (A : ℕ → V → V) : ℕ → V → V
  | 0 => id
  | n+1 => A n ∘ play A n

theorem play_eq (A : ℕ → (Address I × Fin e → R) → Address I × Fin e → R)
    (n : ℕ) (h : ∀ k, k<n → A k = (tickOp W T k).mulVec) :
    play A n = (W.expandMatrix (product (chain (Sync.synchronize T n)))).mulVec := by
  induction n with
  | zero =>
    funext x
    simp only [play,Sync.synchronize,chain,product_one,PowerVec.expand_one,
      Matrix.one_mulVec, id_eq]
  | succ n ih =>
    funext x
    change A n (play A n x) = _
    rw [h n (by omega),ih (fun k hk => h k (by omega)),Matrix.mulVec_mulVec,synchronized_step]

theorem play_feasible {V : Type} [Fintype V] [DecidableEq V]
    (A : ℕ → (V → R) → V → R) (steps : ℕ → ℕ)
    (n : ℕ) (h : ∀ k, k<n → Feasible (A k) (steps k)) :
    Feasible (play A n) (∑ k ∈ range n, steps k) := by
  induction n with
  | zero =>
    exact ((Feasible.permute (R:=R) (id : V → V)).congr
      (fun _ _ => rfl)).mono (by simp)
  | succ n ih =>
    rw [sum_range_succ]
    exact ((ih (fun k hk => h k (by omega))).seq (h n (by omega))).congr (fun _ _ => rfl)

theorem play_net (A : ℕ → (Address I × Fin e → R) → Address I × Fin e → R)
    (steps : ℕ → ℕ) (n : ℕ) (ha : ∀ k, k<n → A k = (tickOp W T k).mulVec)
    (hf : ∀ k, k<n → Feasible (A k) (steps k)) :
    ∃ N : Net R (Address I × Fin e) (Address I × Fin e),
      N.run = (W.expandMatrix (product (chain (Sync.synchronize T n)))).mulVec ∧
      N.transpose.run =
        (W.expandMatrix (product (chain (Sync.synchronize T n)))).transpose.mulVec ∧
      N.size ≤ (∑ k ∈ range n, steps k) ∧
      N.transpose.size ≤ 2*(∑ k ∈ range n, steps k)+Fintype.card (Address I)*e := by
  classical
  obtain ⟨N,hN,hs⟩ := play_feasible A steps n hf
  have he := hN.trans (play_eq W T A n ha)
  refine ⟨N,he,?_,hs,?_⟩
  · funext y
    apply pairing_ext
    intro x
    rw [← Net.transpose_pair,he]
    let M := W.expandMatrix (product (chain (Sync.synchronize T n)))
    change dotProduct (M.mulVec x) y = dotProduct x (M.transpose.mulVec y)
    rw [Matrix.mulVec_transpose,dotProduct_comm]
    exact (Matrix.dotProduct_mulVec _ _ _).trans (dotProduct_comm _ _)
  · rw [Net.transpose_size,Fintype.card_prod,Fintype.card_fin]
    omega

end
end BSV2.RAM.Gen.ListedGrid
