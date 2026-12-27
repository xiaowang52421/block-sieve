import BSV2.OddAxis

/-! Dirty workspace for arbitrary odd axes, with the two small axes handled directly. -/
namespace BSV2.Sync
variable {E : Type} [CommRing E] {n l k d : ℕ}

theorem workspace_forward_dft (F : Phase E n) :
    F.forwardMatrix.mulVec = dft n F.root := rfl

theorem workspace_small (F : Phase E n) (hE : Local E) (hn : n=2 ∨ n=3) :
    Space 38 (16*n) F.forwardMatrix.mulVec := by
  rcases hn with rfl|rfl
  · rw [workspace_forward_dft]
    exact ((dft_two hE F.root).mono (by decide)).inplace _
  · rw [workspace_forward_dft]
    exact (dft_three hE F.root).inplace _

theorem workspace_odd (F : Phase E n) (A : Phase E (l^k)) (hE : Local E)
    (ho : n%2=1) (hl : l=2 ∨ l=3) (hs : 2*n≤l^k) (hu : l^k<6*n)
    (hk : 1920*k+489≤d) : Space d (16*n) F.forwardMatrix.mulVec :=
  (odd_axis F A hE ho hl rfl hs hu).mono hk le_rfl

end BSV2.Sync
