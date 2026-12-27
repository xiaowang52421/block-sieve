import BSV2.LunaMovesVDenseSequence

/-! Sequential composition of explicit networks in the order of the layers. -/
namespace BSV2.Net
open Finset
variable {R V : Type} [CommRing R]

def playNet (P : ℕ → Net R V V) : ℕ → Net R V V
  | 0 => .finish some
  | n+1 => (playNet P n).seq (P n)

theorem run_playNet (P : ℕ → Net R V V) (n : ℕ) :
    (playNet P n).run = RAM.Gen.ListedGrid.play (fun k => (P k).run) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [playNet]
    funext x
    rw [run_seq, ih]
    rfl

omit [CommRing R] in
theorem size_playNet (P : ℕ → Net R V V) (n : ℕ) :
    (playNet P n).size = ∑ k ∈ range n, (P k).size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [playNet,size_seq,ih,sum_range_succ]

end BSV2.Net


