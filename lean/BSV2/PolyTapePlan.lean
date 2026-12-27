import BSV2.PolyTapeBase
import BSV2.LunaMovesPolySchool

/-! Bilinear circuit semantics. Both inputs pass through separate copies of the forward linear network. Every multiplication in the middle takes one predecessor from each copy. -/
namespace BSV2.Appendix.Product.Tape
open Finset ShortCost
variable {R : Type} [CommRing R] {U W q u l n c A k w i d : ℕ}
  {x y : ℕ → R} {X Y : Grid R}

def run (W : ℕ) (L : ℕ → Layer R) (x : ℕ → R) : ℕ → (ℕ → R)
  | 0 => x
  | i+1 => act W (L i) (run W L x i)

structure Plan (R : Type) where
  width : ℕ
  depth : ℕ
  front : ℕ → Layer R
  pairs : Pairs
  back : ℕ → Layer R

namespace Plan

def eval (P : Plan R) (x y : ℕ → R) :=
  let a := run P.width P.front x P.depth
  let b := run P.width P.front y P.depth
  run P.width P.back (dotPairs P.width P.pairs a b) P.depth

def cost (P : Plan R) :=
  P.width * (3*P.depth*6+2*(2^32))

def layer (P : Plan R) (i : ℕ) :=
  if i<2*P.depth then P.front (i%P.depth) else P.back (i-2*P.depth)

end Plan

theorem run_add (W : ℕ) (L : ℕ → Layer R) (x : ℕ → R) (a b : ℕ) :
    run W L x (a+b) = run W (fun i => L (a+i)) (run W L x a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc,run,run,ih]

theorem run_congr {L M : ℕ → Layer R} (h : ∀ i < n, L i=M i) :
    run W L x n = run W M x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,h _ (Nat.lt_succ_self _),ih (fun _ hi => h _ (Nat.lt_succ_of_lt hi))]

theorem Holds.idle {L : ℕ → Layer R} {m n : ℕ} (hx : Holds W q u (run W L x m) X)
    (he : m ≤ n) (h : ∀ i, m ≤ i → i < n → L i=Tape.copy) : Holds W q u (run W L x n) X := by
  induction n,he using Nat.le_induction with
  | base => exact hx
  | succ n hn ih =>
    rw [run,h n hn (Nat.lt_succ_self n)]
    exact (ih fun i hi hi' => h i hi (Nat.lt_succ_of_lt hi')).copy

end BSV2.Appendix.Product.Tape
