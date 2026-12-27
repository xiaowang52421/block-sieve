import BSV2.AppendixGridFields

/-!
Scratch columns occupy the high end of the construction region.
This leaves the final records at the front, where they survive reuse
of all the scratch words. Calls never read unstored suffixes.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}

omit [∀ i, DecidableEq (I i)] in
theorem Column.behind {q : Query} (hw : Column D m a q)
    (he : ∀ i, a ≤ i → w i=m i) : Column D w a q := by
  intro x
  rw [he _ (Nat.le_add_right ..),hw]

omit [∀ i, DecidableEq (I i)] in
theorem Raw.behind (hr : Raw D m a) (he : ∀ i, a ≤ i → w i=m i) : Raw D w a :=
  ⟨hr.root.behind he,hr.width.behind (fun i hi => he i (by omega)),
    hr.rank.behind (fun i hi => he i (by omega))⟩

theorem Counts.behind (hr : Counts D m d) (he : ∀ i, d ≤ i → w i=m i) : Counts D w d :=
  ⟨fun i hi => (he _ (Nat.le_add_right ..)).trans (hr.sites i hi),
    fun i hi => (he (d+(total I+1)+i) (by omega)).trans (hr.tags i hi),
    fun i hi => (he (d+2*(total I+1)+i) (by omega)).trans (hr.volume i hi)⟩

structure Workspace (D : Layout I) (m : Mem) (v c a d B : ℕ) : Prop where
  mask : Mask D m v c
  raw : Raw D m a
  counts : Counts D m d
  low : c ≤ a
  middle : a+3*total I ≤ d
  high : d+3*(total I+1) ≤ B

namespace Workspace
variable (ws : Workspace D m v c a d B)
include ws

theorem room : total I ≤ B := by have := ws.middle;have := ws.high;omega

theorem available : 3 ≤ B := by have := ws.high;omega

theorem frame (hk : Keeps o N m w) (ho : c ≤ o) (hn : o+N ≤ a) :
    Workspace D w v c a d B := by
  have := ws.middle
  exact ⟨ws.mask.transfer (fun i hi => hk i (Or.inl (by omega))),
    ws.raw.behind (fun i hi => hk i (Or.inr (by omega))),
    ws.counts.behind (fun i hi => hk i (Or.inr (by omega))),ws.low,ws.middle,ws.high⟩

end Workspace

namespace Counter

theorem Scanned.read {p : Counter} {z : Expr} {j : ℕ}
    (h : Scanned D m d p) (hd : d+(total I+1) ≤ B) (hr : s r=d)
    (hz : Runs m s B t j z) (hj : j ≤ total I) :
    Runs m s B (t+3) (p.value D j) (indexE r z) :=
  index_ok hd hr h hz (Nat.lt_succ_of_le hj) ((p.bound D _).trans (by omega))

end Counter
end BSV2.Appendix.Gen.Emit.Grid
