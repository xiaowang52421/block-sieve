import BSV2.AppendixGridCounts

/-! Numeric advance of a prefix counter. The tests for active
addresses and block origins use one real memory read each. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {p : Counter} {x : Address I}

theorem Mask.read {z : Expr} (hm : Mask D m v c) (hc : c ≤ B)
    (hr : s r=v) (hz : Runs m s B t (D.siteKey x) z) (hB : 1 ≤ B) :
    Runs m s B (t+3) (if x ∈ D.selected then 1 else 0) (indexE r z) := by
  have h := hm.room.trans hc
  have hi : D.siteKey x < total I := Fin.isLt _
  have hp := add_ok (Expr.slot_ok m _ hr (show v ≤ B by omega)) hz (by omega)
  exact (Expr.read_ok hp (hm.atSite x) (by split <;> omega)).mono (by omega)

namespace Counter

structure Cursor (D : Layout I) (m s : Mem) (B a v d : ℕ) (x : Address I) : Prop where
  masks : Mask D m v d
  data : Raw D m a
  room : a+3*total I ≤ d
  bound : d+total I+1 ≤ B
  step : s 0 = D.siteKey x+1
  active : s 1 = v
  base : s 2 = a
  length : s 3 = total I
  dest : s 4 = d

def prev := op .sub (reg 0) (lit 1)
def live := indexE 1 prev
def first := op .eq prev (indexE 2 prev)
def width := Expr.load (op .add (op .add (reg 2) (reg 3)) prev)
def delta : Counter → Expr
  | sites => lit 1
  | tags => branch first (lit 1) (lit 0)
  | volume => branch first (op .shl (lit 1) width) (lit 0)
def update (p : Counter) := branch live p.delta (lit 0)
def stepCode (p : Counter) := branch (reg 0) (op .add (indexE 4 prev) p.update) (lit 0)

namespace Cursor
variable (hc : Cursor D m s B a v d x)
include hc

theorem prev_ok : Runs m s B 4 (D.siteKey x) prev := by
  have hb := hc.bound
  have he : D.siteKey x < total I := Fin.isLt _
  have hi := Expr.slot_ok m _ hc.step (show D.siteKey x+1 ≤ B by omega)
  exact sub_ok hi (lit_ok m s (show 1 ≤ B by omega))

theorem first_ok :
    Runs m s B 12 (if D.siteKey x = Query.root.value D x then 1 else 0) first := by
  have hb := hc.bound
  have hd := hc.room
  have hi := hc.data.root.read (by omega : a+total I ≤ B) hc.base hc.prev_ok
  exact eq_ok hc.prev_ok hi (by omega)

theorem width_ok : Runs m s B 9 (Query.width.value D x) width := by
  have hb := hc.bound
  have hd := hc.room
  have hi : D.siteKey x < total I := Fin.isLt _
  have hh := pair_ok m hc.base hc.length (show a+total I ≤ B by omega)
  exact Expr.read_ok (add_ok hh hc.prev_ok (by omega)) (hc.data.width x)
    ((Query.width.value_lt D x).le.trans (by omega))

theorem delta_ok (p : Counter) : Runs m s B 24 (p.contribution D x) p.delta := by
  have hb := hc.bound
  have h₀ := lit_ok m s (Nat.zero_le B)
  have h₁ := lit_ok m s (show 1 ≤ B by omega)
  have hw := exp_ok hc.width_ok ((Query.volume_le D x).trans (by omega))
  have he := hc.first_ok
  cases p with
  | sites => exact h₁.mono (by decide)
  | tags =>
    by_cases h : D.siteKey x = Query.root.value D x
    · rw [ite_eq_left h] at he
      rw [contribution,ite_eq_left h]
      exact (yes_ok he (by decide) h₁ _).mono (by decide)
    · rw [ite_eq_right h] at he
      rw [contribution,ite_eq_right h]
      exact (no_ok he _ h₀).mono (by decide)
  | volume =>
    by_cases h : D.siteKey x = Query.root.value D x
    · rw [ite_eq_left h] at he
      rw [contribution,ite_eq_left h]
      exact yes_ok he (by decide) hw _
    · rw [ite_eq_right h] at he
      rw [contribution,ite_eq_right h]
      exact (no_ok he _ h₀).mono (by decide)

theorem update_ok (p : Counter) : Runs m s B 32 (p.increment D x) p.update := by
  have hb := hc.bound
  have he := hc.masks.read (by omega : d ≤ B) hc.active hc.prev_ok (by omega)
  by_cases h : x ∈ D.selected
  · rw [ite_eq_left h] at he
    rw [increment,ite_eq_left h]
    exact yes_ok he (by decide) (hc.delta_ok p) _
  · rw [ite_eq_right h] at he
    rw [increment,ite_eq_right h]
    exact (no_ok he _ (lit_ok m s (Nat.zero_le B))).mono (by decide)

theorem step_ok (p : Counter) (hx : m (d+D.siteKey x) = p.value D (D.siteKey x)) :
    Runs m s B 42 (p.value D (D.siteKey x+1)) p.stepCode := by
  have hb := hc.bound
  have he : D.siteKey x < total I := Fin.isLt _
  have hd := Expr.slot_ok m _ hc.dest (show d ≤ B by omega)
  have hv := Expr.read_ok (add_ok hd hc.prev_ok (by omega)) hx
    ((p.bound D _).trans (by omega))
  have hu := (p.bound D (D.siteKey x+1)).trans (show total I ≤ B by omega)
  rw [p.next] at hu ⊢
  exact yes_ok (Expr.slot_ok m _ hc.step (by omega)) (Nat.succ_ne_zero _)
    (add_ok hv (hc.update_ok p) hu) _

end Cursor
end Counter
end BSV2.Appendix.Gen.Emit.Grid
