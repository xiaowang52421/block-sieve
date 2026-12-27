import BSV2.AppendixGridWorkspace

/-! Exact read and branch expressions for writing a compact column. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
namespace Field
variable {f : Field}

def regs (s : Mem) (v a d o N : ℕ) :=
  frame s [N,v,a,a+N,a+2*N,d,d+(N+1),d+2*(N+1),o]

def point (s : Mem) (v a d o : ℕ) (D : Layout I) (x : Address I) :=
  push (regs s v a d o (total I)) (D.siteKey x)

def rootExpr := indexE 3 (reg 0)
def widthExpr := indexE 4 (reg 0)
def rankExpr := indexE 5 (reg 0)
def siteExpr := indexE 6 (reg 0)
def tagExpr := indexE 7 (reg 0)
def volExpr := indexE 8 (reg 0)
def chosen := indexE 2 (reg 0)

def ifLive : Field → Expr
  | route => lit 1
  | width | offset => op .eq (reg 0) rootExpr

def test (f : Field) := branch chosen f.ifLive (lit 0)

def rowExpr : Field → Expr
  | route => siteExpr
  | width | offset => tagExpr

def dataExpr : Field → Expr
  | route => op .add (indexE 8 rootExpr) rankExpr
  | width => widthExpr
  | offset => volExpr

def destination (f : Field) := op .add (reg 9) f.rowExpr

def step (f : Field) := Cmd.branch f.test (.store f.destination f.dataExpr) .skip

instance (f : Field) (D : Layout I) (x : Address I) : Decidable (f.live D x) := by
  cases f <;> unfold live <;> dsimp only <;> infer_instance

section
variable (ws : Workspace D m v c a d B) (s : Mem) (o : ℕ) (x : Address I)
include ws

theorem index_ok :
    Runs m (point s v a d o D x) B 1 (D.siteKey x) (reg 0) :=
  Expr.slot_ok m 0 rfl ((Fin.isLt _).le.trans ws.room)

theorem root_ok :
    Runs m (point s v a d o D x) B 4 (Query.root.value D x) rootExpr := by
  have := ws.middle
  have := ws.high
  exact ws.raw.root.read (r:=3) (by omega) rfl (index_ok ws s o x)

theorem chosen_ok :
    Runs m (point s v a d o D x) B 4 (if x ∈ D.selected then 1 else 0) chosen := by
  have := ws.low
  have := ws.middle
  have := ws.high
  exact ws.mask.read (r:=2) (by omega) rfl (index_ok ws s o x) (by omega)

theorem test_ok (f : Field) :
    Runs m (point s v a d o D x) B 11 (if f.live D x then 1 else 0) f.test := by
  have hB := (by decide : 1 ≤ 3).trans ws.available
  have he := chosen_ok ws s o x
  by_cases h : x ∈ D.selected
  · rw [ite_eq_left h] at he
    refine yes_ok (u:=6) he (by decide) ?_ _
    cases f with
    | route =>
      rw [ite_eq_left (show route.live D x from ⟨h,trivial⟩)]
      exact (lit_ok _ _ hB).mono (by decide)
    | width | offset =>
      simp only [live,h,true_and]
      exact eq_ok (index_ok ws s o x) (root_ok ws s o x) hB
  · rw [ite_eq_right h] at he
    rw [ite_eq_right (show ¬f.live D x from fun e => h e.1)]
    exact (no_ok he _ (lit_ok m _ (Nat.zero_le B))).mono (by decide)

theorem row_ok (f : Field) :
    Runs m (point s v a d o D x) B 4 (f.row D x) f.rowExpr := by
  have hi := index_ok ws s o x
  have h₀ : D.siteKey x ≤ total I := (Fin.isLt _).le
  have hd := ws.high
  cases f with
  | route => exact ws.counts.sites.read (r:=6) (by omega) rfl hi h₀
  | width | offset => exact ws.counts.tags.read (r:=7) (by omega) rfl hi h₀

theorem data_ok (h : f.live D x) :
    Runs m (point s v a d o D x) B 12 (f.data D x) f.dataExpr := by
  have hi := index_ok ws s o x
  have h₀ : D.siteKey x ≤ total I := (Fin.isLt _).le
  have ha := ws.middle
  have hd := ws.high
  cases f with
  | route =>
    have h₁ := ws.counts.volume.read (r:=8) (by omega) rfl
      (root_ok ws s o x) (Query.key_lt D x).le
    have h₂ := ws.raw.rank.read (r:=5) (by omega) rfl hi
    exact add_ok h₁ h₂ ((data_le h).trans ws.room)
  | width => exact (ws.raw.width.read (r:=4) (by omega) rfl hi).mono (by decide)
  | offset => exact (ws.counts.volume.read (r:=8) (by omega) rfl hi h₀).mono (by decide)

end
end Field
end BSV2.Appendix.Gen.Emit.Grid
