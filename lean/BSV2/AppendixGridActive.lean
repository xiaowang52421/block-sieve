import BSV2.AppendixGridExecute

/-! Bypass empty active rows and zero-rank tensors. In particular an
empty batch has a constant measured cost, even if e is large. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L} {A : PowerVec (ZMod b) E e}

def active (driver : Bank.Driver) :=
  Cmd.branch (indexE 3 (lit 1)) (.branch (reg 0) (execute driver) .skip) .skip

def charge (P : Bank.Plan b) (D : Layout I) (e : ℕ) :=
  if D.V=0 ∨ e=0 then 8 else 7+duration P D e

theorem Packed.empty (m : Mem) (a : ℕ) (X : Coding.Cell I e → V b L)
    (h : D.V=0 ∨ e=0) : Packed D m a X := by
  intro j x
  have hj := j.isLt
  have hx : (D.index x).val < D.V := (D.index x).isLt
  omega

theorem active_ok [NeZero b] (env : Room P D B L e o u a R) (hp : P.Sound)
    (s : Mem) (p : Bool) (hr : P.ready m) (hl : Ledger D m o)
    (A : PowerVec (ZMod b) E e) (hx : Packed D m u X) :
    ∃ w, Cmd.Runs m (runRegs s e L P.base o u a p) B (charge P D e) w (active P.driver) ∧
      Bank.Protect a (D.V+R) u (e*D.V) m w ∧ P.ready w ∧ Ledger D w o ∧
      Packed D w u (action D.pairs A p X) := by
  let f := runRegs s e L P.base o u a p
  have ho := env.ledger
  have ha := env.rows
  have hd := env.fits
  unfold storage at ho
  have h₁ := Expr.slot_ok m 3 (s:=f) (x:=o) rfl (show o ≤ B by omega)
  have hv := Expr.read_ok (add_ok h₁ (lit_ok m f (show 1 ≤ B by omega)) (by omega))
    hl.volume (by omega)
  by_cases he : D.V=0
  · have hh : D.V=0 ∨ e=0 := Or.inl he
    rw [charge,ite_eq_left hh]
    rw [he] at hv
    exact ⟨m,(Cmd.no_ok hv _ (Cube.skip_ok m f B)).mono (by decide),
      fun _ _ _ => rfl,hr,hl,Packed.empty m u _ hh⟩
  have hn := Expr.slot_ok m 0 (s:=f) (x:=e) rfl env.rank
  by_cases ht : e=0
  · have hh : D.V=0 ∨ e=0 := Or.inr ht
    rw [charge,ite_eq_left hh]
    rw [ht] at hn
    exact ⟨m,Cmd.yes_ok hv he (Cmd.no_ok hn _ (Cube.skip_ok m f B)) _,
      fun _ _ _ => rfl,hr,hl,Packed.empty m u _ hh⟩
  obtain ⟨w,hw,hk,hr',hl',hy⟩ := execute_ok env hp s p hr hl A hx
  rw [charge,ite_eq_right (not_or.mpr ⟨he,ht⟩)]
  exact ⟨w,(Cmd.yes_ok hv he (Cmd.yes_ok hn ht hw _) _).mono (by omega),hk,hr',hl',hy⟩

end BSV2.Appendix.Gen.Emit.Grid
