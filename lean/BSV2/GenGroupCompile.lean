import BSV2.GenGroupChoice

/-! Generate a subprogram on a transferred frame. Arbitrary calls
share the same complete sequence of ticks and the same reference scores. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}
namespace Bundle.Kit
variable {m l : A → ℕ} {M : ∀ x, Moduli (Fin (m x)) (N x)}
  {Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x)}
  (h : Kit E m N l n M Z) (j : ∀ x, Fin (Axis.count (m x)))

open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable [Fact (1<b)]

def stride (l N : ℕ) := min (l^6) N

noncomputable def reference (x : A) (r : ℕ) (j) := (h.ticks x j r).combine

def Written (x : A) (a c r loc : ℕ) (w : Mem) :=
  ∀ N' k, BareSeed (E.basis x) (h.keys x) (h.reference x r) (h.slice x a c)
    (board loc (Axis.count (m x)) (stride (l x) (N x)) N' (Q x).natDegree
      (2*(186*n x)) k) (stride (l x) (N x)) (186*n x) w

theorem compile (cp : Calc Γ N) (cl : Calc Γ l) (sn : Short Γ.toFrame n)
    (t : Link Γ Δ f) {a c r : B → ℕ} (ca : Calc Δ a) (cc : Calc Δ c)
    (cr : Calc Δ r) (hr : ∀ y, r y<186*n (f y)) :
    Build Δ (fun y => h.Written (f y) (a y) (c y) (r y) (Δ.free y)) := by
  have cf := (cl.pow 6).min cp
  have sf : Short Γ.toFrame (fun x => stride (l x) (N x)) :=
    (h.limit.raised 6).mono (fun _ => min_le_left ..)
  exact (h.visible.scope t).prepare (cf.scope t) (t.short sf) (fun _ => h.fits _)
    (((Calc.const 186).mul h.clock).scope t) (t.short ((Bound.const 186).mul sn))
    ca cc cr hr

end Bundle.Kit

end BSV2.RAM.Gen
