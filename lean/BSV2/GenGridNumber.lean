import BSV2.GenGridVisible

/-! Reverse Horner evaluation in the actual mixed radices, with
word bounds supplied by the cardinality of the grid. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {m n : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}

namespace Atlas
variable {h : Atlas Γ U} {Y : ∀ x, SparseCount.Address (I x)}

def Point (h : Atlas Γ U) (Y : ∀ x, SparseCount.Address (I x)) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃j : ∀ y, Fin (m (f y))⦄ (cj : Calc Δ (fun y => (j y).val)),
      (h.atAxis t (j:=j) cj).Known (fun y => Y (f y) (j y))

theorem Point.scope (p : h.Point Y) (t : Link Γ Δ f) :
    (h.scope t).Point (fun y => Y (f y)) :=
  fun _ _ _ u j cj => p (t.trans u) (j:=j) cj

theorem Point.number (p : h.Point Y)
    (hw : Wide Γ.toFrame (fun x => Fintype.card (SparseCount.Address (I x)))) :
    Calc Γ (fun x => (Radix.code (U x) (Y x)).val) := by
  let a x := Radix.sizes (I x)
  let v x j := (U x j (Y x j)).val
  let T x r := Radix.suffix (a x) (v x) (m x-r)
  have e : Calc Γ (fun x => T x (m x)) := by
    apply h.count.loop (F:=T) h.short hw
    · intro x i _
      exact (Radix.suffix_le (a:=a x) (x:=v x) (fun j => (U x j (Y x j)).isLt) _).trans
        (Radix.code (U x) (Y x)).isLt.le
    · exact (Calc.const 0).congr fun _ => by simp [T,Radix.suffix_end]
    intro B Δ f t i ci hi last
    let j (y) : Fin (m (f y)) := ⟨m (f y)-(i y+1),by have := hi y; omega⟩
    have cj := (h.count.scope t).sub (ci.add (.const 1))
    have z := p t (j:=j) cj
    have r := (h.arity t (j:=j) cj).1
    apply (z.calc.add (r.mul last)).congr
    intro y
    have he : m (f y)-i y=(j y).val+1 := by dsimp [j];have := hi y;omega
    unfold T
    rw [he]
    exact (Radix.suffix_step (a (f y)) (v (f y)) (j y)).symm
  exact e.congr fun x => by simp only [T,Nat.sub_self,Radix.suffix_zero]; rfl

end Atlas

end BSV2.RAM.Gen
