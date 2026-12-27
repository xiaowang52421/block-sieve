import BSV2.GenMarksLetter
import BSV2.GenGridNumber

/-! Compute signed weights for all axes at an address from the single reference matching. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m n : A → ℕ} {J : A → Type} {D : Book Γ J}
  {i : ∀ x, J x} {M : ∀ x, Match (J x)}

variable {w : A → ℕ → ℤ} {a r j l : A → ℕ} {neg : A → Bool}

structure Marks (Γ : Scope A) (m : A → ℕ) (w : A → ℕ → ℤ) : Prop where
  count : Calc Γ m
  small : Short Γ.toFrame m
  unit : ∀ x i, i<m x → -1 ≤ w x i ∧ w x i ≤ 1
  words : Table Γ m (fun x i => mark (w x i))

theorem Marks.scope (h : Marks Γ m w) (t : Link Γ Δ f) :
    Marks Δ (fun y => m (f y)) (fun y => w (f y)) :=
  ⟨h.count.scope t,t.short h.small,fun _ => h.unit _,h.words.scope t⟩

namespace Atlas
variable {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)] [∀ x i, DecidableEq (I x i)]
  {U : ∀ x, Radix.Letters (I x)} {h : Atlas Γ U}
  {Y : ∀ x, Address (I x)} {T : ∀ x i, Match (I x i)}

theorem Pairing.marks (v : h.Pairing T) (q : h.Point Y)
    (cn : Calc Γ (fun x => (neg x).toNat)) :
    Marks Γ m (fun x => axisValue (weights (T x) (neg x)) (Y x)) := by
  refine ⟨h.count,h.short,?_,?_⟩
  · intro x i hi
    rw [axisValue,dite_eq_left hi]
    exact (signed_balanced _ (Grid.Score.centered (pairs (T x))) (neg x)).unit _ _
  intro B Δ f t i ci hi
  let j y : Fin (m (f y)) := ⟨i y,hi y⟩
  have e : Edges (h.atAxis t (j:=j) ci) (fun y => T (f y) (j y)) :=
    fun _ _ g u _ hk => v (t.trans u) (j:=fun z => j (g z)) (ci.scope u) hk
  have c := e.marked (q t (j:=j) ci)
  apply (((cn.scope t).test (.const 0)).ite c ((Calc.const 2).sub c)).congr
  intro y
  have hb := (Grid.Score.centered (pairs (T (f y)))).unit (j y) (Y (f y) (j y))
  simp only [axisValue,hi y,↓reduceDIte,weights]
  cases neg (f y)
  · rfl
  exact (mark_neg hb.1).symm

end Atlas

end BSV2.RAM.Gen
