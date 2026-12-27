import BSV2.GenTickChirp

/-! Generate the additive circular product in transformed coordinates
and restrict it to two short computable port sets. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {Z : ∀ x, Phase (AdjoinRoot (Q x)) (n x)}
  {Y : ∀ x, Phase (AdjoinRoot (Q x)) (m x)} {l : ℕ} {k : A → ℕ}
variable [Fact (1<b)]

namespace Rotor

theorem circular (h : Rotor E Y) (e : UnitOps E) (hl : l=2 ∨ l=3)
    (ck : Calc Γ k) (hm : ∀ x, m x=l^k x)
    {v : ∀ x, Fin (m x) → AdjoinRoot (Q x)} (hv : h.book.Values E v) :
    Tape (h.book.sum h.book) E (fun x => 80*k x+7)
      (fun x => increment ((Y x).circular (v x))) := by
  obtain ⟨h₁,h₂⟩ := h.axis e hl ck hm
  have hD := Tape.diagAdd e (h.image hv)
  have c := (Calc.const 40).mul ck
  have a := ((h₁.join h₁).seq hD c).seq (h₂.join h₂) (c.add (.const 6))
  apply (a.duration (m:=fun x => 80*k x+7) (fun _ => by omega)).congr
  intro x w j
  cases j with
  | inl i =>
    change (Y x).backwardMatrix.mulVec ((Y x).forwardMatrix.mulVec (w ∘ Sum.inl)) i = w (.inl i)
    rw [Matrix.mulVec_mulVec,(Y x).inverse_product,Matrix.one_mulVec]
    rfl
  | inr i =>
    change (Y x).backwardMatrix.mulVec ((Y x).forwardMatrix.mulVec (w ∘ Sum.inr) +
      (Matrix.diagonal ((Y x).forwardMatrix.mulVec (v x))).mulVec
        ((Y x).forwardMatrix.mulVec (w ∘ Sum.inl))) i = _
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,(Y x).inverse_product,Matrix.one_mulVec,
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
    rfl

theorem restricted (h : Rotor E Z) (a : Rotor E Y) (e : UnitOps E) (hl : l=2 ∨ l=3)
    (ck : Calc Γ k) (hm : ∀ x, m x=l^k x)
    {i j : ∀ x, Fin (n x) ↪ Fin (m x)} {u v : ∀ x, Fin (n x) → AdjoinRoot (Q x)}
    (hi : h.book.Sends a.book (fun x => i x)) (hj : h.book.Sends a.book (fun x => j x))
    (hu : h.book.Values E u) (hv : h.book.Values E v)
    (hs : ∀ x, 2*n x ≤ m x) (ht : ∀ x, m x<6*n x) :
    Plus h.book h.book E (fun x => 320*k x+80) (fun x => 16*n x)
      (fun x => Sync.take (i x) (u x)*((Y x).circular ((Z x).kernel (m x)) *
        (Sync.take (j x) (v x)).transpose)) := by
  let c x := 16*n x
  have h₁ := (Tape.putAdd (j:=j) e hj hv).inplace c
  have h₂ := (a.circular e hl ck hm (h.kernel a)).inplace c
  have h₃ := (Tape.takeAdd (j:=i) e hi hu).inplace c
  have cap x : n x+m x+m x≤c x := by unfold c; have := ht x; omega
  have cap' x : n x+n x+m x≤c x := by unfold c; have := ht x; have := hs x; omega
  have r := ((Calc.const 80).mul ck).add (.const 7)
  have h₄ := Plus.compose h₁ h₂ (.const 6) r cap
  have v₄ := ((Calc.const 2).mul ((Calc.const 6).add r)).add (.const 4)
  have h₅ := Plus.compose h₄ h₃ v₄ (.const 6) cap'
  exact Room.grow h₅ (fun _ => by omega) (((Calc.const 2).mul (v₄.add (.const 6))).add (.const 4))

end Rotor

end BSV2.RAM.Gen
