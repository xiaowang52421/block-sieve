import BSV2.GenGridVisible

/-! Visible schedules on the whole partition, with precisely the
matrices of the global CRT factorization. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}
namespace Bundle.Kit
variable {m l : A → ℕ} {M : ∀ x, Moduli (Fin (m x)) (N x)}
  {Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x)}
  (h : Kit E m N l n M Z) (j : ∀ x, Fin (Axis.count (m x)))

abbrev grid (x : A) := (h.part x).Block (M x)

noncomputable def keys (x : A) : Radix.Letters (h.grid x) :=
  code (h.part x) (M x)

theorem atlas : Atlas Γ (m:=fun x => Axis.count (m x)) (I:=h.grid) h.keys := by
  obtain ⟨c,s⟩ := Bundle.count h.count h.small h.deep
  refine ⟨c,s,?_⟩
  intro B Δ f t j cj
  exact ⟨(h.scope t).arity_calc j cj,(h.scope t).arity_short j⟩

theorem play [Fact (1<b)] :
    ∃ P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (h.grid x i),
      h.atlas.Visible E (fun x => 186*n x) P ∧ ∀ x i,
      Sync.run (P x i) (186*n x) = ((h.part x).pieces (M x) (Z x) i).mulVec := by
  let g x := Axis.count (m x)
  let t := Request.into Γ g
  have cj : Calc (Request.env Γ g) Request.slot := Request.index h.atlas.count.wide
  apply h.atlas.openTape (n:=fun x => 186*n x) (E:=E)
    (R:=fun x i => ((h.part x).pieces (M x) (Z x) i).mulVec)
  exact (h.scope t).tape (fun u => u.2) cj

end Bundle.Kit

end BSV2.RAM.Gen
