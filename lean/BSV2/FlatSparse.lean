import BSV2.FlatGridInput
import BSV2.LunaReachSparseUnitTheorem
import BSV2.ShearBigO

/-! The sparse input assumptions can be supplied by two ordinary programs
emitting a header and an array of local fields. Only their two scalar
arguments must be available to the surrounding computation. -/
namespace BSV2.RAM.GridRun
open SparseCount Tensor Tensor.Padding Gen Appendix.Gen Appendix.Gen.Emit
open Appendix.Gen.Emit.Bank
noncomputable section
variable {p ν k : ℕ} {α K : ℝ} [Fact (1 < p^(ν+1))]

def FlatData {X : Type} (Γ : Scope X) (x : X → Input p ν) (ps : ∀ i, Layers (x i)) :=
  ∃ (u f : X → ℕ) (a v : X → ℕ → ℕ),
    Calc Γ u ∧ Calc Γ f ∧ Short Γ.toFrame f ∧
    (∀ i, (x i).Q.Monic) ∧ (∀ i, 0 < (x i).U) ∧
    (∀ i j, Fintype.card ((x i).I j) = a i j.val) ∧
    (∀ i j, Fintype.card ((x i).I j) ≤ f i) ∧
    WritesArray Γ u f (FlatMeta.size (fun i => (x i).G) (fun i => (x i).Q))
      (FlatMeta.words (fun i => (ps i).length) (fun i => (x i).G) (fun i => (x i).Q) a) ∧
    WritesArray Γ u f (fun i => localWords (ps i).length (x i).G (f i) (x i).U) v ∧
    ∀ E : Ext Γ (fun i => (x i).Q), LocalWords E (fun i => (x i).keys) ps f v

omit [Fact (1 < p^(ν+1))] in
theorem FlatData.present {X : Type} {Γ : Scope X} {x : X → Input p ν}
    {ps : ∀ i, Layers (x i)} (h : FlatData Γ x ps) :
    ∃ (E : Ext Γ (fun i => (x i).Q)) (a : Atlas Γ (fun i => (x i).keys)),
      LocalTables a E ps := by
  obtain ⟨u,f,a,v,cu,cf,sf,hm,hp,hc,hf,hh,hv,hr⟩ := h
  exact generated_local_tables (U:=fun i => (x i).keys) (ps:=ps)
    cu cf sf hm hp hc hf hh hv hr

def FlatSparse (p ν : ℕ) [Fact (1 < p^(ν+1))] (α K : ℝ) (k : ℕ) : Prop :=
  ∃ C n₀ : ℕ, ∀ (X : Type) (x : X → Input p ν) (ps : ∀ i, Layers (x i)) (L : X → ℕ)
    (hne : ∀ i j, Nonempty ((x i).I j)),
    (∀ i, n₀ ≤ (x i).n) →
    (∀ i, Input.UnpaddedBounds K k (L i) (x i) (pieces1 (ps i))) →
    ∃ hs : ∀ i, ((x i).padGrid (pieces1 (ps i))).Size C C,
    let Γ := (paddedDomain x (fun i => pieces1 (ps i)) C C hs).scope
    FlatData Γ x ps →
    ∃ (E : Ext Γ (fun i => (x i).Q)) (a : Atlas Γ (fun i => (x i).keys))
      (t : LocalTables a E ps),
      (∀ i, Both (x i).r ((E.basis i).expandMatrix (product (chain (ps i)))) (x i).support
        (gateCost (x i) α (scalarExponent k))) ∧
      (∀ rev, (Original.mk X x ps hne C C hs E a t).UnitScalarAlgorithm rev α)

theorem UnitSparseTheorem.flat (h : UnitSparseTheorem p ν α K k) :
    FlatSparse p ν α K k := by
  obtain ⟨C,n₀,h⟩ := h
  refine ⟨C,n₀,fun X x ps L hne hn hx => ?_⟩
  obtain ⟨hs,hq⟩ := h X x ps L hne hn hx
  refine ⟨hs,fun hd => ?_⟩
  obtain ⟨E,a,t⟩ := hd.present
  exact ⟨E,a,t,hq E a t⟩

theorem flat_sparse_of_shear [Fact p.Prime] [NeZero (p^(ν+1))]
    (k : ℕ) (hK : 0 ≤ K) (hl : 1/2 ≤ α) (hu : α ≤ 1)
    {q : Cmd} {T : ∀ j, ShearTable (ZMod (p^(ν+1))) j}
    (h : AsymptoticShear (p^(ν+1)) α q T) : FlatSparse p ν α K k := by
  obtain ⟨U,_⟩ := h.explicit
  exact (sparse_unit_of_listing k hK hl hu U).flat

theorem flat_sparse (p ν k : ℕ) [Fact p.Prime] [Fact (1 < p^(ν+1))]
    (hK : 0 ≤ K) (hl : 1/2 < α) (hu : α ≤ 1) : FlatSparse p ν α K k :=
  (sparse_unit p ν k hK hl hu).flat

end
end BSV2.RAM.GridRun
