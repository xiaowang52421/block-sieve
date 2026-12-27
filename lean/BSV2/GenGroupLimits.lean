import BSV2.GenGroupGrid
import BSV2.GenGridBare

/-! Keep the rectangular stride at most the full grid length even
when the crude bound on group cardinalities is larger. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {I : A → Type} [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)]
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {N n : A → ℕ}
namespace Bundle.Kit
variable {m l : A → ℕ} {M : ∀ x, Moduli (Fin (m x)) (N x)}
  {Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x)}
  (h : Kit E m N l n M Z) (j : ∀ x, Fin (Axis.count (m x)))

open SparseCount
theorem total (x : A) : Grid.total (h.grid x) = N x :=
  (Fintype.card_congr ((h.part x).label (M x))).symm.trans (Fintype.card_fin _)

theorem arity_bound (x : A) (i) : Fintype.card (h.grid x i)≤N x := by
  have len : (∏ j, Radix.sizes (h.grid x) j)=N x :=
    (Radix.size_eq _).trans (h.total x)
  exact Nat.le_of_dvd (pos (M x))
    ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (dvd_of_eq len))

theorem fits (x : A) (i) : Fintype.card (h.grid x i)≤min (l x^6) (N x) :=
  le_min (Bundle.short (h.part x) (M x) (h.bound x) i) (h.arity_bound x i)

theorem seed [Fact (1<b)] (c : Calc Γ N) (cl : Calc Γ l) (s : Short Γ.toFrame n)
    {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (h.grid x i)}
    {T : ∀ x i, Match (h.grid x i)}
    (v : h.atlas.Visible E (fun x => 186*n x) P) (z : h.atlas.Pairing T) :
    Build Γ (fun x w => ∀ N' k, Appendix.Product.Machine.Scale.Compact.Chain.Factory.BareSeed
      (E.basis x) (h.keys x) (T x) (P x)
      (Appendix.Product.Machine.Scale.Compact.Chain.Factory.board
        (Γ.free x) (Axis.count (m x)) (min (l x^6) (N x)) N' (Q x).natDegree
        (2*(186*n x)) k) (min (l x^6) (N x)) (186*n x) w) := by
  exact v.seed ((cl.pow 6).min c) ((h.limit.raised 6).mono fun _ => min_le_left ..)
    h.fits z ((Calc.const 186).mul h.clock) ((Bound.const 186).mul s)

end Bundle.Kit

end BSV2.RAM.Gen
