import BSV2.GenSeriesInverse

/-! Generate a decoder scalar from sample indices, without access to any precomputed inverse matrix. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {m n i : A → ℕ}
  {V W : ∀ x, ℕ → AdjoinRoot (Q x)}

namespace Curve
variable {p d : ℕ} [hp : Fact p.Prime] {J : ∀ x, Fin (m x) → Fin (n x)}

def Picks (Γ : Scope A) (m n : A → ℕ) (J : ∀ x, Fin (m x) → Fin (n x)) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, Link Γ Δ f →
    ∀ ⦃i : ∀ y, Fin (m (f y))⦄, Calc Δ (fun y => (i y).val) →
      Calc Δ (fun y => (J (f y) (i y)).val)

theorem Picks.nodes (h : Picks Γ m n J) (s : Ready Γ n) (p d : ℕ) [hp : Fact p.Prime] :
    Nodes (s.field p d) m (fun x => point p d (n x) ∘ J x) := by
  intro B Δ f t i ci
  exact (s.scope t).points p d (j:=fun y => J (f y) (i y)) (h t (i:=i) ci)

theorem Picks.weight (h : Picks Γ m n J) (s : Ready Γ n) (w : Ready Γ m)
    (hj : ∀ x, Function.Injective (J x))
    {a i : ∀ x, Fin (m x)} {r : ∀ x, Fin (rank p d (n x))}
    (ca : Calc Γ (fun x => (a x).val)) (ci : Calc Γ (fun x => (i x).val))
    (cr : Calc Γ (fun x => (r x).val)) :
    Residue Γ (fun x => Coding.rowMatrix (basis p d (n x)) (rank_pos p d _)
      (point p d (n x)) (J x) (a x) (i x,r x)) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  have q := (h.nodes s p d).inverse (s.units p d) w.count w.small
    (fun x => Coding.select_separated (distinct p d _) (hj x)) (k:=a) (j:=i) ca ci
  exact q.rho (a:=fun x => ⟨0,rank_pos p d (n x)⟩) (r:=r) (.const 0) cr

end Curve

end BSV2.RAM.Gen
