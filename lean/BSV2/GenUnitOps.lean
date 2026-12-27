import BSV2.GenFermat
import BSV2.Scaled

/-! Generation of total inverses and decision of the unit test. The
formula works at p = 2, including an ambient field of order two. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Seed Supply Lifting
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {v w : ∀ x, AdjoinRoot (Q x)} {p d : ℕ} [hp : Fact p.Prime] {L : A → ℕ}

def UnitOps (E : Ext Γ Q) : Prop :=
  (∀ x, Sync.Local (AdjoinRoot (Q x))) ∧
    ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
      ∀ ⦃z : ∀ y, AdjoinRoot (Q (f y))⦄, Elt (E.scope t) z →
        Elt (E.scope t) (fun y => Ring.inverse (z y))

omit [Fact (1<b)] in
theorem UnitOps.scope (h : UnitOps E) (t : Link Γ Δ f) : UnitOps (E.scope t) :=
  ⟨fun _ => h.1 _,fun _ _ _ r _ hz => h.2 (t.trans r) hz⟩

omit [Fact (1<b)] in
theorem Elt.inverse (h : Elt E v) (u : UnitOps E) :
    Elt E (fun x => Ring.inverse (v x)) := u.2 (.refl Γ) h

theorem Elt.isUnit (h : Elt E v) (u : UnitOps E) :
    Detect Γ (fun x => IsUnit (v x)) :=
  ((h.mul (h.inverse u)).test (.one E)).congr fun _ =>
    ⟨fun he => isUnit_iff_exists_inv.mpr ⟨_,he⟩,Ring.mul_inverse_cancel _⟩

theorem Elt.neg (h : Elt E v) : Elt E (fun x => -v x) :=
  ((zero E).sub h).congr fun _ => zero_sub _

theorem unit_formula {L : ℕ} (hl : 0<L) (z : RingAt p d L) (hz : IsUnit z) :
    z*(z^(p^degree p L-2)*(z*z^(p^degree p L-2))^(p^d-1))=1 := by
  have h₁ : 2 ≤ p^degree p L :=
    hp.out.two_le.trans (Nat.le_self_pow (degree_bounds p hl).1.ne' _)
  have h₂ := Nat.pow_pos (n:=d) hp.out.pos
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel h₂,← pow_succ',
    show p^degree p L-2+1=p^degree p L-1 by omega,← pow_mul]
  exact unit_period hl hz

theorem lifted_ops (c : Calc Γ L) (h : Short Γ.toFrame L) (hl : ∀ x, 0<L x)
    (E : Ext Γ (fun x => lifted p d (L x))) : UnitOps E := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  refine ⟨fun x => (ring_ok p d (hl x)).1,?_⟩
  intro B Δ f t z hz
  obtain ⟨cn,hn⟩ := c.degree p h
  have q := hz.fermat (cn.scope t) (t.short hn) (fun _ => (degree_bounds p (hl _)).1)
    p hp.out.two_le
  have w := q.mul ((hz.mul q).powConst (p^d-1))
  classical
  apply (Elt.ite ((hz.mul w).test (.one _)) w (.zero _)).congr
  intro y
  split
  · rename_i h₁
    have hu : IsUnit (z y) := isUnit_iff_exists_inv.mpr ⟨_,h₁⟩
    exact hu.mul_left_cancel (h₁.trans (Ring.mul_inverse_cancel (z y) hu).symm)
  rename_i h₁
  exact (Ring.inverse_non_unit _ (fun hu => h₁ (unit_formula (hl _) (z y) hu))).symm

end BSV2.RAM.Gen
