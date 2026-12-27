import BSV2.AppendixQuickLogic

/-!
Division and remainder at zero are implemented by a branch. No illegal
instruction is executed, also for projections from dependent products.
Square roots are used only on short script codes.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM Finset
variable {X Y I : Type} {Γ : Frame X} {a b i k : X → ℕ}

namespace Quick

theorem div (ha : Quick Γ a) (hb : Quick Γ b) : Quick Γ (fun x => a x / b x) := by
  apply (hb.equal (.const 0)).casesOn
  · exact fun p h => (const 0).congr (fun y => by simp [h y])
  · exact fun p h => (ha.scope p).quot (hb.scope p) (fun y => Nat.pos_of_ne_zero (h y))

theorem mod (ha : Quick Γ a) (hb : Quick Γ b) : Quick Γ (fun x => a x % b x) := by
  apply (hb.equal (.const 0)).casesOn
  · exact fun p h => (ha.scope p).congr (fun y => by simp [h y])
  · exact fun p h => (ha.scope p).rem (hb.scope p) (fun y => Nat.pos_of_ne_zero (h y))

theorem nth (hb : Quick Γ b) (ha : Quick Γ a) (hi : Quick Γ i) (hs : Short Γ i)
    (hw : Wide Γ (fun x => b x ^ i x)) :
    Quick Γ (fun x => Gen.nth (b x) (a x) (i x)) :=
  (ha.div (hb.pow hi hs hw)).mod hb

theorem pair (ha : Quick Γ a) (hb : Quick Γ b) :
    Quick Γ (fun x => Nat.pair (a x) (b x)) :=
  (ha.less hb).choose ((hb.mul hb).add ha) (((ha.mul ha).add ha).add hb)

theorem sqrt (ha : Quick Γ a) (hs : Short Γ a) : Quick Γ (fun x => (a x).sqrt) := by
  refine (ha.fold hs (fun x i => Min.min i (a x).sqrt)
    ⟨_,ha.wide,fun _ _ hi => (min_le_left _ _).trans hi⟩ ((const 0).congr (by simp)) ?_).congr
    (fun _ => min_eq_right (Nat.sqrt_le_self _))
  intro Y Δ f p i hi _ hv
  have h := hi.add (.const 1)
  refine (((h.mul h).le (ha.scope p)).choose h hv).congr ?_
  intro y
  simp only [← Nat.le_sqrt]
  split <;> omega

theorem unpair (ha : Quick Γ a) (hs : Short Γ a) :
    Quick Γ (fun x => (a x).unpair.1) ∧ Quick Γ (fun x => (a x).unpair.2) := by
  have h := ha.sqrt hs
  have d := ha.sub (h.mul h)
  constructor
  · exact ((d.less h).choose d h).congr (fun x => by unfold Nat.unpair;dsimp only;split <;> rfl)
  · exact ((d.less h).choose h (d.sub h)).congr
      (fun x => by unfold Nat.unpair;dsimp only;split <;> rfl)

theorem fixedSum (S : Finset I) (v : X → I → ℕ)
    (h : ∀ i ∈ S, Quick Γ (fun x => v x i)) : Quick Γ (fun x => ∑ i ∈ S, v x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (const 0).congr (by simp)
  | @insert i S hi ih =>
    refine ((h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))).congr ?_
    exact fun _ => (sum_insert hi).symm

theorem finite [Fintype I] (v : X → I) (c : I → ℕ) (hc : Function.Injective c)
    (hv : Quick Γ (fun x => c (v x))) (g : I → ℕ) :
    Quick Γ (fun x => g (v x)) := by
  classical
  refine (fixedSum univ (fun x i => if c (v x)=c i then g i else 0)
    (fun i _ => (hv.equal (const _)).choose (const _) (const _))).congr ?_
  intro x
  simp only [hc.eq_iff,Fintype.sum_ite_eq]

theorem finitePair {J : Type} [Fintype I] [Fintype J] (v : X → I) (w : X → J)
    (c : I → ℕ) (d : J → ℕ) (hc : Function.Injective c) (hd : Function.Injective d)
    (hv : Quick Γ (fun x => c (v x))) (hw : Quick Γ (fun x => d (w x))) (g : I → J → ℕ) :
    Quick Γ (fun x => g (v x) (w x)) := by
  refine finite (fun x => (v x,w x)) (fun i => Nat.pair (c i.1) (d i.2)) ?_
    (hv.pair hw) (fun i => g i.1 i.2)
  intro i j h
  have he := congrArg Nat.unpair h
  simp only [Nat.unpair_pair,Prod.mk.injEq] at he
  exact Prod.ext (hc he.1) (hd he.2)

end Quick
end BSV2.Appendix.Gen.Emit
