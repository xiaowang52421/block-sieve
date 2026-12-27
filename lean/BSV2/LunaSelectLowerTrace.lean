import BSV2.RAM

/-! Cost simulation for composition and counted loops. -/
namespace BSV2.RAM.Lowering

open Trace

def CostSim (c : ℕ) {A B : Type} (R : A → B → Prop) (x : Trace A) (y : Trace B) : Prop :=
  R x.out y.out ∧ y.ticks ≤ c*x.ticks ∧ y.peak ≤ x.peak ∧ y.valid = x.valid

namespace CostSim
variable {c : ℕ} {A B C D : Type} {R : A → B → Prop} {S : C → D → Prop}
  {x : Trace A} {y : Trace B}

theorem pay (hc : 1 ≤ c) {a : A} {b : B} (h : R a b) (t p : ℕ) :
    CostSim c R (Trace.pay a t p) (Trace.pay b t p) := by
  exact ⟨h,by exact Nat.le_mul_of_pos_left _ hc,le_rfl,rfl⟩

theorem bind (h : CostSim c R x y) {f : A → Trace C} {g : B → Trace D}
    (hs : ∀ a b, R a b → CostSim c S (f a) (g b)) :
    CostSim c S (x.bind f) (y.bind g) := by
  obtain ⟨hr,ht,hp,hv⟩ := h
  obtain ⟨hr',ht',hp',hv'⟩ := hs _ _ hr
  exact ⟨hr',by simpa only [Trace.bind, Nat.mul_add] using Nat.add_le_add ht ht',
    by exact max_le_max hp hp',by simp only [Trace.bind,hv,hv']⟩

theorem loop {f : ℕ → A → Trace A} {g : ℕ → B → Trace B} {z : A} {w : B}
    (hc : 1 ≤ c) (hz : R z w)
    (hs : ∀ i a b, R a b → CostSim c R (f i a) (g i b)) (k : ℕ) :
    CostSim c R (Trace.loop f z k) (Trace.loop g w k) := by
  induction k with
  | zero => exact pay hc hz _ _
  | succ k ih =>
    change CostSim c R
      ((Trace.loop f z k).bind fun a => (f k a).bind fun a' => Trace.pay a' 3 (k+1))
      ((Trace.loop g w k).bind fun b => (g k b).bind fun b' => Trace.pay b' 3 (k+1))
    apply ih.bind
    intro a b h
    apply (hs k a b h).bind
    intro a' b' h'
    exact pay hc h' _ _

end CostSim
end BSV2.RAM.Lowering
