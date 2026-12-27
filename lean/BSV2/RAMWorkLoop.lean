import BSV2.RAMWorkSeq

/-! Charging a sum of varying step budgets. The index is a live
register. Each body gets its own invariant and current memory. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}

namespace Work
open Finset

structure Visit (a : X → ℕ) (I : X → ℕ → Mem → Prop) where
  x : X
  i : ℕ
  mem : Mem
  lt : i < a x
  inv : I x i mem

def Step (Γ : Frame X) (a : X → ℕ) (I : X → ℕ → Mem → Prop) (U : X → ℕ → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < a (f y)) →
    (∀ y, I (f y) (i y) (Δ.mem y)) →
      Work Δ (fun y => U (f y) (i y)) (fun y => I (f y) (i y+1))

theorem sum_bound (k t n : ℕ) (g : ℕ → ℕ) :
    t+(2+∑ i ∈ range n, ((g i+1)*k+3)) ≤
      ((∑ i ∈ range n, (g i+1))+1)*((t+2)+(k+3)) := by
  have e : (∑ i ∈ range n, ((g i+1)*k+3)) ≤ (∑ i ∈ range n, (g i+1))*(k+3) := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => by nlinarith
  rw [add_mul,one_mul,mul_add]
  omega

theorem walk {I : X → ℕ → Mem → Prop} {U : X → ℕ → ℕ} (ha : Quick Γ a)
    (hz : ∀ x, I x 0 (Γ.mem x)) (h : Step Γ a I U) :
    Work Γ (fun x => ∑ i ∈ range (a x), (U x i+1)) (fun x => I x (a x)) := by
  let f := Visit.x (a:=a) (I:=I)
  let i := Visit.i (a:=a) (I:=I)
  let D := Γ.pull f
  let Δ := {D.push i with mem := Visit.mem}
  have v : Live Γ Δ f :=
    ⟨fun _ => rfl,fun _ => rfl,((Γ.restrict f).trans (D.extend i)).slots⟩
  have hi : Frozen Δ i := .reg 0 ((v.wide ha.wide).mono fun y => y.lt.le) fun _ => rfl
  obtain ⟨c,j,H⟩ := (h v hi Visit.lt Visit.inv).uniform
  obtain ⟨e,B,T,hB,hT,G⟩ := ha.realize
  refine ⟨.repeatN e c,_,_,hB.max (Γ.words.bound j),
    (hT.add (.const 2)).add ((Γ.control.bound j).add (.const 3)),fun x => ?_⟩
  have hs l (hl : l<a x) m (hm : I x l m) :
      ∃ w, Cmd.Runs m (push (Γ.regs x) l) (max (B x) (Γ.words x^j))
        ((U x l+1)*Γ.control x^j) w c ∧ I x (l+1) w := by
    obtain ⟨w,W,hw⟩ := H ⟨x,l,m,hl,hm⟩
    exact ⟨w,W.expand (le_max_right _ _),hw⟩
  obtain ⟨w,W,hw⟩ := Cmd.repeat_inv ((G x).expand (le_max_left _ _)) (I x) _ (hz x) hs
  exact ⟨w,W.mono (sum_bound ..),hw⟩

theorem loop {I : X → ℕ → Mem → Prop} (ha : Quick Γ a)
    (hz : ∀ x, I x 0 (Γ.mem x)) (h : Step Γ a I (fun x _ => R x)) :
    Work Γ (fun x => a x*(R x+1)) (fun x => I x (a x)) := by
  simpa only [sum_const,card_range,smul_eq_mul] using walk ha hz h

theorem scan {I : X → ℕ → Mem → Prop} (ha : Quick Γ a)
    (hz : ∀ x, I x 0 (Γ.mem x)) (h : Step Γ a I (fun _ _ => 0)) :
    Work Γ a (fun x => I x (a x)) := by
  simpa only [zero_add,mul_one] using loop (R:=fun _ => 0) ha hz h

end Work
end BSV2.RAM
