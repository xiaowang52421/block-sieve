import BSV2.RAMScaledSeq

/-! Expose the complete range of legal loop visits before choosing the exponent. This prevents dependence on any specific iteration. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}
open Finset
variable {L : X → ℕ}

namespace Scaled
open Work

def Step (Γ : Frame X) (L : X → ℕ) (a : X → ℕ) (I : X → ℕ → Mem → Prop) (U : X → ℕ → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y < a (f y)) →
    (∀ y, I (f y) (i y) (Δ.mem y)) →
      Scaled Δ (fun y => L (f y)) (fun y => U (f y) (i y)) (fun y => I (f y) (i y+1))


theorem scaled_loop_bound (k t : ℕ) {r : ℕ} (hr : 0<r) (n : ℕ) (g : ℕ → ℕ) :
    t + (2 + ∑ i ∈ range n, (((g i+1)*r+1)*k+3)) ≤
      (((∑ i ∈ range n, (g i+1))+1)*r+1)*((t+2)+(k+3)*2) := by
  have h : (∑ i ∈ range n, (((g i+1)*r+1)*k+3)) ≤
      (∑ i ∈ range n, (g i+1))*r*((k+3)*2) := by
    rw [sum_mul,sum_mul]
    refine sum_le_sum fun i _ => ?_
    have p := Nat.mul_pos (Nat.succ_pos (g i)) hr
    generalize (g i+1)*r = u at p ⊢
    nlinarith
  rw [Nat.mul_add (_+1) (t+2)]
  exact (Nat.add_le_add_left (Nat.add_le_add_left h _) _).trans
    (by rw [← Nat.add_assoc];exact Nat.add_le_add (Nat.le_mul_of_pos_left _
      (Nat.succ_pos _)) (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _
        (Nat.le_succ _)).trans (Nat.le_succ _))))

theorem walk {I : X → ℕ → Mem → Prop} {U : X → ℕ → ℕ} (ha : Quick Γ a) (hl : ∀ x, 0<L x)
    (hz : ∀ x, I x 0 (Γ.mem x)) (h : Step Γ L a I U) :
    Scaled Γ L (fun x => ∑ i ∈ range (a x), (U x i+1)) (fun x => I x (a x)) := by
  let f := Visit.x (a:=a) (I:=I)
  let i := Visit.i (a:=a) (I:=I)
  let D := Γ.pull f
  let Δ := {D.push i with mem := Visit.mem}
  have v : Live Γ Δ f :=
    ⟨fun _ => rfl,fun _ => rfl,((Γ.restrict f).trans (D.extend i)).slots⟩
  have hi : Frozen Δ i := .reg 0 ((v.wide ha.wide).mono fun y => y.lt.le) fun _ => rfl
  obtain ⟨k,hk⟩ := h v hi Visit.lt Visit.inv
  obtain ⟨c,j,H⟩ := hk.uniform
  obtain ⟨e,B,T,hB,hT,G⟩ := ha.realize
  refine ⟨k,.repeatN e c,_,_,hB.max (Γ.words.bound j),
    (hT.add (.const 2)).add (((Γ.control.bound j).add (.const 3)).mul (.const 2)),fun x => ?_⟩
  have hs l (hl : l<a x) m (hm : I x l m) :
      ∃ w, Cmd.Runs m (push (Γ.regs x) l) (max (B x) (Γ.words x^j))
        (((U x l+1)*L x^k+1)*Γ.control x^j) w c ∧ I x (l+1) w := by
    obtain ⟨w,W,hw⟩ := H ⟨x,l,m,hl,hm⟩
    exact ⟨w,W.expand (le_max_right _ _),hw⟩
  obtain ⟨w,W,hw⟩ := Cmd.repeat_inv ((G x).expand (le_max_left _ _)) (I x) _ (hz x) hs
  refine ⟨w,W.mono ?_,hw⟩
  exact scaled_loop_bound _ _ (Nat.pow_pos (hl x)) (a x) (U x)


end Scaled

end BSV2.RAM
