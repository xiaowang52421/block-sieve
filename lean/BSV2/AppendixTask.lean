import BSV2.AppendixLive

/-! Compositional extraction of fixed RAM commands. The result includes
an actual run, its memory postcondition and separate bounds for time
and peak word. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X : Type} {Γ : Frame X} {R M N : X → ℕ} {P Q : X → Mem → Prop}

def Task (Γ : Frame X) (R : X → ℕ) (P : X → Mem → Prop) :=
  ∃ (c : Cmd) (B T : X → ℕ), Wide Γ B ∧ Budget Γ R T ∧
    ∀ x, ∃ w, Cmd.Runs (Γ.mem x) (Γ.regs x) (B x) (T x) w c ∧ P x w

namespace Task

theorem uniform (h : Task Γ R P) :
    ∃ (c : Cmd) (d : ℕ), ∀ x, ∃ w,
      Cmd.Runs (Γ.mem x) (Γ.regs x) (Γ.words x^d) (R x*Γ.control x^d) w c ∧ P x w := by
  obtain ⟨c,B,T,⟨i,hi⟩,⟨a,⟨j,hj⟩,ht⟩,h⟩ := h
  refine ⟨c,max i j,fun x => ?_⟩
  obtain ⟨w,hw,hp⟩ := h x
  exact ⟨w,(raisePeak hw ((hi x).trans (Γ.words.mono x (le_max_left _ _)))).mono
    ((ht x).trans (Nat.mul_le_mul_left _ ((hj x).trans
      (Γ.control.mono x (le_max_right _ _))))),hp⟩

theorem weaken (h : Task Γ R P) (k : ∀ x w, P x w → Q x w) :
    Task Γ R Q := by
  obtain ⟨c,B,T,hB,hT,h⟩ := h
  refine ⟨c,B,T,hB,hT,fun x => ?_⟩
  obtain ⟨w,hw,hp⟩ := h x
  exact ⟨w,hw,k _ _ hp⟩

theorem chain (h : Task Γ R P)
    (k : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, Live Γ Δ f →
      (∀ y, P (f y) (Δ.mem y)) → Task Δ (fun y => R (f y)) (fun y => Q (f y))) :
    Task Γ R Q := by
  let Z := {u : X × Mem // P u.1 u.2}
  let g := fun z : Z => z.val.1
  let Δ : Frame Z := {Γ.pull g with mem := fun z => z.val.2}
  let t : Live Γ Δ g := ⟨fun _ => rfl,fun _ => rfl,(Γ.restrict g).slots⟩
  obtain ⟨c,B,T,hB,hT,hc⟩ := h
  obtain ⟨d,j,hd⟩ := (k t (fun z => z.property)).uniform
  refine ⟨.seq c d,_,_,hB.max (Γ.words.bound j),hT.add
    ((Budget.identity Γ R).mul (Γ.control.bound j)),fun x => ?_⟩
  obtain ⟨w,hw,hp⟩ := hc x
  obtain ⟨v,hv,hq⟩ := hd ⟨(x,w),hp⟩
  exact ⟨v,Cmd.seq_ok (raisePeak hw (le_max_left _ _)) (raisePeak hv (le_max_right _ _)),hq⟩

theorem store {a v : X → ℕ} (ha : Quick Γ a) (hv : Quick Γ v)
    (h : ∀ x, P x (write (Γ.mem x) (a x) (v x))) :
    Task Γ (fun _ => 1) P := by
  obtain ⟨u,B,T,hB,hT,hu⟩ := ha.realize
  obtain ⟨w,C,U,hC,hU,hw⟩ := hv.realize
  refine ⟨.store u w,_,_,hB.max hC,.short (hT.add (hU.add (.const 1))) (fun _ => le_rfl),
    fun x => ⟨_,?_,h x⟩⟩
  exact Cmd.store_ok (raisePeak (hu x) (le_max_left _ _)) (raisePeak (hw x) (le_max_right _ _))

theorem loop (hN : Quick Γ N) (hr : ∀ x, 1 ≤ R x) (hm : ∀ x, 1 ≤ M x)
    (hcost : Budget Γ R (fun x => N x * M x))
    (I : X → ℕ → Mem → Prop) (hz : ∀ x, I x 0 (Γ.mem x))
    (step : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, Live Γ Δ f →
      ∀ {i : Y → ℕ}, Frozen Δ i → (∀ y, i y<N (f y)) → (∀ y, I (f y) (i y) (Δ.mem y)) →
      Task Δ (fun y => M (f y)) (fun y => I (f y) (i y+1))) :
    Task Γ R (fun x => I x (N x)) := by
  let Z := {u : X × ℕ × Mem // u.2.1<N u.1 ∧ I u.1 u.2.1 u.2.2}
  let g := fun z : Z => z.val.1
  let i := fun z : Z => z.val.2.1
  let Δ : Frame Z := {(Γ.pull g).push i with mem := fun z => z.val.2.2}
  let t : Live Γ Δ g := ⟨fun _ => rfl,fun _ => rfl,((Γ.restrict g).slots.extend i)⟩
  have hI : Frozen Δ i :=
    Frozen.reg 0 ((t.wide hN.wide).mono (fun z => z.property.1.le)) (fun _ => rfl)
  obtain ⟨u,B,T,hB,hT,hu⟩ := hN.realize
  obtain ⟨c,d,hc⟩ := (step t hI (fun z => z.property.1) (fun z => z.property.2)).uniform
  let C := fun x => max (B x) (Γ.words x^d)
  let U := fun x => M x*Γ.control x^d
  let T' := fun x => T x+(2+N x*(U x+3))
  have ht : Budget Γ R T' := by
    refine (Budget.short hT hr).add ((Budget.short (.const 2) hr).add
      ((hcost.mul ((Γ.control.bound d).add (.const 3))).mono ?_))
    intro x
    change N x*(M x*Γ.control x^d+3) ≤ N x*M x*(Γ.control x^d+3)
    rw [mul_assoc,mul_add (M x)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (hm x)) _)
  refine ⟨.repeatN u c,C,T',hB.max (Γ.words.bound d),ht,fun x => ?_⟩
  apply Cmd.repeat_const (u:=U x) (raisePeak (hu x) (le_max_left _ _)) (I x) (hz x)
  intro j hj v hv
  obtain ⟨w,hw,he⟩ := hc ⟨(x,j,v),hj,hv⟩
  exact ⟨w,raisePeak hw (le_max_right _ _),he⟩

end Task
end BSV2.Appendix.Gen.Emit
