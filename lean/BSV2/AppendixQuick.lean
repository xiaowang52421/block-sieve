import BSV2.AppendixLevels

/-!
A quick query is realized by a single finite expression of the shared
RAM language. Uniformity is retained under reindexing and extra live
registers. Per-query time is bounded by a polynomial of the control
base. The word base may be much larger.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X Y Z : Type} {Γ : Frame X} {Δ : Frame Y} {Ξ : Frame Z} {f : Y → X}

theorem raisePeak {A : Type} {B C t : ℕ} {v : A} {e : Trace A}
    (h : Trace.Good B t v e) (hB : B ≤ C) : Trace.Good C t v e :=
  ⟨h.1,h.2.1,h.2.2.1.trans hB,h.2.2.2⟩

def Simple (Γ : Frame X) (a : X → ℕ) :=
  ∃ (e : Expr) (B T : X → ℕ), Wide Γ B ∧ Short Γ T ∧
    ∀ x, Expr.Runs (Γ.mem x) (Γ.regs x) (B x) (T x) (a x) e

def Quick (Γ : Frame X) (a : X → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f → Simple Δ (fun y => a (f y))

variable {a b d : X → ℕ}

theorem Level.mono (L : Level X) (x : X) {i j : ℕ} (h : i ≤ j) : L x^i ≤ L x^j :=
  Nat.pow_le_pow_right ((by decide : 0<2).trans_le (L.two x)) h

theorem Level.bound (L : Level X) (i : ℕ) : Bound L (fun x => L x^i) :=
  ⟨i,fun _ => le_rfl⟩

theorem Simple.uniform (h : Simple Γ a) :
    ∃ (e : Expr) (d : ℕ), ∀ x,
      Expr.Runs (Γ.mem x) (Γ.regs x) (Γ.words x^d) (Γ.control x^d) (a x) e := by
  obtain ⟨e,B,T,⟨i,hi⟩,⟨j,hj⟩,he⟩ := h
  exact ⟨e,max i j,fun x => (raisePeak (he x)
    ((hi x).trans (Γ.words.mono x (le_max_left _ _)))).mono
    ((hj x).trans (Γ.control.mono x (le_max_right _ _)))⟩

namespace Quick

theorem scope (h : Quick Γ a) (p : View Γ Δ f) : Quick Δ (fun y => a (f y)) :=
  fun _ _ _ q => h (p.trans q)

theorem realize (h : Quick Γ a) : Simple Γ a := h (View.refl Γ)

theorem uniform (h : Quick Γ a) :
    ∃ (e : Expr) (d : ℕ), ∀ x,
      Expr.Runs (Γ.mem x) (Γ.regs x) (Γ.words x^d) (Γ.control x^d) (a x) e :=
  h.realize.uniform

theorem wide (h : Quick Γ a) : Wide Γ a := by
  obtain ⟨e,b,t,hb,_,he⟩ := h.realize
  exact hb.mono (fun x => Expr.result_le (he x))

theorem congr (h : Quick Γ a) (he : ∀ x, a x=b x) : Quick Γ b :=
  (funext he : a=b) ▸ h

theorem const (k : ℕ) : Quick Γ (fun _ => k) :=
  fun _ _ _ _ => ⟨.lit k,fun _ => k,fun _ => 1,.const _,.const _,
    fun _ => Expr.lit_ok _ _ le_rfl⟩

theorem reg (k : ℕ) (hv : Wide Γ (fun x => Γ.regs x k)) :
    Quick Γ (fun x => Γ.regs x k) := by
  intro Y Δ g p
  refine ⟨.reg (p.slots.slot k),_,fun _ => 1,p.wide hv,.const _,fun y => ?_⟩
  dsimp only
  rw [← p.slots.get]
  exact Expr.reg_ok _ _ le_rfl

theorem read (ha : Quick Γ a) (h : ∀ x, Γ.mem x (a x) = b x) (hb : Wide Γ b) :
    Quick Γ b := by
  intro Y Δ g p
  obtain ⟨e,B,T,hB,hT,he⟩ := ha p
  refine ⟨.load e,_,_,hB.max (p.wide hb),hT.add (.const 1),fun y => ?_⟩
  have hz : Δ.mem y (a (g y)) = b (g y) := (p.memory y ▸ h _)
  dsimp only
  rw [← hz]
  exact Expr.load_ok (raisePeak (he y) (le_max_left _ _)) (le_max_right _ _)

theorem op (o : RAM.Op) (h : Quick Γ a) (k : Quick Γ b)
    (hw : Wide Γ (fun x => o.run (a x) (b x)))
    (hl : ∀ x, o.legal (b x) = true := by intro; rfl) :
    Quick Γ (fun x => o.run (a x) (b x)) := by
  intro Y Δ g p
  obtain ⟨u,B,T,hB,hT,hu⟩ := h p
  obtain ⟨v,C,U,hC,hU,hv⟩ := k p
  refine ⟨.op o u v,_,_,hB.max (hC.max (p.wide hw)),hT.add (hU.add (.const o.time)),
    fun y => ?_⟩
  exact Expr.op_ok o (raisePeak (hu y) (le_max_left _ _))
    (raisePeak (hv y) ((le_max_left _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans (le_max_right _ _)) (hl _)

theorem add (h : Quick Γ a) (k : Quick Γ b) : Quick Γ (fun x => a x + b x) :=
  op .add h k (h.wide.add k.wide)

theorem mul (h : Quick Γ a) (k : Quick Γ b) : Quick Γ (fun x => a x * b x) :=
  op .mul h k (h.wide.mul k.wide)

theorem sub (h : Quick Γ a) (k : Quick Γ b) : Quick Γ (fun x => a x - b x) :=
  op .sub h k (h.wide.mono (fun _ => Nat.sub_le _ _))

theorem min (h : Quick Γ a) (k : Quick Γ b) : Quick Γ (fun x => Min.min (a x) (b x)) :=
  op .min h k (h.wide.mono (fun _ => min_le_left _ _))

theorem quot (h : Quick Γ a) (k : Quick Γ b) (hb : ∀ x, 0 < b x) :
    Quick Γ (fun x => a x / b x) :=
  op .div h k (h.wide.mono (fun _ => Nat.div_le_self _ _))
    (fun x => by simp [RAM.Op.legal,(hb x).ne'])

theorem rem (h : Quick Γ a) (k : Quick Γ b) (hb : ∀ x, 0 < b x) :
    Quick Γ (fun x => a x % b x) :=
  op .mod h k (h.wide.mono (fun _ => Nat.mod_le _ _))
    (fun x => by simp [RAM.Op.legal,(hb x).ne'])

theorem lt (h : Quick Γ a) (k : Quick Γ b) :
    Quick Γ (fun x => if a x < b x then 1 else 0) :=
  op .lt h k ((Bound.const 1).mono (fun _ => by simp only [RAM.Op.run];split <;> decide))

theorem eq (h : Quick Γ a) (k : Quick Γ b) :
    Quick Γ (fun x => if a x = b x then 1 else 0) :=
  op .eq h k ((Bound.const 1).mono (fun _ => by simp only [RAM.Op.run];split <;> decide))

theorem branch (h : Quick Γ a)
    (yes : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, a (f y) ≠ 0) → Quick Δ (fun y => b (f y)))
    (no : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, a (f y) = 0) → Quick Δ (fun y => d (f y))) :
    Quick Γ (fun x => if a x=0 then d x else b x) := by
  intro Y Δ f p
  obtain ⟨u,B,T,hB,hT,hu⟩ := h p
  obtain ⟨v,i,hv⟩ := (yes (p.trans (Δ.restrict (Subtype.val (p:=fun y => a (f y)≠0))))
    (fun y => y.property)).uniform
  obtain ⟨w,j,hw⟩ := (no (p.trans (Δ.restrict (Subtype.val (p:=fun y => a (f y)=0))))
    (fun y => y.property)).uniform
  refine ⟨.branch u v w,_,_,hB.max (Δ.words.bound (max i j)),
    hT.add ((Bound.const 1).add (Δ.control.bound (max i j))),fun y => ?_⟩
  have hu' := raisePeak (hu y) (le_max_left (B y) (Δ.words y^max i j))
  dsimp only at hu' ⊢
  split
  · next hy =>
    rw [hy] at hu'
    exact Expr.no_ok hu' _ ((raisePeak (hw ⟨y,hy⟩)
      ((Δ.words.mono y (le_max_right i j)).trans (le_max_right _ _))).mono
      (Δ.control.mono y (le_max_right _ _)))
  · next hy =>
    exact Expr.yes_ok hu' hy ((raisePeak (hv ⟨y,hy⟩)
      ((Δ.words.mono y (le_max_left i j)).trans (le_max_right _ _))).mono
      (Δ.control.mono y (le_max_left _ _))) _

end Quick
end BSV2.Appendix.Gen.Emit
