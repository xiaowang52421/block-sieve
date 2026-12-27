import BSV2.GenBind

/-! Closure rules for polynomial-time scalar computations. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X} {a b d : X → ℕ}

namespace Calc

theorem op (o : Op) (ha : Calc Γ a) (hb : Calc Γ b)
    (hw : Wide Γ.toFrame (fun x => o.run (a x) (b x)))
    (hl : ∀ x, o.legal (b x)=true := by intro; rfl) :
    Calc Γ (fun x => o.run (a x) (b x)) := by
  apply ha.bind
  intro Y Δ f p h
  apply (hb.scope p).bind
  intro Z Ξ g q k
  apply Read.calc
  intro V Θ s r
  exact Quick.op o (h (q.trans r)) (k r) ((p.trans (q.trans r)).wide hw) (fun v => hl _)

theorem add (ha : Calc Γ a) (hb : Calc Γ b) : Calc Γ (fun x => a x+b x) :=
  op .add ha hb (ha.wide.add hb.wide)

theorem mul (ha : Calc Γ a) (hb : Calc Γ b) : Calc Γ (fun x => a x*b x) :=
  op .mul ha hb (ha.wide.mul hb.wide)

theorem sub (ha : Calc Γ a) (hb : Calc Γ b) : Calc Γ (fun x => a x-b x) :=
  op .sub ha hb (ha.wide.mono fun _ => Nat.sub_le ..)

theorem min (ha : Calc Γ a) (hb : Calc Γ b) : Calc Γ (fun x => Min.min (a x) (b x)) :=
  op .min ha hb (ha.wide.mono fun _ => min_le_left ..)

theorem quot (ha : Calc Γ a) (hb : Calc Γ b) (h : ∀ x, 0<b x) : Calc Γ (fun x => a x/b x) :=
  op .div ha hb (ha.wide.mono fun _ => Nat.div_le_self ..)
    (fun x => by simp [Op.legal,(h x).ne'])

theorem rem (ha : Calc Γ a) (hb : Calc Γ b) (h : ∀ x, 0<b x) : Calc Γ (fun x => a x%b x) :=
  op .mod ha hb (ha.wide.mono fun _ => Nat.mod_le ..)
    (fun x => by simp [Op.legal,(h x).ne'])

theorem lt (ha : Calc Γ a) (hb : Calc Γ b) : Calc Γ (fun x => if a x<b x then 1 else 0) :=
  op .lt ha hb ((Bound.const 1).mono fun _ => by simp only [Op.run];split <;> decide)

theorem eq (ha : Calc Γ a) (hb : Calc Γ b) : Calc Γ (fun x => if a x=b x then 1 else 0) :=
  op .eq ha hb ((Bound.const 1).mono fun _ => by simp only [Op.run];split <;> decide)

theorem pow (ha : Calc Γ a) (d : ℕ) : Calc Γ (fun x => a x^d) := by
  induction d with
  | zero => simp only [pow_zero]; exact .const _
  | succ d ih => simp only [pow_succ]; exact ih.mul ha

theorem shl (ha : Calc Γ a) (hb : Calc Γ b) (h : Wide Γ.toFrame (fun x => a x * 2^b x)) :
    Calc Γ (fun x => a x*2^b x) := by
  have he (x) : Op.shl.run (a x) (b x) = a x*2^b x := Nat.shiftLeft_eq ..
  exact (op .shl ha hb (h.congr fun x => (he x).symm)).congr he

theorem load (ha : Calc Γ a) (hi : ∀ x, a x < Γ.free x)
    (he : ∀ x, Γ.mem x (a x) = b x) (hb : Wide Γ.toFrame b) : Calc Γ b := by
  apply ha.bind
  intro Y Δ f p h
  exact (h.load (fun _ => (hi _).trans_le (p.lower _))
    (fun y => (p.same y _ (hi _)).trans (he _)) (p.wide hb)).calc

end Calc
end BSV2.RAM.Gen
