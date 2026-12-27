import BSV2.AppendixLive
import BSV2.RAMStage

/-! Uniform computations with a private workspace. The control base,
used for time and the scratch footprint, can be far smaller than the
word base. Earlier cells survive all future extensions of the scope. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X Y Z : Type}

structure Scope (X : Type) extends Frame X where
  free : X → ℕ
  room : Bound words free

structure Link (Γ : Scope X) (Δ : Scope Y) (f : Y → X) extends
    Live Γ.toFrame Δ.toFrame f where
  lower : ∀ y, Γ.free (f y) ≤ Δ.free y
  same : ∀ y i, i < Γ.free (f y) → Δ.mem y i = Γ.mem (f y) i

variable {Γ : Scope X} {Δ : Scope Y} {Ξ : Scope Z}
  {f : Y → X} {g : Z → Y} {a b : X → ℕ}

namespace Scope

def pull (Γ : Scope X) (f : Y → X) : Scope Y :=
  ⟨Γ.toFrame.pull f,Γ.free ∘ f,Γ.room.map f fun _ => rfl⟩

def push (Γ : Scope X) (v : X → ℕ) : Scope X :=
  ⟨Γ.toFrame.push v,Γ.free,Γ.room⟩

def sub (Γ : Scope X) (f : Y → X) : Link Γ (Γ.pull f) f :=
  ⟨(Γ.toFrame.restrict f).live,fun _ => le_rfl,fun _ _ _ => rfl⟩

def more (Γ : Scope X) (v : X → ℕ) : Link Γ (Γ.push v) id :=
  ⟨(Γ.toFrame.extend v).live,fun _ => le_rfl,fun _ _ _ => rfl⟩

def after (Γ : Scope X) (m : X → Mem) (n : X → ℕ) (h : Short Γ.toFrame n) : Scope X where
  toFrame := {Γ.toFrame.push Γ.free with mem := m}
  free := fun x => Γ.free x+n x
  room := Γ.room.add (h.larger Γ.le)

def save (Γ : Scope X) (m : X → Mem) {n : X → ℕ} (h : Short Γ.toFrame n)
    (hm : ∀ x i, i < Γ.free x → m x i=Γ.mem x i) : Link Γ (Γ.after m n h) id :=
  ⟨⟨fun _ => rfl,fun _ => rfl,(Γ.more Γ.free).slots⟩,fun _ => Nat.le_add_right ..,hm⟩

end Scope

namespace Link

def refl (Γ : Scope X) : Link Γ Γ id :=
  ⟨Live.refl _,fun _ => le_rfl,fun _ _ _ => rfl⟩

def trans (p : Link Γ Δ f) (q : Link Δ Ξ g) : Link Γ Ξ (f ∘ g) :=
  ⟨p.toLive.trans q.toLive,fun z => (p.lower _).trans (q.lower z),fun z i hi =>
    (q.same z i (hi.trans_le (p.lower _))).trans (p.same _ _ hi)⟩

theorem short (p : Link Γ Δ f) (h : Short Γ.toFrame a) :
    Short Δ.toFrame (fun y => a (f y)) := p.toLive.short h

theorem wide (p : Link Γ Δ f) (h : Wide Γ.toFrame a) :
    Wide Δ.toFrame (fun y => a (f y)) := p.toLive.wide h

end Link

def Read (Γ : Scope X) (a : X → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Scope Y⦄ ⦃f : Y → X⦄, Link Γ Δ f →
    Quick Δ.toFrame (fun y => a (f y))

namespace Read

theorem scope (h : Read Γ a) (p : Link Γ Δ f) : Read Δ (fun y => a (f y)) :=
  fun _ _ _ q => h (p.trans q)

theorem query (h : Read Γ a) : Quick Γ.toFrame a := h (.refl Γ)
theorem wide (h : Read Γ a) : Wide Γ.toFrame a := h.query.wide
theorem const (n : ℕ) : Read Γ (fun _ => n) := fun _ _ _ _ => .const n
theorem reg (i : ℕ) (hw : Wide Γ.toFrame a) (he : ∀ x, Γ.regs x i=a x) : Read Γ a :=
  fun _ _ _ t => Frozen.reg i hw he t.toLive

theorem load (h : Read Γ a) (hi : ∀ x, a x < Γ.free x)
    (he : ∀ x, Γ.mem x (a x) = b x) (hb : Wide Γ.toFrame b) : Read Γ b :=
  fun _ _ _ t => (h t).read (fun y => (t.same y _ (hi _)).trans (he _)) (t.wide hb)

theorem add (ha : Read Γ a) (hb : Read Γ b) : Read Γ (fun x => a x+b x) :=
  fun _ _ _ t => (ha t).add (hb t)

end Read
end BSV2.RAM.Gen
