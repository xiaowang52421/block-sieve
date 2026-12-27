import BSV2.AppendixIndexedCompile

/-!
A command can change memory while preserving the input parameters.
Live views keep the registers and the two resource levels, with no
promise of memory equality. Frozen inputs can be read in every such
view. This is how the generator accesses its input between stores.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X Y Z : Type} {Γ : Frame X} {Δ : Frame Y} {Ξ : Frame Z}
  {f : Y → X} {g : Z → Y} {a b : X → ℕ}

structure Live (Γ : Frame X) (Δ : Frame Y) (f : Y → X) where
  time : ∀ y, Δ.control y = Γ.control (f y)
  size : ∀ y, Δ.words y = Γ.words (f y)
  slots : Access Γ.regs Δ.regs f

def View.live (t : View Γ Δ f) : Live Γ Δ f := ⟨t.time,t.size,t.slots⟩

namespace Live

def refl (Γ : Frame X) : Live Γ Γ id := (View.refl Γ).live

def trans (p : Live Γ Δ f) (q : Live Δ Ξ g) : Live Γ Ξ (f ∘ g) :=
  ⟨fun z => (q.time z).trans (p.time _),fun z => (q.size z).trans (p.size _),
    p.slots.trans q.slots⟩

def preserve (p : Live Γ Δ f) (h : ∀ y, Δ.mem y = Γ.mem (f y)) : View Γ Δ f :=
  ⟨p.time,p.size,h,p.slots⟩

theorem short (p : Live Γ Δ f) (h : Short Γ a) : Short Δ (fun y => a (f y)) :=
  h.map f p.time

theorem wide (p : Live Γ Δ f) (h : Wide Γ a) : Wide Δ (fun y => a (f y)) :=
  h.map f p.size

end Live

def Frozen (Γ : Frame X) (a : X → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f → Quick Δ (fun y => a (f y))

namespace Frozen

theorem reg (i : ℕ) (hw : Wide Γ a) (he : ∀ x, Γ.regs x i = a x) : Frozen Γ a := by
  intro Y Δ f t
  have h (y) : Δ.regs y (t.slots.slot i) = a (f y) := (t.slots.get y i).trans (he _)
  exact (Quick.reg _ ((t.wide hw).congr (fun y => (h y).symm))).congr h

theorem scope (h : Frozen Γ a) (p : Live Γ Δ f) : Frozen Δ (fun y => a (f y)) :=
  fun _ _ _ t => h (p.trans t)

theorem num (h : Frozen Γ a) : Quick Γ a := h (.refl Γ)

theorem const (i : ℕ) : Frozen Γ (fun _ => i) :=
  fun _ _ _ _ => .const i

theorem add (h : Frozen Γ a) (k : Frozen Γ b) : Frozen Γ (fun x => a x+b x) :=
  fun _ _ _ t => (h t).add (k t)

theorem mul (h : Frozen Γ a) (k : Frozen Γ b) : Frozen Γ (fun x => a x*b x) :=
  fun _ _ _ t => (h t).mul (k t)

end Frozen

def Budget (Γ : Frame X) (R T : X → ℕ) :=
  ∃ a, Short Γ a ∧ ∀ x, T x ≤ R x*a x

namespace Budget
variable {R T U : X → ℕ}

theorem short (h : Short Γ T) (hr : ∀ x, 1 ≤ R x) : Budget Γ R T :=
  ⟨T,h,fun x => Nat.le_mul_of_pos_left _ (hr x)⟩

theorem identity (Γ : Frame X) (R : X → ℕ) : Budget Γ R R :=
  ⟨_,.const 1,fun _ => (mul_one _).ge⟩

theorem mono (h : Budget Γ R T) (he : ∀ x, U x ≤ T x) : Budget Γ R U := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,fun x => (he x).trans (h x)⟩

theorem add (h : Budget Γ R T) (k : Budget Γ R U) :
    Budget Γ R (fun x => T x + U x) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  exact ⟨_,ha.add hb,fun x => (Nat.add_le_add (h x) (k x)).trans_eq (mul_add ..).symm⟩

theorem mul (h : Budget Γ R T) (k : Short Γ U) :
    Budget Γ R (fun x => T x * U x) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨_,ha.mul k,fun x => (Nat.mul_le_mul_right _ (h x)).trans_eq (mul_assoc ..)⟩

theorem map (h : Budget Γ R T) (t : Live Γ Δ f) :
    Budget Δ (fun y => R (f y)) (fun y => T (f y)) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨_,t.short ha,fun _ => h _⟩

end Budget
end BSV2.Appendix.Gen.Emit
