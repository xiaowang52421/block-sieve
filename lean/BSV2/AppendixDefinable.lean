import BSV2.AppendixStageProgram

/-!
Arithmetic definability under a register environment. Context maps
permit restriction to a branch, adding stack slots, and induction over a
variable loop bound while keeping one fixed finite expression. In
particular no syntax is allowed to depend on the runtime parameters.
-/
namespace BSV2.Appendix.Gen
open RAM
variable {X Y Z : Type} {s : X → Mem} {r : Y → Mem} {t : Z → Mem}
  {f : Y → X} {g : Z → Y}

structure Access (s : X → Mem) (r : Y → Mem) (f : Y → X) where
  slot : Mem
  get : ∀ y i, r y (slot i)=s (f y) i

namespace Access

def refl (s : X → Mem) : Access s s id := ⟨id,fun _ _ => rfl⟩

def trans (p : Access s r f) (q : Access r t g) : Access s t (f ∘ g) :=
  ⟨q.slot ∘ p.slot,fun z i => (q.get z _).trans (p.get _ i)⟩

def sub (p : Access s r f) (g : Z → Y) : Access s (r ∘ g) (f ∘ g) :=
  ⟨p.slot,fun z i => p.get (g z) i⟩

def extend (p : Access s r f) (x : Y → ℕ) :
    Access s (fun y => push (r y) (x y)) f :=
  ⟨fun i => p.slot i+1,p.get⟩

end Access

def Can (s : X → Mem) (a : X → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃r : Y → Mem⦄ ⦃f : Y → X⦄, Access s r f →
    ∃ e : Calc, ∀ y, e.value (r y) = a (f y)

namespace Can
variable {a b d : X → ℕ}

theorem scope (h : Can s a) (p : Access s r f) : Can r (fun y => a (f y)) :=
  fun _ _ _ q => h (p.trans q)

theorem narrow (h : Can s a) (f : Y → X) : Can (s ∘ f) (a ∘ f) :=
  h.scope ((Access.refl s).sub f)

theorem realize (h : Can s a) : ∃ e : Calc, ∀ x, e.value (s x) = a x :=
  h (Access.refl s)

theorem congr (h : Can s a) (he : ∀ x, a x=b x) : Can s b := (funext he : a=b) ▸ h

theorem const (k : ℕ) : Can s (fun _ => k) :=
  fun _ _ _ _ => ⟨.lit k,fun _ => rfl⟩

theorem reg (k : ℕ) : Can s (fun x => s x k) :=
  fun _ _ _ p => ⟨.var (p.slot k),fun y => p.get y k⟩

theorem op (o : Binary) (h : Can s a) (k : Can s b) :
    Can s (fun x => o.run (a x) (b x)) := by
  intro Y r f p
  obtain ⟨u,hu⟩ := h p
  obtain ⟨v,hv⟩ := k p
  exact ⟨.op o u v,fun y => congrArg₂ o.run (hu y) (hv y)⟩

theorem add (h : Can s a) (k : Can s b) : Can s (fun x => a x + b x) := op .add h k
theorem mul (h : Can s a) (k : Can s b) : Can s (fun x => a x * b x) := op .mul h k
theorem sub (h : Can s a) (k : Can s b) : Can s (fun x => a x - b x) := op .sub h k
theorem div (h : Can s a) (k : Can s b) : Can s (fun x => a x / b x) := op .div h k
theorem mod (h : Can s a) (k : Can s b) : Can s (fun x => a x % b x) := op .mod h k
theorem lt (h : Can s a) (k : Can s b) :
    Can s (fun x => if a x < b x then 1 else 0) := op .lt h k
theorem eq (h : Can s a) (k : Can s b) :
    Can s (fun x => if a x = b x then 1 else 0) := op .eq h k

theorem branch (h : Can s a)
    (yes : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      (∀ y, a (f y) ≠ 0) → Can r (fun y => b (f y)))
    (no : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      (∀ y, a (f y) = 0) → Can r (fun y => d (f y))) :
    Can s (fun x => if a x=0 then d x else b x) := by
  intro Y r f p
  obtain ⟨u,hu⟩ := h p
  obtain ⟨v,hv⟩ := (yes (p.sub (Subtype.val (p:=fun y => a (f y)≠0)))
    (fun y => y.property)).realize
  obtain ⟨w,hw⟩ := (no (p.sub (Subtype.val (p:=fun y => a (f y)=0)))
    (fun y => y.property)).realize
  refine ⟨.branch u v w,fun y => ?_⟩
  have he : (u.eval (r y)).out = a (f y) := hu y
  simp only [Calc.value,Calc.eval,Stamp.after,he]
  split
  · next hy => exact hw ⟨y,hy⟩
  · next hy => exact hv ⟨y,hy⟩

theorem choose (h : Can s a) (k : Can s b) (l : Can s d) :
    Can s (fun x => if a x=0 then d x else b x) :=
  h.branch (fun p _ => k.scope p) (fun p _ => l.scope p)

end Can
end BSV2.Appendix.Gen
