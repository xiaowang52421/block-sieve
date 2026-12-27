import BSV2.AppendixUniformSearch
import BSV2.RAMShear
import BSV2.RAMArrays

/-!
Separate polynomial bounds for control and word size. The control base
will be v+k+2. A second base may also include 2^k and the starting
address. In particular a wide address never licenses a loop of that
length inside the per-gate generator.
-/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X Y Z : Type}

structure Level (X : Type) where
  val : X → ℕ
  two : ∀ x, 2 ≤ val x

instance : CoeFun (Level X) (fun _ => X → ℕ) := ⟨Level.val⟩

def Bound (L : Level X) (f : X → ℕ) := ∃ d : ℕ, ∀ x, f x ≤ L x^d

namespace Bound
variable {L : Level X} {f g : X → ℕ}

theorem identity (L : Level X) : Bound L L.val := ⟨1,fun _ => (pow_one _).ge⟩

theorem const (k : ℕ) : Bound L (fun _ => k) :=
  ⟨k,fun x => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (L.two x) _)⟩

theorem mono (h : Bound L f) (hg : ∀ x, g x ≤ f x) : Bound L g := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun x => (hg x).trans (hd x)⟩

theorem congr (h : Bound L f) (hg : ∀ x, f x=g x) : Bound L g :=
  h.mono fun x => (hg x).ge

theorem add (h : Bound L f) (k : Bound L g) : Bound L (fun x => f x + g x) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨max i j+1,fun x => ?_⟩
  have hv := L.two x
  have h1 := (hi x).trans (Nat.pow_le_pow_right (by omega) (le_max_left i j))
  have h2 := (hj x).trans (Nat.pow_le_pow_right (by omega) (le_max_right i j))
  rw [pow_succ]
  exact (Nat.add_le_add h1 h2).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ hv))

theorem max (h : Bound L f) (k : Bound L g) : Bound L (fun x => max (f x) (g x)) :=
  (h.add k).mono fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem mul (h : Bound L f) (k : Bound L g) : Bound L (fun x => f x * g x) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨i+j,fun x => (Nat.mul_le_mul (hi x) (hj x)).trans_eq (pow_add _ _ _).symm⟩

theorem raised (h : Bound L f) (n : ℕ) : Bound L (fun x => f x^n) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i*n,fun x => (Nat.pow_le_pow_left (hi x) n).trans_eq (pow_mul _ _ _).symm⟩

theorem larger {L' : Level X} (h : Bound L f) (he : ∀ x, L x ≤ L' x) : Bound L' f := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun x => (hi x).trans (Nat.pow_le_pow_left (he x) _)⟩

theorem map {L' : Level Y} (h : Bound L f) (g : Y → X) (he : ∀ y, L' y = L (g y)) :
    Bound L' (fun y => f (g y)) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun y => by rw [he];exact hi _⟩

end Bound

structure Frame (X : Type) where
  control : Level X
  words : Level X
  le : ∀ x, control x ≤ words x
  mem : X → Mem
  regs : X → Mem

abbrev Short (Γ : Frame X) := Bound Γ.control
abbrev Wide (Γ : Frame X) := Bound Γ.words

structure View (Γ : Frame X) (Δ : Frame Y) (f : Y → X) where
  time : ∀ y, Δ.control y = Γ.control (f y)
  size : ∀ y, Δ.words y = Γ.words (f y)
  memory : ∀ y, Δ.mem y = Γ.mem (f y)
  slots : Access Γ.regs Δ.regs f

namespace Frame

def pull (Γ : Frame X) (f : Y → X) : Frame Y where
  control := ⟨Γ.control ∘ f,fun _ => Γ.control.two _⟩
  words := ⟨Γ.words ∘ f,fun _ => Γ.words.two _⟩
  le _ := Γ.le _
  mem := Γ.mem ∘ f
  regs := Γ.regs ∘ f

def push (Γ : Frame X) (v : X → ℕ) : Frame X :=
  {Γ with regs := fun x => RAM.push (Γ.regs x) (v x)}

def restrict (Γ : Frame X) (f : Y → X) : View Γ (Γ.pull f) f :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,(Access.refl _).sub f⟩

def extend (Γ : Frame X) (v : X → ℕ) : View Γ (Γ.push v) id :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,(Access.refl _).extend v⟩

end Frame

namespace View
variable {Γ : Frame X} {Δ : Frame Y} {Ξ : Frame Z} {f : Y → X} {g : Z → Y}

def refl (Γ : Frame X) : View Γ Γ id :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,Access.refl _⟩

def trans (p : View Γ Δ f) (q : View Δ Ξ g) : View Γ Ξ (f ∘ g) :=
  ⟨fun z => (q.time z).trans (p.time _),fun z => (q.size z).trans (p.size _),
    fun z => (q.memory z).trans (p.memory _),p.slots.trans q.slots⟩

theorem short (p : View Γ Δ f) {v : X → ℕ} (h : Short Γ v) : Short Δ (fun y => v (f y)) :=
  h.map f p.time

theorem wide (p : View Γ Δ f) {v : X → ℕ} (h : Wide Γ v) : Wide Δ (fun y => v (f y)) :=
  h.map f p.size

end View
end BSV2.Appendix.Gen.Emit
