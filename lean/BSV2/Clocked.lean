import BSV2.ChirpBlock
import BSV2.GridCircuit

/-!
Synchronous in-place schedules. A tick consists of one relabelling with
diagonal scaling followed by a collection of disjoint unit additions.
The program is indexed by time; only its first d ticks are executed.
-/
namespace BSV2.Sync
variable {E X Y Z : Type} [CommRing E] {a b d : ℕ}
abbrev Endo (E X : Type) := (X → E) → X → E

structure Match (X : Type) where
  get : X → Option X
  free : ∀ i j, get i = some j → get j = none
  once : ∀ i j k, get i = some k → get j = some k → i=j

def Match.idle (X : Type) : Match X where
  get _ := none
  free _ _ h := by cases h
  once _ _ _ h := by cases h

def Match.act (M : Match X) (x : X → E) (i : X) : E := x i + read x (M.get i)

@[simp] theorem Match.idle_act (x : X → E) : (Match.idle X).act x = x := by
  funext i
  simp [Match.act,Match.idle]

structure Tick (E X : Type) where
  src : Equiv.Perm X
  scale : X → E
  combine : Match X

namespace Tick
def first (A : Tick E X) (x : X → E) (i : X) := A.scale i * x (A.src i)
def act (A : Tick E X) (x : X → E) := A.combine.act (A.first x)
def idle (E X : Type) [CommRing E] : Tick E X :=
  ⟨Equiv.refl _,fun _ => 1,Match.idle X⟩

@[simp] theorem idle_act (x : X → E) : (idle E X).act x = x := by
  funext i
  simp [act,first,idle]

end Tick

def run (P : ℕ → Tick E X) : ℕ → Endo E X
  | 0 => id
  | d+1 => (P d).act ∘ run P d

def Depth (d : ℕ) (f : Endo E X) : Prop := ∃ P, run P d = f

def append (a : ℕ) (P Q : ℕ → Tick E X) (j : ℕ) :=
  if j<a then P j else Q (j-a)

theorem run_equal {P Q : ℕ → Tick E X} (h : ∀ i < d, P i = Q i) : run P d = run Q d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [run,run,ih (fun i hi => h i (by omega)),h _ (by omega)]

theorem run_append (a b : ℕ) (P Q : ℕ → Tick E X) :
    run (append a P Q) (a+b) = (run Q b) ∘ (run P a) := by
  induction b with
  | zero =>
    exact run_equal (fun i h => ite_eq_left h)
  | succ b ih =>
    rw [← Nat.add_assoc,run,run,ih,append,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    rfl

namespace Depth
variable {f g : Endo E X}
theorem idle (d : ℕ) : Depth d (id : Endo E X) := by
  refine ⟨fun _ => Tick.idle E X,?_⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [run,ih]
    exact funext (fun _ => Tick.idle_act _)

theorem seq (hf : Depth a f) (hg : Depth b g) : Depth (a+b) (g ∘ f) := by
  obtain ⟨P,rfl⟩ := hf
  obtain ⟨Q,rfl⟩ := hg
  exact ⟨_,run_append ..⟩

theorem mono (hf : Depth a f) (hab : a ≤ b) : Depth b f := by
  have hh := hf.seq (idle (b-a))
  rwa [Nat.add_sub_of_le hab,Function.id_comp] at hh

theorem congr (hf : Depth a f) (h : ∀ x i, f x i = g x i) : Depth a g :=
  (show f=g from funext fun x => funext (h x)) ▸ hf

theorem tick (A : Tick E X) : Depth 1 A.act := ⟨fun _ => A,rfl⟩

theorem move (s : Equiv.Perm X) (w : X → E) :
    Depth 1 (fun x i => w i * x (s i)) := by
  refine (tick ⟨s,w,Match.idle _⟩).congr ?_
  intro x i
  rw [Tick.act]
  exact congrFun (Match.idle_act _) i

theorem perm (s : Equiv.Perm X) : Depth 1 (E:=E) (fun x i => x (s i)) := by
  simpa using move s (fun _ => (1:E))

theorem scale (w : X → E) : Depth 1 (fun x i => w i*x i) := move (Equiv.refl _) w

theorem shear (M : Match X) : Depth 1 (E:=E) M.act := by
  have hh : (Tick.first ⟨Equiv.refl X,fun _ => (1:E),M⟩) = id := by
    funext x i;simp [Tick.first]
  exact (tick ⟨Equiv.refl _,fun _ => (1:E),M⟩).congr
    (fun _ _ => by rw [Tick.act,hh];rfl)

end Depth

end BSV2.Sync

