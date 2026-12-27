import BSV2.BundlePayload

/-! A stack represents a finite forest. Its potential is exactly the
number of visits still required, including zero and full leaves. -/
namespace BSV2.Bundle
open Finset
variable {n v q j r : ℕ} {f : ℕ → Node} {rev : Bool}

abbrev Forest := ℕ → Node
def pending (q : ℕ) (f : Forest) {E : Type} [AddCommMonoid E] (g : Node → E) :=
  ∑ i ∈ range q, g (f i)

def tasks (n v q : ℕ) (f : Forest) := pending q f (Node.weight n v)
def Valid (n v q : ℕ) (f : Forest) := ∀ i < q, Node.Sound n v (f i)

def spawn (rev : Bool) (n v q : ℕ) (f : Forest) : Forest :=
  fun i => if i<q then f i else Node.kid rev n v (f q) (i-q)

theorem pending_last {E : Type} [AddCommMonoid E] (q : ℕ) (f : Forest) (g : Node → E) :
    pending (q+1) f g = pending q f g + g (f q) := sum_range_succ _ q

theorem pending_spawn {E : Type} [AddCommMonoid E] (rev : Bool) (n v q : ℕ) (f : Forest)
    (g : Node → E) :
    pending (q+Node.arity v (f q)) (spawn rev n v q f) g =
    pending q f g + ∑ j ∈ range (Node.arity v (f q)), g (Node.kid rev n v (f q) j) := by
  rw [pending,sum_range_add,pending]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun i hi => by rw [spawn,ite_eq_left (mem_range.mp hi)]
  · exact sum_congr rfl fun i _ => by rw [spawn,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem size_tasks (n v q : ℕ) (f : Forest) : q ≤ tasks n v q f := by
  calc
    _ = ∑ _ ∈ range q, 1 := by simp
    _ ≤ _ := sum_le_sum (fun i _ => visits_pos n v (f i).level (f i).tail)

theorem tasks_spawn (rev : Bool) (h : Node.Cross n v (f q)) :
    tasks n v (q+1) f =
      tasks n v (q+Node.arity v (f q)) (spawn rev n v q f)+1 := by
  rw [tasks,pending_last,Node.weight_step rev h,tasks,pending_spawn]
  omega

theorem tasks_stop (h : ¬Node.Cross n v (f q)) :
    tasks n v (q+1) f = tasks n v q f+1 := by
  rw [tasks,pending_last,Node.weight_stop h]; rfl

theorem Valid.top (h : Valid n v (q+1) f) : Node.Sound n v (f q) := h q (Nat.lt_succ_self q)

theorem Valid.pop (h : Valid n v (q+1) f) : Valid n v q f :=
  fun i hi => h i (Nat.lt_succ_of_lt hi)

theorem spawn_valid (h : Valid n v (q+1) f) (hc : Node.Cross n v (f q)) (rev : Bool) :
    Valid n v (q+Node.arity v (f q)) (spawn rev n v q f) := by
  intro i hi
  rw [spawn]
  split
  · next he => exact h.pop i he
  · exact h.top.child rev (Node.cross_pos hc) (by omega)

theorem spawn_eq {E : Type} [AddCommMonoid E] {g : Node → E}
    (h : Valid n v (q+1) f) (hc : Node.Cross n v (f q))
    (hg : ∀ u, Node.Sound n v u → 0<u.level →
      g u = ∑ j ∈ range (Node.arity v u), g (Node.kid rev n v u j)) :
    pending (q+Node.arity v (f q)) (spawn rev n v q f) g = pending (q+1) f g := by
  rw [pending_spawn,pending_last,hg _ h.top (Node.cross_pos hc)]

end BSV2.Bundle
