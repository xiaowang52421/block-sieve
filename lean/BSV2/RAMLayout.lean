import BSV2.RAMArithmetic

/-! Compact quotient tables. The first m slots represent the small
quotients, the remaining slots represent n/i in decreasing order,
without counting m twice. Input and output slots are interleaved. -/
namespace BSV2.RAM
open Finset
variable {n i q j b : ℕ}

def slots (n : ℕ) := n.sqrt + n/(n.sqrt+1)
def key (n q : ℕ) := if n.sqrt < q then n.sqrt+n/q else q
def entry (n i : ℕ) := if n.sqrt < i then n/(i-n.sqrt) else i

theorem slots_le (n : ℕ) : slots n ≤ 2*n.sqrt := by
  have h : n/(n.sqrt+1) ≤ n.sqrt := large_dual_small (Nat.lt_succ_self n.sqrt)
  unfold slots
  omega

theorem key_mem (hq : q ∈ quotients n) : key n q ∈ initial (slots n) := by
  have hp := quotient_pos hq
  have hd := quotient_pos (dual_closed hq)
  rw [key,mem_initial,slots]
  split
  next h =>
    have h' : n/q ≤ n/(n.sqrt+1) := Nat.div_le_div_left h (Nat.succ_pos n.sqrt)
    exact ⟨by omega,Nat.add_le_add_left h' _⟩
  next h => exact ⟨hp,(le_of_not_gt h).trans (Nat.le_add_right ..)⟩

theorem entry_key (hq : q ∈ quotients n) : entry n (key n q) = q := by
  have hp := quotient_pos (dual_closed hq)
  rw [key]
  split
  next h => rw [entry,ite_eq_left (by omega),Nat.add_sub_cancel_left,dual_involutive hq]
  next h => rw [entry,ite_eq_right h]

theorem entry_big (hi : i ∈ initial (slots n)) (h : n.sqrt < i) :
    i-n.sqrt ∈ initial n.sqrt ∧ n.sqrt < n/(i-n.sqrt) := by
  have ha := mem_initial.mp hi
  have hb := slots_le n
  unfold slots at ha hb
  refine ⟨mem_initial.mpr ⟨by omega,by omega⟩,?_⟩
  have h' := (Nat.le_div_iff_mul_le (Nat.succ_pos n.sqrt)).mp
    (show i-n.sqrt ≤ n/(n.sqrt+1) by omega)
  exact (Nat.le_div_iff_mul_le (by omega : 0 < i-n.sqrt)).mpr (by rwa [Nat.mul_comm])

theorem entry_mem (hi : i ∈ initial (slots n)) : entry n i ∈ quotients n := by
  rw [entry]
  split
  next h => exact dual_closed (small_mem (entry_big hi h).1)
  next h => exact small_mem (mem_initial.mpr ⟨(mem_initial.mp hi).1,le_of_not_gt h⟩)

theorem key_entry (hi : i ∈ initial (slots n)) : key n (entry n i) = i := by
  rw [entry]
  split
  next h =>
    obtain ⟨h1,h2⟩ := entry_big hi h
    rw [key,ite_eq_left h2,dual_involutive (small_mem h1)]
    omega
  next h => rw [key,ite_eq_right h]

theorem sum_entries {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (slots n), f (entry n (i+1)) = ∑ q ∈ quotients n, f q := by
  have hm : ∀ i ∈ range (slots n), i+1 ∈ initial (slots n) :=
    fun _ hi => mem_initial.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
  have hr (q : ℕ) (hq : q ∈ quotients n) := mem_initial.mp (key_mem hq)
  refine sum_bij' (fun i _ => entry n (i+1)) (fun q _ => key n q-1)
    (fun i hi => entry_mem (hm i hi)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    have := hr q hq
    exact mem_range.mpr (by omega)
  · intro i hi
    rw [key_entry (hm i hi),Nat.add_sub_cancel]
  · intro q hq
    rw [Nat.sub_add_cancel (hr q hq).1,entry_key hq]

theorem slots_card (n : ℕ) : slots n = (quotients n).card := by
  simpa using sum_entries n (fun _ => (1:ℕ))

def cell (channel i : ℕ) := 3*i+channel

def Holds (n channel : ℕ) (F : ℕ → ZMod b) (m : Mem) :=
  ∀ q ∈ quotients n, m (cell channel (key n q)) = (F q).val

def Inputs (n : ℕ) (F G : ℕ → ZMod b) (m : Mem) := Holds n 0 F m ∧ Holds n 1 G m

theorem cell_ne {a d : ℕ} (ha : a < 3) (hd : d < 3) (h : a ≠ d) :
    cell a i ≠ cell d j := by unfold cell; omega

theorem inputs_write {F G : ℕ → ZMod b} {m : Mem} (h : Inputs n F G m) (i z : ℕ) :
    Inputs n F G (write m (cell 2 i) z) := by
  constructor
  · intro q hq
    rw [write,ite_eq_right (cell_ne (by decide : 0 < 3) (by decide : 2 < 3) (by decide)),h.1 q hq]
  · intro q hq
    rw [write,ite_eq_right (cell_ne (by decide : 1 < 3) (by decide : 2 < 3) (by decide)),h.2 q hq]

/-- At the boundary the unused cells can contain arbitrary data. -/
def init (n : ℕ) (F G : ℕ → ZMod b) (rest : Mem) : Mem :=
  fun a =>
    if a%3 = 0 then (F (entry n (a/3))).val
    else if a%3 = 1 then (G (entry n (a/3))).val
    else rest a

theorem init_ok (n : ℕ) (F G : ℕ → ZMod b) (rest : Mem) :
    Inputs n F G (init n F G rest) := by
  constructor
  · intro q hq
    simp only [init,cell,show (3*key n q+0)%3 = 0 by omega,ite_true,
      show (3*key n q+0)/3 = key n q by omega,entry_key hq]
  · intro q hq
    simp only [init,cell,show (3*key n q+1)%3 = 1 by omega,show (1:ℕ) ≠ 0 by decide,ite_false,
      ite_true,show (3*key n q+1)/3 = key n q by omega,entry_key hq]

end BSV2.RAM
