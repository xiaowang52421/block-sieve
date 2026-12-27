import BSV2.BundleBuildCell

/-! Executing the complete forward table from the small inputs at
addresses f+1,...,f+m. Input and unused memory may be arbitrary elsewhere. -/
namespace BSV2.RAM.Prefix
open Expr BSV2.Bundle
variable {n b d a f v i B : ℕ} {m s : Mem} {F : ℕ → ZMod b}

def Input (m : Mem) (n f : ℕ) (F : ℕ → ZMod b) :=
  ∀ v ∈ initial n.sqrt, m (f+v) = (F v).val

def Built (n a : ℕ) (F : ℕ → ZMod b) (v i : ℕ) (m : Mem) :=
  ∀ u j, Legal n u j → (u<v ∨ u=v ∧ j < i) → m (location a n u j) = stored n F u j

def Table (m : Mem) (n a : ℕ) (F : ℕ → ZMod b) :=
  ∀ v i, Legal n v i → m (location a n v i) = stored n F v i

theorem Built.next (h : Built n a F v i m) (hi : Legal n v i) :
    Built n a F v (i+1) (write m (location a n v i) (stored n F v i)) := by
  intro u j hu hj
  rw [write]
  split
  · next he =>
    obtain ⟨rfl,rfl⟩ := key_inj hu hi (Nat.add_left_cancel he)
    rfl
  · next he =>
    apply h _ _ hu
    by_contra! hn
    obtain ⟨rfl,rfl⟩ : u=v ∧ j=i := by omega
    exact he rfl

theorem Built.leave (h : Built n a F v (degree v+1) m) : Built n a F (v+1) 0 m := by
  intro u j hu hj
  apply h _ _ hu
  have := hu.2
  rcases lt_trichotomy u v with h|rfl|h <;> omega

theorem build_cell [NeZero b] (h : Cursor n b d a f v i B m s) (hx : f+n.sqrt<a)
    (hf : Input m n f F) (ht : Built n a F v i m) :
    ∃ w, Cmd.Runs m s B 125 w buildCell ∧ Keeps a (capacity n) m w ∧ Built n a F v (i+1) w := by
  have A := h.address h.V h.R h.good
  obtain ⟨ha,hb⟩ := h.good.location a
  refine ⟨_,Cmd.store_ok (u:=115) A ?_,Keeps.write_at ha hb _,ht.next h.good⟩
  cases i with
  | zero =>
    have hm := (mem_initial.mp h.good.1).2
    have hg := (h.room.walk s).room
    have hh := h.room.large.bound.trans_le h.room.params.1
    have hy := h.room.low
    have R := slot_ok m _ h.input h.room.input
    have D := read_ok (add_ok R h.V (by omega)) (hf _ h.good.1)
      ((ZMod.val_lt _).le.trans (by omega))
    rw [stored_zero h.room.large F h.good.pos]
    exact (no_ok h.R combine D).mono (by omega)
  | succ i =>
    have H := ht v i h.good.prev (Or.inr ⟨rfl,Nat.lt_succ_self _⟩)
    have L := ht _ _ h.good.down (Or.inl (lower_bound h.good.pos h.good.2).2)
    exact yes_ok h.R (Nat.succ_ne_zero _) (h.combine_ok H L) _

def create := scan false buildCell

theorem create_ok [NeZero b] (s : Mem) (h : Space n b d a f B)
    (hp : Factors.Complete m d n 0 n.sqrt) (hx : f+n.sqrt<a) (hf : Input m n f F) :
    ∃ w, Cmd.Runs m (regs s n d a f) B (scanTime 125 n) w create ∧
      Keeps a (capacity n) m w ∧ Table w n a F := by
  let I (z : ℕ) := Built n a F (z+1) 0
  have init : I 0 m := fun _ _ hv he => False.elim (by have := hv.pos; omega)
  have step (v : ℕ) (hv : v ∈ initial n.sqrt) (z r : ℕ) (hr : r<degree v+1)
      (w : Mem) (hw : Keeps a (capacity n) m w) (ht : Built n a F v r w) :
      ∃ u, Cmd.Runs w (rowRegs (regs s n d a f) d n z v r r) B 125 u buildCell ∧
        Keeps a (capacity n) w u ∧ Built n a F v (r+1) u := by
    have H := Preparation.complete_left hp (Nat.sqrt_le_self _) hw h.factors
    have hc := cursor h ⟨hv,Nat.le_of_lt_succ hr⟩ H s z r
    refine build_cell hc hx (fun j hj => ?_) ht
    rw [hw _ (Or.inl (by have := (mem_initial.mp hj).2; omega)),hf _ hj]
  obtain ⟨w,hw,hk,ht⟩ := scan_ok h.large (h.walk s) false hp I (Built n a F) init
    (fun _ _ _ h => h) (fun _ _ _ h => h.leave) step
  exact ⟨w,hw,hk,fun v i hv => ht v i hv (Or.inl (Nat.lt_succ_of_le (mem_initial.mp hv.1).2))⟩

end BSV2.RAM.Prefix
