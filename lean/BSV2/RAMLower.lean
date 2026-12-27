import BSV2.RAMReplay
import BSV2.AppendixDAG

/-! Lowering the addressable linear gate DAG to the four-word RAM
format. Inputs occupy offsets 0 through p-1, offset p stores packed
zero, and the gate destinations start at p+1. -/
namespace BSV2.RAM.Tape
open Planes Appendix.Gen
variable {I O : Type} {p b L i j : ℕ}
variable (e : I ≃ Fin p)

def offset (e : I ≃ Fin p) : Ref I → ℕ
  | none => p
  | some (.inl a) => (e a).val
  | some (.inr k) => p+1+k

theorem offset_lt {r : Ref I} (h : Before j r) : offset e r < p+1+j := by
  rcases r with _|(_|k)
  · rw [offset]; omega
  · rename_i a
    rw [offset]
    have := (e a).isLt
    omega
  · rw [offset]
    have := h k rfl
    omega

def lower (P : DAG (ZMod b) I O) (i : Fin P.count) : Row b :=
  ⟨.linear (P.gate i).a (P.gate i).b, offset e (P.gate i).left,offset e (P.gate i).right⟩

def memory (x : I → V b L) (w : Fin L → ℕ → ZMod b) (k : ℕ) : V b L :=
  if h : k < p then x (e.symm ⟨k,h⟩) else if k = p then 0 else fun l => w l (k-(p+1))

theorem memory_gate (x : I → V b L) (w : Fin L → ℕ → ZMod b) (j : ℕ) (l : Fin L) :
    memory e x w (p+1+j) l = w l j := by
  rw [memory,dite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem memory_wire (x : I → V b L) (w : Fin L → ℕ → ZMod b) (r : Ref I) (l : Fin L) :
    memory e x w (offset e r) l = read (Sum.elim (fun a => x a l) (w l)) r := by
  rcases r with _|(_|j)
  · simp [memory,offset]
  · rename_i a
    simp [offset,memory,(e a).isLt]
  · exact memory_gate e x w j l

variable {P : DAG (ZMod b) I O} {f : (I → ZMod b) → O → ZMod b}

theorem lower_valid (h : P.Good f) (x : I → V b L) :
    ∃ w, Valid (p+1) (lower e P) (memory e x w) ∧
      ∀ o l, memory e x w (offset e (P.output o)) l = f (fun i => x i l) o := by
  choose w hw ho using (fun l : Fin L => h.2 (fun i => x i l))
  refine ⟨w,fun j => ⟨⟨offset_lt e (h.1.1 j).1,offset_lt e (h.1.1 j).2⟩,?_⟩,?_⟩
  · funext l
    rw [memory_gate,← hw l j]
    simp only [Gate.run,Row.apply,lower,Operation.act,memory_wire]
  · intro o l
    rw [memory_wire,ho l o]

def Loaded (m : Mem) (d : ℕ) (x : I → V b L) :=
  ∀ a, Rep (x a) (m (d+(e a).val))

theorem seed_prefix {m : Mem} {d : ℕ} {x : I → V b L}
    (h : Loaded e m d x) (hz : Rep (0 : V b L) (m (d+p))) (w : Fin L → ℕ → ZMod b) :
    Prefix m d (p+1) (memory e x w) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
  · rw [memory,dite_eq_left hlt]
    simpa only [e.apply_symm_apply] using h (e.symm ⟨i,hlt⟩)
  · simpa only [memory,lt_self_iff_false,dite_false,ite_true] using hz

end BSV2.RAM.Tape
