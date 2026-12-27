import BSV2.RAMGate
import BSV2.RAMInvariant

/-! Replaying a flat table of two-input gates. A record consists of
the two operation fields and two local addresses. Each data address
holds an entire batch of L lanes. Program storage precedes the output
region. No table field is read without paying for its address. -/
namespace BSV2.RAM
open Expr Planes

def Keeps (lo len : ℕ) (m w : Mem) := ∀ a, a < lo ∨ lo+len ≤ a → w a = m a

theorem Keeps.refl (lo len : ℕ) (m : Mem) : Keeps lo len m m := fun _ _ => rfl

theorem Keeps.write_next {lo len : ℕ} {m w : Mem} (h : Keeps lo len m w) (z : ℕ) :
    Keeps lo (len+1) m (write w (lo+len) z) := by
  intro a ha
  rw [write,ite_eq_right (by omega),h a (by omega)]

namespace Tape
variable {b L B i j cap p d r t q N : ℕ} {m s : Mem}

structure Row (b : ℕ) where
  op : Operation b
  left : ℕ
  right : ℕ

def Row.word (g : Row b) : ℕ → ℕ
  | 0 => g.op.first
  | 1 => g.op.second
  | 2 => g.left
  | _+3 => g.right

def Row.Before (g : Row b) (p : ℕ) := g.left < p ∧ g.right < p

def Row.apply (g : Row b) (z : ℕ → V b L) : V b L :=
  fun i => g.op.act (z g.left i) (z g.right i)

def Recorded (m : Mem) (t : ℕ) (g : Fin N → Row b) :=
  ∀ j : Fin N, ∀ r < 4, m (t+4*j.val+r) = (g j).word r

def Prefix (m : Mem) (d p : ℕ) (z : ℕ → V b L) := ∀ i < p, Rep (z i) (m (d+i))

def Valid (p : ℕ) (g : Fin N → Row b) (z : ℕ → V b L) :=
  ∀ j : Fin N, (g j).Before (p+j.val) ∧ z (p+j.val) = (g j).apply z

structure Room (b L B t d p N : ℕ) : Prop where
  space : Space b L B
  four : 4 ≤ B
  code : t+4*N ≤ d+p
  data : d+p+N ≤ B

def regs (s : Mem) (L t d p N : ℕ) := push (push (push (push (push s L) t) d) p) N

def field (r : ℕ) := load (op .add (op .add (reg 4) (op .mul (lit 4) (reg 0))) (lit r))
def operand (r : ℕ) := load (op .add (reg 3) (field r))
def destination := op .add (op .add (reg 3) (reg 2)) (reg 0)
def step (b : ℕ) : Cmd :=
  .store destination (Operation.code b 5 (field 0) (field 1) (operand 2) (operand 3))
def run (b : ℕ) : Cmd := .repeatN (reg 0) (step b)
def perGate (b : ℕ) := 9+Operation.cost b 8 11

variable [NeZero b] {g : Fin N → Row b} {z : ℕ → V b L} (h : Room b L B t d p N)
include h

theorem field_ok (s : Mem) (hg : Recorded m t g) (j : Fin N)
    (hj : (g j).Before (p+j.val)) (hr : r < 4) :
    Runs m (push (regs s L t d p N) j.val) B 8 ((g j).word r) (field r) := by
  let v := push (regs s L t d p N) j.val
  have h1 := h.four
  have h2 := h.code
  have h3 := h.data
  have h4 := j.isLt
  have ht := slot_ok m 4 (s:=v) (x:=t) rfl (show t ≤ B by omega)
  have hi := slot_ok m 0 (s:=v) (x:=j.val) rfl (show j.val ≤ B by omega)
  have hx := mul_ok (lit_ok _ _ h1) hi (by omega)
  have ha := add_ok (add_ok ht hx (by omega)) (lit_ok _ _ (show r ≤ B by omega)) (by omega)
  refine read_ok ha (hg _ _ hr) ?_
  obtain ⟨hl,hu⟩ := hj
  have hc := (g j).op.first_le.trans h.space.base
  have ha' := (g j).op.second_le.trans h.space.base
  interval_cases r <;> simp only [Row.word] <;> omega

theorem operand_ok (s : Mem) (hg : Recorded m t g) (j : Fin N)
    (hj : (g j).Before (p+j.val)) (hr : r < 4) (he : (g j).word r = i) (hi : i < p+j.val)
    (hp : Prefix m d (p+j.val) z) :
    Runs m (push (regs s L t d p N) j.val) B 11 (m (d+i)) (operand r) := by
  have h3 := h.data
  have h4 := j.isLt
  have hf := field_ok h s hg j hj hr
  rw [he] at hf
  have hd := slot_ok m 3 (s:=push (regs s L t d p N) j.val) (x:=d) rfl (show d ≤ B by omega)
  exact load_ok (add_ok hd hf (by omega)) ((hp i hi).1.le.trans h.space.fits)

theorem step_ok (s : Mem) (hg : Recorded m t g) (j : Fin N)
    (hj : (g j).Before (p+j.val)) (hp : Prefix m d (p+j.val) z) :
    ∃ x, Cmd.Runs m (push (regs s L t d p N) j.val) B (6+Operation.cost b 8 11)
      (write m (d+p+j.val) x) (step b) ∧ Rep ((g j).apply z) x := by
  let v := push (regs s L t d p N) j.val
  have h3 := h.data
  have h4 := j.isLt
  have a := slot_ok m 3 (s:=v) (x:=d) rfl (show d ≤ B by omega)
  have u := slot_ok m 2 (s:=v) (x:=p) rfl (show p ≤ B by omega)
  have v' := slot_ok m 0 (s:=v) (x:=j.val) rfl (show j.val ≤ B by omega)
  have dest := add_ok (add_ok a u (by omega)) v' (by omega)
  have l := operand_ok h s hg j hj (by decide : 2 < 4) rfl hj.1 hp
  have r := operand_ok h s hg j hj (by decide : 3 < 4) rfl hj.2 hp
  obtain ⟨x,hx,he⟩ := Operation.code_ok h.space (s:=v) (k:=5) rfl (g j).op
    (field_ok h s hg j hj (by decide : 0 < 4))
    (field_ok h s hg j hj (by decide : 1 < 4)) l r (hp _ hj.1) (hp _ hj.2)
  exact ⟨x,(Cmd.store_ok dest hx).mono (by omega),he⟩

end Tape
end BSV2.RAM
