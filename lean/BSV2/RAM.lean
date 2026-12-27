import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
A fixed, first-order word-RAM language. Slots are de Bruijn indices into
the live registers. Their indices and the depth of the register stack depend
only on the finite syntax. Indirect addressing is explicit. The evaluator
records the *actual* instruction count and peak word, independently of
any proof of a time bound. Reductions on natural numbers are exact when
the trace fits the selected word size. Division errors are recorded.
-/
namespace BSV2.RAM

abbrev Mem := ℕ → ℕ

def push (s : Mem) (a : ℕ) : Mem
  | 0 => a
  | i+1 => s i

def write (m : Mem) (a x : ℕ) : Mem := fun i => if i = a then x else m i

structure Trace (α : Type) where
  out : α
  ticks : ℕ
  peak : ℕ
  valid : Bool

namespace Trace
variable {α β : Type}

def bind (x : Trace α) (f : α → Trace β) : Trace β :=
  let y := f x.out
  ⟨y.out,x.ticks+y.ticks,max x.peak y.peak,x.valid && y.valid⟩

def pay (a : α) (t p : ℕ) : Trace α := ⟨a,t,p,true⟩

/-- The initial counter and terminal test, then a branch, increment and
test for each iteration. The counter's largest value is the loop bound. -/
def loop (step : ℕ → α → Trace α) (z : α) : ℕ → Trace α
  | 0 => pay z 2 0
  | i+1 => (loop step z i).bind fun v =>
      (step i v).bind fun v' => pay v' 3 (i+1)

/-- Exit at the first zero condition, or at the exclusive bound.
Each increment costs two instructions including the back edge. -/
def seek (test : ℕ → Trace ℕ) (i : ℕ) : ℕ → Trace ℕ
  | 0 => pay i 1 i
  | k+1 => (pay () 1 i).bind fun _ => (test i).bind fun b =>
      if b = 0 then pay i 1 i else
      (pay () 2 (i+1)).bind fun _ => seek test (i+1) k

theorem seek_le (test : ℕ → Trace ℕ) (i k : ℕ) :
    (seek test i k).out ≤ (seek test i k).peak := by
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih =>
    rw [seek]
    simp only [bind,pay]
    split
    · exact le_max_left _ _
    · exact (ih (i+1)).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

def Good (B t : ℕ) (v : α) (x : Trace α) : Prop :=
  x.out = v ∧ x.ticks ≤ t ∧ x.peak ≤ B ∧ x.valid = true

variable {x : Trace α} {B t t' u : ℕ} {v : α} {w : β}

theorem Good.mono (h : Good B t v x) (ht : t ≤ u) : Good B u v x :=
  ⟨h.1,h.2.1.trans ht,h.2.2⟩

theorem Good.bind (hx : Good B t v x) {f : α → Trace β}
    (hf : Good B u w (f v)) : Good B (t+u) w (x.bind f) := by
  obtain ⟨rfl,h1,h2,h3⟩ := hx
  exact ⟨hf.1,Nat.add_le_add h1 hf.2.1,max_le h2 hf.2.2.1,by
    simp only [Trace.bind,h3,hf.2.2.2,Bool.and_self]⟩

theorem good_pay (a : α) {p : ℕ} (hp : p ≤ B) (t : ℕ) :
    Good B t a (pay a t p) := ⟨rfl,le_rfl,hp,rfl⟩

theorem good_loop {step : ℕ → α → Trace α} {z : α} {k : ℕ}
    (v : ℕ → α) (hz : v 0 = z) (hk : k ≤ B)
    (hs : ∀ i < k, Good B t (v (i+1)) (step i (v i))) :
    Good B (2+k*(t+3)) (v k) (loop step z k) := by
  induction k with
  | zero => simp only [loop,hz,Nat.zero_mul,Nat.add_zero]; exact good_pay _ (Nat.zero_le _) _
  | succ k ih =>
    rw [loop,Nat.succ_mul,← Nat.add_assoc]
    refine (ih (by omega) (fun i h => hs i (by omega))).bind ?_
    exact (hs k (by omega)).bind (good_pay _ hk _)

theorem good_seek {test : ℕ → Trace ℕ} {i b k : ℕ}
    (hi : i ≤ b) (hk : b ≤ i+k) (hb : b ≤ B)
    (hs : ∀ j, i ≤ j → j ≤ b → Good B t (if j < b then 1 else 0) (test j)) :
    Good B ((b-i)*(t+3)+(t+2)) b (seek test i k) := by
  induction k generalizing i with
  | zero =>
    obtain rfl : b = i := by omega
    exact (good_pay b hb 1).mono (by omega)
  | succ k ih =>
    rw [seek]
    have h := hs i le_rfl hi
    rcases hi.eq_or_lt with rfl|hlt
    · rw [ite_eq_right (lt_irrefl _)] at h
      have ht : Good B (1+(t+1)) i ((pay () 1 i).bind fun _ =>
          (test i).bind fun d => if d = 0 then pay i 1 i else
            (pay () 2 (i+1)).bind fun _ => seek test (i+1) k) :=
        (good_pay () hb 1).bind (h.bind (good_pay _ hb 1))
      exact ht.mono (by omega)
    rw [ite_eq_left hlt] at h
    have hnext := ih (i:=i+1) hlt (by omega) (fun j hj => hs j (by omega))
    have hm : b-i = (b-(i+1))+1 := by omega
    rw [hm,Nat.succ_mul]
    refine Good.mono (t:=1+(t+(2+((b-(i+1))*(t+3)+(t+2))))) ?_ (by omega)
    apply (good_pay () (hi.trans hb) 1).bind
    apply h.bind
    simp only [one_ne_zero, ite_false]
    apply (good_pay () (show i+1 ≤ B by omega) 2).bind
    exact hnext

end Trace

inductive Op where
  | add | sub | mul | div | mod | lt | eq | min | band | bor | bxor | shl | shr
  deriving DecidableEq

def Op.run : Op → ℕ → ℕ → ℕ
  | add, x, y => x + y
  | sub, x, y => x - y
  | mul, x, y => x * y
  | div, x, y => x / y
  | mod, x, y => x % y
  | lt, x, y => if x < y then 1 else 0
  | eq, x, y => if x = y then 1 else 0
  | min, x, y => Nat.min x y
  | band, x, y => x &&& y
  | bor, x, y => x ||| y
  | bxor, x, y => x ^^^ y
  | shl, x, y => x <<< y
  | shr, x, y => x >>> y

def Op.legal (op : Op) (y : ℕ) : Bool :=
  match op with
  | .div | .mod => y != 0
  | _ => true

/-- Every constructor has a fixed instruction cost excluding its children.
A comparison followed by selection costs two instructions; truncated
subtraction is implemented by comparison and conditional subtraction. -/
def Op.time : Op → ℕ
  | .min | .sub => 2
  | _ => 1

inductive Expr where
  | lit (x : ℕ)
  | reg (i : ℕ)
  | load (a : Expr)
  | op (o : Op) (x y : Expr)
  | branch (test yes no : Expr)
  | save (v body : Expr)
  | fold (count init step : Expr)
  | seek (bound test : Expr)

namespace Expr
open Trace
def eval (m s : Mem) : Expr → Trace ℕ
  | lit a => pay a 1 a
  | reg i => pay (s i) 1 (s i)
  | load a => (eval m s a).bind fun i => pay (m i) 1 (m i)
  | op o x y => (eval m s x).bind fun a => (eval m s y).bind fun b =>
      let c := o.run a b
      ⟨c,o.time,c,o.legal b⟩
  | branch test yes no => (eval m s test).bind fun a =>
      (pay () 1 0).bind fun _ => if a = 0 then eval m s no else eval m s yes
  | save v body => (eval m s v).bind fun a =>
      (pay () 1 0).bind fun _ => eval m (push s a) body
  | fold count init step => (eval m s count).bind fun k => (eval m s init).bind fun z =>
      loop (fun i a => eval m (push (push s i) a) step) z k
  | seek bound test => (eval m s bound).bind fun k =>
      (pay () 1 0).bind fun _ => Trace.seek (fun i => eval m (push s i) test) 0 k
end Expr

inductive Cmd where
  | skip
  | store (a v : Expr)
  | seq (c d : Cmd)
  | branch (test : Expr) (yes no : Cmd)
  | save (v : Expr) (body : Cmd)
  | repeatN (count : Expr) (body : Cmd)

namespace Cmd
open Trace
def eval (m s : Mem) : Cmd → Trace Mem
  | skip => pay m 1 0
  | store a v => (a.eval m s).bind fun i => (v.eval m s).bind fun x => pay (write m i x) 1 0
  | seq c d => (eval m s c).bind fun m' => eval m' s d
  | branch test yes no => (test.eval m s).bind fun a =>
      (pay () 1 0).bind fun _ => if a = 0 then eval m s no else eval m s yes
  | save v body => (v.eval m s).bind fun x =>
      (pay () 1 0).bind fun _ => eval m (push s x) body
  | repeatN count body => (count.eval m s).bind fun k =>
      loop (fun i m' => eval m' (push s i) body) m k

end Cmd
end BSV2.RAM
