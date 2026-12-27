import BSV2.RAMArithmetic

/-!
The certificate verifier uses natural arithmetic with bounded folds and
no external calls. Its mathematical evaluation records every value that
would have to fit in the chosen cap. The following modules compile this
syntax to RAM.Expr, with a distinguished overflow result and certified
instruction and word bounds even on unsuccessful trials.
-/
namespace BSV2.Appendix.Gen
open RAM

inductive Binary
  | add | sub | mul | div | mod | lt | eq

def Binary.run : Binary → ℕ → ℕ → ℕ
  | .add,x,y => x+y
  | .sub,x,y => x-y
  | .mul,x,y => x*y
  | .div,x,y => x/y
  | .mod,x,y => x%y
  | .lt,x,y => if x<y then 1 else 0
  | .eq,x,y => if x=y then 1 else 0

structure Stamp where
  out : ℕ
  peak : ℕ

namespace Stamp

def atom (x : ℕ) : Stamp := ⟨x,x⟩
def after (p : ℕ) (a : Stamp) : Stamp := ⟨a.out,max p a.peak⟩

def clip (v : ℕ) (a : Stamp) := if a.peak ≤ v then a.out else v+1

def iter (step : ℕ → ℕ → Stamp) (z : Stamp) : ℕ → Stamp
  | 0 => z
  | i+1 =>
    let t := iter step z i
    after t.peak (step i t.out)

theorem iter_le {step : ℕ → ℕ → Stamp} {z : Stamp} (k : ℕ)
    (hz : z.out ≤ z.peak) (h : ∀ i x, (step i x).out ≤ (step i x).peak) :
    (iter step z k).out ≤ (iter step z k).peak := by
  induction k with
  | zero => exact hz
  | succ k _ => exact (h k _).trans (le_max_right _ _)

end Stamp

inductive Calc
  | lit (x : ℕ)
  | var (i : ℕ)
  | op (o : Binary) (x y : Calc)
  | branch (test yes no : Calc)
  | save (v body : Calc)
  | fold (count init step : Calc)

namespace Calc
open Stamp

def eval (s : Mem) : Calc → Stamp
  | .lit a => atom a
  | .var i => atom (s i)
  | .op o x y =>
    let a := x.eval s
    let b := y.eval s
    after a.peak (after b.peak (atom (o.run a.out b.out)))
  | .branch test yes no =>
    let a := test.eval s
    after a.peak (if a.out=0 then no.eval s else yes.eval s)
  | .save v body =>
    let a := v.eval s
    after a.peak (body.eval (push s a.out))
  | .fold count init step =>
    let a := count.eval s
    after a.peak (iter (fun i x => step.eval (push (push s i) x)) (init.eval s) a.out)

def value (s : Mem) (e : Calc) := (e.eval s).out

theorem out_le (s : Mem) (e : Calc) : (e.eval s).out ≤ (e.eval s).peak := by
  induction e generalizing s with
  | lit | var => exact le_rfl
  | op => exact (le_max_right _ _).trans (le_max_right _ _)
  | branch t y n _ hy hn =>
    rw [eval]
    refine le_trans ?_ (le_max_right _ _)
    simp only [after]
    split
    · exact hn _
    · exact hy _
  | save _ _ _ h => exact (h _).trans (le_max_right _ _)
  | fold _ z d _ hz hd =>
    rw [eval]
    exact (iter_le _ (hz s) (fun _ _ => hd _)).trans (le_max_right _ _)

def largest : Calc → ℕ
  | .lit n => n
  | .var _ => 0
  | .op _ x y | .save x y => max x.largest y.largest
  | .branch x y z | .fold x y z => max x.largest (max y.largest z.largest)

def clock (v : ℕ) : Calc → ℕ
  | .lit _ | .var _ => 16
  | .op _ x y => x.clock v + y.clock v + 64
  | .save x y => x.clock v + y.clock v + 32
  | .branch x y z => x.clock v + y.clock v + z.clock v + 32
  | .fold x y z => x.clock v + y.clock v + v*(z.clock v + 32) + 32

end Calc
end BSV2.Appendix.Gen
