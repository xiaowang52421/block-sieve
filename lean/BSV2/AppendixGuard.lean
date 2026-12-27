import BSV2.AppendixArithmetic

/-!
The RAM branch discards an oversized result before executing any later
instruction that depends on it. Division and remainder by zero implement
the total natural-number operations with an explicit branch.
-/
namespace BSV2.Appendix.Gen
open RAM RAM.Expr RAM.Trace
variable {m s : Mem} {v B cap x y t u : ℕ} {a d : Expr}

def room (v : ℕ) := (v+2)^2

theorem room_one (h : room v ≤ B) : v+1 ≤ B := by
  unfold room at h
  nlinarith

def Binary.expression : Binary → Expr
  | .add => op .add (reg 1) (reg 0)
  | .sub => op .sub (reg 1) (reg 0)
  | .mul => op .mul (reg 1) (reg 0)
  | .div => branch (reg 0) (op .div (reg 1) (reg 0)) (lit 0)
  | .mod => branch (reg 0) (op .mod (reg 1) (reg 0)) (reg 1)
  | .lt => op .lt (reg 1) (reg 0)
  | .eq => op .eq (reg 1) (reg 0)

theorem Binary.expression_ok (o : Binary) (m s : Mem)
    (h : room v ≤ B) (hx : x ≤ v) (hy : y ≤ v) :
    Runs m (push (push s x) y) B 6 (o.run x y) o.expression := by
  have hv := room_one h
  have rx := slot_ok (s:=push (push s x) y) m 1 (x:=x) rfl (show x ≤ B by omega)
  have ry := slot_ok (s:=push (push s x) y) m 0 (x:=y) rfl (show y ≤ B by omega)
  cases o with
  | add =>
    exact (add_ok rx ry (by unfold room at h;nlinarith)).mono (by decide)
  | sub => exact (sub_ok rx ry).mono (by decide)
  | mul => exact (mul_ok rx ry ((Nat.mul_le_mul hx hy).trans
      (by unfold room at h;nlinarith))).mono (by decide)
  | div =>
    by_cases hy0 : y=0
    · subst y
      rw [run,Nat.div_zero]
      exact (no_ok ry _ (lit_ok _ _ (Nat.zero_le _))).mono (by decide)
    · exact (yes_ok ry hy0 (div_ok rx ry (by omega)) _).mono (by decide)
  | mod =>
    by_cases hy0 : y=0
    · subst y
      rw [run,Nat.mod_zero]
      exact (no_ok ry _ rx).mono (by decide)
    · exact (yes_ok ry hy0 (mod_ok rx ry (by omega)) _).mono (by decide)
  | lt => exact (lt_ok rx ry (by omega)).mono (by decide)
  | eq => exact (eq_ok rx ry (by omega)).mono (by decide)

def guardWord (cap : ℕ) (a d : Expr) : Expr :=
  save a (branch (op .lt (reg (cap+1)) (reg 0))
    (op .add (reg (cap+1)) (lit 1)) d)

theorem guardWord_ok (hc : s cap=v) (h : room v ≤ B)
    (ha : Runs m s B t x a) (hd : x ≤ v → Runs m (push s x) B u y d) :
    Runs m s B (t+u+12) (if x ≤ v then y else v+1) (guardWord cap a d) := by
  have hv := room_one h
  have rc := slot_ok (s:=push s x) m (cap+1) hc (show v ≤ B by omega)
  have rx := slot_ok (s:=push s x) m 0 (x:=x) rfl (result_le ha)
  have ht := lt_ok rc rx (by omega)
  by_cases hle : x ≤ v
  · rw [ite_eq_right (by omega : ¬ v<x)] at ht
    rw [ite_eq_left hle]
    exact (save_ok ha (no_ok ht _ (hd hle))).mono (by omega)
  · rw [ite_eq_left (by omega : v<x)] at ht
    rw [ite_eq_right hle]
    have ho := add_ok rc (lit_ok _ _ (show 1 ≤ B by omega)) hv
    exact (save_ok ha (yes_ok ht (by decide) ho _)).mono (by omega)

def saturate (cap : ℕ) (a : Expr) := guardWord cap a (reg 0)

theorem saturate_ok (hc : s cap=v) (h : room v ≤ B) (ha : Runs m s B t x a) :
    Runs m s B (t+13) ((Stamp.atom x).clip v) (saturate cap a) :=
  guardWord_ok (u:=1) hc h ha (fun _ => reg_ok m 0 (result_le ha))

theorem clipped_guard {p q : Stamp} (hc : s cap=v) (h : room v ≤ B)
    (hp : p.out ≤ p.peak) (ha : Runs m s B t (p.clip v) a)
    (hd : p.peak ≤ v → Runs m (push s p.out) B u (q.clip v) d) :
    Runs m s B (t+u+12) ((Stamp.after p.peak q).clip v) (guardWord cap a d) := by
  have hle : p.clip v ≤ v ↔ p.peak ≤ v := by
    unfold Stamp.clip
    split <;> omega
  have hs := guardWord_ok hc h ha (y:=q.clip v) (u:=u) (d:=d) (fun h' => by
    rw [Stamp.clip,ite_eq_left (hle.mp h')]
    exact hd (hle.mp h'))
  rw [show (Stamp.after p.peak q).clip v =
      (if p.peak ≤ v then q.clip v else v+1) by
    simp only [Stamp.clip,Stamp.after,max_le_iff]
    split_ifs <;> grind]
  simpa only [hle] using hs

end BSV2.Appendix.Gen
