import BSV2.AppendixBankInputs

/-! A finite list of prime-power components is compiled into a
sequence of commands. The widths and the page lengths are always read
from registers. None of the other components has to be supplied. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
variable {S c : ℕ} (D : Suite A) (M : ∀ q, Component A q)

def area (b n S : ℕ) := extent b (ell n) (topWidth (ell n) S)

def base (n S t : ℕ) (q : Part b) := slot t (ell n) (topWidth (ell n) S) q

def values (s : Mem) (n S t : ℕ) := frame s
  [wordsUsed n S,topWidth (ell n) S,limit (ell n) S,S,ell n,t]

def saved (n S t : ℕ) (q : Part b) (w : Mem) :=
  Installed A q (Cost.stage D.registry.spent n) (base n S t q) (ell n) (limit (ell n) S) w

def allSaved (n S t : ℕ) (w : Mem) := ∀ q, saved D n S t q w

def component (q : Part b) : Cmd :=
  .call [.reg 2,.reg 4,slotExpr (.reg 5) (.reg 0) q] (prepare D (M q))

def listCode : List (Part b) → Cmd
  | [] => .skip
  | q::qs => .seq (listCode qs) (component D M q)

def listTime (n S : ℕ) (qs : List (Part b)) :=
  1+(qs.map fun q => setupCost D (M q) n S + 10).sum

structure Checked (n S t B : ℕ) : Prop where
  paid : D.registry.spent 3 ≤ ell n
  cap : room (ell n) ≤ B
  fixed : D.largest ≤ B
  range : t+area b n S ≤ B
  ready : ∀ q, Enough (M q) B (base n S t q) (ell n) (limit (ell n) S)

theorem component_ok (hc : Checked D M n S t B) (s m : Mem) (q : Part b) :
    ∃ w, Cmd.Runs m (values s n S t) B (setupCost D (M q) n S+10) w (component D M q) ∧
      Keeps (base n S t q) (wordsUsed n S) m w ∧ saved D n S t q w := by
  let u := values s n S t
  have hN := (hc.ready q).floor
  have hv := room_one hc.cap
  have ht := hc.range
  have hp : wordsUsed n S ≤ area b n S := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have rN := Expr.slot_ok m 2 (s:=u) (x:=limit (ell n) S) rfl (show limit (ell n) S ≤ B by omega)
  have rv := Expr.slot_ok m 4 (s:=u) (x:=ell n) rfl (show ell n ≤ B by omega)
  have rt := Expr.slot_ok m 5 (s:=u) (x:=t) rfl (show t ≤ B by omega)
  have rp := Expr.slot_ok m 0 (s:=u) (x:=wordsUsed n S) rfl (show wordsUsed n S ≤ B by omega)
  have ra := slot_ok q rt rp ht
  obtain ⟨w,hr,hk,hs⟩ := prepare_ok D (M q) u m hc.paid hc.cap hc.fixed (hc.ready q)
  exact ⟨w,(Cmd.call_ok (.cons rN (.cons rv (.cons ra .nil))) hr).mono
    (by unfold setupCost topWidth;omega),hk,hs⟩

theorem base_le {p q : Part b} (n S t : ℕ) (h : p.val < q.val) :
    base n S t p+wordsUsed n S ≤ base n S t q := by
  rw [base,slot,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem saved.other {p q : Part b} (h : saved D n S t p m)
    (hk : Keeps (base n S t q) (wordsUsed n S) m w) (hne : p ≠ q) :
    saved D n S t p w := by
  rcases lt_or_gt_of_ne (show p.val ≠ q.val from fun he => hne (Subtype.ext he)) with he|he
  · exact Book.left h hk (base_le n S t he)
  · exact Book.right h hk (base_le n S t he)

theorem list_ok (hc : Checked D M n S t B) (s m : Mem) (qs : List (Part b)) :
    ∃ w, Cmd.Runs m (values s n S t) B (listTime D M n S qs) w (listCode D M qs) ∧
      Keeps t (area b n S) m w ∧ ∀ q ∈ qs, saved D n S t q w := by
  induction qs with
  | nil => exact ⟨m,Trace.good_pay _ (Nat.zero_le _) _,Keeps.refl _ _ _,by simp⟩
  | cons q qs ih =>
    obtain ⟨u,hc₁,hk₁,hs₁⟩ := ih
    obtain ⟨w,hc₂,hk₂,hs₂⟩ := component_ok D M hc s u q
    have ha := alloc t (ell n) (topWidth (ell n) S) q
    refine ⟨w,(Cmd.seq_ok hc₁ hc₂).mono ?_,hk₁.trans (hk₂.subset ha.1 ha.2),?_⟩
    · simp only [listTime,List.map_cons,List.sum_cons];omega
    · intro p hp
      by_cases he : p=q
      · subst p;exact hs₂
      · exact saved.other D (hs₁ p ((List.mem_cons.mp hp).resolve_left he)) hk₂ he

end BSV2.Appendix.Gen.Emit.Bank
