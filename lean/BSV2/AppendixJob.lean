import BSV2.AppendixWritePage

/-! The call format is independent of the chosen engine. The code z
can be computed by Suite.selected_code. No stage index or gate count
needs to be supplied to the command. -/
namespace BSV2.Appendix.Gen.Emit
open RAM

def span (v k : ℕ) := 4*(v*(2*2^k)*(k+1))+2*2^k

def widths (k : ℕ) := (k+1)/2+1

def space (v k : ℕ) := (widths k+1)*(span v k+1)

def args (s : Mem) (t v k z : ℕ) := push (push (push (push s t) v) k) z

def page (t v k i : ℕ) := t+(i+1)*(span v k+1)

theorem space_pos (v k : ℕ) : 0 < space v k := by unfold space;positivity

theorem page_first (t v k : ℕ) : page t v k 0 = t+(span v k+1) := by simp [page]

theorem page_next (t v k i : ℕ) :
    page t v k i+(span v k+1) = page t v k (i+1) := by
  rw [page,page,Nat.succ_mul _ (span v k+1),Nat.succ_mul]
  ring

theorem page_end (t v k : ℕ) : page t v k (widths k) = t+space v k := rfl

theorem page_mono (t v k : ℕ) : Monotone (page t v k) := by
  intro i j h
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)) _

theorem page_disjoint (t v k : ℕ) {i j : ℕ} (h : i < j) :
    page t v k i+(span v k+1) ≤ page t v k j := by
  rw [page_next]
  exact page_mono t v k h

theorem page_right (t v k i : ℕ) : t+(span v k+1) ≤ page t v k i := by
  rw [← page_first]
  exact page_mono t v k (Nat.zero_le _)

variable {R : Type} [CommRing R]

structure Job (A : Engine R) where
  t : ℕ
  v : ℕ
  k : ℕ
  j : ℕ
  stage : 3 ≤ j
  paid : fee (A.code j) ≤ v

namespace Job
variable {A : Engine R} (J : Job A)

abbrev code := A.code J.j
abbrev template := A.source J.j
abbrev scale := 2^J.k
abbrev control := J.v+J.k+2
abbrev words := (J.t+2)*J.control*J.scale
abbrev addr := page J.t J.v J.k
abbrev size := span J.v J.k

theorem scale_pos : 1 ≤ J.scale := Nat.one_le_two_pow

theorem code_lt : J.code < J.v := (code_lt_fee _).trans_le J.paid

theorem decoded : decodeTemplate A.radix A.coding J.code = some J.template :=
  load_eq (Nat.find_spec (A.total J.j))

theorem reserve_le : A.radix ^ reserve J.template.width J.template.rows ≤ J.v := by
  have hd := A.dimensions J.j
  have hm : reserve J.template.width J.template.rows ≤ 3*J.code := by
    unfold reserve template code
    omega
  have h := J.paid
  unfold fee at h
  exact (Nat.pow_le_pow_left A.range.2 _).trans
    ((Nat.pow_le_pow_right (by decide : 0<3) hm).trans (by unfold code;omega))

theorem letters_le : A.radix ^ J.template.width ≤ J.v :=
  (Nat.pow_le_pow_right (NeZero.pos A.radix) (show J.template.width ≤
    reserve J.template.width J.template.rows by unfold reserve;omega)).trans J.reserve_le

theorem valid : Valid A.phase J.j J.template := A.valid _

theorem template_ok : Implements A.phase J.template.code (chars A.phase (Fin J.template.width)) :=
  test_sound J.valid.2.2.2

def table (i : ℕ) := compile A.phase J.template J.valid.1 J.valid.2.1 i

theorem correct (i : ℕ) : (J.table i).Good (dft A.phase) :=
  compile_good _ _ J.template_ok i

theorem volume (i : ℕ) (hi : i < widths J.k) : A.radix^i ≤ 2*J.scale := by
  have hn : 2*i ≤ J.k+1 := by unfold widths at hi;omega
  have hl : A.radix ≤ 2^2 := A.range.2.trans (by decide)
  rw [scale,← pow_succ']
  exact (Nat.pow_le_pow_left hl i).trans ((pow_mul _ _ _).ge.trans
    (Nat.pow_le_pow_right (by decide) hn))

end Job
end BSV2.Appendix.Gen.Emit
