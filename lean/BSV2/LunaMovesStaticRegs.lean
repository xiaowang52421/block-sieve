import BSV2.RAM

/-! Syntax bounds the initial register prefix read by a RAM program. -/
namespace BSV2.RAM

def RegAgree (k : ℕ) (s t : Mem) : Prop := ∀ i, i<k → s i = t i

namespace RegAgree

theorem mono {k l : ℕ} {s t : Mem} (h : RegAgree l s t) (hk : k≤l) :
    RegAgree k s t := fun i hi => h i (hi.trans_le hk)

theorem push {k : ℕ} {s t : Mem} (h : RegAgree k s t) (v : ℕ) :
    RegAgree (k+1) (BSV2.RAM.push s v) (BSV2.RAM.push t v) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (by omega)

end RegAgree

namespace Expr

def regCount : Expr → ℕ
  | .lit _ => 0
  | .reg i => i+1
  | .load a => a.regCount
  | .op _ a b => max a.regCount b.regCount
  | .branch a b c => max a.regCount (max b.regCount c.regCount)
  | .save a b => max a.regCount (b.regCount-1)
  | .fold a b c => max a.regCount (max b.regCount (c.regCount-2))
  | .seek a b => max a.regCount (b.regCount-1)

theorem eval_regAgree (e : Expr) (m s t : Mem) (h : RegAgree e.regCount s t) :
    eval m s e = eval m t e := by
  induction e generalizing s t with
  | lit a => rfl
  | reg i =>
    have hi := h i (show i < (reg i).regCount by simp [regCount])
    simp only [eval,hi]
  | load a ih =>
    have ha := ih s t h
    simp only [eval,ha]
  | op o a b ia ib =>
    have ha := ia s t (h.mono (le_max_left ..))
    have hb := ib s t (h.mono (le_max_right ..))
    simp only [eval,ha,hb]
  | branch a b c ia ib ic =>
    have ha := ia s t (h.mono (le_max_left ..))
    have hb := ib s t (h.mono ((le_max_left ..).trans (le_max_right ..)))
    have hc := ic s t (h.mono ((le_max_right ..).trans (le_max_right ..)))
    simp only [eval,ha,hb,hc]
  | save a b ia ib =>
    have ha := ia s t (h.mono (le_max_left ..))
    have hb (v : ℕ) := ib (BSV2.RAM.push s v) (BSV2.RAM.push t v)
      ((h.push v).mono (show b.regCount ≤ (a.save b).regCount+1 by simp only [regCount]; omega))
    simp only [eval,ha,hb]
  | fold a b c ia ib ic =>
    have ha := ia s t (h.mono (le_max_left ..))
    have hb := ib s t (h.mono ((le_max_left ..).trans (le_max_right ..)))
    have hc (i v : ℕ) := ic (BSV2.RAM.push (BSV2.RAM.push s i) v) (BSV2.RAM.push (BSV2.RAM.push t i) v)
      (((h.push i).push v).mono (show c.regCount ≤ (a.fold b c).regCount+1+1 by
        simp only [regCount]; omega))
    simp only [eval,ha,hb,hc]
  | seek a b ia ib =>
    have ha := ia s t (h.mono (le_max_left ..))
    have hb (i : ℕ) := ib (BSV2.RAM.push s i) (BSV2.RAM.push t i)
      ((h.push i).mono (show b.regCount ≤ (a.seek b).regCount+1 by
        simp only [regCount]; omega))
    simp only [eval,ha,hb]

end Expr
end BSV2.RAM

