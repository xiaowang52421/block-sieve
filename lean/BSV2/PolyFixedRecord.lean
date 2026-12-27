import BSV2.PolyTapePrime
import BSV2.PolyFixedBase
import BSV2.LunaSpaceFixedLayout
import BSV2.AppendixProductAccess

/-! Intervals for the emitted circuit and the precomputed transform of a given constant. Both addresses are uniform functions of the input length. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.Appendix.Gen.Emit RAM
variable {b l : ℕ} [NeZero b] {X Y : Type}
  {Γ : Gen.Emit.Frame X} {Δ : Gen.Emit.Frame Y} {f : Y → X}
  {U a d i o j W : X → ℕ}

def page (U : ℕ) :=
  2+(3*depth U*width U*6)*2+(width U*2^32)*2

def room (U : ℕ) := page U+bytes U

def base (t U : ℕ) := slot (t+page U) (width U) (depth U)

def Recorded {b : ℕ} (l : ℕ) (z : ZMod b) (m : Mem) (t U : ℕ)
    (v : Fin U → ZMod b) : Prop :=
  ArrayAt m t (page U) (circuit l z U).datum ∧
    VecAt m (base t U) (width U) (result l U (coefficient U v))

omit [NeZero b] in
theorem Recorded.left {t u a k : ℕ} {m w : Mem} {z : ZMod b} {v : Fin u → ZMod b}
    (h : Recorded l z m t u v) (hk : Keeps a k m w) (he : t+room u≤a) :
    Recorded l z w t u v := by
  have hr : base t u+width u=t+room u := by
    rw [base,slot_next,bytes_end,room,Nat.add_assoc]
  have ht : t+page u≤a := (Nat.add_le_add_left (Nat.le_add_right ..) t).trans he
  exact ⟨h.1.left hk ht,ArrayAt.left h.2 hk (hr.le.trans he)⟩

theorem brief_page (h : Live origin Γ U) : Brief Γ (fun x => page (U x)) := by
  have hw := brief_width (live_brief h)
  have hd := brief_depth (live_brief h)
  exact ((Brief.const 2).add (((((Brief.const 3).mul hd).mul hw).mul (.const 6)).mul (.const 2))).add
    ((hw.mul (.const (2^32))).mul (.const 2))

theorem brief_room (h : Live origin Γ U) : Brief Γ (fun x => room (U x)) :=
  (brief_page h).add (((brief_depth (live_brief h)).add (.const 1)).mul
    (brief_width (live_brief h)))

theorem frozen_page (h : Live origin Γ U) : Frozen Γ (fun x => page (U x)) :=
  fun _ _ _ p => (brief_page (h.trans p)).num

theorem frozen_room (h : Live origin Γ U) : Frozen Γ (fun x => room (U x)) :=
  fun _ _ _ p => (brief_room (h.trans p)).num

theorem frozen_U (h : Live origin Γ U) : Frozen Γ U :=
  fun _ _ _ p => (live_brief (h.trans p)).num

def startAddr (U : ℕ) := 3*U
def secondAddr (U : ℕ) := startAddr U+room U

theorem end_eq (U : ℕ) : U+2*U=startAddr U := by unfold startAddr; omega

end BSV2.Appendix.Product.Tape.Fixed
