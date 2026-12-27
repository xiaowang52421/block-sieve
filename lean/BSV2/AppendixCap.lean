import BSV2.AppendixGuardFold

/-! Certified translation to the shared RAM instruction set. A failed
cap test is observable as v+1. Every invocation has a time bound depending
only on the syntax and the cap, never on an oversized candidate. -/
namespace BSV2.Appendix.Gen.Calc
open RAM Stamp
variable {m s r ρ : Mem} {v B cap : ℕ}

def skipSlot (ρ : Mem) : Mem := fun i => ρ i+1
def bindSlot (ρ : Mem) : Mem := push (skipSlot ρ) 0

def Env (s r ρ : Mem) (B : ℕ) := ∀ i, s (ρ i)=r i ∧ r i ≤ B

theorem Env.skip (he : Env s r ρ B) (x : ℕ) : Env (push s x) r (skipSlot ρ) B :=
  fun i => he i

theorem Env.extend (he : Env s r ρ B) {x : ℕ} (hx : x ≤ B) :
    Env (push s x) (push r x) (bindSlot ρ) B := by
  intro i
  cases i with
  | zero => exact ⟨rfl,hx⟩
  | succ i => exact he i

def translate (cap : ℕ) (ρ : Mem) : Calc → Expr
  | .lit a => saturate cap (.lit a)
  | .var i => saturate cap (.reg (ρ i))
  | .op o x y => guardWord cap (x.translate cap ρ)
      (guardWord (cap+1) (y.translate (cap+1) (skipSlot ρ))
        (saturate (cap+2) o.expression))
  | .branch t y n => guardWord cap (t.translate cap ρ)
      (.branch (.reg 0) (y.translate (cap+1) (skipSlot ρ)) (n.translate (cap+1) (skipSlot ρ)))
  | .save x d => guardWord cap (x.translate cap ρ) (d.translate (cap+1) (bindSlot ρ))
  | .fold x z d => guardWord cap (x.translate cap ρ)
      (.fold (.reg 0) (z.translate (cap+1) (skipSlot ρ))
        (keep (cap+3) (d.translate (cap+3) (bindSlot (bindSlot (skipSlot ρ))))))

theorem translate_ok (e : Calc) (hc : s cap=v) (h : room v ≤ B)
    (hm : e.largest ≤ B) (he : Env s r ρ B) :
    Expr.Runs m s B (e.clock v) ((e.eval r).clip v) (e.translate cap ρ) := by
  have hv := room_one h
  induction e generalizing s r ρ cap with
  | lit a =>
    exact (saturate_ok hc h (Expr.lit_ok _ _ hm)).mono (show 1+13 ≤ 16 by decide)
  | var i =>
    exact (saturate_ok hc h (Expr.slot_ok _ _ (he i).1 (he i).2)).mono (show 1+13 ≤ 16 by decide)
  | op o x y hx hy =>
    obtain ⟨h1,h2⟩ := max_le_iff.mp hm
    rw [translate,eval,clock]
    refine (clipped_guard (u:=y.clock v+31) hc h (out_le r x)
      (hx hc h1 he) (fun hpx => ?_)).mono (by omega)
    have hc' : push s (x.eval r).out (cap+1)=v := hc
    refine clipped_guard hc' h (out_le r y) (hy hc' h2 (he.skip _)) (fun hpy => ?_)
    exact saturate_ok (cap:=cap+2) hc h
      (o.expression_ok m s h ((out_le r x).trans hpx) ((out_le r y).trans hpy))
  | save x d hx hd =>
    obtain ⟨h1,h2⟩ := max_le_iff.mp hm
    rw [translate,eval,clock]
    refine (clipped_guard (u:=d.clock v) hc h (out_le r x) (hx hc h1 he)
      (fun hp => ?_)).mono (by omega)
    exact hd (cap:=cap+1) hc h2 (he.extend (((out_le r x).trans hp).trans (by omega)))
  | branch t y n ht hy hn =>
    obtain ⟨h1,h2,h3⟩ := (max_le_iff.trans (and_congr_right (fun _ => max_le_iff))).mp hm
    rw [translate,eval,clock]
    refine (clipped_guard (u:=y.clock v+n.clock v+4) hc h (out_le r t)
      (ht hc h1 he) (fun hp => ?_)).mono (by omega)
    have hc' : push s (t.eval r).out (cap+1)=v := hc
    have hr := Expr.slot_ok (s:=push s (t.eval r).out) m 0 (x:=(t.eval r).out) rfl
      (((out_le r t).trans hp).trans (show v ≤ B by omega))
    split
    · next hz =>
      have hzero : Expr.Runs m (push s (t.eval r).out) B 1 0 (.reg 0) := by
        simpa only [hz] using hr
      exact (Expr.no_ok hzero _ (hn hc' h3 (he.skip _))).mono (by omega)
    · next hz =>
      exact (Expr.yes_ok hr hz (hy hc' h2 (he.skip _)) _).mono (by omega)
  | fold x z d hx hz hd =>
    obtain ⟨h1,h2,h3⟩ := (max_le_iff.trans (and_congr_right (fun _ => max_le_iff))).mp hm
    rw [translate,eval,clock]
    refine (clipped_guard (u:=z.clock v+v*(d.clock v+32)+12) hc h
      (out_le r x) (hx hc h1 he) (fun hp => ?_)).mono (by omega)
    have hk := (out_le r x).trans hp
    have hc' : push s (x.eval r).out (cap+1)=v := hc
    refine repeat_clip hc h hk (out_le r z) (hz hc' h2 (he.skip _))
      (fun _ _ => out_le _ d) (fun i hi a ha => ?_)
    exact hd (cap:=cap+3) hc h3 (((he.skip _).extend (show i ≤ B by omega)).extend
      (show a ≤ B by omega))

end BSV2.Appendix.Gen.Calc
