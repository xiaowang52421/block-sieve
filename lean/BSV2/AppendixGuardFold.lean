import BSV2.AppendixGuard

/-! Once the accumulator has overflowed it remains marked. Each remaining
iteration still costs its branch, register accesses and loop instructions. -/
namespace BSV2.Appendix.Gen
open RAM RAM.Expr Stamp
variable {m s : Mem} {v B cap i k t u : ℕ} {a d : Expr}

def keep (cap : ℕ) (a : Expr) : Expr :=
  branch (op .lt (reg cap) (reg 0)) (reg 0) a

theorem keep_ok {p q : Stamp} (hc : s cap=v) (h : room v ≤ B)
    (hp : p.out ≤ p.peak)
    (ha : p.peak ≤ v → Runs m (push (push s i) p.out) B t (q.clip v) a) :
    Runs m (push (push s i) (p.clip v)) B (t+8) ((after p.peak q).clip v)
      (keep (cap+2) a) := by
  have hv := room_one h
  have rc (x : ℕ) := slot_ok (s:=push (push s i) x) m (cap+2) hc (show v ≤ B by omega)
  by_cases he : p.peak ≤ v
  · have rx := slot_ok (s:=push (push s i) p.out) m 0 (x:=p.out) rfl (show p.out ≤ B by omega)
    have ht := lt_ok (rc _) rx (by omega)
    rw [ite_eq_right (by omega : ¬ v<p.out)] at ht
    rw [show p.clip v=p.out from ite_eq_left he,
      show (after p.peak q).clip v=q.clip v by simp [clip,after,he]]
    exact (no_ok ht _ (ha he)).mono (by omega)
  · have rx := slot_ok (s:=push (push s i) (v+1)) m 0 (x:=v+1) rfl hv
    have ht := lt_ok (rc _) rx (by omega)
    rw [ite_eq_left (Nat.lt_succ_self _)] at ht
    rw [show p.clip v=v+1 from ite_eq_right he,
      show (after p.peak q).clip v=v+1 by simp [clip,after,he]]
    exact (yes_ok ht (by decide) rx _).mono (by omega)

theorem repeat_clip {z : Stamp} {step : ℕ → ℕ → Stamp}
    (hc : s cap=v) (h : room v ≤ B) (hk : k ≤ v)
    (hz : z.out ≤ z.peak) (ha : Runs m (push s k) B t (z.clip v) a)
    (hs : ∀ i x, (step i x).out ≤ (step i x).peak)
    (hd : ∀ i < k, ∀ x ≤ v, Runs m (push (push (push s k) i) x) B u
      ((step i x).clip v) d) :
    Runs m (push s k) B (t+v*(u+32)+12) ((iter step z k).clip v)
      (fold (reg 0) a (keep (cap+3) d)) := by
  have hv := room_one h
  have rk := slot_ok (s:=push s k) m 0 (x:=k) rfl (show k ≤ B by omega)
  refine (fold_ok (t':=u+8) rk ha (by omega) (fun i => (iter step z i).clip v) rfl
    (fun i hi => ?_)).mono ?_
  · have hb := iter_le i hz hs
    rw [iter]
    exact keep_ok (cap:=cap+1) (s:=push s k) hc h hb fun hi' =>
      hd i hi _ (hb.trans hi')
  · have hvk := Nat.mul_le_mul hk (show u+8+3 ≤ u+32 by omega)
    omega

end BSV2.Appendix.Gen
