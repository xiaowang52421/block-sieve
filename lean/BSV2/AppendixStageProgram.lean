import BSV2.AppendixStopStage

/-!
The register containing the cap is the only input to the stage selector.
Its fixed RAM expression exactly realizes Cost.stage at cap ell(n). The
clock is a polynomial in the cap with a syntax-dependent fixed exponent.
-/
namespace BSV2.Appendix.Gen.Suite
open RAM RAM.Expr
variable {b v B credit n : ℕ} {A : Machines b} (D : Suite A) {m s : Mem}

def query (credit stage : ℕ) : Expr :=
  .branch (.op .lt (.reg stage) (.reg credit))
    (.branch (.op .lt (.reg credit) (.lit (b^6))) (.lit 0)
      (D.group credit stage D.parts)) (.lit 0)

def advance (credit : ℕ) : Expr :=
  .seek (.reg credit) (D.query (credit+1) 0)

def selector (credit : ℕ) : Expr :=
  .save (D.advance credit) (.branch (.op .lt (.lit 3) (.reg 0))
    (.op .sub (.reg 0) (.lit 1)) (.lit 0))

def queryTime (v : ℕ) := D.groupTime v D.parts+12

def time (v : ℕ) := v*(D.queryTime v+3)+D.queryTime v+20

theorem polynomial : PolynomialTime D.time := by
  have h : PolynomialTime D.queryTime := (D.group_polynomial D.parts).add (.constant _)
  exact ((PolynomialTime.variableTime.mul (h.add (.constant _))).add h).add (.constant _)

theorem query_ok {stage j : ℕ} (hc : s credit=v) (hj : s stage=j)
    (hr : room v ≤ B) (hl : D.largest ≤ B) (h1 : j ≤ v) :
    Runs m s B (D.queryTime v) (if D.registry.single j ≤ v then 1 else 0)
      (D.query credit stage) := by
  have hv := room_one hr
  have hb := (max_le_iff.mp (max_le_iff.mp hl).1).2
  have rv := slot_ok m credit hc (show v ≤ B by omega)
  have rt := lt_ok (slot_ok m stage hj (by omega)) rv (by omega)
  simp only [query,D.single_iff,queryTime]
  by_cases hj' : j<v
  · rw [ite_eq_left hj'] at rt
    have ht := lt_ok rv (lit_ok _ _ hb) (by omega)
    by_cases hb' : v < b^6
    · rw [ite_eq_left hb'] at ht
      rw [ite_eq_right (fun h => hb'.not_ge h.2.1)]
      exact (yes_ok rt (by decide) (yes_ok ht (by decide)
        (lit_ok _ _ (Nat.zero_le _)) _) _).mono (by omega)
    · rw [ite_eq_right hb'] at ht
      simp only [hj',le_of_not_gt hb',true_and]
      exact (yes_ok rt (by decide) (no_ok ht _ (D.group_ok hc hj hr hl h1 _)) _).mono (by omega)
  · rw [ite_eq_right hj'] at rt
    rw [ite_eq_right (fun h => hj' h.1)]
    exact (no_ok rt _ (lit_ok _ _ (Nat.zero_le _))).mono (by omega)

theorem advance_ok (hc : s credit=v) (hr : room v ≤ B) (hl : D.largest ≤ B) :
    Runs m s B (v*(D.queryTime v+3)+(D.queryTime v+4)) (D.registry.miss v)
      (D.advance credit) := by
  have hv := room_one hr
  have hk := D.registry.miss_le v
  have rv := slot_ok m credit hc (show v ≤ B by omega)
  unfold advance
  refine (seek_ok (u:=D.queryTime v) rv hk (by omega) (fun i hi => ?_)).mono ?_
  · have h := D.query_ok (m:=m) (s:=push s i) (credit:=credit+1) (stage:=0)
      hc (show push s i 0=i from rfl) hr hl (hi.trans hk)
    simpa only [D.registry.single_iff hi] using h
  · have hm := Nat.mul_le_mul_right (D.queryTime v+3) hk
    omega

theorem selector_ok (hc : s credit=v) (hr : room v ≤ B) (hl : D.largest ≤ B) :
    Runs m s B (D.time v) (D.registry.output v) (D.selector credit) := by
  have hv := room_one hr
  have hm := D.advance_ok (m:=m) hc hr hl
  let t := push s (D.registry.miss v)
  have rx := slot_ok (s:=t) m 0 (x:=D.registry.miss v) rfl (result_le hm)
  have ht := lt_ok (lit_ok _ _ (show 3 ≤ B by
    have := (max_le_iff.mp (max_le_iff.mp hl).1).1;omega)) rx (by omega)
  unfold selector time Registry.output
  split
  · next h =>
    rw [ite_eq_left h] at ht
    exact (save_ok hm (yes_ok ht (by decide)
      (sub_ok rx (lit_ok _ _ (show 1 ≤ B by omega))) _)).mono (by omega)
  · next h =>
    rw [ite_eq_right h] at ht
    exact (save_ok hm (no_ok ht _ (lit_ok _ _ (Nat.zero_le _)))).mono (by omega)

theorem stage_ok (hc : s credit=ell n) :
    Runs m s (max (room (ell n)) D.largest) (D.time (ell n))
      (Cost.stage D.registry.spent n) (D.selector credit) := by
  rw [D.registry.stage_eq]
  exact D.selector_ok hc (le_max_left _ _) (le_max_right _ _)

end BSV2.Appendix.Gen.Suite
