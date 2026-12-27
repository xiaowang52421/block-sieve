import BSV2.AppendixSearchController

/-! RAM execution of a bounded component search. A return value below
the cap is the precise code of the first valid certificate. The cap
itself denotes rejection, including exhausted or overflowing trials. -/
namespace BSV2.Appendix.Gen.Verifier
open RAM RAM.Expr
variable {R : Type} [CommRing R] {A : Engine R} (C : Verifier A)
  {m s : Mem} {credit stage j v i B : ℕ}

theorem probe_ok (hc : s credit=v) (hj : s stage=j) (hr : room v ≤ B)
    (hl : C.trial.largest ≤ B) (h1 : j ≤ v) :
    Runs m s B (C.probeTime v) (C.stop v j) (C.probe credit stage) := by
  have hv := room_one hr
  have hs := C.stop_le v j
  have rc := slot_ok m credit hc (show v ≤ B by omega)
  unfold probe
  refine (seek_ok (u:=C.inspectTime v+9) rc hs (by omega) (fun i hi => ?_)).mono ?_
  · have rx := slot_ok (s:=push s i) m 0 (x:=i) rfl (show i ≤ B by omega)
    have rv := slot_ok (s:=push s i) m (credit+1) hc (show v ≤ B by omega)
    have ht := lt_ok rx rv (by omega)
    by_cases hi' : i<v
    · rw [ite_eq_left hi'] at ht
      have hi0 := C.inspect_ok (m:=m) (s:=push s i) (credit:=credit+1) (stage:=stage+1)
        (code:=0) hc hj (show push s i 0=i from rfl) hr hl h1 hi'.le
      have hz := eq_ok hi0 (lit_ok _ _ (Nat.zero_le _)) (by omega)
      have he : (C.checked v j i=0) ↔ i<C.stop v j := by
        constructor
        · intro he
          exact hi.lt_of_ne (by rintro rfl;exact C.stop_test hi' he)
        · exact fun hi => (C.before_stop hi).2
      simp only [he] at hz
      exact (yes_ok ht (by decide) hz _).mono (by omega)
    · rw [ite_eq_right hi'] at ht
      rw [ite_eq_right (by omega : ¬ i<C.stop v j)]
      exact (no_ok ht _ (lit_ok _ _ (Nat.zero_le _))).mono (by omega)
  · unfold probeTime
    rw [show C.inspectTime v+9+3=C.inspectTime v+12 by omega]
    have hm := Nat.mul_le_mul_right (C.inspectTime v+12) hs
    omega

theorem search_ok (hc : s credit=v) (hj : s stage=j) (hr : room v ≤ B)
    (hl : C.trial.largest ≤ B) (h1 : j ≤ v) :
    Runs m s B (C.searchTime v) (if C.cap j ≤ v then A.code j else v)
      (C.search credit stage) := by
  have hv := room_one hr
  have hs := C.stop_le v j
  have hp := C.probe_ok (m:=m) hc hj hr hl h1
  let t := push s (C.stop v j)
  have rx := slot_ok (s:=t) m 0 (x:=C.stop v j) rfl (show C.stop v j ≤ B by omega)
  have rv := slot_ok (s:=t) m (credit+1) hc (show v ≤ B by omega)
  have ht := lt_ok rx rv (by omega)
  unfold search searchTime
  by_cases hstop : C.stop v j < v
  · rw [ite_eq_left hstop] at ht
    have hi := C.inspect_ok (m:=m) (s:=t) (credit:=credit+1) (stage:=stage+1)
      (code:=0) hc hj (show t 0=C.stop v j from rfl) hr hl h1 hs
    have he := eq_ok hi (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)
    by_cases hc' : C.cap j ≤ v
    · obtain ⟨hz,_,hb⟩ := C.stop_ready hc'
      rw [ite_eq_left (show C.checked v j (C.stop v j)=1 by rw [hz,hb])] at he
      rw [ite_eq_left hc',← hz]
      exact (save_ok hp (yes_ok ht (by decide) (yes_ok he (by decide) rx _) _)).mono (by omega)
    · rw [ite_eq_right (fun h => hc' (C.ready_of_stop hstop h))] at he
      rw [ite_eq_right hc']
      exact (save_ok hp (yes_ok ht (by decide) (no_ok he _ rv) _)).mono (by omega)
  · rw [ite_eq_right hstop] at ht
    have hn : ¬ C.cap j ≤ v := by
      intro h
      have he := C.stop_ready h
      exact hstop (he.1.trans_lt he.2.1)
    rw [ite_eq_right hn]
    exact (save_ok hp (no_ok ht _ rv)).mono (by omega)

end BSV2.Appendix.Gen.Verifier
