import BSV2.AppendixTrial

/-!
Stop at the first successful certificate or the first trial that did not
fit. In the latter case the component rejects this stage. In particular a
later success cannot hide an earlier unfinished trial.
-/
namespace BSV2.Appendix.Gen.Verifier
open RAM RAM.Expr
variable {R : Type} [CommRing R] {A : Engine R} (C : Verifier A) {j v i B : ℕ}

theorem stops (v j : ℕ) : ∃ z, v ≤ z ∨ C.checked v j z ≠ 0 :=
  ⟨v,Or.inl le_rfl⟩

def stop (v j : ℕ) := Nat.find (C.stops v j)

theorem stop_le (v j : ℕ) : C.stop v j ≤ v :=
  Nat.find_min' (C.stops v j) (Or.inl le_rfl)

theorem before_stop (hi : i < C.stop v j) :
    i < v ∧ C.checked v j i = 0 := by
  have h := Nat.find_min (C.stops v j) hi
  exact ⟨by omega,by omega⟩

theorem stop_test (hi : C.stop v j < v) : C.checked v j (C.stop v j) ≠ 0 :=
  (Nat.find_spec (C.stops v j)).resolve_left hi.not_ge

theorem zero_iff : C.checked v j i = 0 ↔
    C.peak j i ≤ v ∧ ¬ Accept A.coding A.phase j i := by
  unfold checked
  split_ifs <;> simp_all

theorem one_iff (hi : i < v) : C.checked v j i = 1 ↔
    C.peak j i ≤ v ∧ Accept A.coding A.phase j i := by
  unfold checked
  have h : v+1 ≠ 1 := by omega
  split_ifs <;> simp_all

theorem stop_ready (hc : C.cap j ≤ v) :
    C.stop v j = A.code j ∧ A.code j < v ∧ C.checked v j (A.code j) = 1 := by
  have ht := C.cap_le_iff.mp hc
  have he := (code_lt_fee _).trans_le ((C.fee_le j _).trans (ht _ le_rfl))
  have hk := (C.one_iff he).mpr ⟨ht _ le_rfl,Nat.find_spec (A.total j)⟩
  refine ⟨(Nat.find_eq_iff _).mpr ⟨Or.inr (by rw [hk];decide),?_⟩,he,hk⟩
  intro i hi
  have hv := hi.trans he
  have hf := (C.zero_iff (j:=j) (v:=v) (i:=i)).mpr
    ⟨ht i hi.le,Nat.find_min (A.total j) hi⟩
  exact not_or.mpr ⟨hv.not_ge,not_not.mpr hf⟩

theorem ready_of_stop (hs : C.stop v j < v) (he : C.checked v j (C.stop v j)=1) :
    C.cap j ≤ v := by
  obtain ⟨hm,ha⟩ := (C.one_iff hs).mp he
  have hk : A.code j ≤ C.stop v j := Nat.find_min' (A.total j) ha
  refine C.cap_le_iff.mpr (fun i hi => ?_)
  rcases (hi.trans hk).eq_or_lt with h|h
  · exact h ▸ hm
  · exact (C.zero_iff.mp (C.before_stop h).2).1

def probe (credit stage : ℕ) : Expr :=
  .seek (.reg credit) (.branch (.op .lt (.reg 0) (.reg (credit+1)))
    (.op .eq (C.inspect (credit+1) (stage+1) 0) (.lit 0)) (.lit 0))

def search (credit stage : ℕ) : Expr :=
  .save (C.probe credit stage)
    (.branch (.op .lt (.reg 0) (.reg (credit+1)))
      (.branch (.op .eq (C.inspect (credit+1) (stage+1) 0) (.lit 1))
        (.reg 0) (.reg (credit+1)))
      (.reg (credit+1)))

def probeTime (v : ℕ) := v*(C.inspectTime v+12)+(C.inspectTime v+16)

def searchTime (v : ℕ) := C.probeTime v+C.inspectTime v+16

theorem search_polynomial : PolynomialTime C.searchTime := by
  have h : PolynomialTime C.inspectTime := C.trial.clock_polynomial.add (.constant 2)
  have h' : PolynomialTime C.probeTime :=
    (PolynomialTime.variableTime.mul (h.add (.constant _))).add (h.add (.constant _))
  exact (h'.add h).add (.constant 16)

end BSV2.Appendix.Gen.Verifier
