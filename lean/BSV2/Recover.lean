import BSV2.Samples

namespace BSV2.Coding
open Finset Matrix
variable {E R I O : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {k s c : ℕ} (B : PowerVec R E c)

/-- Recover the coefficient in the base ring, even though interpolation is in E. -/
theorem constant_coord (hc : 0 < c) (x : R) :
    B.encode (algebraMap R E x) ⟨0,hc⟩ = x := by
  let i : Fin c := ⟨0,hc⟩
  have he := B.encode_scale (B.T^i.val) x i
  have hu : B.encode (B.T^i.val) i = 1 := (B.unit i i).trans (ite_eq_left rfl)
  rw [hu,mul_one] at he
  rw [show i.val=0 by rfl,pow_zero,mul_one] at he
  exact he

noncomputable def rowMatrix (hc : 0 < c) (z : Fin s → E) (j : Fin k → Fin s)
    (t : Fin k) (p : Fin k × Fin c) : R :=
  B.rho (((vandermonde (z ∘ j))⁻¹) t p.1) ⟨0,hc⟩ p.2

theorem decode_row (hc : 0 < c) {z : Fin s → E} (hz : Separated z)
    (j : Fin k → Fin s) (hj : Function.Injective j) (x : Fin k → R) (t : Fin k) :
    ∑ p : Fin k × Fin c, rowMatrix B hc z j t p * sampleCode B z x (j p.1,p.2) = x t := by
  have he := congrFun (interp hz hj (algebraMap R E ∘ x)) t
  let V := (vandermonde (z ∘ j))⁻¹
  let u (i : Fin k) := eval z (algebraMap R E ∘ x) (j i)
  change (∑ i, V t i * u i) = algebraMap R E (x t) at he
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, B.encode (V t i * u i) ⟨0,hc⟩ := by
      refine sum_congr rfl fun i _ => ?_
      have h := B.rho_apply (V t i) (B.encode (u i)) ⟨0,hc⟩
      rw [B.decode_encode] at h
      exact h
    _ = _ := by rw [← B.encode_sum, he, constant_coord B hc]

variable [DecidableEq O]

/-- Forward output of k independent inputs, retaining exactly T. -/
def batchRows [Fintype I] (M : Matrix O I R) (T : Finset O)
    (x : Fin k × I → R) (r : Fin k × O) :=
  selected M T (fun i => x (r.1,i)) r.2

def positions {T : Finset O} (pick : ↥T → Fin k → Fin s) (o : ↥T) (p : Fin k × Fin c) :
    Scans s c O := (pick o p.1,p.2,o.val)

noncomputable def recovery (hc : 0 < c) (z : Fin s → E) (T : Finset O)
    (pick : ↥T → Fin k → Fin s) (data : Scans s c O → R) (r : ↥T × Fin k) :=
  ∑ p : Fin k × Fin c, rowMatrix B hc z (pick r.1) r.2 p * data (positions pick r.1 p)

omit [DecidableEq O] in
theorem recovery_cost (hc : 0 < c) (z : Fin s → E) (T : Finset O)
    (pick : ↥T → Fin k → Fin s) :
    Feasible (recovery B hc z T pick) (T.card*k*(k*c)) := by
  have h := Feasible.sparse_rows (fun _ : ↥T × Fin k => (univ : Finset (Fin k × Fin c)))
    (fun r => rowMatrix B hc z (pick r.1) r.2)
    (fun r p => some (positions pick r.1 p))
  rw [sum_const,smul_eq_mul,card_univ,card_univ,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at h
  exact h

theorem recovery_spec [Fintype I] (hc : 0 < c) {z : Fin s → E} (hz : Separated z)
    (M : Matrix O I R) (H : Fin s → Finset O) (T : Finset O)
    (pick : ↥T → Fin k → Fin s) (hinj : ∀ o, Function.Injective (pick o))
    (hh : ∀ (o : ↥T) i, o.val ∈ H (pick o i))
    (x : Fin k × I → R) (r : ↥T × Fin k) :
    recovery B hc z T pick (scanAll M H (encodeAll B z x)) r =
      M.mulVec (fun i => x (r.2,i)) r.1.val := by
  let y (i : Fin k) := M.mulVec (fun j => x (i,j)) r.1.val
  refine Eq.trans ?_ (decode_row B hc hz (pick r.1) (hinj _) y r.2)
  unfold recovery
  apply sum_congr rfl
  intro p _
  rw [positions,capture _ _ _ _ _ _ _ _ (hh r.1 p.1)]

theorem encode_scan_recover [Fintype I] (hc : 0 < c) {z : Fin s → E} (hz : Separated z)
    (M : Matrix O I R) (H : Fin s → Finset O) (T : Finset O)
    (pick : ↥T → Fin k → Fin s) (hinj : ∀ o, Function.Injective (pick o))
    (hh : ∀ (o : ↥T) i, o.val ∈ H (pick o i)) {fee : ℕ} {sc : Fin s → ℕ}
    (h₁ : Feasible (sampleCode (k:=k) B z) fee)
    (h₂ : ∀ j, Feasible (selected M (H j)) (sc j)) :
    Feasible (batchRows (k:=k) M T)
      (Fintype.card I*fee + c*(∑ j, sc j) + T.card*k*(k*c)) := by
  let take (r : Fin k × O) : Option (↥T × Fin k) :=
    if h : r.2 ∈ T then some (⟨r.2,h⟩,r.1) else none
  have h := (((encodeAll_cost (I:=I) B h₁).seq (scanAll_cost h₂)).seq
    (recovery_cost B hc z T pick)).seq (Feasible.copy take)
  rw [add_zero] at h
  apply h.congr
  intro x r
  by_cases ho : r.2 ∈ T
  · simp only [wires,take,dite_eq_left ho, read_some,batchRows,selected,ite_eq_left ho]
    exact recovery_spec B hc hz M H T pick hinj hh x (⟨r.2,ho⟩,r.1)
  · simp [wires,take,ho,batchRows,selected]

end BSV2.Coding

