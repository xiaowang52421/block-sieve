import BSV2.ShearUnit

/-! Effective generation with separate asymptotic bounds on gate count, actual
execution time and bit length. All three bounds can be made simultaneous at
every width without replacing either the circuit or the generating program. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Filter Asymptotics Finset
variable {b : ℕ} [NeZero b] {α : ℝ}

private theorem all_widths {u : ℕ → ℕ} {v : ℕ → ℝ} (hv : ∀ j, 0 < v j) :
    (fun j => (u j : ℝ)) =O[atTop] v ↔ ∃ C : ℕ, ∀ j, (u j:ℝ) ≤ C * v j := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := isBigO_iff.mp h
    obtain ⟨N,hN⟩ := eventually_atTop.1 hc
    obtain ⟨C,hC⟩ := exists_nat_ge (max c (∑ k ∈ range N, (u k:ℝ) / v k))
    refine ⟨C,fun j => ?_⟩
    rcases lt_or_ge j N with hj|hj
    · have hs := single_le_sum (f:=fun k => (u k:ℝ) / v k)
        (fun k _ => div_nonneg (Nat.cast_nonneg _) (hv k).le) (mem_range.mpr hj)
      exact (div_le_iff₀ (hv j)).mp (hs.trans ((le_max_right ..).trans hC))
    · have hb := hN j hj
      rw [Real.norm_natCast,Real.norm_of_nonneg (hv j).le] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hC) (hv j).le)
  · rintro ⟨C,hC⟩
    refine isBigO_iff.mpr ⟨C,Eventually.of_forall fun j => ?_⟩
    rw [Real.norm_natCast,Real.norm_of_nonneg (hv j).le]
    exact hC j

private theorem all_nat {u v : ℕ → ℕ} (hv : ∀ j, 0 < v j) :
    (fun j => (u j:ℝ)) =O[atTop] (fun j => (v j:ℝ)) ↔
      ∃ C : ℕ, ∀ j, u j ≤ C * v j := by
  rw [all_widths (fun j => Nat.cast_pos.mpr (hv j))]
  simp only [← Nat.cast_mul, Nat.cast_le]

def generation (q : Cmd) (j : ℕ) := Cmd.eval 0 (push 0 j) q

def AsymptoticShear (b : ℕ) [NeZero b] (α : ℝ) (q : Cmd)
    (T : ∀ j, ShearTable (ZMod b) j) : Prop :=
  (∀ j, (T j).Good (Tensor.shearPower j) ∧ (generation q j).valid = true ∧
    Listing (T j) (generation q j).out) ∧
  (fun j => ((T j).count:ℝ)) =O[atTop] (fun j : ℕ => (2:ℝ)^j*((j:ℝ)+1)^α) ∧
  (fun j => (Nat.clog 2 ((generation q j).peak + 1):ℝ)) =O[atTop]
    (fun j : ℕ => ((j+1:ℕ):ℝ)) ∧
  ∃ d : ℕ, (fun j => ((generation q j).ticks:ℝ)) =O[atTop]
    (fun j : ℕ => ((2^j*(j+2)^d:ℕ):ℝ))

theorem AsymptoticShear.explicit {q : Cmd} {T : ∀ j, ShearTable (ZMod b) j}
    (h : AsymptoticShear b α q T) :
    ∃ U : GeneratedShear b α, U.body = q ∧ U.table = T := by
  obtain ⟨hT,hg,hw,d,ht⟩ := h
  obtain ⟨C,hC⟩ := (all_widths (v:=fun j : ℕ => (2:ℝ)^j*((j:ℝ)+1)^α)
    (fun j => by positivity)).mp hg
  obtain ⟨A,hA⟩ := (all_nat (v:=fun j => j+1) (fun _ => by omega)).mp hw
  obtain ⟨B,hB⟩ := (all_nat (v:=fun j => 2^j*(j+2)^d) (fun _ => by positivity)).mp ht
  refine ⟨⟨C,A+B+d,q,T,fun j => (hT j).1,?_,?_⟩,rfl,rfl⟩
  · intro j
    simpa only [mul_assoc] using hC j
  · intro j
    refine ⟨(generation q j).out,⟨rfl,?_,?_,(hT j).2.1⟩,(hT j).2.2⟩
    · have hb : B ≤ (j+2)^(A+B) :=
        Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by omega : 2 ≤ j+2) B).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
      refine (hB j).trans ?_
      rw [pow_add]
      calc
        _ ≤ (j+2)^(A+B)*(2^j*(j+2)^d) := Nat.mul_le_mul_right _ hb
        _ = _ := by ring
    · have hb : Nat.clog 2 ((generation q j).peak + 1) ≤ (j+1)*(A+B+d) :=
        (hA j).trans (by rw [Nat.mul_comm A]; exact Nat.mul_le_mul_left _ (by omega))
      exact (Nat.le_succ _).trans ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mp hb)

theorem GeneratedShear.asymptotic (U : GeneratedShear b α) :
    AsymptoticShear b α U.body U.table := by
  refine ⟨fun j => ?_,?_,?_,U.degree,?_⟩
  · obtain ⟨m,hm,hl⟩ := U.generate j
    exact ⟨U.good j,hm.2.2.2,hm.1.symm ▸ hl⟩
  · refine (all_widths (fun j => by positivity)).mpr ⟨U.factor,fun j => ?_⟩
    simpa only [mul_assoc] using U.count j
  · refine (all_nat (fun j => by positivity)).mpr ⟨U.degree+1,fun j => ?_⟩
    obtain ⟨m,hm,_⟩ := U.generate j
    have hp : (generation U.body j).peak ≤ 2^((j+1)*U.degree) := hm.2.2.1
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    have hpos : 0 < 2^((j+1)*U.degree) := by positivity
    calc
      _ ≤ 2^((j+1)*U.degree+1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · refine (all_nat (fun j => by positivity)).mpr ⟨1,fun j => ?_⟩
    obtain ⟨m,hm,_⟩ := U.generate j
    rw [one_mul]
    exact hm.2.1

end BSV2.Appendix.Gen.Emit.Bank
