import BSV2.AppendixScaleFactorySiteRoom

/-! The true extension rank need not be polynomial in H. Its bit size
is at most cubic in ell. Use the eighth-power padding directly. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
variable {b G F N U n k X a R L p r m S d t : ℕ}

def spanAt (m : ℕ) := 2^(ell m^4)

theorem span_height (he : r≤ell m) : H m^r≤spanAt m := by
  apply (Nat.pow_le_pow_left (height_lt m).le r).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0<2)
  exact (Nat.mul_le_mul_left _ he).trans ((sq _).ge.trans (ell_power m (by decide)))

theorem span_rank (he : 7≤ell m) : 2^(7*ell m^3)≤spanAt m := by
  apply Nat.pow_le_pow_right (by decide : 0<2)
  rw [show ell m^4=ell m*ell m^3 from pow_succ' _ _]
  exact Nat.mul_le_mul_right _ he

theorem span_padding (he : 38+r≤ell m) :
    spanAt m^37*H m^r≤padding m := by
  apply (Nat.mul_le_mul_left _ (span_height (by omega : r≤ell m))).trans
  rw [← pow_succ]
  unfold spanAt padding
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0<2)
  have h : 38 ≤ ell m^4 := (show 38 ≤ ell m by omega).trans (ell_linear m (by decide))
  exact (Nat.mul_le_mul_left _ h).trans_eq (pow_add (ell m) 4 4).symm

theorem span_small (b d r : ℕ) :
    ∀ᶠ m in atTop, ∀ S, Resolution m S →
      ∀ G ≤ 2*H m, ∀ N ≤ Bank.limit (ell m) S, 0<N →
      ∀ F ≤ N, ∀ U ≤ 2^(7*ell m^3), 0<U → ∀ n ≤ ell m^d,
        Small b G F N U n (spanAt m) m S r := by
  filter_upwards [Bank.large_eventually,ell_absorb_nat 1 d,
    H_to_top.eventually (eventually_ge_atTop (100000+Axis.buildRate b+(b*b+2*b)+2^32)),
    ell_to_top.eventually (eventually_ge_atTop (38+r))] with m hlarge hlayers hhigh he
  intro S hs G hg N hn hpos F hf U hu hu' n ht
  have hl := hlarge S hs
  have h₁ : H m≤spanAt m := by simpa using span_height (by omega : 1≤ell m)
  have h₂ : H m^2≤spanAt m := span_height (by omega)
  have h₃ : G+1≤spanAt m := by nlinarith only [hhigh,hg,h₂]
  have h₄ := hu.trans (span_rank (by omega))
  have env : Envelope b G F N U n (spanAt m) :=
    ⟨by omega,by omega,h₃,hf,hpos,hu',h₄,by omega⟩
  have all : N*spanAt m^37*H m^r≤S := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul hn (span_padding he)).trans (Nat.div_mul_le_self _ _)
  have hsmall : N*spanAt m^4≤N*spanAt m^37 :=
    Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega) (by decide))
  exact ⟨env,hl.high.trans h₁,by omega,by omega,
    (Nat.mul_le_mul_right _ env.setup_bound).trans all,
    hsmall.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos m))).trans all)⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

