import BSV2.AppendixChannelScripts

/-! Finite script for the actual pencil applied to the simultaneous rows. -/
namespace BSV2.Appendix.Gen
open Finset Matrix
variable {K E X J : Type} [CommRing K] [CommRing E] [Algebra K E]
  {l c d M : ℕ} [Fintype X] [Fintype J]

section
variable [NeZero l] {F : Phase K l}

theorem many_high (B : PowerVec K E c) {L t T a : ℕ}
    {C : Input l M → Route X (Label L t) K}
    (s : ∀ (r : High L t) (x : ZMod l), HighPaths F (fun j => C (j,x)) (highRect K l T a r) d)
    (W : Input l M → Matrix J J E) :
    Built F B (I:=J × Label L t) (O:=J × Label L t) (X:=X)
      (fun f y p => ∑ r, transmit C (highRect K l T a r) W f y p)
      (l*(Fintype.card J*(2*(2^t)^L*(t+1)^L*d))) := by
  let g := fun r : High L t => transmit C (highRect K l T a r) W
  let h := fun r : High L t => (highRect K l T a r).src.card + (highRect K l T a r).dst.card
  have ht := Built.sum (p:=g)
    (a:=fun r => l*(Fintype.card J*(h r*d))) (fun r => high_powers B (s r) W)
  refine ht.mono ?_
  rw [← mul_sum,← mul_sum,← sum_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (endpoints_total K L t l T a)))

variable [DecidableEq X]

theorem pencil_script (P : Spectrum F X M) (B : PowerVec K E c) {p ν t T a : ℕ}
    (hp : p.Prime) (hchar : (p:K)^(ν+1)=0) (ht : l*T % p^(ν+1+a) = 1)
    {C : Input l M → Route X (Label (l*a) t) K}
    (hc : ∀ u w, C u w w = P.op u)
    (g : ∀ u, LowPaths F (C u) d)
    (s : ∀ (r : High (l*a) t) (x : ZMod l), HighPaths F (fun j => C (j,x)) (highRect K l T a r) d)
    (W : Input l M → Matrix J J E) :
    Built F B (action P (fun u => copies (Label (l*a) t) (W u)))
      (routeCount l M (l*a) t T a (Fintype.card J) d) := by
  let V := Label (l*a) t
  let low := fun r : Low (l*a) t T a => transmit C (lowRect K r) W
  have h1 := Built.sum_const low
    (fun r => low_transmit B g (lowRect K r) W)
  have hi : Fintype.card (Input l M) = M*l := by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]
  rw [low_card,hi] at h1
  have h2 := many_high B s W
  exact (h1.add h2).congr
    (recovered_drive P C W (lowRect K) (highRect K l T a)
      (identity_rectangles hp hchar F.pos ht) hc)

end

variable {p ν t T a : ℕ} [hlp : Fact l.Prime] [hpp : Fact p.Prime]

set_option synthInstance.maxSize 2048 in
theorem generate_pencil (F : Phase K l) (B : LocalData K p ν)
    (P : PowerVec K E c) (hm : (M:ZMod l)=1) (ht : l*T % p^(ν+1+a) = 1)
    (W : Input l M → Matrix J J E) :
    Built F P
      (action (spectrum F M (Ambient l a t) hm) (fun u => copies (Names l a t) (W u)))
      (routeCount l M (l*a) t T a (Fintype.card J) (2*(Fintype.card (Ambient l a t)+1))) := by
  let C := fun (u : Input l M) (v w : Names l a t) => cross F (probe l v) (probe l w) u
  have hp := probe_isotropic (a:=a) (t:=t) hlp.out.two_le
  exact pencil_script (spectrum F M (Ambient l a t) hm) P hpp.out B.nilpotent ht (C:=C)
    (fun u w => cross_same F (hp w) u)
    (lowPaths F _ (probe l))
    (fun r x => Classical.choice (highPaths F _ (probe l) hp (high_orthogonal K T a r) x)) W

end BSV2.Appendix.Gen
