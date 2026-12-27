import BSV2.AppendixShared

/-! Weighted cross-label cancellation occurs after taking f column copies. -/
namespace BSV2.Appendix
open Finset Matrix
variable {K E X V J U R S : Type} [CommRing K] [CommRing E] [Algebra K E]
  {l c d M : ℕ} [NeZero l] {F : Phase K l}
  [Fintype X] [Fintype J] [Fintype V] [DecidableEq V] [Fintype U] [Fintype R] [Fintype S]

theorem sum_transmit (C : U → Route X V K) (W : U → Matrix J J E) (ρ : R → Rect K V)
    (f : ℕ) (x : Batch (J × V) X f → E) (p : Batch (J × V) X f) :
    (∑ r, transmit C (ρ r) W f x p) =
      ∑ u, ∑ i, ∑ v, (algebraMap K E (∑ r, (ρ r).entry v p.1.2)*W u p.1.1 i) *
        evaluate (C u v p.1.2) f (row x (i,v)) p.2 := by
  unfold transmit channel
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [map_sum,sum_mul,sum_mul]

theorem cancellation (C : U → Route X V K) (W : U → Matrix J J E)
    (ρ : R → Rect K V) (τ : S → Rect K V)
    (he : ∀ v w, ((∑ r, (ρ r).entry v w) + ∑ s, (τ s).entry v w) =
      if v=w then 1 else 0)
    (f : ℕ) (x : Batch (J × V) X f → E) (p : Batch (J × V) X f) :
    ((∑ r, transmit C (ρ r) W f x p) + ∑ s, transmit C (τ s) W f x p) =
      ∑ u, ∑ i, W u p.1.1 i *
        evaluate (C u p.1.2 p.1.2) f (row x (i,p.1.2)) p.2 := by
  rw [sum_transmit,sum_transmit,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  simp only [← add_mul,← map_add,he]
  rw [sum_eq_single_of_mem p.1.2 (mem_univ _)]
  · simp
  · intro v _ hv
    simp [hv]

variable [DecidableEq X]

theorem recovered_drive (P : Spectrum F X M) (C : Input l M → Route X V K)
    (W : Input l M → Matrix J J E) (ρ : R → Rect K V) (τ : S → Rect K V)
    (he : ∀ v w, ((∑ r, (ρ r).entry v w) + ∑ s, (τ s).entry v w) =
      if v=w then 1 else 0)
    (hc : ∀ u w, C u w w = P.op u)
    (f : ℕ) (x : Batch (J × V) X f → E) (p : Batch (J × V) X f) :
    ((∑ r, transmit C (ρ r) W f x p) + ∑ s, transmit C (τ s) W f x p) =
      action P (fun u => copies V (W u)) f x p := by
  rw [cancellation C W ρ τ he]
  simp only [action,drive,copies,blockDiagonal_apply,Fintype.sum_prod_type,ite_mul,zero_mul,
    Fintype.sum_ite_eq,hc]
  rfl

def routeCount (l M L t T a J d : ℕ) :=
  ((L*T).choose a*(2^t)^a)*(M*l*(J*d)) + l*(J*(2*(2^t)^L*(t+1)^L*d))

omit [DecidableEq X] in
theorem transmit_high_cost (B : PowerVec K E c) {L t T a : ℕ}
    {C : Input l M → Route X (Label L t) K}
    (s : ∀ (r : High L t) (x : ZMod l), Shared F (fun j => C (j,x)) (highRect K l T a r) d)
    (W : Input l M → Matrix J J E) :
    Can F B (Fintype.card X) (I:=Batch (J × Label L t) X) (O:=Batch (J × Label L t) X)
      (fun f y p => ∑ r, transmit C (highRect K l T a r) W f y p)
      (l*(Fintype.card J*(2*(2^t)^L*(t+1)^L*d))) := by
  let g := fun r : High L t => transmit C (highRect K l T a r) W
  let h := fun r : High L t => (highRect K l T a r).src.card + (highRect K l T a r).dst.card
  have ht := Can.sum (batchSize (J × Label L t) X) (g:=g)
    (a:=fun r => l*(Fintype.card J*(h r*d))) (fun r => transmit_powers B (s r) W)
  refine ht.mono ?_
  rw [← mul_sum,← mul_sum,← sum_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (endpoints_total K L t l T a)))

theorem pencil_cost (P : Spectrum F X M) (B : PowerVec K E c) {p ν t T a : ℕ}
    (hp : p.Prime) (hchar : (p:K)^(ν+1)=0) (ht : l*T % p^(ν+1+a) = 1)
    {C : Input l M → Route X (Label (l*a) t) K}
    (hc : ∀ u w, C u w w = P.op u)
    (g : ∀ u, Common F (C u) d)
    (s : ∀ (r : High (l*a) t) (x : ZMod l), Shared F (fun j => C (j,x)) (highRect K l T a r) d)
    (W : Input l M → Matrix J J E) :
    Can F B (Fintype.card X) (action P (fun u => copies (Label (l*a) t) (W u)))
      (routeCount l M (l*a) t T a (Fintype.card J) d) := by
  let V := Label (l*a) t
  let low := fun r : Low (l*a) t T a => transmit C (lowRect K r) W
  have h1 := Can.sum_const (batchSize (J × V) X) low
    (fun r => transmit_common B g (lowRect K r) W)
  have hi : Fintype.card (Input l M) = M*l := by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]
  rw [low_card,hi] at h1
  have h2 := transmit_high_cost B s W
  exact (h1.add h2 (batchSize (J × V) X)).congr
    (recovered_drive P C W (lowRect K) (highRect K l T a)
      (identity_rectangles hp hchar F.pos ht) hc)

end BSV2.Appendix
