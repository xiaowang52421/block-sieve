import BSV2.AppendixChannel

/-!
For an orthogonal rectangle, all specified axes use the same two endpoint
transforms. The central transmissions and row mixing are done after the
source calls and before the target calls.
-/
namespace BSV2.Appendix
open Matrix Finset
variable {K E X V J A : Type} [CommRing K] [CommRing E] [Algebra K E]
  {l c d M : ℕ} [NeZero l] {F : Phase K l} [Fintype X] [DecidableEq V]

structure Shared (F : Phase K l) (C : A → Route X V K) (r : Rect K V) (d : ℕ) where
  src : V → Matrix X X K
  dst : V → Matrix X X K
  middle : A → Route X V K
  src_cost : ∀ v, Fast F (Fintype.card X) (endpointWork r.src d v) (src v)
  dst_cost : ∀ w, Fast F (Fintype.card X) (endpointWork r.dst d w) (dst w)
  link_cost : ∀ a v w, Fast F (Fintype.card X) 0 (middle a v w)
  eq : ∀ a v w, v ∈ r.src → w ∈ r.dst → C a v w = dst w * (middle a v w * src v)

omit [DecidableEq V] in
theorem row_endpoint (U : V → Matrix X X K) (f : ℕ) (x : Batch (J × V) X f → E)
    (j : J × V) :
    row (endpoint U f x) j = evaluate (U j.2) f (row x j) := rfl

variable [Fintype V] [Fintype A] [Fintype J]

theorem row_transmit (C : A → Route X V K) (r : Rect K V) (W : A → Matrix J J E)
    (f : ℕ) (x : Batch (J × V) X f → E) (j : J × V) :
    row (transmit C r W f x) j =
      ∑ a, ∑ i, ∑ v, (algebraMap K E (r.entry v j.2)*W a j.1 i) •
        evaluate (C a v j.2) f (row x (i,v)) := by
  funext z
  simp only [row,transmit,channel,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem shared_eq {C : A → Route X V K} {r : Rect K V} (s : Shared F C r d)
    (W : A → Matrix J J E) (f : ℕ) (x : Batch (J × V) X f → E)
    (p : Batch (J × V) X f) :
    endpoint s.dst f (transmit s.middle r W f (endpoint s.src f x)) p =
      transmit C r W f x p := by
  change evaluate (s.dst p.1.2) f (row (transmit s.middle r W f (endpoint s.src f x)) p.1) p.2 =
    row (transmit C r W f x) p.1 p.2
  rw [row_transmit,row_transmit]
  simp only [evaluate_sum,evaluate_scale,row_endpoint,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
  by_cases h : v ∈ r.src ∧ p.1.2 ∈ r.dst
  · rw [s.eq a _ _ h.1 h.2,evaluate_mul,evaluate_mul]
  · simp [Rect.entry,h]

theorem channel_free (B : PowerVec K E c) {C : Route X V K}
    (hc : ∀ v w, Fast F (Fintype.card X) 0 (C v w))
    (r : Rect K V) (W : Matrix J J E) (i : J) :
    Can F B (Fintype.card X) (channel C r W i) 0 := by
  let g : J × V → V → Family (Batch (J × V) X) (Cells X) E :=
    fun j v f x => evaluate (C v j.2) f (row x (i,v))
  let z := fun (j : J × V) v => algebraMap K E (r.entry v j.2) * W j.1 i
  have hg : ∀ j v, Can F B (Fintype.card X) (g j v) 0 :=
    fun j v => (Can.eval B (hc v j.2)).input (fun _ a => ((i,v),a))
  have ht := Can.stack_free (I:=Batch (J × V) X) (O:=Cells X)
    (fun j f x => ∑ v, z j v • g j v f x)
    (fun j => Can.lincomb (columnSize X) (g j) (z j) (hg j))
  exact ht.congr fun f x p => by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,z,g,channel]

theorem transmit_free (B : PowerVec K E c) {C : A → Route X V K}
    (hc : ∀ a v w, Fast F (Fintype.card X) 0 (C a v w))
    (r : Rect K V) (W : A → Matrix J J E) :
    Can F B (Fintype.card X) (transmit C r W) 0 := by
  refine Can.sum_free (batchSize (J × V) X)
    (fun a f x p => ∑ i, channel (C a) r (W a) i f x p) ?_
  exact fun a => Can.sum_free (batchSize (J × V) X)
    (channel (C a) r (W a)) (fun i => channel_free B (hc a) r (W a) i)

theorem transmit_shared (B : PowerVec K E c) {C : A → Route X V K} {r : Rect K V}
    (s : Shared F C r d) (W : A → Matrix J J E) :
    Can F B (Fintype.card X) (transmit C r W)
      (Fintype.card J*((r.src.card+r.dst.card)*d)) := by
  have h1 := can_endpoint B J r.src s.src d s.src_cost
  have h2 := transmit_free B s.link_cost r W
  have h3 := can_endpoint B J r.dst s.dst d s.dst_cost
  exact (((h1.seq h2).seq h3).congr (shared_eq s W)).mono (by ring_nf; exact le_rfl)

theorem transmit_powers (B : PowerVec K E c) {C : Input l M → Route X V K}
    {r : Rect K V}
    (s : ∀ a : ZMod l, Shared F (fun j => C (j,a)) r d) (W : Input l M → Matrix J J E) :
    Can F B (Fintype.card X) (transmit C r W)
      (l*(Fintype.card J*((r.src.card+r.dst.card)*d))) := by
  let g := fun a : ZMod l => transmit (fun j => C (j,a)) r (fun j => W (j,a))
  have h := Can.sum_const (batchSize (J × V) X) g
    (fun a => transmit_shared B (s a) (fun j => W (j,a)))
  rw [ZMod.card] at h
  exact h.congr fun _ _ _ => by
    simp only [g,transmit,Fintype.sum_prod_type]
    rw [sum_comm]

end BSV2.Appendix
