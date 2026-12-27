import BSV2.AppendixBatch

/-!
A full pencil term across the label set. A low rectangle aggregates all
its source rows before calling a single common kernel, then distributes
the result. This preserves the count per rectangle rather than per pair.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {K E X V J A : Type} [CommRing K] [CommRing E] [Algebra K E]
  {l c d : ℕ} [NeZero l] {F : Phase K l} [Fintype X]

abbrev Route (X V K : Type) := V → V → Matrix X X K

structure Common (F : Phase K l) (C : Route X V K) (d : ℕ) where
  src : V → Matrix X X K
  dst : V → Matrix X X K
  common : Matrix X X K
  src_cost : ∀ v, Fast F (Fintype.card X) 0 (src v)
  dst_cost : ∀ w, Fast F (Fintype.card X) 0 (dst w)
  common_cost : Fast F (Fintype.card X) d common
  eq : ∀ v w, C v w = dst w * (common * src v)

variable [DecidableEq V]

def left (r : Rect K V) (v : V) : K := if v ∈ r.src then 1 else 0
def right (r : Rect K V) (v : V) : K := if v ∈ r.dst then r.weight else 0

theorem factor_entry (r : Rect K V) (v w : V) : r.entry v w = right r w * left r v := by
  unfold Rect.entry left right
  split_ifs <;> simp_all

variable [Fintype V]

def channel (C : Route X V K) (r : Rect K V) (M : Matrix J J E) (i : J) :
    Family (Batch (J × V) X) (Batch (J × V) X) E :=
  fun f x p => ∑ v, (algebraMap K E (r.entry v p.1.2)*M p.1.1 i) *
    evaluate (C v p.1.2) f (row x (i,v)) p.2

def pool (U : V → Matrix X X K) (r : Rect K V) (i : J) :
    Family (Batch (J × V) X) (Cells X) E :=
  fun f x => ∑ v, algebraMap K E (left r v) • evaluate (U v) f (row x (i,v))

def distribute (U : V → Matrix X X K) (r : Rect K V) (M : Matrix J J E) (i : J) :
    Family (Cells X) (Batch (J × V) X) E :=
  fun f x p => (algebraMap K E (right r p.1.2)*M p.1.1 i) * evaluate (U p.1.2) f x p.2

theorem common_eq {C : Route X V K} (s : Common F C d)
    (r : Rect K V) (M : Matrix J J E) (i : J)
    (f : ℕ) (x : Batch (J × V) X f → E) (p : Batch (J × V) X f) :
    distribute s.dst r M i f (evaluate s.common f (pool s.src r i f x)) p =
      channel C r M i f x p := by
  simp only [distribute,pool,channel,s.eq,evaluate_mul,evaluate_sum,evaluate_scale,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,factor_entry,map_mul]
  exact sum_congr rfl fun v _ => by ring

variable [Fintype J]

omit [Fintype J] in
theorem pool_free (B : PowerVec K E c) (r : Rect K V)
    (U : V → Matrix X X K) (h : ∀ v, Fast F (Fintype.card X) 0 (U v)) (i : J) :
    Can F B (Fintype.card X) (pool U r i) 0 := by
  let g : V → Family (Batch (J × V) X) (Cells X) E :=
    fun v f x => evaluate (U v) f (row x (i,v))
  exact Can.lincomb (columnSize X) g (fun v => algebraMap K E (left r v))
    (fun v => (Can.eval B (h v)).input (fun _ a => ((i,v),a)))

theorem distribute_free (B : PowerVec K E c) (r : Rect K V)
    (U : V → Matrix X X K) (h : ∀ w, Fast F (Fintype.card X) 0 (U w))
    (M : Matrix J J E) (i : J) :
    Can F B (Fintype.card X) (distribute U r M i) 0 := by
  let g : J × V → Family (Cells X) (Cells X) E := fun j => evaluate (U j.2)
  have ht : ∀ j, Can F B (Fintype.card X) (g j) 0 := fun j => Can.eval B (h j.2)
  exact (Can.stack_free g ht).scale (batchSize (J × V) X)
    (fun _ p => algebraMap K E (right r p.1.2)*M p.1.1 i)

theorem common_cost (B : PowerVec K E c) {C : Route X V K} (s : Common F C d)
    (r : Rect K V) (M : Matrix J J E) (i : J) :
    Can F B (Fintype.card X) (channel C r M i) d := by
  have h1 := pool_free B r s.src s.src_cost i
  have h2 := (h1.seq (Can.eval B s.common_cost)).seq
    (distribute_free B r s.dst s.dst_cost M i)
  rw [zero_add] at h2
  exact h2.congr (common_eq s r M i)

variable [Fintype A]

def transmit (C : A → Route X V K) (r : Rect K V) (M : A → Matrix J J E) :
    Family (Batch (J × V) X) (Batch (J × V) X) E :=
  fun f x p => ∑ a, ∑ i, channel (C a) r (M a) i f x p

theorem transmit_common (B : PowerVec K E c) {C : A → Route X V K}
    (s : ∀ a, Common F (C a) d) (r : Rect K V) (M : A → Matrix J J E) :
    Can F B (Fintype.card X) (transmit C r M) (Fintype.card A*(Fintype.card J*d)) := by
  unfold transmit
  refine Can.sum_const (batchSize (J × V) X)
    (fun a f x p => ∑ i, channel (C a) r (M a) i f x p) ?_
  exact fun a => Can.sum_const (batchSize (J × V) X)
    (channel (C a) r (M a)) (fun i => common_cost B (s a) r (M a) i)

end BSV2.Appendix
