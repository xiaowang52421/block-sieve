import BSV2.AppendixRepairCost

/-! Helpers for composing finitely many row-wise tensor maps. -/
namespace BSV2.Appendix
open Matrix Finset
variable {K E X A D V : Type} [CommRing K] [CommRing E] [Algebra K E]
  {l v c m : ℕ} [NeZero l] {F : Phase K l} {B : PowerVec K E c}
  {I O : ℕ → Type}

abbrev Cells (X : Type) (f : ℕ) := Columns f X

def evaluate [Fintype X] (A : Matrix X X K) :
    Family (Cells X) (Cells X) E :=
  fun f => (Spectrum.extend (algebraMap K E) A f).mulVec

theorem evaluate_mul [Fintype X] (A D : Matrix X X K) (f : ℕ) (x : Cells X f → E) :
    evaluate (A*D) f x = evaluate A f (evaluate D f x) := by
  rw [evaluate,evaluate,evaluate,Spectrum.extend_mul,mulVec_mulVec]

theorem evaluate_sum [Fintype X] (A : Matrix X X K) (f : ℕ)
    (s : Finset V) (g : V → Cells X f → E) :
    evaluate A f (∑ i ∈ s, g i) = ∑ i ∈ s, evaluate A f (g i) :=
  Matrix.mulVec_sum _ _ _

theorem evaluate_scale [Fintype X] (A : Matrix X X K) (f : ℕ)
    (u : E) (x : Cells X f → E) :
    evaluate A f (u • x) = u • evaluate A f x := Matrix.mulVec_smul _ _ _

namespace Can

theorem eval [Fintype X] {A : Matrix X X K}
    (B : PowerVec K E c) (h : Fast F v m A) :
    Can F B v (evaluate A) m := h.can B

theorem stack_const [Fintype A] (g : A → Family I O E)
    (h : ∀ i, Can F B v (g i) m) :
    Can F B v (O:=fun f => A × O f)
      (fun f x p => g p.1 f x p.2) (Fintype.card A*m) := by
  simpa only [sum_const,card_univ,smul_eq_mul] using
    stack (g:=g) (a:=fun _ => m) h

theorem stack_free [Fintype A] (g : A → Family I O E)
    (h : ∀ i, Can F B v (g i) 0) :
    Can F B v (O:=fun f => A × O f)
      (fun f x p => g p.1 f x p.2) 0 := by
  simpa only [mul_zero] using stack_const g h

theorem sum_const [Fintype A] [∀ f, Fintype (O f)] (ho : LinearSize v O)
    (g : A → Family I O E) (h : ∀ i, Can F B v (g i) m) :
    Can F B v (fun f x y => ∑ i, g i f x y) (Fintype.card A*m) := by
  simpa only [Finset.sum_const,card_univ,smul_eq_mul] using
    Can.sum (g:=g) (a:=fun _ => m) ho h

theorem sum_free [Fintype A] [∀ f, Fintype (O f)] (ho : LinearSize v O)
    (g : A → Family I O E) (h : ∀ i, Can F B v (g i) 0) :
    Can F B v (fun f x y => ∑ i, g i f x y) 0 := by
  simpa only [mul_zero] using sum_const ho g h

theorem lincomb [Fintype A] [∀ f, Fintype (O f)] (ho : LinearSize v O)
    (g : A → Family I O E) (z : A → E) (h : ∀ i, Can F B v (g i) 0) :
    Can F B v (fun f x => ∑ i, z i • g i f x) 0 := by
  have ht := sum_free ho (I:=I)
    (fun i f x y => z i*g i f x y) (fun i => (h i).scale ho (fun _ _ => z i))
  exact ht.congr fun f x y => by simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

end Can

variable [Fintype X] [Fintype A] [Fintype V] [DecidableEq V]

def endpointWork (S : Finset V) (d : ℕ) (v : V) := if v ∈ S then d else 0

theorem endpointWork_sum (S : Finset V) (d : ℕ) :
    (∑ v, endpointWork S d v) = S.card*d := by
  unfold endpointWork
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,Finset.sum_const,smul_eq_mul]

def endpoint (U : V → Matrix X X K) :
    Family (Batch (A × V) X) (Batch (A × V) X) E :=
  fun f x p => evaluate (U p.1.2) f (row x p.1) p.2

theorem can_endpoint (B : PowerVec K E c) (A : Type) [Fintype A]
    (S : Finset V) (U : V → Matrix X X K) (d : ℕ)
    (h : ∀ w, Fast F (Fintype.card X) (endpointWork S d w) (U w)) :
    Can F B (Fintype.card X) (endpoint (A:=A) U) (Fintype.card A*(S.card*d)) := by
  let g : A × V → Family (Batch (A × V) X) (Cells X) E :=
    fun j f x => evaluate (U j.2) f (row x j)
  have hx : ∀ j, Can F B (Fintype.card X) (g j) (endpointWork S d j.2) :=
    fun j => (Can.eval B (h j.2)).input (fun _ i => (j,i))
  have ht := Can.stack (g:=g) (a:=fun j => endpointWork S d j.2) hx
  rw [Fintype.sum_prod_type] at ht
  simp only [endpointWork_sum,Finset.sum_const,card_univ,smul_eq_mul] at ht
  exact ht

end BSV2.Appendix
