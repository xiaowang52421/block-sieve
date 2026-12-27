import BSV2.AppendixProductSIMD

/-! A counted SIMD summation and a read with zero-padding on the
coefficient dimension. Padding supplies the packed ring zero. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}

def sumE (b k : ℕ) (count body : Expr) :=
  Expr.fold count (zeroE k) (addE b (k+2) (reg 0) body)

theorem sumE_ok [NeZero b] (hs : Space b L B) (hk : s k=L)
    (hc : Runs m s B t n e) (f : ℕ → V b L)
    (h : ∀ i < n, ∀ a, Rep (∑ j ∈ range i, f j) a →
      Gets m (push (push s i) a) B u (f i) g) :
    Gets m s B (t+12+n*(4+u+mixCost b)) (∑ i ∈ range n, f i) (sumE b k e g) := by
  obtain ⟨a,ha,hz⟩ := zeroE_ok hs hk m
  let P := fun (i a : ℕ) => Rep (∑ j ∈ range i, f j) a
  have hz' : P 0 a := by simpa only [P,range_zero,sum_empty] using hz
  let f' := addE b (k+2) (reg 0) g
  let step := fun i a => f'.eval m (push (push s i) a)
  have next (i : ℕ) (hi : i<n) (a : ℕ) (hP : P i a) :
      ∃ a', Trace.Good B (1+u+mixCost b) a' (step i a) ∧ P (i+1) a' := by
    have ha' : Gets m (push (push s i) a) B 1 (∑ j ∈ range i, f j) (reg 0) :=
      ⟨a,slot_ok m 0 rfl (hP.1.le.trans hs.fits),hP⟩
    obtain ⟨v,hv,hr⟩ := addE_ok hs (k:=k+2) hk ha' (h i hi a hP)
    exact ⟨v,hv,by dsimp only [P];rw [sum_range_succ];exact hr⟩
  obtain ⟨v,hv,hr⟩ := Trace.loop_invariant (step:=step) P (fun _ => 1+u+mixCost b)
    hz' (result_le hc) next
  refine ⟨v,?_,hr⟩
  unfold Runs sumE
  rw [Expr.eval]
  refine (hc.bind (ha.bind hv)).mono ?_
  simp only [sum_const,card_range,smul_eq_mul]
  exact le_of_eq (by ring)

def Stored (m : Mem) (a q c : ℕ) (X : Grid (V b L)) :=
  ∀ i < q, ∀ j < c, Rep (X i j) (m (a+i*c+j))

def Apart (a p d n : ℕ) := a+p≤d ∨ d+n≤a

theorem Apart.symm (h : Apart a p d n) : Apart d n a p := Or.symm h

theorem linear_lt (hi : i<q) (hj : j<c) : i*c+j<q*c := by
  have h := Nat.mul_le_mul_right c hi
  rw [Nat.succ_mul] at h
  omega

theorem Stored.transfer (hx : Stored m a q c X) (hw : Keeps d n m v)
    (h : Apart a (q*c) d n) : Stored v a q c X := by
  intro i hi j hj
  have := linear_lt hi hj
  unfold Apart at h
  rw [hw _ (by omega)]
  exact hx i hi j hj

def fetch (a c i j : Expr) := Expr.load (op .add (op .add a (op .mul i c)) j)
def padded (k : ℕ) (a c i j : Expr) := branch (op .lt j c) (fetch a c i j) (zeroE k)

variable {ea ec ei ej : Expr} {ta tc ti tj : ℕ}
theorem fetch_ok (hs : Space b L B) (hx : Stored m a q c X) (ha : a+q*c≤B)
    (h₁ : Runs m s B ta a ea) (h₂ : Runs m s B tc c ec)
    (h₃ : Runs m s B ti i ei) (h₄ : Runs m s B tj j ej) (hi : i<q) (hj : j<c) :
    Gets m s B (ta+tc+ti+tj+4) (X i j) (fetch ea ec ei ej) := by
  have := linear_lt hi hj
  have h := hx i hi j hj
  have h₅ := mul_ok h₃ h₂ (by omega)
  have h₆ := add_ok (add_ok h₁ h₅ (by omega)) h₄ (by omega)
  exact ⟨_,(load_ok h₆ (h.1.le.trans hs.fits)).mono (by omega),h⟩

theorem padded_ok [NeZero b] (hs : Space b L B) (hk : s k=L) (hx : Stored m a q c X)
    (ha : a+q*c≤B) (h₁ : Runs m s B ta a ea) (h₂ : Runs m s B tc c ec)
    (h₃ : Runs m s B ti i ei) (h₄ : Runs m s B tj j ej) (hi : i<q) :
    Gets m s B (ta+2*tc+ti+2*tj+14) (pad c (X i) j) (padded k ea ec ei ej) := by
  have h := lt_ok h₄ h₂ ((NeZero.pos b).trans_le hs.base)
  unfold pad
  split
  next hj =>
    rw [ite_eq_left hj] at h
    exact (Gets.yes h one_ne_zero (fetch_ok hs hx ha h₁ h₂ h₃ h₄ hi hj) _).mono (by omega)
  next hj =>
    rw [ite_eq_right hj] at h
    exact (Gets.no h _ (zeroE_ok hs hk m)).mono (by omega)


end BSV2.Appendix.Product.Machine
