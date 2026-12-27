import BSV2.BoundaryEnumeration

/-!
The direct routine for exceptional integers. One actual divisor list is
formed and reused for all pairs and triples. Scanning all candidate pairs
is allowed, including the pairs whose product does not divide v.
-/
namespace BSV2.Boundary
open Finset
variable {n m W H ell v : ℕ}

def pairList (v : ℕ) : List (ℕ × ℕ) :=
  (tailList v 0).map fun i => (i,v/i)

def candidates (v : ℕ) : List (ℕ × ℕ) := (tailList v 0) ×ˢ (tailList v 0)

def selected (v : ℕ) : List (ℕ × ℕ) :=
  (candidates v).filter fun ij => decide (ij.1*ij.2 ∣ v)

def tripleList (v : ℕ) : List (ℕ × ℕ × ℕ) :=
  (selected v).map fun ij => (ij.1,ij.2,v/(ij.1*ij.2))

theorem pairList_exact (hv : 0 < v) :
    (pairList v).Nodup ∧ (pairList v).toFinset = v.divisorsAntidiagonal := by
  constructor
  · exact (tailList_nodup ..).map (fun _ _ h => (Prod.mk.inj h).1)
  · ext z
    obtain ⟨i,j⟩ := z
    rw [List.mem_toFinset,pairList,List.mem_map,Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rw [← List.mem_toFinset,tailList_full hv] at hx
      exact ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hx),hv.ne'⟩
    · rintro ⟨h,_⟩
      change i*j=v at h
      have hd : i ∣ v := ⟨j,h.symm⟩
      refine ⟨i,?_,Prod.ext rfl (Nat.div_eq_of_eq_mul_right
        (Nat.pos_of_dvd_of_pos hd hv) h.symm)⟩
      rw [← List.mem_toFinset,tailList_full hv]
      exact Nat.mem_divisors.mpr ⟨hd,hv.ne'⟩

theorem candidates_toFinset (hv : 0 < v) :
    (candidates v).toFinset = v.divisors ×ˢ v.divisors := by
  ext ⟨i,j⟩
  rw [List.mem_toFinset,candidates,List.mem_product,mem_product,← tailList_full hv]
  simp only [List.mem_toFinset]

theorem selected_toFinset (hv : 0 < v) :
    (selected v).toFinset = (v.divisors ×ˢ v.divisors).filter fun ij => ij.1*ij.2 ∣ v := by
  ext z
  simp only [selected, List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_filter,
    ← candidates_toFinset hv]

theorem tripleList_exact (hv : 0 < v) :
    (tripleList v).Nodup ∧ (tripleList v).toFinset = triples v := by
  constructor
  · have h : (candidates v).Nodup := (tailList_nodup ..).product (tailList_nodup ..)
    apply (h.filter _).map
    rintro ⟨i,j⟩ ⟨x,y⟩ he
    exact Prod.ext (Prod.mk.inj he).1 (Prod.mk.inj (Prod.mk.inj he).2).1
  · ext z
    simp only [triples,tripleList,List.mem_toFinset,List.mem_map,mem_image,← selected_toFinset hv]

/-- Headers and array visits, counting both construction and consumption. -/
def directLoopsAt (v : ℕ) : ℕ :=
  enumSteps (v.factorization ·) (tailPrimes v 0) + (tailList v 0).length +
    (pairList v).length + 2*(candidates v).length + (selected v).length + (tripleList v).length

def directLoops (n m W H ell : ℕ) : ℕ :=
  ∑ v ∈ exceptions n m W H ell, directLoopsAt v

theorem directLoopsAt_le (hv : 0 < v) : directLoopsAt v ≤ 10 * tau v^2 := by
  have he := fullSteps_le hv
  have h1 : tau v ≤ tau v^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (tau_pos hv)
  have h2 : (selected v).length ≤ (candidates v).length := List.length_filter_le _ _
  have h3 : (candidates v).length = tau v^2 := by
    rw [candidates,List.length_product,full_length hv,sq]
  rw [directLoopsAt,pairList,tripleList,List.length_map,List.length_map,full_length hv]
  omega

theorem directLoops_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) (hw : m ≤ W) :
    H^2 * directLoops n m W H ell ≤ 990 * W := by
  calc
    _ ≤ H^2 * (∑ v ∈ exceptions n m W H ell, 10*tau v^2) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun _ hx => directLoopsAt_le (v_pos (mem_sdiff.mp hx).1))
    _ = 10 * (H^2 * ∑ v ∈ exceptions n m W H ell, tau v^2) := by rw [← mul_sum,mul_left_comm]
    _ ≤ 10 * (99*W) :=
      Nat.mul_le_mul_left _ (exceptions_cost_le hm hH hell hw (big_height hell he))
    _ = _ := by ring

end BSV2.Boundary
