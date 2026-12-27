import BSV2.Gauss

/-! An additive update by an odd-length Fourier matrix factors through
a smooth-length circulant. Only the requested output submatrix is used. -/
namespace BSV2.Phase
open Matrix Finset
variable {E : Type} [CommRing E] {n m : ℕ}
variable (F : Phase E n) (A : Phase E m)

def kernel (m : ℕ) (j : Fin m) := F.chirp j.val

def circular (x : Fin m → E) :=
  A.backwardMatrix * (diagonal (A.forwardMatrix.mulVec x) * A.forwardMatrix)

theorem circle_entry (x : Fin m → E) (a b d : Fin m) (hd : d.val+b.val=a.val) :
    A.circular x a b = x d := by
  rw [circular,Matrix.mul_apply]
  simp only [Matrix.diagonal_mul,forwardMatrix,backwardMatrix,Matrix.of_apply,Matrix.mulVec,dotProduct]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  exact Eq.trans (sum_congr rfl (fun j _ => by
    have eq : (m-a.val+(j.val+b.val))%m = 0 ↔ d=j := by
      have hm : 0 < m := A.pos
      have hi : j.val < m := j.isLt
      have hb : b.val ≤ a.val := by omega
      rw [show m-a.val+(j.val+b.val) = m-d.val+j.val by omega,Fin.ext_iff]
      by_cases h : d.val ≤ j.val
      · rw [show m-d.val+j.val=m+(j.val-d.val) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    have ht : A.inv * (∑ k : Fin m, A.χ k.val (m-a.val+(j.val+b.val))) =
        if d=j then 1 else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => A.χ k _),A.χ_sum]
      simp only [eq,mul_ite,A.scale,mul_zero]
    have hv := congrArg (fun y => y*x j) ht
    simp only [mul_sum,sum_mul,ite_mul,one_mul,zero_mul] at hv
    refine Eq.trans ?_ hv
    apply sum_congr rfl
    intro k _
    rw [A.χ_add, A.χ_add k.val j.val]
    change A.inv * A.χ k.val (m-a.val) * (A.χ k.val j.val * x j * A.χ k.val b.val) = _
    ac_rfl)) (sum_ite_eq_of_mem _ _ x (mem_univ d))

def leftPort (h : 2*n ≤ m) (i : Fin n) : Fin m := ⟨n-1+i.val,by omega⟩
def rightPort (h : 2*n ≤ m) (j : Fin n) : Fin m := ⟨n-1-j.val,by omega⟩

theorem left_inj (h : 2*n ≤ m) : Function.Injective (leftPort h) := by
  intro i j he
  rw [Fin.ext_iff] at he ⊢
  unfold leftPort at he
  dsimp only at he;omega

theorem right_inj (h : 2*n ≤ m) : Function.Injective (rightPort h) := by
  intro i j he
  rw [Fin.ext_iff] at he ⊢
  unfold rightPort at he
  dsimp only at he;omega

theorem chirp_submatrix (ho : n%2=1) (h : 2*n ≤ m) (i j : Fin n) :
    F.undo i.val * A.circular (F.kernel m) (leftPort h i) (rightPort h j) * F.undo j.val =
      F.forwardMatrix i j := by
  let d : Fin m := ⟨i.val+j.val,by omega⟩
  have he : d.val + (rightPort h j).val = (leftPort h i).val := by
    simp only [d,rightPort,leftPort];omega
  rw [A.circle_entry _ _ _ d he]
  change F.undo i.val * F.chirp (i.val+j.val) * F.undo j.val = F.χ i.val j.val
  rw [F.square_odd ho]
  calc
    _ = (F.chirp i.val * F.undo i.val)*(F.chirp j.val * F.undo j.val) * F.χ i.val j.val :=
      by ac_rfl
    _ = _ := by rw [F.chirp_cancel,F.chirp_cancel,one_mul,one_mul]

theorem mirror_invol : Function.Involutive F.mirror := by
  intro x
  apply Fin.ext
  show (n-(n-x.val)%n)%n = x.val
  by_cases h : x.val=0
  · simp [h]
  · rw [Nat.mod_eq_of_lt (show n-x.val < n by omega),
      show n-(n-x.val) = x.val by omega, Nat.mod_eq_of_lt x.isLt]

theorem inverse_entry (i j : Fin n) :
    F.backwardMatrix i j = F.inv * F.forwardMatrix (F.mirror i) j := by
  change F.inv * F.χ j.val (n-i.val) = F.inv * F.χ ((n-i.val)%n) j.val
  rw [F.χ_swap _ j.val,F.χ_mod]

end BSV2.Phase

