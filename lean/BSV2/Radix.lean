import BSV2.Fold

/-! Exact λ-ary Fourier circuits in a power-basis representation. -/
namespace BSV2
open Finset
variable {E R : Type} [CommRing E] [CommRing R] [Algebra R E]
variable {n l k c q N : ℕ}

def dft (n : ℕ) (z : E) (x : Fin n → E) (i : Fin n) := ∑ j, z^(i.val*j.val)*x j

def remIndex (hn : 0 < n) (i : Fin N) : Fin n := ⟨i.val % n, Nat.mod_lt _ hn⟩

theorem dft_product (hn : 0 < n) (z : E) (hz : z^(n*l) = 1)
    (x : Fin (n*l) → E) (i : Fin (n*l)) :
    dft (n*l) z x i =
      ∑ a : Fin l, z^(i.val*a.val) *
        dft n (z^l) (fun j => x (finProdFinEquiv (j,a))) (remIndex hn i) := by
  unfold dft
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h : (z^l)^n = 1 := by rw [← pow_mul, Nat.mul_comm]; exact hz
  have he : (z^l)^((remIndex hn i).val*j.val) = (z^l)^(i.val*j.val) := by
    rw [pow_mul,pow_mul,Short.power_mod h i.val]
    rfl
  rw [he, ← mul_assoc, ← pow_mul, ← pow_add]
  have eq : i.val * (finProdFinEquiv (j,a)).val = i.val*a.val + l*(i.val*j.val) := by
    change i.val*(a.val+l*j.val) = _
    ring
  rw [eq]

theorem dft_single (z : E) (x : Fin 1 → E) (i : Fin 1) : dft 1 z x i = x i := by
  have hi : i = 0 := Subsingleton.elim _ _
  simp [dft,hi]

namespace PowerVec
variable (B : PowerVec R E c)

theorem dft_radix (hl : l=2 ∨ l=3) (hs : B.Sparse) (k q : ℕ) (hn : N = l^k)
    (hp : (B.T^q)^N = 1) : B.cheap (dft N (B.T^q)) (24*N*c*k) := by
  induction k generalizing N q with
  | zero =>
    rw [pow_zero] at hn
    subst N
    simp only [Nat.mul_zero]
    have he : dft 1 (B.T^q) = fun x i => x i := funext fun _ => funext (dft_single _ _)
    rw [he]
    exact B.cheap_copy id
  | succ k ih =>
    rw [pow_succ] at hn
    subst N
    let m := l^k
    have hm : 0 < m := Nat.pow_pos (by omega)
    have ht : (B.T^(q*l))^m = 1 := by
      rw [pow_mul,← pow_mul,Nat.mul_comm l m]
      exact hp
    have h := ih (q*l) (N:=m) rfl ht
    let input (a : Fin l) (j : Fin m) := finProdFinEquiv (j,a)
    let each (a : Fin l) (x : Fin (m*l) → E) (i : Fin (m*l)) :=
      (B.T^q)^(i.val*a.val) * dft m ((B.T^q)^l) (x ∘ input a) (remIndex hm i)
    have hf (a : Fin l) : B.cheap (each a) (24*m*c*k + 7*Fintype.card (Fin (m*l))*c) := by
      have h₁ := B.cheap_post (B.cheap_pre h (input a)) (remIndex (N:=m*l) hm)
      have h₂ := B.cheap_diagonal hs (fun i : Fin (m*l) => q*(i.val*a.val))
      apply Feasible.congr (B.cheap_seq h₁ h₂)
      intro x i
      simp only [lift,pack,each,← pow_mul]
    have hall := B.cheap_sum (f:=each) (a:=fun _ => 24*m*c*k + 7*Fintype.card (Fin (m*l))*c) hf
    have he : (fun x i => ∑ a, each a x i) = dft (m*l) (B.T^q) :=
      funext fun x => funext fun i => (dft_product hm (B.T^q) hp x i).symm
    rw [he] at hall
    apply Feasible.mono hall
    simp only [sum_const,card_univ,smul_eq_mul,Fintype.card_fin]
    change l*(24*m*c*k + 7*(m*l)*c + m*l*c) ≤ 24*(m*l)*c*(k+1)
    nlinarith only [Nat.mul_le_mul_right (8*(m*l)*c) (show l ≤ 3 by omega)]

theorem dft_forward (hl : l=2 ∨ l=3) (hs : B.Sparse) (hn : N = l^k)
    (hp : B.T^N = 1) : B.cheap (dft N B.T) (24*N*c*k) := by
  simpa only [pow_one] using B.dft_radix hl hs k 1 hn (by rw [pow_one,hp])

end PowerVec

namespace Phase
variable (F : Phase E N)

def idft (x : Fin N → E) (i : Fin N) := F.inv * ∑ k : Fin N, F.rev k i * x k

def mirror (i : Fin N) : Fin N := ⟨(N-i.val)%N,Nat.mod_lt _ F.pos⟩

theorem inverse_dft (x : Fin N → E) (i : Fin N) :
    F.idft x i = F.inv * dft N F.root x (F.mirror i) := by
  unfold idft dft
  congr 1
  apply sum_congr rfl
  intro j _
  change F.root^(j.val*(N-i.val)) * _ = F.root^(((N-i.val)%N)*j.val) * _
  rw [Nat.mul_comm j.val, pow_mul,pow_mul,← Short.power_mod F.periodic]

theorem idft_cost (B : PowerVec R E c) (hl : l=2 ∨ l=3) (hs : B.Sparse) (hn : N = l^k)
    (hz : F.root = B.T) (u : R) (hu : F.inv = algebraMap R E u) :
    B.cheap F.idft (24*N*c*k+N*c) := by
  have h : B.cheap (dft N F.root) (24*N*c*k) := by
    rw [hz]
    exact B.dft_forward hl hs hn (by rw [← hz]; exact F.periodic)
  have h1 := B.cheap_post h F.mirror
  have h2 := B.cheap_scalar (fun _ : Fin N => u)
  rw [Fintype.card_fin] at h2
  have he := B.cheap_seq h1 h2
  have hx : (fun (x : Fin N → E) (i : Fin N) => algebraMap R E u * dft N F.root x (F.mirror i)) =
      F.idft := by
    funext x i
    rw [F.inverse_dft,hu]
  rwa [hx] at he

theorem orth_fin (i j : Fin N) :
    F.inv * (∑ k : Fin N, F.rev k i * F.χ k j) = if i=j then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => F.rev k i * F.χ k j),F.orthogonal i.isLt j.isLt]
  by_cases h : i=j
  · subst j; simp [F.scale]
  · have hh : i.val ≠ j.val := fun h' => h (Fin.ext h')
    simp [h,hh]

theorem idft_dft (x : Fin N → E) : F.idft (dft N F.root x) = x := by
  funext i
  unfold idft dft
  simp only [mul_sum]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl ?_) (sum_ite_eq_of_mem _ _ x (mem_univ i))
  intro j _
  have h := congrArg (· * x j) (F.orth_fin i j)
  simpa only [χ,ite_mul,one_mul,zero_mul,mul_sum,sum_mul,mul_assoc] using h

end Phase
end BSV2

