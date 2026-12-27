import BSV2.DirectLoop

/-! The exception cutoffs are tested by the program, including a scan
of the actual exponent column. No classification table is assumed. -/
namespace BSV2.RAM
open Expr

def Expr.fixedPower (e : Expr) : ℕ → Expr
  | 0 => lit 1
  | k+1 => op .mul (fixedPower e k) e

theorem Expr.fixedPower_ok {m s : Mem} {x B k : ℕ} {e : Expr}
    (h : Runs m s B 1 x e) (hp : 0<x) (hk : x^k ≤ B) :
    Runs m s B (2*k+1) (x^k) (fixedPower e k) := by
  induction k with
  | zero => rw [fixedPower,pow_zero] at *; exact lit_ok m s hk
  | succ k ih =>
    have H := ih ((Nat.pow_le_pow_right hp (Nat.le_succ _)).trans hk)
    rw [pow_succ] at hk ⊢
    exact (mul_ok H h hk).mono (by omega)

namespace Packets
open BSV2.Bundle Finset
variable {n b v D B a r w x y W i : ℕ} {m s : Mem} {F G : ℕ → ZMod b} {mode : Bool}

def pass (n v i : ℕ) :=
  if ∀ j ∈ range i, exponent v (j+1) ≤ 80*ell n then 1 else 0

theorem pass_step (n v i : ℕ) :
    pass n v (i+1) = if 80*ell n < exponent v (i+1) then 0 else pass n v i := by
  simp only [pass,range_add_one,forall_mem_insert]
  split_ifs <;> simp_all; omega

theorem pass_full (n v : ℕ) :
    pass n v (degree v) =
      if ∀ p ∈ v.primeFactors, v.factorization p ≤ 80*ell n then 1 else 0 := by
  have he : (∀ j ∈ range (degree v), exponent v (j+1) ≤ 80*ell n) ↔
      ∀ p ∈ v.primeFactors, v.factorization p ≤ 80*ell n := by
    refine ⟨fun h p hp => ?_,fun h j hj => h _ (prime_next (mem_range.mp hj)).1⟩
    have ht := rank_strict hp (Nat.prime_of_mem_primeFactors hp).pos
    rw [Factors.rank_zero] at ht
    have hl : Factors.rank v p ≤ degree v := Factors.rank_le ..
    have hh := h (Factors.rank v p-1) (mem_range.mpr (by omega))
    rwa [exponent,Nat.sub_add_cancel ht,prime_at (mem_insert_of_mem hp)] at hh
  simp only [pass,he]

def powerStep := branch (op .lt (op .mul (lit 80) (reg 2)) (Prefix.fieldE 3 next)) (lit 0) (reg 0)
def powerScan := fold (load (reg 1)) (lit 1) powerStep

theorem powerScan_ok (l : Large n b) (hp : Page n v D B m) (h₀ : s 0=ell n) (h₁ : s 1=D) :
    Runs m s B (5+degree v*21) (pass n v (degree v)) powerScan := by
  have hc := Boundary.cap_domain (H:=H n) (ell:=ell n) rfl (by have := l.size; omega)
  have hh := (height_le (Nat.sqrt_pos.mp l.sqrt_pos)).trans (Nat.sqrt_le_self n)
  have hu : 80*ell n ≤ H n := by
    have he := l.size
    exact (show _ ≤ ell n^2 by nlinarith).trans
      ((Nat.pow_le_pow_right (by omega) (by decide : 2≤6)).trans hc)
  have hb := hp.small
  have he := l.size
  have step (i : ℕ) (hi : i<degree v) :
      Runs m (push (push s i) (pass n v i)) B 18 (pass n v (i+1)) powerStep := by
    let f := push (push s i) (pass n v i)
    have h := hp.depth
    have I := slot_ok m 1 (s:=f) (x:=i) rfl (by omega : i≤B)
    have E := slot_ok m 2 (s:=f) h₀ (by omega : ell n≤B)
    have P := hp.power h₁ (add_ok I (lit_ok _ _ (by omega : 1≤B)) (by omega)) hi
    have T := lt_ok (mul_ok (lit_ok _ _ (by omega : 80≤B)) E (by omega)) P (by omega)
    rw [pass_step]
    split
    · next h' =>
      rw [ite_eq_left h'] at T
      exact yes_ok T one_ne_zero (lit_ok _ _ (Nat.zero_le _)) _
    · next h' =>
      rw [ite_eq_right h'] at T
      exact no_ok T _ (slot_ok _ 0 (x:=pass n v i) rfl (by unfold pass; split <;> omega))
  exact (fold_ok (hp.length h₁) (lit_ok _ _ (by omega : 1≤B)) (by have := hp.depth; omega)
    (pass n v) (by simp [pass]) step).mono (by omega)

end Packets
end BSV2.RAM
