import BSV2.AppendixProductArena

/-! Evaluate the radix exponent by comparing successive squares of
radix powers with 16*u. A probe stops at the first sufficient power. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost

def power (l : ℕ) (e : Expr) := Expr.fold e (lit 1) (op .mul (reg 0) (lit l))
def probe (l : ℕ) := op .lt (power (l^2) (reg 0)) (op .mul (lit 16) (reg 1))
def exponent (l : ℕ) := Expr.seek (reg 0) (probe l)
def baseE (l : ℕ) := power l (exponent l)
def degreeE (l : ℕ) (e : Expr) := op .mul (lit (l-1)) (op .div e (lit l))
def normE (z : ZMod b) (e : Expr) :=
  Expr.fold e (lit (1:ZMod b).val) (times b (reg 0) (lit z.val))
def bitsE (e : Expr) := save (op .add e (lit 1)) computeCeil

theorem power_ok (he : Runs m s B t i e) (hp : 0<l) (hl : l≤B) (hb : l^i≤B) :
    Runs m s B (t+3+6*i) (l^i) (power l e) := by
  have h₁ := lit_ok m s (show 1≤B by omega)
  have h₂ (j : ℕ) (hj : j < i) :
      Runs m (push (push s j) (l^j)) B 3 (l^(j+1)) (op .mul (reg 0) (lit l)) := by
    have h₃ := (Nat.pow_le_pow_right hp hj.le).trans hb
    have h₄ := (Nat.pow_le_pow_right hp hj).trans hb
    rw [pow_succ] at h₄ ⊢
    exact mul_ok (slot_ok m 0 rfl h₃) (lit_ok _ _ hl) h₄
  exact (fold_ok he h₁ (result_le he) (fun j => l^j) (pow_zero l) h₂).mono (by omega)

theorem normE_ok [NeZero b] (he : Runs m s B t i e) (hs : ModFits b B) (z : ZMod b) :
    Runs m s B (t+3+8*i) (z^i).val (normE z e) := by
  have h₁ := lit_ok m s (val_fits hs (1:ZMod b))
  have h₂ (j : ℕ) (_ : j < i) :
      Runs m (push (push s j) (z^j).val) B 5 (z^(j+1)).val (times b (reg 0) (lit z.val)) := by
    rw [pow_succ]
    exact times_ok hs (slot_ok m 0 rfl (val_fits hs (z^j))) (lit_ok _ _ (val_fits hs z))
  exact (fold_ok he h₁ (result_le he) (fun j => (z^j).val) (by simp) h₂).mono (by omega)

theorem bitsE_ok (he : Runs m s B t u e) (hu : 0<u) (hb : 2*(u+2)≤B) :
    Runs m s B (t+13+8*bits u) (bits u) (bitsE e) := by
  have h := add_ok he (lit_ok m s (show 1≤B by omega)) (by omega)
  rw [bits_clog hu]
  exact (save_ok h (ceil_ok m s (n:=u+1) hb)).mono (by omega)

theorem probe_ok (m s : Mem) (hl : l=2 ∨ l=3) (hu : 32<bits u)
    (hb : 144*u+144≤B) (hi : i≤radixExp l u) :
    Runs m (push (push s u) i) B (8+6*bits u)
      (if i<radixExp l u then 1 else 0) (probe l) := by
  let g := push (push s u) i
  have hh := large_input hu
  have h₀ : 0<u := by omega
  have h₁ := radixExp_le_bits hl hu
  have h₂ := bits_le h₀
  obtain ⟨hp,hq⟩ := lam_sq_bound hl
  have h₃ := Nat.pow_le_pow_right (by omega : 0<l^2) hi
  rw [← radix_square] at h₃
  have h₄ := radix_upper hl h₀
  have he := slot_ok m 0 (s:=g) (x:=i) rfl (show i≤B by omega)
  have hf := slot_ok m 1 (s:=g) (x:=u) rfl (show u≤B by omega)
  have hg := power_ok he (by omega : 0<l^2) (by omega) (by omega)
  have hr := lt_ok hg (mul_ok (lit_ok m g (show 16≤B by omega)) hf (by omega)) (by omega)
  simp only [← Nat.lt_clog_iff_pow_lt hp] at hr
  exact hr.mono (by omega)


end BSV2.Appendix.Product.Machine
