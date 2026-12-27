import BSV2.AppendixGroup

/-!
Concrete gate recurrence. Reserve at least A+W tail digits to obtain both
enough rows and A(f+1) ≤ k. This permits a nonasymptotic geometric induction.
-/
namespace BSV2.Appendix
open Boundary
variable {l A W σ C k f r T : ℕ}

def reserve (A W : ℕ) := 2*A+W
def shorter (A W k : ℕ) := (k-(A+W))/A
def spare (A W k : ℕ) := k-A*shorter A W k

theorem pieces (hA : 2 ≤ A) (hk : reserve A W ≤ k) :
    1 ≤ shorter A W k ∧ shorter A W k < k ∧
    A+W ≤ spare A W k ∧ spare A W k < reserve A W ∧
    A*(shorter A W k + 1) ≤ k ∧ spare A W k + A*shorter A W k = k := by
  unfold reserve at hk
  have hp : 1 ≤ shorter A W k := Nat.div_pos (by omega) (by omega)
  have h1 : A*shorter A W k ≤ k-(A+W) := Nat.mul_div_le _ _
  have h2 : k-(A+W) < shorter A W k*A + A := Nat.lt_div_mul_add (by omega)
  rw [mul_comm (shorter ..)] at h2
  have hm := Nat.le_mul_of_pos_left (shorter A W k) (show 0 < A by omega)
  rw [Nat.mul_succ]
  unfold spare reserve
  omega

theorem room_tail (hl : 2 ≤ l) (hA : 2 ≤ A) (hk : reserve A W ≤ k) :
    W ≤ l^spare A W k := by
  have hi := (pieces hA hk).2.2.1
  exact (by omega : W ≤ spare A W k).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hl _))

def stepGates (l W σ C r s f T : ℕ) :=
  chunks (l^r) W * (σ*(l^s/l^f)*T + C*l^s) + l^s*(l^r*l^r)

def gateCount (l A W σ C : ℕ) (hA : 2 ≤ A) (k : ℕ) : ℕ :=
  if _h : reserve A W ≤ k then
    let f := shorter A W k
    stepGates l W σ C (spare A W k) (A*f) f (gateCount l A W σ C hA f)
  else l^k*l^k
termination_by k
decreasing_by exact (pieces hA _h).2.1

theorem gate_small (hA : 2 ≤ A) (hk : k < reserve A W) (l σ C : ℕ) :
    gateCount l A W σ C hA k = l^k*l^k := by rw [gateCount,dite_eq_right hk.not_ge]

theorem gate_large (hA : 2 ≤ A) (hk : reserve A W ≤ k) (l σ C : ℕ) :
    gateCount l A W σ C hA k =
      stepGates l W σ C (spare A W k) (A*shorter A W k) (shorter A W k)
        (gateCount l A W σ C hA (shorter A W k)) := by rw [gateCount,dite_eq_left hk]

def LayerRule {K : Type} [CommRing K] [NeZero l] (F : Phase K l)
    (A W σ C : ℕ) :=
  ∀ f T, Feasible (I:=Plane l f) (dft F) T →
    Feasible (parallel F W (A*f)) (σ*(l^(A*f)/l^f)*T + C*l^(A*f))

theorem gate_feasible {K : Type} [CommRing K] [NeZero l] {F : Phase K l}
    (hA : 2 ≤ A) (hW : 1 ≤ W) (h : LayerRule F A W σ C) (k : ℕ) :
    Feasible (I:=Plane l k) (dft F) (gateCount l A W σ C hA k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : reserve A W ≤ k
    · let f := shorter A W k
      let r := spare A W k
      have hf : f < k := (pieces hA hk).2.1
      have hs : r + A*f = k := (pieces hA hk).2.2.2.2.2
      have ht := parallel_pad hW (h f _ (ih f hf)) (Plane l r)
      rw [plane_card] at ht
      have hu := join_digits ht (direct_dft F r)
      rw [hs] at hu
      rw [gate_large hA hk]
      exact hu
    · rw [gate_small hA (by omega)]
      exact direct_dft F k

theorem template_overhead {s : ℕ} (hW : 1 ≤ W) (hr : W ≤ l^r)
    (hres : r < reserve A W) (hl : 2 ≤ l) (C : ℕ) :
    chunks (l^r) W*(C*l^s) + l^s*(l^r*l^r) ≤
      (2*C+l^reserve A W)*l^(r+s) := by
  have h0 := chunk_upper (l^r) W
  have h1 := Nat.le_mul_of_pos_right (chunks (l^r) W) hW
  have ht : chunks (l^r) W ≤ 2*l^r := by omega
  have hs : l^r ≤ l^reserve A W := Nat.pow_le_pow_right (by omega) hres.le
  calc
    _ ≤ 2*l^r*(C*l^s) + l^s*(l^r*l^reserve A W) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ht) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs))
    _ = _ := by rw [pow_add]; ring

theorem template_calls {s : ℕ} (hr : W ≤ l^r) (f σ T : ℕ) :
    W*l^f*(chunks (l^r) W*(σ*(l^s/l^f)*T)) ≤ 2*σ*l^(r+s)*T := by
  have h1 : chunks (l^r) W*W ≤ 2*l^r := (chunk_upper _ _).trans (by omega)
  calc
    _ = (chunks (l^r) W*W)*((l^s/l^f)*l^f)*(σ*T) := by ring
    _ ≤ 2*l^r*l^s*(σ*T) := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 (Nat.div_mul_le_self ..))
    _ = _ := by rw [pow_add]; ring

def fixedCost (l A W C : ℕ) := 2*C+l^reserve A W

theorem gate_recurrence (hl : 2 ≤ l) (hA : 2 ≤ A) (hW : 1 ≤ W)
    (hk : reserve A W ≤ k) (σ C : ℕ) :
    let f := shorter A W k
    W*l^f*gateCount l A W σ C hA k ≤
      2*σ*l^k*gateCount l A W σ C hA f + W*l^f*(fixedCost l A W C*l^k) := by
  let f := shorter A W k
  let r := spare A W k
  have he : r+A*f = k := (pieces hA hk).2.2.2.2.2
  have hr := room_tail hl hA hk
  have h1 := template_calls (s:=A*f) hr f σ (gateCount l A W σ C hA f)
  have h2 := template_overhead (s:=A*f) hW hr (pieces hA hk).2.2.2.1 hl C
  change spare A W k + A*f = k at he
  rw [he] at h1 h2
  dsimp only
  rw [gate_large hA hk,stepGates,mul_add (chunks ..),add_assoc,mul_add (W*_)]
  exact Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)

end BSV2.Appendix
