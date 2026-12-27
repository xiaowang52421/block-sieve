import BSV2.RAMMark

/-! The sieve branch is computed by reading the bitmap. There is no
primality-test instruction, either here or in the later passes. -/
namespace BSV2.RAM.Sieve
open Expr Boundary Finset
variable {M p i k j d B : ℕ} {s m : Mem} {F : Finset ℕ}

def inspect (i k : ℕ) :=
  op .mul (op .lt (lit 1) (reg k)) (op .eq (indexE i (reg k)) (lit 0))

theorem inspect_ok (hf : bitmap m d M F) (hw : d+(M+1) ≤ B)
    (hd : s i = d) (hk : s k = p) (hu : p ≤ M) :
    Runs m s B 10 (if 2 ≤ p ∧ p ∉ F then 1 else 0) (inspect i k) := by
  have x := slot_ok m k hk (by omega : p ≤ B)
  have l := lt_ok (lit_ok m s (by omega : 1 ≤ B)) x (by omega)
  have bit := index_ok hw hd hf x (by omega) (by split <;> omega)
  have r := eq_ok bit (lit_ok m s (Nat.zero_le _)) (by omega)
  have h : (if 1 < p then 1 else 0) * (if (if p ∈ F then 1 else 0) = 0 then 1 else 0 : ℕ) =
      (if 2 ≤ p ∧ p ∉ F then 1 else 0) := by
    by_cases h : p ∈ F <;> simp [h,Nat.succ_le_iff]
  rw [← h]
  exact mul_ok l r (by rw [h]; split <;> omega)

theorem final_criterion (hu : p ≤ M) :
    (2 ≤ p ∧ p ∉ flags M M) ↔ p.Prime := by
  rcases p with _|p
  · simp [Nat.not_prime_zero]
  have h : p+1 ∈ flags M M ↔ hitBy M p (p+1) := by
    rw [mem_flags le_rfl]
    constructor <;> rintro ⟨hz,x,hx,hp,hd,hl⟩ <;> exact ⟨hz,x,by omega,hp,hd,hl⟩
  have h' := clear_iff_prime hu (mem_flags (by omega : p ≤ M))
  rwa [h,← mem_flags (by omega : p ≤ M)]

def Primes (m : Mem) (d M : ℕ) := bitmap m d M (flags M M)

theorem primes_ok (hf : Primes m d M) (hw : d+(M+1) ≤ B)
    (hd : s i = d) (hk : s k = p) (hu : p ≤ M) :
    Runs m s B 10 (if p.Prime then 1 else 0) (inspect i k) := by
  have h := inspect_ok hf hw hd hk hu
  simp only [final_criterion hu] at h
  exact h

def turn : Cmd := .save (nextE 0) (.branch (inspect 2 0) (mark 2 3 0) .skip)
def turnCost (M r : ℕ) := 23+12*(if (r+1).Prime then M/(r+1) else 0)

theorem turn_ok {r : ℕ} (hf : bitmap m d M (flags M r)) (hw : d+(M+1) ≤ B)
    (hd : s 0 = d) (hm : s 1 = M) (hr : r < M) :
    ∃ w, Cmd.Runs m (push s r) B (turnCost M r) w turn ∧
      Keeps d (M+1) m w ∧ bitmap w d M (flags M (r+1)) := by
  let v := push s r
  let u := push v (r+1)
  have x := slot_ok m 0 (s:=v) (x:=r) rfl (by omega : r ≤ B)
  have y := add_ok x (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)
  have t := inspect_ok (s:=u) (p:=r+1) (i:=2) (k:=0) hf hw hd rfl hr
  have he := clear_iff_prime (m:=M) (k:=r) hr (mem_flags (by omega))
  simp only [flags,he,turnCost] at t ⊢
  by_cases hp : (r+1).Prime
  · rw [ite_eq_left hp] at t
    obtain ⟨w,hw',hk,hl⟩ := mark_ok (s:=u) (p:=r+1) (i:=2) (j:=3) (k:=0) hf hw hd hm rfl
      (Nat.succ_pos r) hr
    simp only [ite_eq_left hp]
    exact ⟨w,(Cmd.save_ok y (Cmd.yes_ok t (by decide) hw' .skip)).mono
      (by unfold rowLength; omega),hk,hl⟩
  · rw [ite_eq_right hp] at t
    have e : Cmd.Runs m u B 1 m .skip := Trace.good_pay _ (Nat.zero_le B) _
    simp only [ite_eq_right hp]
    exact ⟨m,(Cmd.save_ok y (Cmd.no_ok t (mark 2 3 0) e)).mono (by omega),Keeps.refl _ _ _,hf⟩

end BSV2.RAM.Sieve
