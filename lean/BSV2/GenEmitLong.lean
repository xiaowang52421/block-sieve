import BSV2.GenWeightTable

/-! A common physical cost rule for tables occupying N times a fixed
polynomial in the small control base. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Supply Filter
open Recovery (block context gap)
variable {p : ℕ} [Fact p.Prime] {slot : Fin 14}

namespace Case
noncomputable def N (x : Case p) := Seed.period x.n p x.L x.S

theorem npos (x : Case p) : 0<x.N := x.ok.length.1

theorem fits (x : Case p) : padding x.n*x.N ≤ x.S := by
  have he := (Seed.rank_bounds (p:=p) x.ok.smooth.1).1
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ he)).trans x.ok.length.2.2.1

def Linear (p : ℕ) [Fact p.Prime] (u : Case p → ℕ) :=
  ∃ d, ∀ x, u x ≤ x.N*limit x.n^d

theorem Linear.factor {u v : Case p → ℕ} (h : Linear p u)
    (hv : Short (addr p slot).toFrame v) : Linear p (fun x => u x*v x) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨k,hk⟩ := hv
  exact ⟨d+k,fun x => (Nat.mul_le_mul (hd x) (hk x)).trans_eq
    (by rw [pow_add,← Nat.mul_assoc]; rfl)⟩

theorem Linear.of_le {u : Case p → ℕ} (h : ∀ x, u x ≤ x.N) : Linear p u :=
  ⟨0,fun x => (h x).trans_eq (by rw [pow_zero,mul_one])⟩

theorem Linear.time {u : Case p → ℕ} (h : Linear p u) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Case p, x.n=n → (u x+1)*limit x.n^k ≤ n.sqrt := by
  obtain ⟨d,hd⟩ := h
  filter_upwards [limit_absorb (d+1+k)] with n hn
  intro x he
  subst n
  have hl : 2 ≤ limit x.n := (addr p 0).control.two x
  have hp : 0<x.N*limit x.n^d := Nat.mul_pos x.npos (Nat.pow_pos (by omega))
  have ht : u x+1 ≤ x.N*limit x.n^(d+1) := by
    have hb := hd x
    have h2 := Nat.mul_le_mul_left (x.N*limit x.n^d) hl
    rw [pow_succ,← Nat.mul_assoc]
    omega
  calc
    _ ≤ x.N*limit x.n^(d+1)*limit x.n^k := Nat.mul_le_mul_right _ ht
    _ = limit x.n^(d+1+k)*x.N := by rw [Nat.mul_assoc,← pow_add,Nat.mul_comm]
    _ ≤ padding x.n*x.N := Nat.mul_le_mul_right _ hn
    _ ≤ x.n.sqrt := x.fits.trans x.ok.resolution.2.1

omit [Fact p.Prime] in
theorem block_reg (x : Case p) (k : Fin 14) :
    AtResolution.context x.s (x.a x.n) x.n x.S (12+k.val)=block x.n k.val := by fin_cases k <;> rfl

def Writes (slot : Fin 14) (F : Case p → ℕ → ℕ) (u : Case p → ℕ) (k : ℕ) (c : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ x : Case p, x.n=n → ∀ B, (n+2)^(50+k) ≤ B → ∃ w,
    Cmd.Runs x.m (AtResolution.context x.s (x.a n) n x.S) B (designTime n) w c ∧
    Keeps (block n slot.val) (gap n) x.m w ∧ ArrayAt w (block n slot.val) (u x) (F x)

theorem emit {F : Case p → ℕ → ℕ} {u : Case p → ℕ} (h : Table (addr p slot) u F)
    (cu : Calc (addr p slot) u) (hu : Linear p u) :
    ∃ (c : Cmd) (k : ℕ), Writes slot F u k c := by
  obtain ⟨c,k,H⟩ := h.longRun cu
  refine ⟨.save (.reg (12+slot.val)) c,k,?_⟩
  filter_upwards [hu.time k] with n hn
  intro x he B hb
  subst n
  have hx := (Nat.pow_le_pow_right (by omega : 0<x.n+2) (Nat.le_add_right 50 k)).trans hb
  have hy := (Nat.pow_le_pow_right (by omega : 0<x.n+2) (Nat.le_add_left k 50)).trans hb
  have hr := (Recovery.block_mono x.n slot.isLt.le).trans (Recovery.blocks_fit hx)
  have R := Expr.slot_ok x.m _ (x.block_reg slot) hr
  obtain ⟨w,W,hw,hf⟩ := H x
  have ht := hn x rfl
  have h' := (Nat.sqrt_le_self x.n).trans
    ((Nat.le_succ x.n).trans (Recovery.gap_basic x.n).1)
  exact ⟨w,(Cmd.save_ok R ((W.expand hy).mono ht)).mono (by unfold designTime; omega),
    hw.subset le_rfl (Nat.add_le_add_left (ht.trans h') (block x.n slot.val)),hf⟩

end Case
end BSV2.RAM.Gen
