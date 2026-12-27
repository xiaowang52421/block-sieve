import BSV2.GenWeightExec

/-! A separate input convention for the weight lemma. The only external registers are n and S. The program needs no array of precomputed roots, coefficients or labels. -/
namespace BSV2.RAM.Gen.LambdaTable
open Appendix.Gen.Emit Supply Cost Filter
variable {p n L S d : ℕ}

structure Request (p : ℕ) where
  n : ℕ
  S : ℕ
  ok : Seed.Ready p n (parameter n) S

def input (n S : ℕ) := push (push 0 S) n

def registers (n S : ℕ) :=
  push (push (push (push (input n S) n.sqrt) (H n)) (ell n)) (parameter n)

def baseCost (n : ℕ) := (H n+2)*(parameter n+1)

theorem base_two (n : ℕ) : 2 ≤ baseCost n :=
  le_trans (by omega : 2 ≤ H n + 2) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem base_le (x : Request p) : baseCost x.n ≤ x.n+2 := by
  have hH : H x.n + 2 ≤ 2*padding x.n := by
    have hh := height_lt x.n
    have he : 2^ell x.n ≤ padding x.n :=
      Nat.pow_le_pow_right (by decide) (ell_linear x.n (by decide : 1 ≤ 8))
    have hp : 1 ≤ padding x.n := Nat.one_le_pow _ _ (by decide)
    omega
  calc
    _ ≤ (2*padding x.n)*(parameter x.n+1) := Nat.mul_le_mul_right _ hH
    _ = padding x.n*(2*(parameter x.n+1)) := by ring
    _ ≤ padding x.n*(18*(parameter x.n+1)^2) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ x.S := x.ok.room
    _ ≤ x.n+2 := x.ok.resolution.2.1.trans ((Nat.sqrt_le_self _).trans (by omega))

def frame (p : ℕ) : Scope (Request p) where
  control := ⟨fun x => baseCost x.n, fun x => base_two x.n⟩
  words := ⟨fun x => x.n+2, fun _ => Nat.le_add_left ..⟩
  le := base_le
  mem _ := 0
  regs x := registers x.n x.S
  free _ := 0
  room := ⟨1, fun _ => Nat.zero_le _⟩

theorem short_height (p : ℕ) : Short (frame p).toFrame (fun x => H x.n) :=
  (Bound.identity (frame p).control).mono fun x =>
    (show H x.n ≤ H x.n+2 by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem calc_height (p : ℕ) : Calc (frame p) (fun x => H x.n) :=
  (Read.reg 2 ((short_height p).larger (frame p).le) (fun _ => rfl)).calc

theorem setup (p : ℕ) :
    Setup (frame p) p Request.n (fun x => parameter x.n) Request.S := by
  have h := Bound.identity (frame p).control
  have hl : Short (frame p).toFrame (fun x => parameter x.n) :=
    h.mono fun x => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < H x.n+2))
  have he : Short (frame p).toFrame (fun x => ell x.n) :=
    h.mono fun x => ((ell_le_height x.n).trans (Nat.le_succ _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hs : Wide (frame p).toFrame Request.S :=
    (Bound.identity (frame p).words).mono fun x => x.ok.resolution.2.1.trans
      ((Nat.sqrt_le_self x.n).trans (Nat.le_add_right x.n 2))
  exact ⟨Request.ok,(Read.reg 0 (hl.larger (frame p).le) (fun _ => rfl)).calc,hl,
    (Read.reg 5 hs (fun _ => rfl)).calc,(Read.reg 1 (he.larger (frame p).le)
      (fun _ => rfl)).calc⟩

theorem span (p b : ℕ) :
    Wide (frame p).toFrame (fun x => 2^(b * Boundary.lanes b (H x.n))) := by
  refine ⟨b, fun x => ?_⟩
  have hn : 1 ≤ x.n := (((by decide : 1≤32).trans x.ok.resolution.1).trans
    x.ok.resolution.2.1).trans (Nat.sqrt_le_self _)
  have ht : 2^H x.n ≤ x.n+2 := by
    have hx := sqrt_lower hn
    have hy := H_pos x.n
    rw [show 2^H x.n = 2*2^(H x.n-1) by rw [← pow_succ',Nat.sub_add_cancel hy]]
    nlinarith [Nat.sqrt_le x.n]
  change 2^(b * Boundary.lanes b (H x.n)) ≤ (x.n+2)^b
  rw [Nat.mul_comm b, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) (Planes.lanes_height _ _)).trans ht) _

end BSV2.RAM.Gen.LambdaTable
