import BSV2.GenWeightExec

namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Cost Supply Filter
open Recovery (block context)

namespace Case
variable {p : ℕ}

def fine (x : Case p) := (H x.n + 2)*(x.L+1)

theorem fine_two (x : Case p) : 2 ≤ fine x := by
  unfold fine
  have := H_pos x.n
  nlinarith

theorem fine_H (x : Case p) : H x.n ≤ fine x := by
  unfold fine
  have := H_pos x.n
  nlinarith

theorem fine_L (x : Case p) : x.L+1 ≤ fine x := by
  unfold fine
  have := H_pos x.n
  nlinarith

theorem fine_ell (x : Case p) : ell x.n ≤ fine x := by
  have h : ell x.n ≤ H x.n + 1 := by
    unfold ell
    have := Nat.clog_le_of_le_pow (b:=2) (x:=H x.n) (y:=H x.n)
      (Nat.lt_two_pow_self (n:=H x.n)).le
    omega
  apply h.trans
  unfold fine
  have := H_pos x.n
  nlinarith

theorem fine_le (x : Case p) : fine x ≤ x.n+2 := by
  have hp : 1 ≤ padding x.n := Nat.one_le_pow _ _ (by decide)
  have hH : H x.n + 2 ≤ 2*padding x.n := by
    have hh := height_lt x.n
    have he : 2^ell x.n ≤ padding x.n :=
      Nat.pow_le_pow_right (by decide) (ell_linear x.n (by decide : 1 ≤ 8))
    omega
  calc
    fine x ≤ (2*padding x.n)*(x.L+1) := Nat.mul_le_mul_right _ hH
    _ = padding x.n * (2*(x.L+1)) := by ring
    _ ≤ padding x.n * (18*(x.L+1)^2) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ x.S := x.ok.room
    _ ≤ x.n+2 := x.size_le.trans (by omega)

def fineAddr (p : ℕ) (k : Fin 14) : Scope (Case p) where
  control := ⟨fine, fine_two⟩
  words := ⟨fun x => x.n+2,fun _ => Nat.le_add_left ..⟩
  le := fine_le
  mem := fun x => x.m
  regs := fun x => AtResolution.context x.s (x.a x.n) x.n x.S
  free := fun x => block x.n k.val
  room := ⟨50,fun x => (Recovery.block_mono x.n k.isLt.le).trans
    (Recovery.blocks_fit le_rfl)⟩

theorem fine_setup (p : ℕ) (k : Fin 14) :
    Setup (fineAddr p k) p Case.n Case.L Case.S := by
  have hc := Bound.identity (fineAddr p k).control
  have hs : Short (fineAddr p k).toFrame Case.L := hc.mono fun x =>
    (Nat.le_succ _).trans (fine_L x)
  have he : Short (fineAddr p k).toFrame (fun x => ell x.n) := hc.mono fine_ell
  have hw : Wide (fineAddr p k).toFrame Case.S :=
    (Bound.identity (fineAddr p k).words).mono fun x => x.size_le.trans (Nat.le_add_right ..)
  exact ⟨Case.ok,(Read.reg 43 (hs.larger (fineAddr p k).le) (fun _ => rfl)).calc,hs,
    (Read.reg 4 hw (fun _ => rfl)).calc,(Read.reg 3 (he.larger (fineAddr p k).le)
      (fun _ => rfl)).calc⟩

theorem fine_height (p : ℕ) (k : Fin 14) :
    Calc (fineAddr p k) (fun x => H x.n) := by
  have hh : Short (fineAddr p k).toFrame (fun x => H x.n) :=
    (Bound.identity (fineAddr p k).control).mono fine_H
  exact (Read.reg 2 (hh.larger (fineAddr p k).le) fun _ => rfl).calc

theorem fine_small_height (p : ℕ) (k : Fin 14) :
    Short (fineAddr p k).toFrame (fun x => H x.n) :=
  (Bound.identity (fineAddr p k).control).mono fine_H

theorem fine_span (p : ℕ) (k : Fin 14) (b : ℕ) :
    Wide (fineAddr p k).toFrame (fun x => 2^(b * Boundary.lanes b (H x.n))) := by
  refine ⟨b,fun x => ?_⟩
  have hn : 1 ≤ x.n := (Nat.le_trans (by decide : 1≤32) x.ok.resolution.1).trans x.size_le
  have ht : 2^H x.n ≤ x.n+2 := by
    have hx := sqrt_lower hn
    have hy := H_pos x.n
    have hg : 2^H x.n = 2*2^(H x.n-1) := by rw [← pow_succ',Nat.sub_add_cancel hy]
    rw [hg]
    nlinarith [Nat.sqrt_le x.n]
  change 2^(b * Boundary.lanes b (H x.n)) ≤ (x.n+2)^b
  rw [Nat.mul_comm b, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) (Planes.lanes_height _ _)).trans ht) _

end Case
end BSV2.RAM.Gen
