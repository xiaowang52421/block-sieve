import BSV2.GenLong
import BSV2.RAMBroadcast

/-! Per-address preparation has a smaller control base than global
setup. In particular it cannot use r as a loop bound. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Cost Supply Filter
open Recovery (block context)
variable {p : ℕ}

theorem limit_height (n : ℕ) : H n ≤ limit n :=
  (height_lt n).le.trans (Nat.pow_le_pow_right (by decide) (ell_linear n (by decide)))

theorem limit_small (n : ℕ) : limit n ≤ padding n :=
  Nat.pow_le_pow_right (by decide) (ell_power n (by decide))

theorem limit_absorb (d : ℕ) : ∀ᶠ n : ℕ in atTop, limit n^d ≤ padding n := by
  filter_upwards [ell_to_top.eventually (eventually_ge_atTop d)] with n hn
  unfold limit padding
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 8=3+5 by decide,pow_add]
  exact Nat.mul_le_mul_left _ (hn.trans (Nat.le_self_pow (by decide) _))

namespace Case

def addr (p : ℕ) (k : Fin 14) : Scope (Case p) where
  control := ⟨fun x => limit x.n,fun _ => Nat.le_self_pow (Nat.pow_pos (ell_pos _)).ne' _⟩
  words := ⟨fun x => x.n+2,fun _ => Nat.le_add_left ..⟩
  le x := (limit_small _).trans (x.pad_le.trans (x.size_le.trans (Nat.le_add_right ..)))
  mem x := x.m
  regs x := AtResolution.context x.s (x.a x.n) x.n x.S
  free x := block x.n k.val
  room := ⟨50,fun x => (Recovery.block_mono x.n k.isLt.le).trans
    (Recovery.blocks_fit le_rfl)⟩

variable (p : ℕ) (k : Fin 14)

theorem address_setup : Setup (addr p k) p Case.n Case.L Case.S := by
  have hc := Bound.identity (addr p k).control
  have hs : Short (addr p k).toFrame Case.L :=
    hc.mono fun x => (Nat.le_succ _).trans x.ok.smooth.2.2
  have he : Short (addr p k).toFrame (fun x => ell x.n) :=
    hc.mono (fun _ => Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (ell_linear _ (by decide))))
  have hw : Wide (addr p k).toFrame Case.S :=
    (Bound.identity (addr p k).words).mono fun x => x.size_le.trans (Nat.le_add_right ..)
  exact ⟨Case.ok,(Read.reg 43 (hs.larger (addr p k).le) (fun _ => rfl)).calc,hs,
    (Read.reg 4 hw (fun _ => rfl)).calc,(Read.reg 3 (he.larger (addr p k).le)
      (fun _ => rfl)).calc⟩

theorem small_height : Short (addr p k).toFrame (fun x => H x.n) :=
  (Bound.identity (addr p k).control).mono fun _ => limit_height _

theorem height : Calc (addr p k) (fun x => H x.n) :=
  (Read.reg 2 ((small_height p k).larger (addr p k).le) fun _ => rfl).calc

theorem span (b : ℕ) :
    Wide (addr p k).toFrame (fun x => 2^(b * Boundary.lanes b (H x.n))) := by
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
