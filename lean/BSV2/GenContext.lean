import BSV2.GenPlan
import BSV2.RAMAssembly
import BSV2.LunaEdgesInputSLayout

/-! Instantiate the abstract scope using the actual registers produced
by recovery. The setup control base is padding n, even when a register
contains a wide array address. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Supply Seed Cost
open Recovery (context block)
variable {p : ℕ}

structure Case (p : ℕ) where
  n : ℕ
  a : ℕ → ℕ
  m : Mem
  s : Mem
  S : ℕ
  ok : Seed.Ready p n (parameter n) S

namespace Case

def L (x : Case p) := parameter x.n

theorem pad_two (n : ℕ) : 2 ≤ padding n :=
  Nat.le_self_pow (Nat.pow_pos (ell_pos n)).ne' _

theorem pad_le (x : Case p) : padding x.n ≤ x.S :=
  (Nat.le_mul_of_pos_right _ (by positivity)).trans x.ok.room

theorem size_le (x : Case p) : x.S ≤ x.n := x.ok.resolution.2.1.trans (Nat.sqrt_le_self _)

theorem L_le (x : Case p) : x.L ≤ padding x.n :=
  (Nat.le_succ _).trans (x.ok.smooth.2.2.trans
    (Nat.pow_le_pow_right (by decide) (ell_power _ (by decide : 3≤8))))

theorem ell_le (n : ℕ) : ell n ≤ padding n :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
    (ell_linear n (by decide : 1≤8)))

def scope (p : ℕ) : Scope (Case p) where
  control := ⟨fun x => padding x.n,fun _ => pad_two _⟩
  words := ⟨fun x => x.n+2,fun _ => Nat.le_add_left ..⟩
  le x := x.pad_le.trans (x.size_le.trans (Nat.le_add_right ..))
  mem x := x.m
  regs x := AtResolution.context x.s (x.a x.n) x.n x.S
  free x := block x.n 8
  room := ⟨50,fun x => (Recovery.block_mono x.n (by decide : 8≤14)).trans
    (Recovery.blocks_fit le_rfl)⟩

theorem setup (p : ℕ) : Setup (scope p) p Case.n Case.L Case.S := by
  have hc := Bound.identity (scope p).control
  have hs : Short (scope p).toFrame Case.L := hc.mono L_le
  have he : Short (scope p).toFrame (fun x => ell x.n) := hc.mono (fun _ => ell_le _)
  have hw : Wide (scope p).toFrame Case.S :=
    (Bound.identity (scope p).words).mono fun x => x.size_le.trans (Nat.le_add_right ..)
  exact ⟨Case.ok,(Read.reg 43 (hs.larger (scope p).le) (fun _ => rfl)).calc,hs,
    (Read.reg 4 hw (fun _ => rfl)).calc,(Read.reg 3 (he.larger (scope p).le)
      (fun _ => rfl)).calc⟩

end Case
end BSV2.RAM.Gen
