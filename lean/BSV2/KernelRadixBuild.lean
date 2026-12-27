import BSV2.KernelRadixRead
import BSV2.LunaMovesFourierStored

/-! A fixed bottom-up command compiles all widths through k at the native radix. The time budget counts each store, including the intermediate pages. -/
namespace BSV2.Appendix.Gen.Emit.Radix
open RAM
variable {K : Type} [CommRing K] [Fintype K] [DecidableEq K] {l j q : ℕ} [NeZero l]
  {r : K ≃ Fin q} {F : Phase K l} {T : Template K l}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {k i : X → ℕ}

namespace Inputs

theorem write {h : Valid F j T} (a : Inputs Γ l k) (hl : 2 ≤ l) (hj : 1 ≤ j)
    (hi : Frozen Γ i) (he : ∀ x, i x ≤ k x)
    (hs : ∀ x, Ready r h (k x) (i x) (Γ.mem x)) :
    Task Γ (fun x => l^k x) (fun x w =>
      Keeps (place l (coefficient l T) (k x) (i x))
        (area l (coefficient l T) (k x)+1) (Γ.mem x) w ∧
      Page r h (k x) (i x) w) := by
  refine Task.emit (a.addr _ hi) (a.size _) (fun _ => pow_pos (NeZero.pos l) _)
    (a.cost _) (fun x => table_fit hl hj h (he x)) ?_
  intro Y Δ f p hk
  exact (a.scope p).step ⟨hi p,p.short (a.small.mono he)⟩ (fun y => he (f y))
    (fun y => (hs _).preserved (he _) (hk y))

theorem build (a : Inputs Γ l k) (r : K ≃ Fin q) (hl : 2 ≤ l) (hj : 1 ≤ j)
    (h : Valid F j T) :
    Task Γ (fun x => l^k x) (fun x w => Ready r h (k x) (k x+1) w) := by
  have hp (x) : 1 ≤ l^k x := pow_pos (NeZero.pos l) _
  refine Task.loop (a.width.num.add (.const 1)) hp (M:=fun x => l^k x) hp
    ⟨_,a.small.add (.const 1),fun _ => (mul_comm ..).le⟩
    (fun x i m => Ready r h (k x) i m) (fun _ _ he => (Nat.not_lt_zero _ he).elim) ?_
  intro Y Δ f p i hi he hs
  refine ((a.scope p).write hl hj hi (fun y => Nat.le_of_lt_succ (he y)) hs).weaken ?_
  intro y w hw
  exact ((hs y).preserved (Nat.le_of_lt_succ (he y)) hw.1).append hw.2

end Inputs

theorem pages (r : K ≃ Fin q) (hl : 2 ≤ l) (hj : 1 ≤ j) (h : Valid F j T) :
    ∃ (c : Cmd) (d : ℕ), ∀ k : ℕ, ∃ w,
      Cmd.Runs 0 (RAM.push 0 k) (((k+2)*l^k)^d) (l^k*(k+2)^d) w c ∧
      Stored r (tensorOrder l k) (tensorOrder l k) (tensorTable F T h.1 h.2.1 k)
        w 1 (area l (coefficient l T) k) := by
  obtain ⟨c,d,hc⟩ := ((initial_ok l).build r hl hj h).uniform
  refine ⟨c,d,fun k => ?_⟩
  obtain ⟨w,hw,hs⟩ := hc k
  have hp : Page r h k k w := hs k (Nat.lt_succ_self _)
  have hh := Stored.tensor F T h.1 h.2.1 r hp
  exact ⟨w,hw,by simpa only [place,Nat.sub_self,Nat.zero_mul,Nat.add_zero] using hh⟩

end BSV2.Appendix.Gen.Emit.Radix
