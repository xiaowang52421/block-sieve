import BSV2.AppendixProductPasses

/-! Explicit call arguments and charges for the four non-FFT passes. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {A : ℕ}
variable {ξ : ZMod b} {Z : Grid (V b L)}

namespace Arguments
variable (P : Arguments s B L q u n c l w k a h y)
include P

theorem expandArgs (m : Mem) : Args m s B 16 [L,q*n,n,c,u,w,a,h]
    [reg 0,reg 8,reg 3,reg 4,reg 2,reg 6,reg 9,reg 10] := by
  have hu := P.order.2
  exact .cons (slot_ok m 0 P.lanes.1 P.lanes.2) (.cons (slot_ok m 8 P.rows.1 P.rows.2) (
    .cons (slot_ok m 3 P.radix.1 P.radix.2) (.cons (slot_ok m 4 P.rank.1 P.rank.2) (
    .cons (slot_ok m 2 P.order.1 (by omega)) (.cons (slot_ok m 6 P.width.1 P.width.2) (
    .cons (slot_ok m 9 P.data.1 P.data.2) (.cons (slot_ok m 10 P.work.1 P.work.2) .nil)))))))

theorem foldArgs (m : Mem) : Args m s B 12 [L,q*n,n,c,a,h]
    [reg 0,reg 8,reg 3,reg 4,reg 9,reg 10] :=
  .cons (slot_ok m 0 P.lanes.1 P.lanes.2) (.cons (slot_ok m 8 P.rows.1 P.rows.2) (
    .cons (slot_ok m 3 P.radix.1 P.radix.2) (.cons (slot_ok m 4 P.rank.1 P.rank.2) (
    .cons (slot_ok m 9 P.data.1 P.data.2) (.cons (slot_ok m 10 P.work.1 P.work.2) .nil)))))

theorem copyArgs (m : Mem) (hM : q*n*c≤B) : Args m s B 14 [a,q*n,c,sheet h (q*n*c) k]
    [reg 9,reg 8,reg 4,resultPage] :=
  .cons (slot_ok m 9 P.data.1 P.data.2) (.cons (slot_ok m 8 P.rows.1 P.rows.2) (
    .cons (slot_ok m 4 P.rank.1 P.rank.2) (.cons (P.page m hM) .nil)))

theorem sealArgs (m : Mem) (hM : q*n*c≤B) (hu : 0<u) :
    Args m s B 26 [L,q,n,c,w,2*u,y,sheet h (q*n*c) k,a]
      [reg 0,reg 1,reg 3,reg 4,reg 6,op .mul (lit 2) (reg 2),reg 11,resultPage,reg 9] := by
  have ht := P.order.2
  have hd := mul_ok (lit_ok m s (show 2≤B by omega)) (slot_ok m 2 P.order.1 (by omega)) ht
  exact .cons (slot_ok m 0 P.lanes.1 P.lanes.2) (.cons (slot_ok m 1 P.batches.1 P.batches.2) (
    .cons (slot_ok m 3 P.radix.1 P.radix.2) (.cons (slot_ok m 4 P.rank.1 P.rank.2) (
    .cons (slot_ok m 6 P.width.1 P.width.2) (.cons (show Runs _ _ _ _ _ _ from hd) (
    .cons (slot_ok m 11 P.scale.1 P.scale.2) (.cons (P.page m hM) (
    .cons (slot_ok m 9 P.data.1 P.data.2) .nil))))))))

end Arguments

def advanceTime (b q n c k : ℕ) := 58+80*(q*n*c)+fftTime b q n c k
def retreatTime (b q u n c k : ℕ) :=
  66+q*n*c*(147+3*mixCost b)+q*(2*u)*(117+3*mixCost b)+fftTime b q n c k

namespace Task
variable [NeZero b] (env : Task b L B q u n c l w k a h)
include env

theorem advance_ok (s : Mem) (hy : y≤B) (hx : Stored m a q u X) :
    ∃ v z, Cmd.Runs m (taskRegs s L q u n c l w k a h y) B (advanceTime b q n c k)
        z (advance b) ∧
      Keeps h ((k+1)*(q*n*c)) m v ∧ Keeps a (q*n*c) v z ∧
      Stored z a (q*n) c (down u w n c l k X) := by
  let g := taskRegs s L q u n c l w k a h y
  have ha := env.args s hy
  have h₀ := env.layers.head_bound
  have h₁ := env.parent
  have h₂ := env.child_le
  have h₃ := env.layers.output
  have h₄ := env.layers.bound.2.2.2.2.2
  have h₅ : a+q*u≤h := by rw [show q*(2*u)=2*(q*u) by ring] at h₁;omega
  obtain ⟨v,hv,hkv,hxv⟩ := env.layers.expand_ok g hx env.order env.thin
    (by omega) (Or.inl h₅)
  obtain ⟨z,hz,hkz,hxz⟩ := env.layers.fft_ok g hxv
  rw [sheet_next] at h₃
  obtain ⟨v',hv',hkv',hxv'⟩ := blit_ok (d:=a) g env.layers.space hxz h₃
    (by omega) (Or.inr (by unfold sheet;omega)) env.layers.rank ha.rank.2
  have r₁ := Cmd.call_ok (ha.expandArgs m) hv
  have r₂ := Cmd.call_ok (ha.fftArgs v) hz
  have r₃ := Cmd.call_ok (ha.copyArgs z h₄) hv'
  have he := Nat.le_mul_of_pos_left (q*n*c) (Nat.succ_pos k)
  exact ⟨z,v',(Cmd.seq_ok r₁ (Cmd.seq_ok r₂ r₃)).mono
    (le_of_eq (by unfold advanceTime;ring)),(hkv.subset le_rfl (Nat.add_le_add_left he h)).trans hkz,hkv',hxv'⟩

end Task

end BSV2.Appendix.Product.Machine
