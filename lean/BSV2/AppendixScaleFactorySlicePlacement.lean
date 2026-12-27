import BSV2.AppendixScaleFactorySliceReserve

/-! Caller-visible addresses use fixed powers and a movable base t.
No dimension, word or driver inspection is required to place the board. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {b G F N U n k X a R L p r m S d t c l j D B : ℕ}
variable {u v s : Mem} {f : Provider b} {P : Bank.Plan b}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {C : Radix.Letters I} {T : ∀ i, Sync.Match (I i)}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}

namespace Slice

structure Placement (f : Provider b) (m S c p t G F N U n k : ℕ) : Prop where
  cache : (f.plan m S t).stop≤boardAt m c t
  board : boardAt m c t≤(m+2)^p
  count : k≤(m+2)^p
  gap : buf (boardAt m c t) G F N U n k S+k*(U*N)≤dataAt m c t
  extent : dataAt m c t+k*(U*N)≤endAt m c t
  limit : endAt m c t≤2^RAM.wordBits m (p+2)-1

theorem place (h : f.Calibrated m S c p r d G F N U n)
    (hp : c+6≤p) (ht : t≤(m+2)^c) (hk : k≤(m+2)^c) :
    Placement f m S c p t G F N U n k := by
  have hm := h.bank.large.S_le
  have hz := h.small.memory.trans hm
  have hdata := Nat.mul_le_mul hk (h.small.data.trans hm)
  have hpow := Nat.le_mul_of_pos_left m (Nat.pow_pos (n:=c) (show 0<m+2 by omega))
  have hlen := reserve_length m c
  have hstop := h.small.envelope.storage (a:=boardAt m c t) (k:=k) (R:=S)
  have hb := end_bound ht hp
  have hx := block_size m c
  have ha : boardAt m c t≤endAt m c t := by unfold boardAt endAt; omega
  refine ⟨?_,ha.trans hb,hk.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    ?_,?_,?_⟩
  · rw [f.stop]
    have hl := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Cost.H_pos m))).trans h.bank.length
    exact Nat.add_le_add_left ((hl.trans hm).trans ((Nat.le_add_right m 2).trans
      (Nat.le_self_pow (Nat.succ_ne_zero _) _))) _
  · unfold buf dataAt
    omega
  · unfold dataAt boardAt endAt
    omega
  · exact Nat.le_sub_one_of_lt ((hb.trans (Nat.pow_le_pow_right (by omega)
      (show p≤p+2 by omega))).trans_lt (word_fits m (by omega : 0<p+2)))

theorem Placement.hi (h : Placement f m S c p t G F N U n k) :
    dataAt m c t+k*(U*N)≤2^RAM.wordBits m (p+2)-1 := h.extent.trans h.limit

theorem Placement.retain (h : Placement f m S c p t G F N U n k)
    (hk : Untouched t (dataAt m c t+k*(U*N)) u v) :
    Keeps t ((m+2)^(c+5)) u v := fun i hi =>
  hk i (hi.imp_right fun hj => h.extent.trans hj)

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

