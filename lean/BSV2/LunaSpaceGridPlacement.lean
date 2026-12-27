import BSV2.LunaSectionGridCapacity
import BSV2.LunaSpaceGridProducts

/-! The physical premises for a cold call. The origin and number of
simultaneous groups are the only request-dependent size bounds. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ} {b : Family p d} {z : WideJob p d b}
noncomputable section

structure ColdSpace [NeZero (p^(d+1))] (K : Kernel (p^(d+1))) (c t k B : ℕ) (z : WideJob p d b) : Prop where
  base : t+1+K.source.bankWords (Nat.log 2 (points z)) ≤ Slice.boardAt z.val.n (2*c) t
  cap : 3*Bank.size K.source.factor (Nat.log 2 (points z)) ≤ z.val.S
  room : denseNeed (Slice.boardAt z.val.n (2*c) t) (p^(d+1)) z.val.lanes (axes z)
    (strideAt z) (points z) (rankAt z) (2*clockAt z) k z.val.S (ell z.val.n) ≤ B
  gap : Slice.buf (Slice.boardAt z.val.n (2*c) t) (axes z) (strideAt z) (points z)
    (rankAt z) (clockAt z) k z.val.S+k*(rankAt z*points z) ≤ Slice.dataAt z.val.n (2*c) t
  data : Slice.dataAt z.val.n (2*c) t+k*(rankAt z*points z) ≤ B
  level : ell z.val.n ≤ B
  pre : 2*(points z+2) ≤ B
  mem : t+1+K.source.bankWords (Nat.log 2 (points z)) ≤ B
  ceil : Bank.ceiling (t+1) K.source.factor (Nat.log 2 (points z)) K.source.degree ≤ B

theorem cold_space [NeZero (p^(d+1))] (K : Kernel (p^(d+1))) {c h t k B : ℕ}
    (hc : Capacity K c h z) (ht : t≤(z.val.n+2)^c) (hk : k≤(z.val.n+2)^c)
    (hB : (z.val.n+2)^(K.degree c) ≤ B) : ColdSpace K c t k B z := by
  let M := z.val.n+2
  have hM : 2≤M := by dsimp [M];omega
  have hpos : 0<M := by omega
  have hN : 0<points z := z.positive
  have hr : 0<z.val.P.r := z.val.many
  have hNs : points z≤z.val.S := Nat.le_mul_of_pos_right _ hr
  have hUs : rankAt z≤z.val.S :=
    (Nat.le_mul_of_pos_right _ hN).trans hc.ready.data
  have hks : k≤M^c := hk
  have hd : 2*c+6≤K.degree c := by
    apply le_trans _ (le_max_left (8*GenericSpace.q (p^(d+1)) (2*c+6)) _)
    unfold GenericSpace.q
    omega
  have hcb : M^c≤B :=
    (Nat.pow_le_pow_right hpos ((show c≤2*c+6 by omega).trans hd)).trans hB
  have hbb : M^(2*c+6)≤B := (Nat.pow_le_pow_right hpos hd).trans hB
  have ht' : t≤M^c := ht
  have hN' : points z≤M^c := hNs.trans hc.size
  have hU' : rankAt z≤M^c := hUs.trans hc.size
  have hS' : z.val.S≤M^c := hc.size
  have hstep : clockAt z≤M^c := by
    have hh := hc.ticks
    change 2*clockAt z≤M^c at hh
    omega
  have hboard : Slice.boardAt z.val.n (2*c) t≤M^(2*c+6) := by
    apply le_trans _ (GenericSpace.end_bound ht)
    unfold Slice.boardAt Slice.endAt
    exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (by omega)) _
  have hbase : t+1+K.source.bankWords (Nat.log 2 (points z)) ≤ Slice.boardAt z.val.n (2*c) t := by
    have hw : 1+K.source.bankWords (Nat.log 2 (points z)) ≤ M^c := hc.length.trans hc.size
    have hpw := Nat.pow_le_pow_right hpos (show c≤2*c+1 by omega)
    unfold Slice.boardAt
    change _ ≤ t+M^(2*c+1)
    omega
  have hroom : denseNeed (Slice.boardAt z.val.n (2*c) t) (p^(d+1)) z.val.lanes (axes z)
      (strideAt z) (points z) (rankAt z) (2*clockAt z) k z.val.S (ell z.val.n) ≤ B := by
    apply le_trans _ ((Nat.pow_le_pow_right hpos
      (show 8*GenericSpace.q (p^(d+1)) (2*c+6)≤K.degree c from le_max_left ..)).trans hB)
    exact GenericSpace.dense_need z.val.n (2*c+6) (p^(d+1)) z.val.lanes (axes z)
      (strideAt z) (points z) (rankAt z) (2*clockAt z) k z.val.S
      (Slice.boardAt z.val.n (2*c) t) (ell z.val.n) hN
      (z.val.rank_pos) z.val.size.stride (axes_le z) (Planes.lanes_height z.val.n (p^(d+1)))
      (hN'.trans (Nat.pow_le_pow_right hpos (by omega)))
      (hU'.trans (Nat.pow_le_pow_right hpos (by omega)))
      ((show 2*clockAt z ≤ M^c from hc.ticks).trans (Nat.pow_le_pow_right hpos (by omega)))
      (hk.trans (Nat.pow_le_pow_right hpos (by omega)))
      (hc.level.trans (Nat.pow_le_pow_right hpos (by omega))) hboard
      (hS'.trans (Nat.pow_le_pow_right hpos (by omega)))
  have hgap := GenericSpace.gap (t:=t) hc.ready.envelope
    (hc.ready.memory.trans hc.size) (hc.ready.data.trans hc.size) hk hc.size
  have hdata := (GenericSpace.data_extent (t:=t) (hc.ready.data.trans hc.size) hk).trans
    ((GenericSpace.end_bound ht).trans hbb)
  have hsum : t+points z+2≤M^(c+2) := by
    calc
      _ ≤ M^c*4 := by have := Nat.pow_pos (n:=c) hpos;omega
      _ ≤ M^c*M^2 := Nat.mul_le_mul_left _ ((by decide : 4≤2^2).trans (Nat.pow_le_pow_left hM 2))
      _ = _ := by rw [pow_add]
  have hwords : (t+points z+2)^K.source.genericWordDegree ≤ B := by
    calc
      _ ≤ (M^(c+2))^K.source.genericWordDegree := Nat.pow_le_pow_left hsum _
      _ = M^((c+2)*K.source.genericWordDegree) := by rw [pow_mul]
      _ ≤ M^(K.degree c) := Nat.pow_le_pow_right hpos (le_max_right ..)
      _ ≤ B := hB
  have hw := K.source.generic_words (t:=t) hN
  exact ⟨hbase,hc.cache,hroom,hgap,hdata,hc.level.trans hcb,
    hw.1.trans hwords,hw.2.1.trans hwords,hw.2.2.trans hwords⟩

theorem cold_space_word [NeZero (p^(d+1))] (K : Kernel (p^(d+1))) {c h t k : ℕ}
    (hc : Capacity K c h z) (ht : t≤(z.val.n+2)^c) (hk : k≤(z.val.n+2)^c) :
    ColdSpace K c t k (2^RAM.wordBits z.val.n (K.degree c+2)-1) z :=
  cold_space K hc ht hk (Nat.le_sub_one_of_lt
    ((Nat.pow_le_pow_right (by omega : 0<z.val.n+2) (show K.degree c≤K.degree c+2 by omega)).trans_lt
      (RAM.word_fits _ (by omega))))

end
end BSV2.RAM.GridRun.Job.WideJob




