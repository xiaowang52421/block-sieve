import BSV2.AppendixScaleFactoryAxisSet

/-! The first portion compiles a gate row and an all-one site mask
in the same frame used by the restricted portion. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {b B U l G F N t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {xs : List (Layer I E)} {P : Bank.Plan b} {L u z f R k : ℕ}
variable {T : ∀ i, Sync.Match (I i)} {a j D ell o g p₀ : ℕ}

namespace Slice

theorem allMask_ok {V : ℕ} (s : Mem) (q : Replay) (neg flip : Bool)
    (hr : SelectRoom P d B L l G F (total I) V U xs.length u z f R k t o g D j ell)
    (hx : Seed W C T d F a t m xs) :
    ∃ v, Cmd.Runs m (signedRegs s d q G F (total I) U xs.length a t o g D j ell neg)
        B (24+Grid.Clock.Mirror.scanTime G F (total I)) v (allMask flip) ∧
      Keeps t (d.inv-t) m v ∧
      Source W C (whole_univ ((entire flip).axes (chunk G D j))) d v ∧
      Records W C d.raw F v xs := by
  let y := signedRegs s d q G F (total I) U xs.length a t o g D j ell neg
  let J := (entire flip).axes (chunk G D j)
  obtain ⟨ht,ho,hg,hu,hz,hb⟩ := hr.lower
  have hgate := hr.off
  have hmask := hr.mask
  unfold Grid.Score.maskAt at hmask
  have hstop : d.mask+total I=d.inv := by omega
  have hsep : d.gate+G=d.mask := by omega
  have hN := hr.core.full.map.ready.build.size
  have hd := hr.chunkSize
  have hj := hr.chunkIndex
  have hend := chunk_end hd hj
  have hj' := hj.trans_le (Nat.div_le_self G D)
  obtain ⟨v,hv,hvk,hbit⟩ := Grid.Score.mark_ok m y flip hd hj (by omega : d.gate+G≤B)
  have ha : Args m y B 8 [G,d.gate,D,j] [reg 12,reg 16,reg 28,reg 29] :=
    .cons (slot_ok m 12 (x:=G) rfl (by omega)) (.cons (slot_ok m 16 (x:=d.gate) rfl (by omega))
      (.cons (slot_ok m 28 (x:=D) rfl (by omega)) (.cons (slot_ok m 29 (x:=j) rfl (by omega)) .nil)))
  obtain ⟨w,hw,hwk,hm⟩ := Grid.Sweep.ones_ok C (fun i => Pairing.trivial (I i)) J y v
    (by omega : d.mask+total I≤B) (by omega)
  have harg : Args v y B 4 [d.mask,total I] [reg 18,reg 14] :=
    .cons (slot_ok v 18 (x:=d.mask) rfl (by omega)) (.cons (slot_ok v 14 (x:=total I) rfl (by omega)) .nil)
  have keep : Keeps t (d.inv-t) m w := by
    intro i hi
    rw [hwk _ (by omega),hvk _ (by omega)]
  have hrec : Records W C d.raw F w xs :=
    (Records.promote (d:={d.raw with rank := t}) (hx.records.rank t) hr.entries
      (show t≤d.inv by omega) (v:=w) (fun i hi => keep i (Or.inl hi))).rank d.rank
  have hf := hx.front
  rw [hstop] at hm
  refine ⟨w,(Cmd.seq_ok (Cmd.call_ok ha hv) (Cmd.call_ok harg hw)).mono
    (allMask_time ..),keep,⟨hm,by omega,?_,hx.polynomial.transfer keep (Or.inl hf),
    by omega⟩,hrec⟩
  intro i
  rw [hwk _ (Or.inl ((Nat.add_lt_add_left i.isLt _).trans_eq hsep)),hbit]
  cases flip <;> rfl

end Slice

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

