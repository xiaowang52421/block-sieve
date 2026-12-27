import BSV2.AppendixScaleFactoryLoop

/-! A variable-length mixed directory is constructed by the same
repeatN command for all input lists. It preserves both the prefix of
input parameters and the entire suffix containing all data groups. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
variable {b B U l G F N V t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {x : Layer I E} {xs : List (Layer I E)} {ts : List (Ticket I E)}

def Records (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (d : Ports) (F : ℕ) (m : Mem) (xs : List (Layer I E)) : Prop :=
  ∀ i, ∀ hi : i<xs.length, xs[i].Raw W C d F (d.record G F U i) m

def Untouched (a z : ℕ) (m v : Mem) : Prop := ∀ i, i < a ∨ z ≤ i → v i=m i

theorem install_ok [Fact (1<b)] (s : Mem) (q : Replay) (h : Whole J S)
    (hr : Room d b B l G F (total I) S.card U xs.length)
    (hc : Common W C h d m) (hx : Records W C d F m xs) :
    ∃ v, Cmd.Runs m (regs s d q G F (total I) S.card U xs.length)
        B (installTime b F (total I) S.card U xs) v (install b l) ∧
      Untouched d.directory (d.block G F (total I) S.card U xs.length) m v ∧
      BuildInventory W C h (tickets d F (total I) S.card U xs) v d.directory d.tables
        (d.block G F (total I) S.card U xs.length) := by
  let f := regs s d q G F (total I) S.card U xs.length
  let ts := tickets d F (total I) S.card U xs
  let block := d.block G F (total I) S.card U
  let cost := fun x : Layer I E => x.time b G F (total I) S.card U
  let charge := fun i => if hi : i<xs.length then 42+cost xs[i] else 0
  let Inv := fun i v => Untouched d.directory (block i) m v ∧
    BuildInventory W C h (ts.take i) v d.directory d.tables (block i)
  have hlen : ts.length=xs.length := tickets_length
  have hd := hr.entries
  have hb := hr.stop
  unfold entryAt at hd
  unfold Ports.block at hb
  have hinit : Inv 0 m := by
    refine ⟨fun _ _ => rfl,?_⟩
    simp only [List.take_zero,block,Ports.block,Nat.zero_mul,Nat.add_zero]
    exact BuildInventory.empty h (by omega) le_rfl
  have hstep (i : ℕ) (hi : i<xs.length) (v : Mem) (hv : Inv i v) :
      ∃ w, Cmd.Runs v (push f i) B (charge i) w (visitLayer b l) ∧ Inv (i+1) w := by
    have hkeep : ∀ j < d.directory, v j=m j := fun j hj => hv.1 _ (Or.inl hj)
    have hcv := hc.retain h hkeep
    have hslot := hr.slot hi
    have hp := hslot.record
    unfold width at hp
    have x := (hx i hi).retain (by omega) hkeep
    have args := visit_args s q h hr hi hcv x.radix
    have htake : (ts.take i).length=i := by
      rw [List.length_take,hlen,min_eq_left hi.le]
    have hslot' : Slot d b B l G F (total I) S.card U (d.record G F U i) (block i)
        (entryAt d.directory (ts.take i).length) := by rw [htake];exact hslot
    obtain ⟨w,hw,hk,hout⟩ := one_ok (push f i) h hslot' hcv x hv.2
    rw [htake] at hw hk
    have hi' : i<ts.length := by omega
    have hnext : block (i+1)=block i+pitch G F (total I) S.card U := block_step ..
    refine ⟨w,?_,?_,?_⟩
    · dsimp only [charge]
      rw [dite_eq_left hi]
      exact Cmd.call_ok args hw
    · intro j hj
      have he := hslot.entry
      have ht : d.tables≤block i := hslot.first
      have hlo := hslot.lower
      exact (hk j (by omega) (by omega)).trans (hv.1 j (by omega))
    · have hticket : ts[i]=xs[i].ticket (block i+offset G F (total I) U) S.card :=
        ticket_at hi
      rw [List.take_succ_eq_append_getElem hi',hticket,hnext]
      exact hout
  have hn := slot_ok m 7 (s:=f) (x:=xs.length) rfl (show xs.length≤B by omega)
  obtain ⟨v,hv,hk,hout⟩ := Cmd.repeat_inv hn Inv charge hinit hstep
  have hsum : ∑ i ∈ range xs.length, (charge i+3)=(xs.map fun x => 45+cost x).sum := by
    rw [← sum_entries xs (fun x => 45+cost x)]
    refine sum_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    simp only [charge,dite_eq_left hi']
    omega
  have he : ts.take xs.length=ts := by rw [← hlen,List.take_length]
  rw [he] at hout
  refine ⟨v,hv.mono ?_,hk,hout⟩
  rw [hsum]
  change 1+(2+_)≤3+(xs.map fun x => 45+cost x).sum
  omega

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
