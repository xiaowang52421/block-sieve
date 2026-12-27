import BSV2.AppendixScaleAxisAddress

/-! A single enabled factor is applied in the extension ring before
advancing the source address and the radix weight. -/
namespace BSV2.Appendix.Product.Machine.Scale.Axis
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B U l a d u h r q F G c g : ℕ} {m : Mem}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
  {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Mono (I i) E}
  {J : Finset (Fin G)}

namespace Setup
variable (env : Setup b B l U G F (total I) c h)
include env

theorem accumulate_ok [Fact (1<b)] (s : Mem) (i : Fin G) (x : Address I)
    (hi : Input W C M J m r F u q g a d c) (hs : State W C M J x m h i.val) :
    ∃ v, Cmd.Runs m (loopRegs s U G F r u q g a d h (Radix.code C x).val i.val)
        B (35+updateTime b U) v (accumulate b l) ∧ Keeps (h+2) (U+constSize U) m v ∧
      Vector v (h+2) (spread 1 (W.encode (multiplier (Mono.mask M J) x (i.val+1)))) := by
  let z := loopRegs s U G F r u q g a d h (Radix.code C x).val i.val
  obtain ⟨hc,hh,_,_,hb⟩ := env.limits
  have hact := (env.basic s i x hi).2.2.2
  by_cases ht : i∈J
  · have ha := hi.inverse
    have hd := hi.front
    have hf := hi.rows.end_le i (x i)
    have c₁ := slot_ok m 1 (s:=z) (x:=U) rfl (show U≤B by omega)
    have c₆ := slot_ok m 6 (s:=z) (x:=q) rfl (show q≤B by omega)
    have c₈ := slot_ok m 8 (s:=z) (x:=a) rfl (show a≤B by omega)
    have c₉ := slot_ok m 9 (s:=z) (x:=d) rfl (show d≤B by omega)
    have hletter := (env.read_letter s i x hi hs.radix).2
    have hfactor : Runs m z B 19 (q+slot C F i (x i)*U) factorAt :=
      add_ok c₆ (mul_ok hletter c₁ (by omega)) (by omega)
    have hbuf := add_ok (env.basic s i x hi).1 (lit_ok m z hb) (by omega)
    obtain ⟨v,hv,hk,hp⟩ := update_ok z env.fit (by omega) (by omega) (by omega) hh
      hi.tables (hi.rows.coeff i (x i)) hs.packed
    have hcall := Cmd.call_ok (.cons c₁ (.cons c₈ (.cons c₉ (.cons hfactor
      (.cons hbuf .nil))))) hv
    refine ⟨v,(Cmd.yes_ok hact ((hi.mask.set i).mpr ht) hcall .skip).mono (by omega),hk,?_⟩
    simpa only [multiplier_next,Mono.mask,ite_eq_left ht] using hp
  · rw [of_not_not (mt (hi.mask.set i).mp ht)] at hact
    refine ⟨m,(Cmd.no_ok hact _ (Cube.skip_ok m z B)).mono (by omega),Keeps.refl _ _ _,?_⟩
    simpa only [multiplier_next,Mono.mask,ite_eq_right ht,Mono.idle,one_mul] using hs.packed

theorem record_ok (s : Mem) (i : Fin G) (x : Address I)
    (hi : Input W C M J m r F u q g a d c)
    (hx : m h=sourcePart C (shifted M J x) i.val) (hs : m (h+1)=base I i.val) :
    ∃ v, Cmd.Runs m (loopRegs s U G F r u q g a d h (Radix.code C x).val i.val)
        B 46 v record ∧ Keeps h 2 m v ∧
      v h=sourcePart C (shifted M J x) (i.val+1) ∧ v (h+1)=base I (i.val+1) := by
  let z := loopRegs s U G F r u q g a d h (Radix.code C x).val i.val
  let y := sourcePart C (shifted M J x) (i.val+1)
  let v := write m h y
  have hN := Nat.zero_lt_of_lt (Radix.code C x).isLt
  have hb := env.before
  have hh := env.limits.2.1
  have hsize := env.size
  have ⟨_,hprod,_⟩ := positions hN i
  have hsum : y≤B := (source_lt C (shifted M J x) (i.val+1)).le.trans hsize
  have hsrc := env.read_src s i x hi hs
  have hstride := env.read_stride s i x hi hs
  have haddr := (env.basic s i x hi).1
  have hprefix := read_ok haddr hx ((source_lt C (shifted M J x) i.val).le.trans hsize)
  have hnext : Runs m z B 31 y
      (op .add (Expr.load (reg 10)) (op .mul actual Axis.stride)) := by
    change sourcePart C (shifted M J x) (i.val+1)≤B at hsum
    rw [source_next C (shifted M J x) i] at hsum
    have hm := mul_ok hsrc hstride (show (C i (shifted M J x i)).val*base I i.val≤B by omega)
    change Runs m z B 31 (sourcePart C (shifted M J x) (i.val+1)) _
    rw [source_next C (shifted M J x) i]
    exact add_ok hprefix hm hsum
  have hkeep : Keeps h 2 m v := fun j hj => by
    simp [v,write,show j≠h by omega]
  have hiv := hi.transfer (fun j hj => hkeep _ (Or.inl (by omega)))
  have hsv : v (h+1)=base I i.val := by simpa [v,write,show h+1≠h by omega] using hs
  have hvbasic := env.basic s i x hiv
  have hweight := mul_ok (env.read_stride s i x hiv hsv) hvbasic.2.2.1 (hprod.trans hsize)
  let w := write v (h+1) (base I i.val*Radix.sizes I i)
  have hwkeep : Keeps h 2 v w := fun j hj => by
    simp [w,write,show j≠h+1 by omega]
  refine ⟨w,Cmd.seq_ok (Cmd.store_ok haddr hnext) (Cmd.store_ok hvbasic.2.1 hweight),
    hkeep.trans hwkeep,?_,?_⟩
  · simp [w,v,y,write]
  · simp [w,write,base_next]

end Setup
end BSV2.Appendix.Product.Machine.Scale.Axis
