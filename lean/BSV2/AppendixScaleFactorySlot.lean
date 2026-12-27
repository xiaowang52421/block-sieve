import BSV2.AppendixScaleFactory

/-! Decode the tag in memory, derive all physical pointers, and publish
one entry. The branch bodies do not depend on the number of layers. -/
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

def oneRegs (s : Mem) (d : Ports) (G F N V U p t e : ℕ) :=
  frame s [p,t,e,U,G,F,d.radix,d.gate,d.inv,d.front,N,V,d.rank,d.mask,offset G F N U]

def rowsAt := op .add (reg 0) (lit 1)
def factorsAt := op .add rowsAt (op .mul (reg 4) (reg 5))
def fullAt := op .add (reg 1) (reg 10)
def scratchAt := op .add fullAt (op .mul (reg 10) (reg 3))
def tableAt := op .add (reg 1) (reg 14)
def monoOperands := [reg 3,reg 4,reg 5,reg 6,rowsAt,factorsAt,reg 7,reg 8,reg 9,reg 1,
  fullAt,scratchAt,reg 10,reg 11,reg 12,tableAt,op .add tableAt (reg 11),reg 2]
def shearOperands := [reg 4,reg 6,rowsAt,reg 5,reg 1,reg 7,reg 13,tableAt,reg 10,reg 2]
def one (b l : ℕ) := Cmd.branch (Expr.load (reg 0))
  (.call shearOperands installShear) (.call monoOperands (installMono b l))

def Layer.time (b G' F N V U : ℕ) : Layer I E → ℕ
  | .mono .. => 61+installMonoTime b G' U N V
  | .shear .. => 27+installShearTime G' F N

structure Slot (d : Ports) (b B l G F N V U p t e : ℕ) : Prop where
  fit : Fit b 1 B l (2*U)
  stride : F≤B
  size : 0<N
  full : N≤B
  selected : V≤B
  record : p+width G F U ≤ d.directory
  entry : e+3≤d.tables
  lower : d.directory≤e
  first : d.tables≤t
  stop : t+pitch G F N V U≤B

theorem Room.slot (hr : Room d b B l G F N V U n) (hi : i<n) :
    Slot d b B l G F N V U (d.record G F U i) (d.block G F N V U i)
      (entryAt d.directory i) :=
  ⟨hr.fit,hr.stride,hr.size,hr.full,hr.selected,(hr.limits hi).1,(hr.limits hi).2.1,
    Nat.le_add_right ..,Nat.le_add_right ..,(hr.limits hi).2.2⟩

namespace Slot
variable (hr : Slot d b B l G F N V U p t e)
include hr

theorem mono_space :
    t+N+N*U+Axis.room U ≤ t+offset G F N U ∧
    t+offset G F N U+V+V*U ≤ t+pitch G F N V U ∧
    t+pitch G F N V U≤B := by
  have ha : N+N*U+Axis.room U≤offset G F N U := le_max_left ..
  have hb : V+V*U≤max (V+V*U) (Grid.reserved N) := le_max_left ..
  exact ⟨by omega,by unfold pitch;omega,hr.stop⟩

theorem shear_space :
    t+Grid.Clock.extent G F ≤ t+offset G F N U ∧
    t+offset G F N U+Grid.reserved N ≤ t+pitch G F N V U ∧
    t+pitch G F N V U≤B := by
  have ha : Grid.Clock.extent G F≤offset G F N U := le_max_right ..
  have hb : Grid.reserved N≤max (V+V*U) (Grid.reserved N) := le_max_right ..
  exact ⟨by omega,by unfold pitch;omega,hr.stop⟩

theorem bounds : p+1+G*F ≤ d.directory ∧ d.directory ≤ t ∧ e+3≤t ∧
    t+offset G F N U+V ≤ B ∧ 1≤B := by
  obtain ⟨_,hf,hs⟩ := hr.mono_space
  have hp := hr.record
  unfold width at hp
  have he := hr.entry
  have hd := hr.lower
  have ht := hr.first
  omega
end Slot

variable (hr : Slot d b B l G F (total I) S.card U p t e)
include hr

theorem mono_args (s : Mem) (h : Whole J S) (hc : Common W C h d m)
    (ha : d.radix+G ≤ d.directory) :
    Args m (oneRegs s d G F (total I) S.card U p t e) B 58
      [U,G,F,d.radix,p+1,p+1+G*F,d.gate,d.inv,d.front,t,t+total I,
        t+total I+total I*U,total I,S.card,d.rank,t+offset G F (total I) U,
        t+offset G F (total I) U+S.card,e] monoOperands := by
  let f := oneRegs s d G F (total I) S.card U p t e
  obtain ⟨hp,hd,he,hv,hB⟩ := hr.bounds
  obtain ⟨hs,_,_⟩ := hr.mono_space
  have hg := hc.gates
  have ha' := hc.inverse
  have hd' := hc.front
  have hq := hc.ranks
  have hU := hr.fit.arithmetic
  have aᵣ (i y : ℕ) (ht : f i=y) (hy : y≤B) := slot_ok m i (s:=f) ht hy
  have cU := aᵣ 3 U rfl (by omega)
  have cG := aᵣ 4 G rfl (by omega)
  have cF := aᵣ 5 F rfl hr.stride
  have cN := aᵣ 10 (total I) rfl hr.full
  have cV := aᵣ 11 S.card rfl hr.selected
  have ct := aᵣ 1 t rfl (by omega)
  have cr := add_ok (aᵣ 0 p rfl (by omega)) (lit_ok m f hB) (by omega)
  have cq := add_ok cr (mul_ok cG cF (by omega)) (by omega)
  have cp := add_ok ct cN (by omega)
  have ch := add_ok cp (mul_ok cN cU (by omega)) (by omega)
  have co := add_ok ct (aᵣ 14 (offset G F (total I) U) rfl (by omega)) (by omega)
  exact .cons cU (.cons cG (.cons cF (.cons (aᵣ 6 d.radix rfl (by omega))
    (.cons cr (.cons cq (.cons (aᵣ 7 d.gate rfl (by omega))
      (.cons (aᵣ 8 d.inv rfl (by omega)) (.cons (aᵣ 9 d.front rfl (by omega))
        (.cons ct (.cons cp (.cons ch (.cons cN (.cons cV
          (.cons (aᵣ 12 d.rank rfl (by omega)) (.cons co (.cons (add_ok co cV hv)
            (.cons (aᵣ 2 e rfl (by omega)) .nil)))))))))))))))))

theorem shear_args (s : Mem) (h : Whole J S) (hc : Common W C h d m)
    (ha : d.radix+G ≤ d.directory) :
    Args m (oneRegs s d G F (total I) S.card U p t e) B 24
      [G,d.radix,p+1,F,t,d.gate,d.mask,t+offset G F (total I) U,total I,e] shearOperands := by
  let f := oneRegs s d G F (total I) S.card U p t e
  obtain ⟨hp,hd,he,hv,hB⟩ := hr.bounds
  have hg := hc.gates
  have hm := hc.mapping.mask.room
  have hq := hc.ranks
  have aᵣ (i y : ℕ) (ht : f i=y) (hy : y≤B) := slot_ok m i (s:=f) ht hy
  have ct := aᵣ 1 t rfl (by omega)
  have cr := add_ok (aᵣ 0 p rfl (by omega)) (lit_ok m f hB) (by omega)
  have co := add_ok ct (aᵣ 14 (offset G F (total I) U) rfl (by omega)) (by omega)
  exact .cons (aᵣ 4 G rfl (by omega)) (.cons (aᵣ 6 d.radix rfl (by omega))
    (.cons cr (.cons (aᵣ 5 F rfl hr.stride) (.cons ct (.cons (aᵣ 7 d.gate rfl (by omega))
      (.cons (aᵣ 13 d.mask rfl (by omega)) (.cons co (.cons (aᵣ 10 (total I) rfl hr.full)
        (.cons (aᵣ 2 e rfl (by omega)) .nil)))))))))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
