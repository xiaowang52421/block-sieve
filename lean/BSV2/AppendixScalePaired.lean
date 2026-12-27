import BSV2.AppendixScaleTransposeLayout

/-! Reuse the paired driver from row-major compact data, paying
two charged layout conversions and keeping all tables intact. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B L U G a d u o R : ℕ} {m : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {D : Grid.Layout I} {J : Finset (Fin G)} {S : Finset (Address I)}
  {C : Radix.Letters I} {Q : Pairs I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
  {X : D.Site × Fin U → V b L}
variable {P : Bank.Plan b}

def paired (D : Grid.Layout I) (W : PowerVec (ZMod b) E U) (rev : Bool)
    (X : D.Site × Fin U → V b L) :=
  gather D (Grid.action D.pairs W rev (inflate D X))

theorem pick_inflate (D : Grid.Layout I) (Y : Address I × Fin U → V b L) (j : Fin L) :
    (fun x => inflate D (gather D Y) x j) = Row.pick (Coding.strip U D.selected) (fun x => Y x j) := by
  funext x
  by_cases hx : x.1∈D.selected <;>
    simp only [inflate,gather,Row.pick,Coding.strip_mem,hx,dite_true,dite_false,ite_true,ite_false,
      Pi.zero_apply]

theorem paired_gather (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (Q : Pairs I) (hs : eligible S J) (hw : Whole J S) (rev : Bool)
    (Y : Address I × Fin U → V b L) :
    let D := Grid.Layout.restrictTo C Q hs
    paired D W rev (gather D Y)=gather D (Grid.selectedAction Q J S W rev Y) := by
  dsimp only
  let D := Grid.Layout.restrictTo C Q hs
  funext x j
  change Grid.action D.pairs W rev (inflate D (gather D Y)) (x.1.val,x.2) j =
    Grid.selectedAction Q J S W rev Y (x.1.val,x.2) j
  have hmat : Grid.matrix D.pairs W rev =
      let A := W.expandMatrix (partialOp (pairFamily Q) J)
      if rev then A.transpose else A := by
    simp only [Grid.matrix,D,Grid.Layout.restrictTo,partial_pair]
  have hA := Tensor.keeps W (pairFamily Q) hw
  have hclosed : Row.Closed (Grid.matrix D.pairs W rev) (Coding.strip U S) := by
    rw [hmat]
    cases rev
    · exact hA
    · exact hA.transpose
  unfold Grid.action Grid.selectedAction
  rw [pick_inflate D Y j]
  change (Grid.matrix D.pairs W rev).mulVec (Row.pick (Coding.strip U S) (fun x => Y x j)) _ = _
  rw [hclosed.apply]
  rw [hmat]

def pairedRegs (s : Mem) (U V L t o u d a : ℕ) (rev : Bool) :=
  frame s [U,V,L,t,o,u,d,a,rev.toNat]
def forwardArgs := [reg 1,reg 0,reg 5,reg 6]
def activeArgs := [reg 0,reg 2,reg 3,reg 4,reg 6,reg 7,reg 8]
def reverseArgs := [reg 0,reg 1,reg 6,reg 5]
def pairedCode (driver : Bank.Driver) := Cmd.seq (.call forwardArgs swap)
  (.seq (.call activeArgs (Grid.active driver)) (.call reverseArgs swap))
def pairedTime (P : Bank.Plan b) (D : Grid.Layout I) (U : ℕ) :=
  30+swapTime D.V U+Grid.charge P D U+swapTime U D.V

structure PairedRoom (P : Bank.Plan b) (D : Grid.Layout I) (B L U o u d a R : ℕ) : Prop where
  inner : Grid.Room P D B L U o d a R
  before : u+D.V*U≤d

namespace PairedRoom
variable (env : PairedRoom P D B L U o u d a R)
include env

theorem paired_ok [NeZero b] (s : Mem) (rev : Bool) (hp : P.Sound) (hr : P.ready m)
    (hl : Grid.Ledger D m o) (hx : Data (encoding D) m u X)
    (W : PowerVec (ZMod b) E U) :
    ∃ w, Cmd.Runs m (pairedRegs s U D.V L P.base o u d a rev)
        B (pairedTime P D U) w (pairedCode P.driver) ∧
      Bank.Protect d (a-d+D.V+R) u (D.V*U) m w ∧
      Data (encoding D) w u (paired D W rev X) := by
  let f := pairedRegs s U D.V L P.base o u d a rev
  have hbefore := env.before
  have hd := env.inner.rows
  have ha := env.inner.fits
  have hledger := env.inner.ledger
  have hcache := env.inner.cache
  have hbase := hp.header
  have hU := env.inner.rank
  have hV : D.V≤B := by omega
  have hdiv : d+D.V*U≤B := by rw [Nat.mul_comm];omega
  obtain ⟨v,hv,hvk,hvx⟩ := to_columns f env.inner.space (by omega) hdiv (Or.inl hbefore)
    hx hV hU
  have hrv := hp.stable hr hvk hcache
  have hlv := hl.left hvk hledger
  obtain ⟨z,hz,hzk,_,_,hzx⟩ := Grid.active_ok env.inner hp f rev hrv hlv W hvx
  have hdiv' : u+U*D.V≤B := by rw [Nat.mul_comm];omega
  have hdiv'' : Apart d (U*D.V) u (U*D.V) := by
    unfold Apart
    rw [Nat.mul_comm]
    exact Or.inr hbefore
  obtain ⟨w,hw,hwk,hwx⟩ := to_rows f env.inner.space (by omega) hdiv' hdiv'' hzx hV hU
  have haddr (m : Mem) : Runs m f B 1 u (reg 5) := slot_ok m 5 rfl (by omega)
  have hmid (m : Mem) : Runs m f B 1 d (reg 6) := slot_ok m 6 rfl (by omega)
  have hsize (m : Mem) : Runs m f B 1 U (reg 0) := slot_ok m 0 rfl hU
  have hrows (m : Mem) : Runs m f B 1 D.V (reg 1) := slot_ok m 1 rfl hV
  have arg₁ : Args m f B 8 [D.V,U,u,d] forwardArgs :=
    .cons (hrows m) (.cons (hsize m) (.cons (haddr m) (.cons (hmid m) .nil)))
  have arg₂ : Args v f B 14 [U,L,P.base,o,d,a,rev.toNat] activeArgs :=
    .cons (hsize v) (.cons (slot_ok v 2 rfl env.inner.space.lanes)
      (.cons (slot_ok v 3 (x:=P.base) rfl (by omega)) (.cons (slot_ok v 4 (x:=o) rfl (by omega))
        (.cons (hmid v) (.cons (slot_ok v 7 (x:=a) rfl (by omega))
          (.cons (slot_ok v 8 rfl (rev.toNat_le.trans (env.inner.base.trans' (by decide)))) .nil))))))
  have arg₃ : Args z f B 8 [U,D.V,d,u] reverseArgs :=
    .cons (hsize z) (.cons (hrows z) (.cons (hmid z) (.cons (haddr z) .nil)))
  have hrun := Cmd.seq_ok (Cmd.call_ok arg₁ hv) (Cmd.seq_ok (Cmd.call_ok arg₂ hz) (Cmd.call_ok arg₃ hw))
  refine ⟨w,hrun.mono (by unfold pairedTime;omega),?_,hwx⟩
  intro i hi hu
  have hmul : U*D.V=D.V*U := Nat.mul_comm ..
  have hin := (hzk i (by omega) (by omega)).trans (hvk i (by omega))
  exact (hwk _ (by omega)).trans hin

end PairedRoom

theorem paired_bound (P : Bank.Plan b) (C : Radix.Letters I) (Q : Pairs I) (hs : eligible S J) :
    pairedTime P (Grid.Layout.restrictTo C Q hs) U ≤
      52+173*U*S.card+shearWork U P.unitTime Q J S := by
  have h := Grid.partial_charge P C Q U hs
  unfold pairedTime swapTime
  change _ + (7+19*(S.card*U)) + _ + (7+19*(U*S.card)) ≤ _ 
  nlinarith only [h]

end BSV2.Appendix.Product.Machine.Scale.Compact
