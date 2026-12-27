import BSV2.AppendixProductLevel
import BSV2.RAMArrays
import BSV2.RAMArgs

/-! Each field or polynomial coefficient is one actual word of L
lanes. Operands of the Boolean formulas are saved before use. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}

def Gets (m s : Mem) (B t : ℕ) (x : V b L) (e : Expr) :=
  ∃ y, Runs m s B t y e ∧ Rep x y

theorem Gets.mono (he : Gets m s B t x e) (ht : t≤u) : Gets m s B u x e := by
  obtain ⟨x,hv,hr⟩ := he
  exact ⟨x,hv.mono ht,hr⟩

theorem Gets.yes (hg : Runs m s B t y g) (hy : y ≠ 0) (he : Gets m s B u x e) (f : Expr) :
    Gets m s B (t+(1+u)) x (branch g e f) := by
  obtain ⟨v,hv,hx⟩ := he
  exact ⟨v,yes_ok hg hy hv _,hx⟩

theorem Gets.no (hg : Runs m s B t 0 g) (e : Expr) (hf : Gets m s B u x f) :
    Gets m s B (t+(1+u)) x (branch g e f) := by
  obtain ⟨v,hv,hx⟩ := hf
  exact ⟨v,no_ok hg _ hv,hx⟩

def mixCost (b : ℕ) := 2+opCost b 1 1
def mix (k : ℕ) (op : ZMod b → ZMod b → ZMod b) (e f : Expr) :=
  save e (save (reindex f Nat.succ) (binary (k+2) op (reg 1) (reg 0)))
def addE (b k : ℕ) := mix k (fun x y : ZMod b => x+y)
def subE (b k : ℕ) := mix k (fun x y : ZMod b => x-y)
def mulE (b k : ℕ) := mix k (fun x y : ZMod b => x*y)
def zeroE (k : ℕ) := broadcast k (lit 0)

variable [NeZero b] (hs : Space b L B) (hk : s k=L)
include hs hk

theorem mix_ok (op : ZMod b → ZMod b → ZMod b)
    (he : Gets m s B t x e) (hf : Gets m s B u x' f) :
    Gets m s B (t+u+mixCost b) (fun i => op (x i) (x' i)) (mix k op e f) := by
  obtain ⟨a,ha,hr⟩ := he
  obtain ⟨d,hd,ht⟩ := hf
  have hf' : Runs m (push s a) B u d (reindex f Nat.succ) := by
    unfold Runs
    rw [reindex_eval f m (push s a) s Nat.succ (fun _ => rfl)]
    exact hd
  let g := push (push s a) d
  have h₁ := slot_ok m 1 (s:=g) rfl (result_le ha)
  have h₂ := slot_ok m 0 (s:=g) rfl (result_le hd)
  obtain ⟨v,hv,hx⟩ := binary_ok hs (k:=k+2) (s:=g) hk op hr ht h₁ h₂
  exact ⟨v,(save_ok ha (save_ok hf' hv)).mono (by unfold mixCost;omega),hx⟩

theorem addE_ok (he : Gets m s B t x e) (hf : Gets m s B u x' f) :
    Gets m s B (t+u+mixCost b) (x+x') (addE b k e f) :=
  mix_ok hs hk (fun x y => x+y) he hf

theorem subE_ok (he : Gets m s B t x e) (hf : Gets m s B u x' f) :
    Gets m s B (t+u+mixCost b) (x-x') (subE b k e f) :=
  mix_ok hs hk (fun x y => x-y) he hf

theorem mulE_ok (he : Gets m s B t x e) (hf : Gets m s B u x' f) :
    Gets m s B (t+u+mixCost b) (x*x') (mulE b k e f) :=
  mix_ok hs hk (fun x y => x*y) he hf

theorem broadcast_gets {d : ZMod b} (he : Runs m s B t d.val e) :
    Gets m s B (t+9) (fun _ : Fin L => d) (broadcast k e) :=
  ⟨_,broadcast_ok hs hk he,uniform_rep ..⟩

theorem zeroE_ok (m : Mem) : Gets m s B 10 (0 : V b L) (zeroE k) :=
  broadcast_gets hs hk (d:=0) (show Runs _ _ _ 1 _ _ by
    rw [ZMod.val_zero];exact lit_ok m s (Nat.zero_le _))


end BSV2.Appendix.Product.Machine
