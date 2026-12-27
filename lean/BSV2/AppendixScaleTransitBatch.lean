import BSV2.AppendixScaleFactoryGenerated

/-! A single transposition at the boundary of a batch converts
[group,site,coordinate] to [group,coordinate,site] or vice versa. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize Back flat_parts flat_lt flat_cover Physical)
variable {b B L G U N k a u r q : ℕ} {m v w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] {D : Grid.Layout I}
  {C : Radix.Letters I}
variable {H K d : ℕ}

def batchRegs (s : Mem) (H K a d k : ℕ) := frame s [H,K,a,d,k]
def delta := op .mul (reg 0) (op .mul (reg 1) (reg 2))
def swapGroup := Cmd.call [reg 1,reg 2,op .add (reg 3) delta,op .add (reg 4) delta] swap
def exchange := Cmd.repeatN (reg 4) swapGroup
def exchangeTime (k H K : ℕ) := 3+k*(30+19*(H*K))

def Slabs (m : Mem) (a : ℕ) (X : Fin k → Fin H → Fin K → V b L) :=
  ∀ i : Fin k, Slab m (a+i.val*(H*K)) (X i)

theorem exchange_ok (s : Mem) (hs : Planes.Space b L B) (hh : H≤B) (hk : K≤B) (hc : k≤B)
    (ha : a+k*(H*K)≤B) (hd : d+k*(H*K)≤B) (hp : Apart a (k*(H*K)) d (k*(H*K)))
    {X : Fin k → Fin H → Fin K → V b L} (hx : Slabs m a X) :
    ∃ v, Cmd.Runs m (batchRegs s H K a d k) B (exchangeTime k H K) v exchange ∧
      Keeps d (k*(H*K)) m v ∧ Slabs v d (fun i j x => X i x j) := by
  let g := batchRegs s H K a d k
  let Inv := fun j v => Keeps d (k*(H*K)) m v ∧
    ∀ i : Fin k, i.val < j → Slab v (d+i.val*(H*K)) (fun y x => X i x y)
  have init : Inv 0 m := ⟨Keeps.refl _ _ _,fun _ he => (Nat.not_lt_zero _ he).elim⟩
  unfold Apart at hp
  have step (j : ℕ) (hj : j<k) (v : Mem) (hv : Inv j v) :
      ∃ w, Cmd.Runs v (push g j) B (20+swapTime H K) w swapGroup ∧ Inv (j+1) w := by
    let i : Fin k := ⟨j,hj⟩
    have he : i.val=j := rfl
    have hlim := Nat.mul_le_mul_right (H*K) hj
    rw [Nat.succ_mul] at hlim
    have hinput : Slab v (a+j*(H*K)) (X i) := by
      intro x y
      have hlt := flat_lt x.isLt y.isLt
      rw [hv.1 _ (by omega)]
      exact hx i x y
    obtain ⟨w,hw,hwk,hout⟩ := swap_ok (d:=d+j*(H*K)) (push g j) hs
      (by omega) (by omega) (by unfold Apart;omega) hinput hh hk
    have ah := slot_ok v 1 (s:=push g j) (x:=H) rfl hh
    have ak := slot_ok v 2 (s:=push g j) (x:=K) rfl hk
    have aj := slot_ok v 0 (s:=push g j) (x:=j) rfl (show j≤B by omega)
    have dv := mul_ok aj (mul_ok ah ak (by omega)) (by omega)
    have aa := add_ok (slot_ok v 3 (s:=push g j) (x:=a) rfl (by omega)) dv (by omega)
    have ad := add_ok (slot_ok v 4 (s:=push g j) (x:=d) rfl (by omega)) dv (by omega)
    have args := Cmd.call_ok (.cons ah (.cons ak (.cons aa (.cons ad .nil)))) hw
    refine ⟨w,args,hv.1.trans (hwk.subset (by omega) (by omega)),fun i' hi' => ?_⟩
    rcases eq_or_ne i' i with h|h
    · exact h.symm ▸ hout
    have hne : i'.val≠i.val := mt Fin.ext h
    have hlt : i'.val < j := by omega
    have hbefore := Nat.mul_le_mul_right (H*K) hlt
    rw [Nat.succ_mul] at hbefore
    intro y x
    have hold := flat_lt y.isLt x.isLt
    rw [Nat.mul_comm K H] at hold
    rw [hwk _ (Or.inl (by omega))]
    exact hv.2 i' hlt y x
  have hn := slot_ok m 4 (s:=g) (x:=k) rfl hc
  obtain ⟨v,hv,hk',hout⟩ := Cmd.repeat_const hn Inv init step
  refine ⟨v,hv.mono (by unfold exchangeTime swapTime;exact le_of_eq (by ring)),hk',fun i => ?_⟩
  change Slab v (d+i.val*(K*H)) (fun j x => X i x j)
  rw [Nat.mul_comm K H]
  exact hout i i.isLt

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Transit
