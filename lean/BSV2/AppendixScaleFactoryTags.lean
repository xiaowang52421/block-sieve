import BSV2.AppendixScaleFactorySynchronized

/-! The layer count is twice the tick count. Fill record tags directly
from the loop counter, leaving every payload word untouched. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
variable {b B U l G F N t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {d : Ports} {xs : List (Layer I E)} {P : Bank.Plan b} {L u z f R k : ℕ}
open Grid.Clock (extent Rows)
open Grid.Clock.Mirror (weights)
variable {T : ∀ i, Sync.Match (I i)} {a j D ell o g : ℕ}
open Grid.Moves (inverseAt)
variable {p₀ : ℕ}
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}

def tagSlot := op .add (reg 20) (op .mul (reg 0) (reg 22))
def tagBody := Cmd.store tagSlot (op .mod (reg 0) (lit 2))
def tagAll := Cmd.repeatN (reg 6) tagBody
def tagTime (n : ℕ) := 3+24*n

structure Headers (d : Ports) (G F U n : ℕ) (m v : Mem) : Prop where
  elsewhere : ∀ i, (∀ j<n, i≠d.record G F U j) → v i=m i
  value : ∀ i<n, v (d.record G F U i)=i%2

theorem record_next (d : Ports) (G F U i : ℕ) :
    d.record G F U (i+1)=d.record G F U i+width G F U := by
  unfold Ports.record
  rw [Nat.succ_mul,Nat.add_assoc]

theorem record_step (d : Ports) (G F U : ℕ) {i j : ℕ} (hi : i<j) :
    d.record G F U i+width G F U ≤ d.record G F U j :=
  Ports.record_bound le_rfl hi

theorem record_strict (d : Ports) (G F U : ℕ) {i j : ℕ} (hi : i<j) :
    d.record G F U i < d.record G F U j := by
  have h := record_step d G F U hi
  unfold width at h
  omega

theorem Headers.keeps (h : Headers d G F U n m v) : Keeps d.input (n*width G F U) m v := by
  intro i hi
  apply h.elsewhere
  intro j hj
  have he := record_strict d G F U hj
  unfold Ports.record at he ⊢
  omega

theorem Headers.payload (h : Headers d G F U n m v)
    (hl : d.record G F U i<t) (hu : t<d.record G F U i+width G F U) : v t=m t := by
  apply h.elsewhere
  intro j _
  by_cases hj : i<j
  · exact ne_of_lt (hu.trans_le (record_step d G F U hj))
  have he := Nat.mul_le_mul_right (width G F U) (show j ≤ i by omega)
  unfold Ports.record at hl ⊢
  omega

theorem tag_ok (m s : Mem) (hn : s 6=2*n) (hp : s 19=d.input) (hw : s 21=width G F U)
    (he : d.record G F U (2*n)≤B) (hb : 2≤B) :
    ∃ v, Cmd.Runs m s B (tagTime n) v tagAll ∧ Headers d G F U (2*n) m v := by
  have hpos : 0<width G F U := by unfold width;omega
  have hcnt : 2*n≤2*n*width G F U := Nat.le_mul_of_pos_right _ hpos
  have hl := he
  unfold Ports.record at hl
  have hinit : Headers d G F U 0 m m :=
    ⟨fun _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have hstep (i : ℕ) (hi : i<2*n) (v : Mem) (hv : Headers d G F U i m v) :
      ∃ w, Cmd.Runs v (push s i) B 9 w tagBody ∧ Headers d G F U (i+1) m w := by
    have hbound := Ports.record_bound he hi
    unfold Ports.record at hbound
    have c₀ := slot_ok v 0 (s:=push s i) (x:=i) rfl (show i≤B by omega)
    have cp := slot_ok v 20 (s:=push s i) hp (show d.input≤B by omega)
    have cw := slot_ok v 22 (s:=push s i) hw (show width G F U≤B by omega)
    have ca : Runs v (push s i) B 5 (d.record G F U i) tagSlot := add_ok cp (mul_ok c₀ cw (by omega)) (by omega)
    have cv := mod_ok c₀ (lit_ok v (push s i) hb) (by decide)
    refine ⟨_,Cmd.store_ok ca cv,fun j hj => ?_,fun j hj => ?_⟩
    · rw [write,ite_eq_right (hj i (by omega))]
      exact hv.elsewhere j (fun l hl => hj l (by omega))
    rcases eq_or_ne j i with h|h
    · subst j
      exact ite_eq_left rfl
    have hji : j < i := by omega
    rw [write,ite_eq_right (ne_of_lt (record_strict d G F U hji))]
    exact hv.value j hji
  obtain ⟨v,hv,hout⟩ := Cmd.repeat_const (slot_ok m 6 hn (show 2*n≤B by omega))
    (fun i => Headers d G F U i m) hinit hstep
  exact ⟨v,hv.mono (by unfold tagTime;omega),hout⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
