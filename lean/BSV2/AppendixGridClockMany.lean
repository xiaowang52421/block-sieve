import BSV2.AppendixGridClockBatch

/-! Pass the scalar input count alongside the computed directory
arguments, first for all full packs and then the last partial pack. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}
variable [∀ i, DecidableEq (I i)]
variable {T : ∀ i, Sync.Match (I i)} {a' : ℕ}
variable {d l : ℕ} {J : Finset (Fin G)}
variable {P : Bank.Plan b} {e L z R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L}
open Boundary
variable {Y : Batch.Packs I b e k L}

def manyRegs (s : Mem) (r a a' F h G d j l e L t u z : ℕ) (p : Bool) (k : ℕ) :=
  runRegs (push s k) r a a' F h G d j l e L t u z p

def batchArgs := [reg 1,reg 0,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 8,reg 9,reg 11]
def batchReplay (driver : Bank.Driver) := Cmd.branch (reg 15)
  (.call (reg 15 :: addresses) (.call batchArgs (Batch.run driver))) .skip

def extended (s : Mem) (k e L t o₁ o₂ v a u z f : ℕ) (p : Bool) :=
  frame s [k,e,L,t,o₁,o₂,v,a,u,z,f,p.toNat]

theorem batchArgs_ok (m s : Mem) (p : Bool) {o₁ o₂ v f : ℕ}
    (hh : k ≤ B) (he : e ≤ B) (hL : L ≤ B) (ht : t ≤ B)
    (h₁ : o₁ ≤ B) (h₂ : o₂ ≤ B) (hv : v ≤ B) (ha : a ≤ B) (hu : u ≤ B)
    (hz : z ≤ B) (hb : 1 ≤ B) :
    Args m (extended s k e L t o₁ o₂ v a u z f p) B 22
      [e,k,L,t,o₁,o₂,v,a,u,z,p.toNat] batchArgs := by
  let q := extended s k e L t o₁ o₂ v a u z f p
  have hp : p.toNat ≤ B := by cases p <;> simp;omega
  exact .cons (Expr.slot_ok m 1 (s:=q) rfl he) (.cons (Expr.slot_ok m 0 rfl hh)
    (.cons (Expr.slot_ok m 2 rfl hL) (.cons (Expr.slot_ok m 3 rfl ht)
    (.cons (Expr.slot_ok m 4 rfl h₁) (.cons (Expr.slot_ok m 5 rfl h₂)
    (.cons (Expr.slot_ok m 6 rfl hv) (.cons (Expr.slot_ok m 7 rfl ha)
    (.cons (Expr.slot_ok m 8 rfl hu) (.cons (Expr.slot_ok m 9 rfl hz)
    (.cons (Expr.slot_ok m 11 rfl hp) .nil))))))))))

theorem batchReplay_ok [NeZero b] (s : Mem) (p : Bool) (r a a' d j : ℕ)
    (hx : Installed C T M J l m h F)
    (env : Multiple P G F (total I) B e k L h u z R) (hp : P.Sound) (hr : P.ready m)
    (hG : 0<G) (hN : 0<total I) (hb : Score.ceiling l G ≤ B)
    (A : PowerVec (ZMod b) E e) (hi : Batch.Stored C m u Y) :
    ∃ w, Cmd.Runs m (manyRegs s r a a' F h G d j l e L P.base u z p k) B
        (298+batchCost P C T M J l e k L) w (batchReplay P.driver) ∧
      Bank.Protect z (e*total I+total I+R) u (Batch.span k L e (total I)) m w ∧ P.ready w ∧
      Installed C T M J l w h F ∧
      Batch.Stored C w u (Batch.outcome (Clock.pairs M) (sink T J l) A p Y) := by
  let g := manyRegs s r a a' F h G d j l e L P.base u z p k
  have hk := Expr.slot_ok m 15 (s:=g) (x:=k) rfl env.count
  by_cases he : k=0
  · rw [he] at hk
    refine ⟨m,(Cmd.no_ok hk _ (Cube.skip_ok m g B)).mono (by omega),
      fun _ _ _ => rfl,hr,hx,fun i => ?_⟩
    have hi' := Batch.begins env.lanes i
    omega
  have hargs := addresses_ok (push s k) p r a a' d j hx (env.one he) hp hG hN hb
  let g' := extended g k e L P.base (firstAt h (total I) G F) (ledgerAt h (total I) G F)
    (hitAt h G F) (h+buildSize (total I) G F) u z (z+e*total I) p
  obtain ⟨w,hw,hy⟩ := hx.batch env hp hr g' p A hi
  obtain ⟨ht,h₁,h₂,hv,ha,hu,hz,_,_,_,_,hh,_,_⟩ := ((env.one he).room C T M J l).pointer hp hx.stored
  have hl := Nat.lt_two_pow_self.le.trans env.space.span
  have hgo := batchArgs_ok (f:=z+e*total I) m g p env.count env.rank hl ht
    h₁ h₂ hv ha hu hz (by omega)
  have ha' := Cmd.call_ok (.cons hk hargs) (Cmd.call_ok hgo hw)
  exact ⟨w,(Cmd.yes_ok hk he ha' _).mono (by omega),hy⟩

end BSV2.Appendix.Gen.Emit.Grid.Clock
