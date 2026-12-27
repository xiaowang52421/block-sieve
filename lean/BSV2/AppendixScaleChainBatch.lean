import BSV2.AppendixScaleWalk

/-! One directory and one scratch region serve every full SIMD group.
In particular the directory is never regenerated inside the group loop. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B L U l G a d u z f R e k : ℕ} {m : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {P : Bank.Plan b}
variable {ts : List (Ticket I E)}

theorem Inventory.weaken {u' : ℕ} (h : Whole J S) (hi : Inventory W C h ts m e u) (hu : u≤u') :
    Inventory W C h ts m e u' := by
  exact ⟨hi.bound.trans hu,hi.words,fun i => by
    have hb := hi.booked i
    generalize ts.get i = x at hb ⊢
    cases x with
    | mono M t p => exact ⟨hb.1.trans hu,hb.2.1.trans hu,hb.2.2⟩
    | shear Q o => exact ⟨hb.1.trans hu,hb.2⟩⟩

structure BatchRoom (P : Bank.Plan b) (B L l U N V a d u z f R k : ℕ) : Prop where
  fit : Fit b L B l (2*U)
  inverse : a+U≤u
  front : d+U≤u
  cache : P.stop≤u
  data : u+k*(V*U)≤z
  mono : z+area V U≤B
  columns : z+U*V≤f
  paired : f+V+R≤B
  widths : Grid.Clock.capacity P N R
  count : k≤B

def manyWalkRegs (s : Mem) (U V L a d t e n u z f : ℕ) (rev : Bool) (k : ℕ) :=
  frame s [U,V,L,a,d,t,e,n,u,z,f,rev.toNat,k]
def groupData := op .add (reg 9) (op .mul (reg 0) (op .mul (reg 2) (reg 1)))
def groupWalkArgs := [reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 8,groupData,reg 10,reg 11,reg 12]
def manyWalk (b l : ℕ) (driver : Bank.Driver) :=
  Cmd.repeatN (reg 12) (.call groupWalkArgs (walk b l driver))
def activeWalk (b l : ℕ) (driver : Bank.Driver) :=
  Cmd.branch (reg 1) (manyWalk b l driver) .skip

noncomputable def manyWalkTime (P : Bank.Plan b) (U : ℕ) (J : Finset (Fin G))
    (S : Finset (Address I)) (ts : List (Ticket I E)) (k : ℕ) :=
  3+k*(33+walkTime P U J S ts)
noncomputable def activeWalkTime (P : Bank.Plan b) (U : ℕ) (J : Finset (Fin G))
    (S : Finset (Address I)) (ts : List (Ticket I E)) (k : ℕ) :=
  if S.card=0 then 3 else 2+manyWalkTime P U J S ts k

namespace BatchRoom
variable (env : BatchRoom P B L l U (total I) S.card a d u z f R k)
include env

omit [∀ i, DecidableEq (I i)] in
theorem group (i : Fin k) : ReplayRoom P B L l U (total I) S.card a d (u+i.val*(S.card*U)) z f R :=
  ⟨env.fit,env.inverse.trans (Nat.le_add_right ..),env.front.trans (Nat.le_add_right ..),
    env.cache.trans (Nat.le_add_right ..),(next_le u _ i).trans env.data,env.mono,env.columns,
    env.paired,env.widths⟩

omit [∀ i, DecidableEq (I i)] in
theorem group_args [NeZero b] (s : Mem) (rev : Bool) (hp : P.Sound)
    (n : ℕ) (he : e+n*3≤u) (i : Fin k) :
    Args m (push (manyWalkRegs s U S.card L a d P.base e n u z f rev k) i.val) B 30
      [U,S.card,L,a,d,P.base,e,n,u+i.val*(S.card*U),z,f,rev.toNat] groupWalkArgs := by
  let g := push (manyWalkRegs s U S.card L a d P.base e n u z f rev k) i.val
  have hdata := env.data
  have hpeak := env.mono
  have hcols := env.columns
  have hpair := env.paired
  have hinv := env.inverse
  have hfront := env.front
  have hcache := env.cache
  have hbase := hp.header
  have hk := i.isLt.trans_le env.count
  have hU := env.fit.arithmetic
  have hg := (env.group i).data
  have c₀ := slot_ok m 0 (s:=g) (x:=i.val) rfl hk.le
  have c₁ := slot_ok m 1 (s:=g) (x:=U) rfl (show U≤B by omega)
  have c₂ := slot_ok m 2 (s:=g) (x:=S.card) rfl (show S.card≤B by omega)
  have c₉ := slot_ok m 9 (s:=g) (x:=u) rfl (show u≤B by omega)
  have c₁₂ := slot_ok m 12 (s:=g) (x:=rev.toNat) rfl (rev.toNat_le.trans (by omega : 1≤B))
  have cdata : Runs m g B 7 (u+i.val*(S.card*U)) groupData :=
    add_ok c₉ (mul_ok c₀ (mul_ok c₂ c₁ (by omega)) (by omega)) (by omega)
  exact .cons c₁ (.cons c₂ (.cons (slot_ok m 3 rfl env.fit.space.lanes)
    (.cons (slot_ok m 4 (x:=a) rfl (by omega)) (.cons (slot_ok m 5 (x:=d) rfl (by omega))
      (.cons (slot_ok m 6 (x:=P.base) rfl (by omega)) (.cons (slot_ok m 7 (x:=e) rfl (by omega))
        (.cons (slot_ok m 8 (x:=n) rfl (by omega))
          (.cons cdata (.cons (slot_ok m 10 (x:=z) rfl (by omega))
            (.cons (slot_ok m 11 (x:=f) rfl (by omega)) (.cons c₁₂ .nil)))))))))))

theorem many_walk_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hp : P.Sound) (hr : P.ready m) (ht : Tables m a d U W.relation)
    (hi : Inventory W C h ts m e u)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : Groups (encoding (home C h)) m u (fun i => gather (home C h) (Y i))) :
    ∃ w, Cmd.Runs m (manyWalkRegs s U S.card L a d P.base e ts.length u z f rev k)
        B (manyWalkTime P U J S ts k) w (manyWalk b l P.driver) ∧
      Bank.Protect z (footprint S.card U z f R) u (k*(S.card*U)) m w ∧
      Groups (encoding (home C h)) w u (fun i => gather (home C h)
        (evaluate (oriented rev (chainMatrix W J (ts.map Ticket.piece))) (Y i))) := by
  let g := manyWalkRegs s U S.card L a d P.base e ts.length u z f rev k
  let M := oriented rev (chainMatrix W J (ts.map Ticket.piece))
  let D := home C h
  let G (i : Fin k) := gather D (evaluate M (Y i))
  let Q := fun j v => Bank.Protect z (footprint S.card U z f R) u (j*(S.card*U)) m v ∧
    ∀ i : Fin k, i.val < j → Data (encoding D) v (u+i.val*(S.card*U)) (G i)
  have hinit : Q 0 m := ⟨fun _ _ _ => rfl,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have hc := env.cache
  have ha := env.inverse
  have hd := env.front
  have hstep (j : ℕ) (hj : j<k) (v : Mem) (hv : Q j v) :
      ∃ w, Cmd.Runs v (push g j) B (30+walkTime P U J S ts) w
        (.call groupWalkArgs (walk b l P.driver)) ∧ Q (j+1) w := by
    let i : Fin k := ⟨j,hj⟩
    have hbefore : u≤u+i.val*(S.card*U) := Nat.le_add_right ..
    have hgroup : u+i.val*(S.card*U)+S.card*U≤z := (next_le u _ i).trans env.data
    have hprior : u+j*(S.card*U)≤z := by change u+j*(S.card*U)+S.card*U≤z at hgroup;omega
    have hkeep := hv.1.keeps hprior
    have hiv := (hi.retain h (fun t ht => hv.1 _ (Or.inl (by omega)) (Or.inl ht))).weaken h hbefore
    have hr' := hp.stable hr hkeep hc
    have htv := ht.transfer hkeep ha hd
    have hx := (hy i).retain (fun t ht hh => hv.1 _ (Or.inl (hh.trans_le hgroup))
      (Or.inr ht))
    obtain ⟨w,hw,hwk,hout⟩ := (env.group i).walk_ok (push g j) rev h hp hr' htv hiv (Y i) hx
    rw [replayData_matrix] at hout
    have hcall := Cmd.call_ok (env.group_args (m:=v) s rev hp ts.length hi.bound i) hw
    change Bank.Protect z (footprint S.card U z f R) (u+j*(S.card*U)) (S.card*U) v w at hwk
    refine ⟨w,hcall,?_,?_⟩
    · intro t ht hr
      rw [Nat.succ_mul] at hr
      exact (hwk t ht (by omega)).trans (hv.1 t ht (by omega))
    · intro i' hi'
      by_cases hEq : i'.val=j
      · exact (Fin.ext hEq : i'=i).symm ▸ hout
      have hj' : i'.val<j := by omega
      have hx := Nat.mul_le_mul_right (S.card*U) (show i'.val+1≤j by omega)
      rw [Nat.succ_mul] at hx
      refine (hv.2 i' hj').retain (fun t _ ht => ?_)
      change t<u+i'.val*(S.card*U)+S.card*U at ht
      exact hwk _ (Or.inl (by omega)) (Or.inl (by omega))
  have hn := slot_ok m 12 (s:=g) (x:=k) rfl env.count
  obtain ⟨w,hw,hwk,hout⟩ := Cmd.repeat_const hn Q hinit hstep
  refine ⟨w,hw.mono (by unfold manyWalkTime;exact le_of_eq (by ring)),hwk,fun i => hout i i.isLt⟩

theorem active_walk_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hp : P.Sound) (hr : P.ready m) (ht : Tables m a d U W.relation)
    (hi : Inventory W C h ts m e u)
    (Y : Fin k → Address I × Fin U → V b L)
    (hy : Groups (encoding (home C h)) m u (fun i => gather (home C h) (Y i))) :
    ∃ w, Cmd.Runs m (manyWalkRegs s U S.card L a d P.base e ts.length u z f rev k)
        B (activeWalkTime P U J S ts k) w (activeWalk b l P.driver) ∧
      Bank.Protect z (footprint S.card U z f R) u (k*(S.card*U)) m w ∧
      Groups (encoding (home C h)) w u (fun i => gather (home C h)
        (evaluate (oriented rev (chainMatrix W J (ts.map Ticket.piece))) (Y i))) := by
  let g := manyWalkRegs s U S.card L a d P.base e ts.length u z f rev k
  have hpair := env.paired
  by_cases hs : S.card=0
  · have hn := slot_ok m 1 (s:=g) (x:=S.card) rfl (show S.card≤B by omega)
    rw [hs] at hn
    refine ⟨m,?_,fun _ _ _ => rfl,?_⟩
    · rw [activeWalkTime,ite_eq_left hs]
      exact Cmd.no_ok hn (manyWalk b l P.driver) (Cube.skip_ok m g B)
    · intro _ x
      have hx : (encoding (home C h) x).val<S.card := (encoding (home C h) x).isLt
      omega
  · obtain ⟨v,hv,hkeep,hout⟩ := env.many_walk_ok s rev h hp hr ht hi Y hy
    have hn := slot_ok m 1 (s:=g) (x:=S.card) rfl (show S.card≤B by omega)
    refine ⟨v,?_,hkeep,hout⟩
    rw [activeWalkTime,ite_eq_right hs]
    exact (Cmd.yes_ok hn hs hv .skip).mono (by omega)

end BatchRoom
end BSV2.Appendix.Product.Machine.Scale.Compact.Chain
