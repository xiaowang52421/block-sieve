import BSV2.AppendixScaleDispatch

/-! Interpret the physical descriptor directory in either direction,
sharing scratch for all monomial and paired stages. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B L U l G a d u z f R e : ℕ} {m : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {P : Bank.Plan b}
variable {ts : List (Ticket I E)}

def entryAt (e i : ℕ) := e+i*3
def orderList (rev : Bool) (ts : List α) := if rev then ts.reverse else ts
def orderIndex (rev : Bool) (n i : ℕ) := if rev then n-1-i else i

theorem order_length (rev : Bool) (ts : List α) : (orderList rev ts).length=ts.length := by
  cases rev <;> simp [orderList]

theorem order_lt (rev : Bool) {i n : ℕ} (hi : i<n) : orderIndex rev n i<n := by
  cases rev <;> simp only [orderIndex,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem order_entry (rev : Bool) (ts : List α) (i : ℕ) (hi : i<ts.length) :
    (orderList rev ts)[i]'(by rw [order_length];exact hi) =
      ts[(orderIndex rev ts.length i)]'(order_lt rev hi) := by
  cases rev
  · rfl
  · exact List.getElem_reverse _

theorem sum_entries (xs : List α) (F : α → ℕ) :
    ∑ i ∈ range xs.length, (if hi : i<xs.length then F xs[i] else 0) = (xs.map F).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (∑ i ∈ range (xs.length+1), (if hi : i<(x::xs).length then F (x::xs)[i] else 0)) = _
    rw [Finset.sum_range_succ']
    have he :
        ∑ i ∈ range xs.length, (if hi : i+1<(x::xs).length then F (x::xs)[i+1] else 0) =
        ∑ i ∈ range xs.length, (if hi : i<xs.length then F xs[i] else 0) := by
      refine sum_congr rfl ?_
      intro i hi
      have h := mem_range.mp hi
      rw [dite_eq_left (show i+1<(x::xs).length from Nat.succ_lt_succ h),dite_eq_left h,List.getElem_cons_succ]
    rw [he,ih,dite_eq_left (by simp),List.getElem_cons_zero,List.map_cons,List.sum_cons,add_comm]

structure Inventory (W : PowerVec (ZMod b) E U) (C : Radix.Letters I) (h : Whole J S)
    (ts : List (Ticket I E)) (m : Mem) (e u : ℕ) : Prop where
  bound : e+ts.length*3≤u
  words : ∀ i : Fin ts.length, (ts.get i).Words m (entryAt e i.val)
  booked : ∀ i : Fin ts.length, (ts.get i).Booked W C h m u

theorem Inventory.retain (h : Whole J S) (hi : Inventory W C h ts m e u)
    (hv : ∀ j<u, v j=m j) : Inventory W C h ts v e u := by
  refine ⟨hi.bound,?_,fun j => Ticket.booked_retain h (hi.booked j) hv⟩
  intro j
  exact (hi.words j).retain (by have := hi.bound;have := j.isLt;unfold entryAt;omega) hv

def walkRegs (s : Mem) (U V L a d t e k u z f : ℕ) (rev : Bool) :=
  frame s [U,V,L,a,d,t,e,k,u,z,f,rev.toNat]
def dispatchIndex :=
  branch (reg 12) (op .sub (op .sub (reg 8) (lit 1)) (reg 0)) (reg 0)
def directoryEntry := op .add (reg 7) (op .mul dispatchIndex (lit 3))
def walkArgs := [directoryEntry,reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 9,reg 10,reg 11,reg 12]
def visit (b l : ℕ) (driver : Bank.Driver) := Cmd.call walkArgs (dispatch b l driver)
def walk (b l : ℕ) (driver : Bank.Driver) := Cmd.repeatN (reg 7) (visit b l driver)

noncomputable def walkTime (P : Bank.Plan b) (U : ℕ) (J : Finset (Fin G))
    (S : Finset (Address I)) (ts : List (Ticket I E)) :=
  3+(ts.map fun x => 66+x.cost P U J S).sum

namespace ReplayRoom
variable (env : ReplayRoom P B L l U (total I) S.card a d u z f R)
include env

omit [∀ i, DecidableEq (I i)] in
theorem visit_args [NeZero b] (s : Mem) (rev : Bool) (hp₀ : P.Sound) {i n : ℕ} (hi : i<n) (he : e+n*3≤u) :
    Args m (push (walkRegs s U S.card L a d P.base e n u z f rev) i) B 34
      [entryAt e (orderIndex rev n i),U,S.card,L,a,d,P.base,u,z,f,rev.toNat] walkArgs := by
  let g := push (walkRegs s U S.card L a d P.base e n u z f rev) i
  have hbefore := env.data
  have hf := env.columns
  have hp := env.paired
  have ha := env.inverse
  have hd := env.front
  have hbase := env.cache
  have hstop := hp₀.header
  have hU := env.fit.arithmetic
  have hV : S.card≤B := by omega
  have hn : n≤B := by omega
  have hB : 3≤B := by omega
  have ci := slot_ok m 0 (s:=g) (x:=i) rfl (show i≤B by omega)
  have ce := slot_ok m 7 (s:=g) (x:=e) rfl (show e≤B by omega)
  have cn := slot_ok m 8 (s:=g) (x:=n) rfl hn
  have cr := slot_ok m 12 (s:=g) (x:=rev.toNat) rfl (rev.toNat_le.trans (by omega : 1≤B))
  have hi' : Runs m g B 9 (orderIndex rev n i) dispatchIndex := by
    cases rev
    · exact (no_ok cr _ ci).mono (by decide)
    · exact yes_ok cr one_ne_zero (sub_ok (sub_ok cn (lit_ok m g (by omega : 1≤B))) ci) _
  have hlt := order_lt rev hi
  have hentry : Runs m g B 13 (entryAt e (orderIndex rev n i)) directoryEntry :=
    add_ok ce (mul_ok hi' (lit_ok m g hB) (by omega)) (by omega)
  exact .cons hentry
    (.cons (slot_ok m 1 (x:=U) rfl (by omega)) (.cons (slot_ok m 2 rfl hV)
      (.cons (slot_ok m 3 rfl env.fit.space.lanes) (.cons (slot_ok m 4 (x:=a) rfl (by omega))
        (.cons (slot_ok m 5 (x:=d) rfl (by omega)) (.cons (slot_ok m 6 (x:=P.base) rfl (by omega))
          (.cons (slot_ok m 9 (x:=u) rfl (by omega)) (.cons (slot_ok m 10 (x:=z) rfl (by omega))
            (.cons (slot_ok m 11 (x:=f) rfl (by omega)) (.cons cr .nil))))))))))

theorem walk_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hp : P.Sound) (hr : P.ready m) (ht : Tables m a d U W.relation)
    (hi : Inventory W C h ts m e u)
    (Y : Address I × Fin U → V b L) (hy : Data (encoding (home C h)) m u (gather (home C h) Y)) :
    ∃ w, Cmd.Runs m (walkRegs s U S.card L a d P.base e ts.length u z f rev)
        B (walkTime P U J S ts) w (walk b l P.driver) ∧
      Bank.Protect z (footprint S.card U z f R) u (S.card*U) m w ∧
      Data (encoding (home C h)) w u
        (gather (home C h) (replayData W J rev (ts.map Ticket.piece) Y)) := by
  let g := walkRegs s U S.card L a d P.base e ts.length u z f rev
  let xs := orderList rev ts
  let evaluate := fun i => (xs.take i).foldl (fun Y x => effect W J rev x.piece Y) Y
  let F := fun x : Ticket I E => x.cost P U J S
  let charge := fun i => if hj : i<xs.length then 63+F xs[i] else 0
  let Inv := fun i v => Bank.Protect z (footprint S.card U z f R) u (S.card*U) m v ∧
    Data (encoding (home C h)) v u (gather (home C h) (evaluate i))
  have hlen : xs.length=ts.length := order_length rev ts
  have hinit : Inv 0 m := ⟨fun _ _ _ => rfl,hy⟩
  have hbefore := env.data
  have hz := env.mono
  have hc := env.cache
  have ha := env.inverse
  have hd := env.front
  have he := hi.bound
  have hstep (i : ℕ) (hig : i<ts.length) (v : Mem) (hv : Inv i v) :
      ∃ w, Cmd.Runs v (push g i) B (charge i) w (visit b l P.driver) ∧ Inv (i+1) w := by
    let j : Fin ts.length := ⟨orderIndex rev ts.length i,order_lt rev hig⟩
    let a' := entryAt e j.val
    have hj : j.val<ts.length := j.isLt
    have hentry : a'+3≤u := by unfold a' entryAt;omega
    have hiv := hi.retain h (fun k hk => hv.1 _ (Or.inl (by omega)) (Or.inl hk))
    have hrv := hp.stable hr (hv.1.keeps hbefore) hc
    have htv := ht.transfer (hv.1.keeps hbefore) ha hd
    obtain ⟨w,hw,hkeep,hout⟩ := env.dispatch_ok (push g i) rev h hp hrv htv (ts.get j) hentry
      (hiv.words j) (hiv.booked j) (evaluate i) hv.2
    have hjx : i<xs.length := by omega
    have hjq : xs[i]=ts.get j := order_entry rev ts i hig
    have heval : evaluate (i+1)=effect W J rev (ts.get j).piece (evaluate i) := by
      dsimp only [evaluate]
      rw [List.take_succ_eq_append_getElem hjx,List.foldl_append,List.foldl_cons,List.foldl_nil,hjq]
    have htime : 34+(29+F (ts.get j))≤charge i := by
      dsimp only [charge]
      rw [dite_eq_left hjx,hjq]
      omega
    refine ⟨w,(Cmd.call_ok (env.visit_args (m:=v) s rev hp hig he) hw).mono htime,?_,?_⟩
    · exact fun k hk hs => (hkeep k hk hs).trans (hv.1 k hk hs)
    · rwa [heval]
  have hn := slot_ok m 7 (s:=g) (x:=ts.length) rfl (show ts.length≤B by omega)
  obtain ⟨w,hw,hkeep,hout⟩ := Cmd.repeat_inv hn Inv charge hinit hstep
  have hsum : ∑ i ∈ range ts.length, (charge i+3)=(ts.map fun x => 66+F x).sum := by
    rw [← hlen]
    calc
      _ = ∑ i ∈ range xs.length, (if hi : i<xs.length then 66+F xs[i] else 0) := by
        refine sum_congr rfl ?_
        intro i hi
        have h := mem_range.mp hi
        simp only [charge,dite_eq_left h]
        omega
      _ = (xs.map fun x => 66+F x).sum := sum_entries xs (fun x => 66+F x)
      _ = _ := by cases rev <;> simp [xs,orderList,List.map_reverse,List.sum_reverse]
  have heval : evaluate ts.length=replayData W J rev (ts.map Ticket.piece) Y := by
    dsimp only [evaluate]
    rw [← hlen,List.take_length]
    cases rev
    · change ts.foldl (fun Y x => effect W J false x.piece Y) Y =
        (ts.map Ticket.piece).foldl (fun Y x => effect W J false x Y) Y
      rw [List.foldl_map]
    · change ts.reverse.foldl (fun Y x => effect W J true x.piece Y) Y =
        (ts.map Ticket.piece).reverse.foldl (fun Y x => effect W J true x Y) Y
      rw [← List.map_reverse,List.foldl_map]
  refine ⟨w,hw.mono (by rw [hsum];unfold walkTime;exact le_of_eq (by ring)),hkeep,?_⟩
  rwa [heval] at hout

end ReplayRoom
end BSV2.Appendix.Product.Machine.Scale.Compact.Chain
