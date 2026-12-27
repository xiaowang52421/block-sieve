import BSV2.AppendixScaleChainMath

/-! Three words designate an installed layer. The same dispatch
command selects an actual monomial deck or an actual paired ledger. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B L U l G a d u z f R e : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {P : Bank.Plan b}

inductive Ticket (I : Fin G → Type) (E : Type)
  | mono (M : ∀ i, Mono (I i) E) (source coeff : ℕ)
  | shear (Q : Pairs I) (ledger : ℕ)

namespace Ticket

def piece : Ticket I E → Piece I E
  | .mono M _ _ => .mono M
  | .shear Q _ => .shear Q

def tag : Ticket I E → ℕ
  | .mono .. => 0
  | .shear .. => 1

def first : Ticket I E → ℕ
  | .mono _ t _ => t
  | .shear _ o => o

def second : Ticket I E → ℕ
  | .mono _ _ p => p
  | .shear .. => 0

structure Words (x : Ticket I E) (m : Mem) (e : ℕ) : Prop where
  tag : m e = x.tag
  first : m (e+1) = x.first
  second : m (e+2) = x.second

omit [CommRing E] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem Words.retain {x : Ticket I E} (hx : x.Words m e) (he : e+3≤u)
    (hv : ∀ j<u, v j=m j) : x.Words v e :=
  ⟨(hv _ (by omega)).trans hx.tag,(hv _ (by omega)).trans hx.first,
    (hv _ (by omega)).trans hx.second⟩

def Booked (W : PowerVec (ZMod b) E U) (C : Radix.Letters I) (h : Whole J S)
    (m : Mem) (u : ℕ) : Ticket I E → Prop
  | .mono M t p => t+S.card≤u ∧ p+S.card*U≤u ∧
    Deck W (encoding (home C h)) (narrow (home C h) (Mono.parallel (Mono.mask M J))
      (axis_closed (home C h) M h)) m t p
  | .shear Q o => o+Grid.storage (total I)≤u ∧ Grid.Ledger (layout C Q h) m o

theorem booked_retain (h : Whole J S) {x : Ticket I E} (hx : x.Booked W C h m u)
    (hv : ∀ j<u, v j=m j) : x.Booked W C h v u := by
  cases x with
  | mono M t p =>
    obtain ⟨ht,hp,hd⟩ := hx
    refine ⟨ht,hp,⟨?_,?_⟩⟩
    · intro i
      have hi : (encoding (home C h) i).val<S.card := (encoding (home C h) i).isLt
      exact (hv _ (by omega)).trans (hd.source i)
    · intro i j
      have he : p+(encoding (home C h) i).val*U+U≤u :=
        (row_end p (encoding (home C h)) i U).trans hp
      have hj := j.isLt
      exact (hv _ (by omega)).trans (hd.coeff i j)
  | shear Q o =>
    obtain ⟨ho,hl⟩ := hx
    exact ⟨ho,hl.transfer (fun j _ hj => hv _ (hj.trans_le ho))⟩

noncomputable def cost (P : Bank.Plan b) (U : ℕ) (J : Finset (Fin G))
    (S : Finset (Address I)) : Ticket I E → ℕ
  | .mono .. => 14+S.card*(factor b U*U)
  | .shear Q _ => 52+173*U*S.card+shearWork U P.unitTime Q J S

end Ticket

def footprint (V U z f R : ℕ) := max (area V U) (f-z+V+R)

structure ReplayRoom (P : Bank.Plan b) (B L l U N V a d u z f R : ℕ) : Prop where
  fit : Fit b L B l (2*U)
  inverse : a+U≤u
  front : d+U≤u
  cache : P.stop≤u
  data : u+V*U≤z
  mono : z+area V U≤B
  columns : z+U*V≤f
  paired : f+V+R≤B
  widths : Grid.Clock.capacity P N R

def dispatchRegs (s : Mem) (e U V L a d t u z f : ℕ) (rev : Bool) :=
  frame s [e,U,V,L,a,d,t,u,z,f,rev.toNat]
def firstPort := indexE 0 (lit 1)
def secondPort := indexE 0 (lit 2)
def monoArgs := [reg 3,reg 1,reg 2,reg 4,reg 5,firstPort,secondPort,reg 7,reg 8,reg 10]
def shearArgs := [reg 1,reg 2,reg 3,reg 6,firstPort,reg 7,reg 8,reg 9,reg 10]
def dispatch (b l : ℕ) (driver : Bank.Driver) :=
  Cmd.branch (Expr.load (reg 0)) (.call shearArgs (pairedCode driver)) (.call monoArgs (run b l))

namespace ReplayRoom
variable (env : ReplayRoom P B L l U (total I) S.card a d u z f R)
include env

theorem dispatch_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (h : Whole J S)
    (hp : P.Sound) (hr : P.ready m) (ht : Tables m a d U W.relation)
    (x : Ticket I E) (hh : e+3≤u) (hw : x.Words m e) (hx : x.Booked W C h m u)
    (Y : Address I × Fin U → V b L) (hy : Data (encoding (home C h)) m u (gather (home C h) Y)) :
    ∃ w, Cmd.Runs m (dispatchRegs s e U S.card L a d P.base u z f rev)
        B (29+x.cost P U J S) w (dispatch b l P.driver) ∧
      Bank.Protect z (footprint S.card U z f R) u (S.card*U) m w ∧
      Data (encoding (home C h)) w u (gather (home C h) (effect W J rev x.piece Y)) := by
  let g := dispatchRegs s e U S.card L a d P.base u z f rev
  have hₐ := env.inverse
  have h𝒹 := env.front
  have hc := env.cache
  have hu := env.data
  have hz := env.mono
  have hf := env.columns
  have hf' := env.paired
  have hU := env.fit.order
  have hL := env.fit.space.lanes
  have hbase := hp.header
  have hV : S.card≤B := by omega
  have cu := slot_ok m 7 (s:=g) (x:=u) rfl (show u≤B by omega)
  have cz := slot_ok m 8 (s:=g) (x:=z) rfl (show z≤B by omega)
  have cf := slot_ok m 9 (s:=g) (x:=f) rfl (show f≤B by omega)
  have cL := slot_ok m 3 (s:=g) (x:=L) rfl hL
  have cU := slot_ok m 1 (s:=g) (x:=U) rfl (show U≤B by
    have := env.fit.arithmetic
    omega)
  have cV := slot_ok m 2 (s:=g) (x:=S.card) rfl hV
  have ce := slot_ok m 0 (s:=g) (x:=e) rfl (show e≤B by omega)
  have cr := slot_ok m 10 (s:=g) (x:=rev.toNat) rfl (rev.toNat_le.trans (show 1≤B by omega))
  have c₁ := add_ok ce (lit_ok m g (show 1≤B by omega)) (by omega)
  have c₂ := add_ok ce (lit_ok m g (show 2≤B by omega)) (by omega)
  cases x with
  | mono M t p =>
    obtain ⟨hst,hsp,deck⟩ := hx
    have ctag : Runs m g B 2 0 (Expr.load (reg 0)) := read_ok ce hw.tag (Nat.zero_le _)
    have cp₁ := read_ok c₁ hw.first (show t≤B by omega)
    have cp₂ := read_ok c₂ hw.second (show p≤B by omega)
    have args : Args m g B 26 [L,U,S.card,a,d,t,p,u,z,rev.toNat] monoArgs :=
      .cons cL (.cons cU (.cons cV (.cons (slot_ok m 4 (x:=a) rfl (by omega))
        (.cons (slot_ok m 5 (x:=d) rfl (by omega))
          (.cons cp₁ (.cons cp₂ (.cons cu (.cons cz (.cons cr .nil)))))))))
    have harea : z+S.card*U+constSize U≤B := by simpa only [area,Nat.add_assoc] using hz
    have room : Ready b B L l U S.card a d t p u z :=
      ⟨env.fit,by omega,by omega,by omega,by omega,hu,harea⟩
    obtain ⟨v,w,hrun,hvk,hwk,hwy⟩ := room.run_ok g rev ht deck hy
    refine ⟨w,(Cmd.no_ok ctag _ (Cmd.call_ok args hrun)).mono ?_,?_,?_⟩
    · have htime := time_bound b S.card (show 0<U by omega)
      change 2+(1+(26+time b S.card U))≤29+(14+S.card*(factor b U*U))
      omega
    · intro i hi hui
      have hs : area S.card U≤footprint S.card U z f R := le_max_left .. 
      exact (hwk _ hui).trans (hvk _ (by omega))
    · change Data (encoding (home C h)) w u (gather (home C h) (effect W J rev (.mono M) Y))
      rw [← mono_effect W C M h rev Y]
      exact hwy
  | shear Q o =>
    obtain ⟨ho,hl⟩ := hx
    have ctag : Runs m g B 2 1 (Expr.load (reg 0)) := read_ok ce hw.tag (by omega)
    have cp₁ := read_ok c₁ hw.first (show o≤B by omega)
    have args : Args m g B 21 [U,S.card,L,P.base,o,u,z,f,rev.toNat] shearArgs :=
      .cons cU (.cons cV (.cons cL (.cons (slot_ok m 6 (x:=P.base) rfl (by omega))
        (.cons cp₁ (.cons cu (.cons cz (.cons cf (.cons cr .nil))))))))
    have hwidth := env.widths.every (layout C Q h)
    have room : PairedRoom P (layout C Q h) B L U o u z f R :=
      ⟨⟨env.fit.space,result_le cU,fun j => (hwidth j).1,by omega,by omega,hf,
        hf',fun j => (hwidth j).2⟩,hu⟩
    obtain ⟨w,hrun,hwk,hwy⟩ := room.paired_ok g rev hp hr hl hy W
    refine ⟨w,(Cmd.yes_ok ctag one_ne_zero (Cmd.call_ok args hrun) _).mono ?_,?_,?_⟩
    · have htime : pairedTime P (layout C Q h) U ≤
          52+173*U*S.card+shearWork U P.unitTime Q J S :=
        paired_bound P C Q (eligible_of_whole h)
      change 2+(1+(21+pairedTime P (layout C Q h) U)) ≤ 29+(52+173*U*S.card+shearWork U P.unitTime Q J S)
      omega
    · intro i hi hui
      have hs : f-z+S.card+R≤footprint S.card U z f R := le_max_right ..
      change Bank.Protect z (f-z+S.card+R) u (S.card*U) m w at hwk
      exact hwk i (by omega) hui
    · change Data (encoding (layout C Q h)) w u (gather (layout C Q h) (effect W J rev (.shear Q) Y))
      rw [← pair_effect W C Q h rev Y]
      exact hwy

end ReplayRoom
end BSV2.Appendix.Product.Machine.Scale.Compact.Chain
