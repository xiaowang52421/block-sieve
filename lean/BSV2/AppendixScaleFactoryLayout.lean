import BSV2.AppendixScaleFactoryFull

/-! Contiguous allocation, with all source records before the reciprocal.
The slot stride includes every transient full deck and alphabet. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize)
variable {b B U l G F N V t p e i n : ℕ} {m v : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {L k R a : ℕ} {P : Bank.Plan b}

def pack (a G F N U n : ℕ) : Ports :=
  let radix := a+U
  let gate := radix+G
  let mask := gate+G
  let input := mask+N
  let inv := input+n*width G F U
  let rank := inv+U
  let dir := rank+mapSize N
  ⟨radix,gate,inv,a,mask,rank,input,dir,dir+n*3⟩

def dataAt (a G F N V U n : ℕ) := (pack a G F N U n).block G F N V U n
def tempAt (a G F N V U n k : ℕ) := dataAt a G F N V U n+k*(V*U)
def gateAt (a G F N V U n k : ℕ) := tempAt a G F N V U n k+U*V
def endAt (a G F N V U n k R : ℕ) :=
  max (tempAt a G F N V U n k+area V U) (gateAt a G F N V U n k+V+R)

def arithmetic (b L U : ℕ) :=
  max (max (b*b+2*b) (2^(b*L))) (max (2^32) (144*(2*U)+144))

def need (a b L G F N V U n k R : ℕ) :=
  max (arithmetic b L U) (max (max F k) (endAt a G F N V U n k R))

def wordBits (a b L G F N V U n k R : ℕ) :=
  Nat.log 2 (need a b L G F N V U n k R)+1

theorem need_bits (a b L G F N V U n k R : ℕ) :
    need a b L G F N V U n k R ≤ 2^(wordBits a b L G F N V U n k R)-1 :=
  Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by decide) _)

theorem fit_of_arithmetic [NeZero L] (hU : 0<U) (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b))
    (hb : arithmetic b L U ≤ B) : Fit b L B l (2*U) ∧ Fit b 1 B l (2*U) := by
  simp only [arithmetic,max_le_iff] at hb
  have hm : ModFits b B := hb.1.1
  have hp : 2^(b*1) ≤ B := (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.mul_le_mul_left b (NeZero.pos L))).trans hb.1.2
  exact ⟨⟨⟨hm.base,hb.1.2⟩,hm,by omega,hl,hunit,hb.2.1,hb.2.2⟩,
    ⟨⟨hm.base,hp⟩,hm,by omega,hl,hunit,hb.2.1,hb.2.2⟩⟩

theorem pack_room [NeZero L] (hN : 0<N) (hU : 0<U) (hl : l=2 ∨ l=3)
    (hunit : IsUnit (l:ZMod b)) (hbase : P.stop≤a) (hcap : Grid.Clock.capacity P N R)
    (hb : need a b L G F N V U n k R ≤ B) :
    FullRoom P (pack a G F N U n) B L l G F N V U n (dataAt a G F N V U n)
      (tempAt a G F N V U n k) (gateAt a G F N V U n k) R k := by
  simp only [need,endAt,max_le_iff] at hb
  obtain ⟨fit,single⟩ := fit_of_arithmetic (L:=L) hU hl hunit hb.1
  have hz := hb.2.2.1
  have hf := hb.2.2.2
  have hu : dataAt a G F N V U n ≤ B := by unfold tempAt at hz;omega
  have hv : V≤B := by omega
  have hn : N≤B := by
    simp only [dataAt,Ports.block,pack] at hu
    omega
  have hlow : (pack a G F N U n).directory ≤ dataAt a G F N V U n := by
    simp only [dataAt,Ports.block,pack];omega
  have hcache : P.stop ≤ (pack a G F N U n).inv := by simp only [pack];omega
  have hq : (pack a G F N U n).rank ≤ (pack a G F N U n).directory := by
    simp only [pack];omega
  have hi : (pack a G F N U n).inv ≤ (pack a G F N U n).rank := Nat.le_add_right ..
  have hr : (pack a G F N U n).record G F U n ≤ (pack a G F N U n).rank := hi
  have hc := hcache.trans (hi.trans hq)
  refine ⟨⟨⟨⟨single,hb.2.1.1,hN,hn,hv,hr.trans hq,le_rfl,hu⟩,
    ⟨fit,?_,?_,hc.trans hlow,le_rfl,hz,le_rfl,hf,hcap,hb.2.1.2⟩,hc,le_rfl⟩,
    hcache.trans hi,hr,le_rfl⟩,hcache,le_rfl,le_rfl⟩
  · exact hq.trans hlow
  · apply le_trans _ hlow
    simp only [pack]
    omega

theorem packed_end (a G F N V U n k R : ℕ) :
    let z := tempAt a G F N V U n k
    z+footprint V U z (gateAt a G F N V U n k) R=endAt a G F N V U n k R := by
  dsimp only [footprint,gateAt,endAt]
  omega

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
