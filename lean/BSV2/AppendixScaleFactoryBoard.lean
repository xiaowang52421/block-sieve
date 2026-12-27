import BSV2.AppendixScaleFactorySigned

/-! One layout for both signs. Every external address depends only on
the original dimensions, never on the cardinality of the hit set. -/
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

structure Board where
  ports : Ports
  reference : ℕ
  mirror : ℕ
  alphabet : ℕ
  switches : ℕ
  data : ℕ
  temp : ℕ
  gate : ℕ

def board (a G F N U n k : ℕ) : Board :=
  let r := a+U
  let ref := r+G
  let input := ref+G*F
  let t := input+n*width G F U
  let o := t+G*F
  let g := o+extent G F
  let mask := Grid.Score.maskAt g G
  let inv := mask+N
  let rank := inv+U
  let dir := rank+mapSize N
  let d : Ports := ⟨r,g+G,inv,a,mask,rank,input,dir,dir+n*3⟩
  let u := d.block G F N N U n
  let z := u+k*(N*U)
  ⟨d,ref,t,o,g,u,z,z+U*N⟩

def Board.stop (w : Board) (N U R : ℕ) := max (w.temp+area N U) (w.gate+N+R)
def Board.startRegs (w : Board) (s : Mem) (P : Bank.Plan b) (L G F N U n k D j ell : ℕ)
    (neg rev : Bool) :=
  signedRegs s w.ports (replay P L w.data w.temp w.gate rev k) G F N U n
    w.reference w.mirror w.alphabet w.switches D j ell neg

def signedNeed (a b L G F N U n k R ell : ℕ) :=
  max (max (arithmetic b L U) (Grid.Score.ceiling ell G))
    (max (max F k) (max (max (width G F U) (pitch G F N N U))
      ((board a G F N U n k).stop N U R)))

def signedBits (a b L G F N U n k R ell : ℕ) :=
  Nat.log 2 (signedNeed a b L G F N U n k R ell)+1

theorem signed_bits (a b L G F N U n k R ell : ℕ) :
    signedNeed a b L G F N U n k R ell ≤ 2^(signedBits a b L G F N U n k R ell)-1 :=
  Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by decide) _)

theorem pitch_mono {V : ℕ} (hV : V≤N) :
    pitch G F N V U ≤ pitch G F N N U := by
  unfold pitch
  exact Nat.add_le_add_left (max_le_max (Nat.add_le_add hV (Nat.mul_le_mul_right _ hV)) le_rfl) _

theorem board_frame {V : ℕ} (hV : V≤N) :
    let w := board a G F N U n k
    w.ports.block G F N V U n ≤ w.data ∧ w.data+k*(V*U)≤w.temp ∧
    w.temp+U*V≤w.gate ∧ w.temp+footprint V U w.temp w.gate R≤w.stop N U R := by
  let w := board a G F N U n k
  have h₁ := Nat.mul_le_mul_right U hV
  have h₂ := Nat.mul_le_mul_left U hV
  have he : w.gate=w.temp+U*N := rfl
  refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_left n (pitch_mono hV)) _,
    Nat.add_le_add_left (Nat.mul_le_mul_left k h₁) _,Nat.add_le_add_left h₂ _,?_⟩
  change w.temp+footprint V U w.temp w.gate R≤w.stop N U R
  unfold footprint Board.stop area
  omega

theorem board_room [NeZero L] {V : ℕ} (hN : 0<N) (hV : V≤N) (hU : 0<U)
    (hl : l=2 ∨ l=3) (hunit : IsUnit (l:ZMod b)) (hbase : P.stop≤a)
    (hcap : Grid.Clock.capacity P N R) (hD : 0<D) (hj : j<G/D)
    (hb : signedNeed a b L G F N U n k R ell ≤ B) :
    let w := board a G F N U n k
    SelectRoom P w.ports B L l G F N V U n w.data w.temp w.gate R k
      w.mirror w.alphabet w.switches D j ell := by
  let w := board a G F N U n k
  simp only [signedNeed,max_le_iff] at hb
  obtain ⟨fit,single⟩ := fit_of_arithmetic (L:=L) hU hl hunit hb.1.1
  obtain ⟨hs,hd,hf,_⟩ := board_frame (a:=a) (G:=G) (F:=F) (n:=n) (U:=U) (k:=k) (R:=R) hV
  have hp : w.stop N U R≤B := hb.2.2.2
  have hz : w.temp+area N U≤B := (max_le_iff.mp hp).1
  have hgate : w.gate+N+R≤B := (max_le_iff.mp hp).2
  have hn : N≤B := by omega
  have hv : w.temp+area V U≤B := by
    have := Nat.mul_le_mul_right U hV
    unfold area at hz ⊢
    omega
  have hf' : w.gate+V+R≤B := by omega
  have hu : w.data≤B := by
    change w.data+k*(V*U)≤w.temp at hd
    omega
  have start : w.ports.block G F N V U n≤w.data := hs
  have before : w.ports.rank≤w.data := by
    change w.ports.rank≤w.ports.tables+n*pitch G F N N U
    have hd' : w.ports.tables=w.ports.rank+mapSize N+n*3 := rfl
    omega
  have ha : a+U≤w.mirror := by simp only [w,board];omega
  have ht : w.mirror≤w.ports.inv := by
    change w.mirror≤w.mirror+G*F+extent G F+2*G+N
    omega
  have hi : w.ports.inv≤w.ports.rank := Nat.le_add_right ..
  have hc : P.stop≤w.mirror := by omega
  have hc' := hc.trans ht
  have hr : w.ports.rank≤w.ports.directory := Nat.le_add_right ..
  have hfront : w.ports.front+U≤w.data := ha.trans (ht.trans (hi.trans before))
  have hrad : w.ports.radix≤w.ports.inv := ha.trans ht
  have hready : Ready P w.ports B L l G F N V U n w.data w.temp w.gate R k :=
    ⟨⟨single,hb.2.1.1,hN,hn,hV.trans hn,ht.trans (hi.trans hr),le_rfl,start.trans hu⟩,
      ⟨fit,before,hfront,hc'.trans (hi.trans before),hd,hv,hf,hf',hcap,hb.2.1.2⟩,
      hc'.trans (hi.trans hr),start⟩
  exact ⟨⟨⟨⟨hready,hc'.trans hi,ht.trans hi,le_rfl⟩,hc',ht,le_rfl⟩,hrad,hb.2.2.1.1,
    (pitch_mono hV).trans hb.2.2.1.2⟩,hc,le_rfl,le_rfl,le_rfl,rfl,rfl,rfl,hD,hj,hb.1.2⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
