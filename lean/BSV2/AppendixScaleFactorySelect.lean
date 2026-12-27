import BSV2.AppendixScaleFactoryBoot

/-! The signed selector and all layer installations share the same
word-RAM execution. Raw records and the polynomial precede the selector. -/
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

def signedRegs (s : Mem) (d : Ports) (q : Replay) (G F N U n a t o g D j ell : ℕ) (neg : Bool) :=
  bootRegs (frame s [a,t,o,g,D,j,ell,neg.toNat]) d q G F N U n

def selectArgs := [reg 12,reg 15,reg 24,reg 13,reg 25,reg 31,reg 26,reg 27,reg 28,reg 29,
  reg 30,reg 14]
def select := Cmd.call selectArgs Grid.Clock.Mirror.scan
def signedProgram (b l : ℕ) (driver : Bank.Driver) := Cmd.seq select (boot b l driver)

noncomputable def signedTime (P : Bank.Plan b) (d : Ports) (F U : ℕ)
    (J : Finset (Fin G)) (S : Finset (Address I)) (xs : List (Layer I E)) (k : ℕ) :=
  24+Grid.Clock.Mirror.scanTime G F (total I)+bootTime P d F U J S xs k

structure SelectRoom (P : Bank.Plan b) (d : Ports)
    (B L l G F N V U n u z f R k t o g D j ell : ℕ) : Prop where
  core : BootRoom P d B L l G F N V U n u z f R k
  cache : P.stop≤t
  entries : d.record G F U n≤t
  alphabet : t+G*F≤o
  gates : o+extent G F≤g
  off : d.gate=g+G
  mask : d.mask=Grid.Score.maskAt g G
  cut : d.inv=Grid.Score.cutAt g G N
  chunkSize : 0<D
  chunkIndex : j<G/D
  ceiling : Grid.Score.ceiling ell G≤B

structure Seed (W : PowerVec (ZMod b) E U) (C : Radix.Letters I)
    (T : ∀ i, Sync.Match (I i)) (d : Ports) (F a t : ℕ) (m : Mem)
    (xs : List (Layer I E)) : Prop where
  rows : Grid.Clock.Rows C T m d.radix a F t
  polynomial : Raw m d.front (Monic.forward W.relation U)
  front : d.front+U≤t
  records : Records W C {d with directory := t} F m xs

theorem SelectRoom.lower {V : ℕ}
    (hr : SelectRoom P d B L l G F N V U n u z f R k t o g D j ell) :
    t≤o ∧ o≤g ∧ g+2*G+N=d.inv ∧ d.inv≤u ∧ u≤z ∧ z≤B := by
  obtain ⟨hi,hq,he,ha,hd,hz,hf⟩ := hr.core.bounds
  have ht := hr.alphabet
  have hg := hr.gates
  exact ⟨by omega,by omega,hr.cut.symm,by omega,hd,hz.trans hf⟩

omit [∀ i, DecidableEq (I i)] in
theorem select_args {V : ℕ} (s : Mem) (q : Replay) (neg : Bool)
    (hr : SelectRoom P d B L l G F N V U n u z f R k t o g D j ell)
    (hx : Grid.Clock.Rows C T m d.radix a F t) :
    Args m (signedRegs s d q G F N U n a t o g D j ell neg) B 24
      [G,d.radix,a,F,t,neg.toNat,o,g,D,j,ell,N] selectArgs := by
  let y := signedRegs s d q G F N U n a t o g D j ell neg
  obtain ⟨ht,ho,hg,hu,hz,hb⟩ := hr.lower
  have hj := hr.chunkIndex
  have hd := Nat.div_pos_iff.mp (Nat.zero_lt_of_lt hj)
  have hi := hj.trans_le (Nat.div_le_self G D)
  have hf := hr.core.full.map.ready.build.stride
  have hl := (Grid.Score.ceiling_le ell G).2.1.trans hr.ceiling
  have ha := hx.room
  have hrad := hx.arities.room
  have aᵣ (i y' : ℕ) (he : y i=y') (hy : y'≤B) := slot_ok m i (s:=y) he hy
  exact .cons (aᵣ 12 G rfl (by omega)) (.cons (aᵣ 15 d.radix rfl (by omega))
    (.cons (aᵣ 24 a rfl (by omega)) (.cons (aᵣ 13 F rfl hf)
      (.cons (aᵣ 25 t rfl (by omega)) (.cons (aᵣ 31 neg.toNat rfl (neg.toNat_le.trans (by omega)))
        (.cons (aᵣ 26 o rfl (by omega)) (.cons (aᵣ 27 g rfl (by omega))
          (.cons (aᵣ 28 D rfl (by omega)) (.cons (aᵣ 29 j rfl (by omega))
            (.cons (aᵣ 30 ell rfl hl) (.cons (aᵣ 14 N rfl (by omega)) .nil)))))))))))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
