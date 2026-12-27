import BSV2.AppendixGridClockRoom

/-! A fixed call instruction loads all physical replay parameters
from base addresses and the generated metadata. -/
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

def frontE := op .add (op .add indexE' (op .mul (lit 3) volume)) (lit 1)
def scratchE := op .add (reg 13) (op .mul (reg 9) volume)

def addresses := [reg 9,reg 10,reg 11,frontE,ledgerE,maskE,indexE',reg 12,
  reg 13,scratchE,reg 14]

theorem addresses_ok [NeZero b] (s : Mem) (p : Bool) (r a a' d j : ℕ)
    (hx : Installed C T M J l m h F)
    (env : Available P G F (total I) B e L h u z R) (hp : P.Sound)
    (hG : 0<G) (hN : 0<total I) (hb : Score.ceiling l G ≤ B) :
    Args m (runRegs s r a a' F h G d j l e L P.base u z p) B 272
      [e,L,P.base,firstAt h (total I) G F,ledgerAt h (total I) G F,hitAt h G F,
        h+buildSize (total I) G F,u,z,z+e*total I,p.toNat] addresses := by
  let f := runRegs s r a a' F h G d j l e L P.base u z p
  let q := frame (frame s [e,L,P.base,u,z,p.toNat]) [d,j,l]
  have ht := env.table
  have hd := env.data
  have hz := env.peak
  have hc := env.cache
  have hp' := hp.header
  have hB := (Score.ceiling_le l G).1.trans hb
  have hu : h+buildSize (total I) G F ≤ B := by unfold setupSweepSize at ht;omega
  have he := split_at h (total I) G F
  have hs : past h G F+2*G+total I+reserved (total I) = h+buildSize (total I) G F := he
  have hh : past h G F ≤ B := by omega
  have h₄ := next_ok q m r a a' hG hh
  have hg := Expr.slot_ok m 5 (s:=f) (x:=G) rfl (show G ≤ B by omega)
  have h₅ : Runs m f B 21 (past h G F) stop := add_ok h₄ (sized_ok q m r a a' hG hh) hh
  have h₆ := add_ok h₅ (mul_ok (lit_ok m f (show 2 ≤ B by omega)) hg (by omega)) (by omega)
  have h₇ := volume_ok q r a a' hG hh hx.ready.both hN (by omega)
  have h₈ := ledgerE_ok q r a a' hG hu hx.ready.both hN
  have h₉ : Runs m f B 23 (reserved (total I)) (op .add (op .mul (lit 9) volume) (lit 6)) := by
    unfold reserved at *
    exact add_ok (mul_ok (lit_ok _ _ (show 9 ≤ B by omega)) h₇ (by omega))
      (lit_ok _ _ (show 6 ≤ B by omega)) (by omega)
  have h₁₀ := add_ok h₈ h₉ (by omega)
  rw [he] at h₁₀
  have h₁₁ : h+buildSize (total I) G F+3*total I+1 ≤ B := by
    unfold setupSweepSize Sweep.reserve at ht
    omega
  have ho := add_ok (add_ok h₁₀ (mul_ok (lit_ok m f (show 3 ≤ B by omega))
    h₇ (by omega)) (by omega)) (lit_ok _ _ (show 1 ≤ B by omega)) h₁₁
  rw [show h+buildSize (total I) G F+3*total I+1=firstAt h (total I) G F by
    unfold firstAt Sweep.start Sweep.maskAt;omega] at ho
  have s₉ := Expr.slot_ok m 9 (s:=f) (x:=e) rfl env.rank
  have s₁₀ := Expr.slot_ok m 10 (s:=f) (x:=L) rfl (Nat.lt_two_pow_self.le.trans env.space.span)
  have s₁₁ := Expr.slot_ok m 11 (s:=f) (x:=P.base) rfl (show P.base ≤ B by omega)
  have s₁₂ := Expr.slot_ok m 12 (s:=f) (x:=u) rfl (show u ≤ B by omega)
  have s₁₃ := Expr.slot_ok m 13 (s:=f) (x:=z) rfl (show z ≤ B by omega)
  have s₁₄ := Expr.slot_ok m 14 (s:=f) (x:=p.toNat) rfl
    (show p.toNat ≤ B by cases p <;> simp;omega)
  have hzin := add_ok s₁₃ (mul_ok s₉ h₇ (by omega)) (by omega)
  exact .cons s₉ (.cons s₁₀ (.cons s₁₁ (.cons ho (.cons h₈ (.cons h₆ (.cons h₁₀
    (.cons s₁₂ (.cons s₁₃ (.cons hzin (.cons s₁₄ .nil))))))))))

end BSV2.Appendix.Gen.Emit.Grid.Clock
