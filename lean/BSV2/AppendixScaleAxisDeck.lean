import BSV2.AppendixScaleAxisProcess

/-! Publish the source and coefficients for each target row in physical
order. All rows reuse the same one-lane accumulation space. -/
namespace BSV2.Appendix.Product.Machine.Scale.Axis
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B U l a d u h r q F G c g t p N : ℕ} {m : Mem}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
  {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Mono (I i) E}
  {J : Finset (Fin G)}

def deckRegs (s : Mem) (U G F r u q g a d t p h N : ℕ) :=
  frame s [U,G,F,r,u,q,g,a,d,t,p,h,N]

def axisArgs := [reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 8,reg 9,reg 12,reg 0]
def sourceAt := op .add (reg 10) (reg 0)
def accumAt := op .add (reg 12) (lit 2)
def coeffAt := op .add (reg 11) (op .mul (reg 0) (reg 1))
def publish (b l : ℕ) := Cmd.seq (.call axisArgs (process b l))
  (.seq (.store sourceAt (Expr.load (reg 12))) (.call [reg 1,accumAt,coeffAt] (unroll b)))
def build (b l : ℕ) := Cmd.repeatN (reg 12) (publish b l)
def publishTime (b G U : ℕ) := 40+processTime b G U+unrollTime b U
def buildTime (b G U N : ℕ) := 3+N*(publishTime b G U+3)

structure DeckRoom (b B l U G F N c t p h : ℕ) : Prop where
  work : Setup b B l U G F N c h
  before : c≤t
  sources : t+N≤p
  coeffs : p+N*U≤h

def Frozen (j U h t p : ℕ) (m v : Mem) : Prop :=
  ∀ i : ℕ, (i < h ∨ h + room U ≤ i) → i ≠ t + j →
    (i < p + j * U ∨ p + j * U + U ≤ i) → v i = m i

namespace DeckRoom
variable (env : DeckRoom b B l U G F (total I) c t p h)
include env

theorem publish_ok [Fact (1<b)] (s : Mem) (x : Address I)
    (hi : Input W C M J m r F u q g a d c) :
    let j := (Radix.code C x).val
    ∃ v, Cmd.Runs m (push (deckRegs s U G F r u q g a d t p h (total I)) j)
        B (publishTime b G U) v (publish b l) ∧ Frozen j U h t p m v ∧
      v (t+j)=(Radix.code C (shifted M J x)).val ∧
      Raw v (p+j*U) (W.encode ((Mono.parallel (Mono.mask M J)).scale x)) := by
  let j := (Radix.code C x).val
  let z := push (deckRegs s U G F r u q g a d t p h (total I)) j
  obtain ⟨_,hh,_,_,hb⟩ := env.work.limits
  have hct := env.before
  have ht := env.sources
  have hp := env.coeffs
  have ha := hi.inverse
  have hd := hi.front
  have hr := hi.rows.sizes.room
  have hu := hi.rows.sources
  have hq := hi.rows.factors
  have hg := hi.mask.room
  have hj : j<total I := (Radix.code C x).isLt
  have hrow : p+j*U+U≤h := (row_end p (Radix.code C) x U).trans hp
  have c₀ := slot_ok m 0 (s:=z) (x:=j) rfl (hj.le.trans env.work.size)
  have c₁ := slot_ok m 1 (s:=z) (x:=U) rfl (show U≤B by omega)
  have c₂ := slot_ok m 2 (s:=z) (x:=G) rfl env.work.arity
  have c₃ := slot_ok m 3 (s:=z) (x:=F) rfl env.work.stride
  have args : Args m z B 22 [U,G,F,r,u,q,g,a,d,h,j] axisArgs :=
    .cons c₁ (.cons c₂ (.cons c₃ (.cons (slot_ok m 4 (x:=r) rfl (by omega))
      (.cons (slot_ok m 5 (x:=u) rfl (by omega)) (.cons (slot_ok m 6 (x:=q) rfl (by omega))
        (.cons (slot_ok m 7 (x:=g) rfl (by omega)) (.cons (slot_ok m 8 (x:=a) rfl (by omega))
          (.cons (slot_ok m 9 (x:=d) rfl (by omega)) (.cons (slot_ok m 12 (x:=h) rfl (by omega))
            (.cons c₀ .nil))))))))))
  obtain ⟨v,hv,hk,hfrom,hx⟩ := env.work.process_ok z x hi
  have v₀ := slot_ok v 0 (s:=z) (x:=j) rfl (hj.le.trans env.work.size)
  have v₁₀ := slot_ok v 10 (s:=z) (x:=t) rfl (show t≤B by omega)
  have v₁₂ := slot_ok v 12 (s:=z) (x:=h) rfl (show h≤B by omega)
  have hstore := Cmd.store_ok (add_ok v₁₀ v₀ (by omega))
    (read_ok v₁₂ hfrom ((Radix.code C _).isLt.le.trans env.work.size))
  let w := write v (t+j) (Radix.code C (shifted M J x)).val
  have hwk : Keeps (t+j) 1 v w := fun i hi => by
    simp [w,write,show i≠t+j by omega]
  have hwx := hx.transfer hwk (Or.inr (by omega))
  have w₀ := slot_ok w 0 (s:=z) (x:=j) rfl (hj.le.trans env.work.size)
  have w₁ := slot_ok w 1 (s:=z) (x:=U) rfl (show U≤B by omega)
  have w₁₁ := slot_ok w 11 (s:=z) (x:=p) rfl (show p≤B by omega)
  have w₁₂ := slot_ok w 12 (s:=z) (x:=h) rfl (show h≤B by omega)
  have hsrc := add_ok w₁₂ (lit_ok w z hb) (by omega)
  have hdst := add_ok w₁₁ (mul_ok w₀ w₁ (by omega)) (by omega)
  obtain ⟨y,hy,hyk,hyx⟩ := unroll_ok (h:=p+j*U) z env.work.fit.space hwx
    (by omega) (by omega) (Or.inr (by omega))
  have hruns := Cmd.seq_ok (Cmd.call_ok args hv)
    (Cmd.seq_ok hstore (Cmd.call_ok (.cons w₁ (.cons hsrc (.cons hdst .nil))) hy))
  refine ⟨y,hruns.mono (by unfold publishTime;omega),?_,?_,hyx⟩
  · change Frozen j U h t p m y
    intro i hi hs hf
    rw [hyk _ hf,hwk _ (by omega),hk _ hi]
  · change y (t+j)=(Radix.code C (shifted M J x)).val
    rw [hyk _ (Or.inl (by omega))]
    simp [w,write]

theorem build_ok [Fact (1<b)] (s : Mem) (hi : Input W C M J m r F u q g a d c) :
    ∃ v, Cmd.Runs m (deckRegs s U G F r u q g a d t p h (total I))
        B (buildTime b G U (total I)) v (build b l) ∧
      Keeps t (h+room U-t) m v ∧ Deck W (Radix.code C) (Mono.parallel (Mono.mask M J)) v t p := by
  let z := deckRegs s U G F r u q g a d t p h (total I)
  let T := Mono.parallel (Mono.mask M J)
  let code := Radix.code C
  let P := fun j v => Keeps t (h+room U-t) m v ∧ ∀ x, (code x).val<j →
    v (t+(code x).val)=(code (shifted M J x)).val ∧
      Raw v (p+(code x).val*U) (W.encode (T.scale x))
  have hinit : P 0 m := ⟨Keeps.refl _ _ _,fun _ hx => (Nat.not_lt_zero _ hx).elim⟩
  have ht := env.sources
  have hp := env.coeffs
  have hc := env.before
  have hth : t≤h := by omega
  have hstep (j : ℕ) (hj : j<total I) (v : Mem) (hv : P j v) :
      ∃ w, Cmd.Runs v (push z j) B (publishTime b G U) w (publish b l) ∧ P (j+1) w := by
    obtain ⟨x,hx⟩ := code.surjective ⟨j,hj⟩
    have hval : (code x).val=j := congrArg Fin.val hx
    subst j
    have hiv := hi.transfer (fun i hi => hv.1 _ (Or.inl (by omega)))
    obtain ⟨w,hw,hk,hsrc,hcoef⟩ := env.publish_ok s x hiv
    change Frozen (code x).val U h t p v w at hk
    have hrow := (row_end p code x U).trans hp
    refine ⟨w,hw,?_,?_⟩
    · intro i hi
      exact (hk _ (by omega) (by omega) (by omega)).trans (hv.1 _ hi)
    · intro y hy
      rcases eq_or_ne y x with hyx|hyx
      · subst y
        exact ⟨hsrc,hcoef⟩
      have hne : (code y).val≠(code x).val :=
        fun he => hyx (code.injective (Fin.ext he))
      have hlt : (code y).val<(code x).val := by omega
      have hys : (code y).val<total I := hlt.trans hj
      have hbefore := Nat.mul_le_mul_right U (show (code y).val+1≤(code x).val by omega)
      rw [Nat.succ_mul] at hbefore
      obtain ⟨hs,hf⟩ := hv.2 y hlt
      refine ⟨(hk _ (Or.inl (by omega)) (by omega) (Or.inl (by omega))).trans hs,?_⟩
      intro k
      exact (hk _ (Or.inl (by have := k.isLt;omega)) (by omega)
        (Or.inl (by have := k.isLt;omega))).trans (hf k)
  have hN := slot_ok m 12 (s:=z) (x:=total I) rfl env.work.size
  obtain ⟨v,hv,hk,hy⟩ := Cmd.repeat_const hN P hinit hstep
  exact ⟨v,hv.mono (by unfold buildTime;omega),hk,⟨fun x => (hy x (code x).isLt).1,fun x => (hy x (code x).isLt).2⟩⟩

end DeckRoom
end BSV2.Appendix.Product.Machine.Scale.Axis
