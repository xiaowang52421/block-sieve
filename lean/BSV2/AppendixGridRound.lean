import BSV2.AppendixGridDesignBounds

/-! Coupled execution of bitmap construction, ledger construction and
one in-place selected shear. Registers after the first eight are
[e,L,cache,input,scratch,direction]. Future invocations need only the
ledger and the cache. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
variable {z : Address I → V b L} {p : Bool} {y₀ : ℕ}
variable {P : Bank.Plan b} {R : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {X : Coding.Cell I e → V b L} {A : PowerVec (ZMod b) E e}
variable {T : Pairs I} {J : Finset (Fin G)} {l : ℕ}
namespace Score
variable {z₀ : ℕ}

def roundRegs (s : Mem) (h z g G d j l N e L t u a : ℕ) (p : Bool) :=
  designRegs (frame s [e,L,t,u,a,p.toNat]) h z g G d j l N

def round (driver : Bank.Driver) := Cmd.seq design
  (.call [reg 8,reg 9,reg 10,op .add maskIndex (reg 7),reg 11,reg 12,reg 13]
    (Grid.active driver))

theorem Design.transfer (hr : Design C T Q J l m g)
    (he : ∀ i < cutAt g G (total I)+storage (total I), w i=m i) :
    Design C T Q J l w g := by
  refine ⟨⟨?_,?_⟩,hr.mask.transfer (fun i hi => he i (hi.trans_le (Nat.le_add_right ..))),
    hr.ledger.transfer (fun i _ hi => he i hi)⟩
  · intro i
    have := i.isLt
    unfold cutAt maskAt at he
    rw [he _ (by omega),hr.marks.on]
  · intro i
    have := i.isLt
    unfold cutAt maskAt at he
    rw [he _ (by omega),hr.marks.off]

def roundTime (P : Bank.Plan b) (D : Layout I) (e : ℕ) :=
  designTime (total I) G+(20+charge P D e)

theorem round_ok [NeZero b] (s : Mem) (p : Bool) (hp : P.Sound) (hr : P.ready m)
    (hx : Alphabet C T m h c) (hy : Alphabet C Q m z₀ c)
    (hd : 0 < d) (hj : j < G/d) (hc : c ≤ g) (hb : ceiling l G ≤ B)
    (ht : P.stop ≤ g) (ho : g+designSize (total I) G ≤ u)
    (env : Room P (target C T Q (chunk G d j) l) B L e (cutAt g G (total I)) u a R)
    (A : PowerVec (ZMod b) E e)
    (hi : Packed (target C T Q (chunk G d j) l) m u X) :
    let J := chunk G d j
    let D := target C T Q J l
    ∃ r w, Cmd.Runs m (roundRegs s h z₀ g G d j l (total I) e L P.base u a p) B
        (roundTime P D e) w (round P.driver) ∧
      Keeps g (designSize (total I) G) m r ∧
      Bank.Protect a (D.V+R) u (e*D.V) r w ∧ P.ready w ∧
      Design C T Q J l w g ∧
      Packed D w u (selectedAction Q Jᶜ (hits (signs T) J l) A p X) := by
  let J := chunk G d j
  let D := target C T Q J l
  let f := roundRegs s h z₀ g G d j l (total I) e L P.base u a p
  have ha := env.rows
  have hb' := env.fits
  have h₀ := env.ledger
  have hs := hp.header
  have hL := Nat.lt_two_pow_self.le.trans env.space.span
  have h₂ := (ceiling_le l G).1.trans hb
  obtain ⟨r,h₁,k₁,y₁⟩ := design_ok (B:=B) (frame s [e,L,P.base,u,a,p.toNat])
    hx hy hd hj hc hb (by omega)
  obtain ⟨w,h₃,k₃,hr',_,y₃⟩ := active_ok env hp f p (hp.stable hr k₁ ht)
    y₁.ledger A (hi.transfer (fun i _ => k₁ _ (Or.inr (by omega))))
  unfold cutAt maskAt at h₀
  have hg := Expr.slot_ok r 2 (s:=f) (x:=g) rfl (show g ≤ B by omega)
  have hG := Expr.slot_ok r 3 (s:=f) (x:=G) rfl (show G ≤ B by omega)
  have hN := Expr.slot_ok r 7 (s:=f) (x:=total I) rfl (show total I ≤ B by omega)
  have he := Expr.slot_ok r 8 (s:=f) (x:=e) rfl env.rank
  have hl := Expr.slot_ok r 9 (s:=f) (x:=L) rfl hL
  have ht' := Expr.slot_ok r 10 (s:=f) (x:=P.base) rfl (show P.base ≤ B by omega)
  have hu := Expr.slot_ok r 11 (s:=f) (x:=u) rfl (show u ≤ B by omega)
  have ha' := Expr.slot_ok r 12 (s:=f) (x:=a) rfl (show a ≤ B by omega)
  have hp' := Expr.slot_ok r 13 (s:=f) (x:=p.toNat) rfl (show p.toNat ≤ B by cases p <;> simp;omega)
  have hm := add_ok hg (mul_ok (lit_ok r f (show 2 ≤ B by omega)) hG (by omega)) (by omega)
  have ho' := add_ok hm hN (by omega)
  have run := Cmd.call_ok (.cons he (.cons hl (.cons ht' (.cons ho'
    (.cons hu (.cons ha' (.cons hp' .nil))))))) h₃
  refine ⟨r,w,Cmd.seq_ok h₁ run,k₁,k₃,hr',y₁.transfer ?_,
    packed_restrict C Q (eligible_hits (signs T) J l) y₃⟩
  intro i hi
  unfold cutAt maskAt at hi
  exact k₃ i (Or.inl (by omega)) (Or.inl (by omega))

end Score
end BSV2.Appendix.Gen.Emit.Grid
