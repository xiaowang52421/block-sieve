import BSV2.AppendixGridCompile

/-! Whole sparse round from physical matching rows and a compact
input pack. The number of words, ledger address and bucket widths are
read or computed by the program. The cached kernel bank is reusable. -/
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

def runRegs (s : Mem) (r a a' F h G d j l e L t u z : ℕ) (p : Bool) :=
  compileRegs (frame s [e,L,t,u,z,p.toNat]) r a a' F h G d j l

def ledgerE := op .add (op .add stop (op .mul (lit 2) (reg 5))) volume

def run (driver : Bank.Driver) := Cmd.seq compile
  (.call [reg 9,reg 10,reg 11,ledgerE,reg 12,reg 13,reg 14] (Grid.active driver))

def runTime (P : Bank.Plan b) (D : Layout I) (e F : ℕ) :=
  buildTime (total I) G F+(58+charge P D e)

theorem ledgerE_ok (s : Mem) (r a a' : ℕ) (hG : 0<G)
    (hh : h+buildSize (total I) G F ≤ B)
    (hx : Both C T M m h F) (hN : 0 < total I) :
    Runs m (duplexRegs s r a a' F h G) B 45 (ledgerAt h (total I) G F) ledgerE := by
  have he := (ledger_le ..).trans hh
  unfold ledgerAt Score.cutAt Score.maskAt at he
  have hp : past h G F ≤ B := by omega
  have h₅ := Expr.slot_ok m 5 (s:=duplexRegs s r a a' F h G) (x:=G) rfl
    (show G ≤ B by omega)
  have hs := add_ok (next_ok s m r a a' hG hp) (sized_ok s m r a a' hG hp) hp
  have hv := volume_ok s r a a' hG hp hx hN (by omega)
  have hu := mul_ok (lit_ok _ _ (show 2 ≤ B by omega)) h₅ (by omega)
  have ha := add_ok hs hu (by change past h G F+2*G ≤ B;omega)
  exact add_ok ha hv (by change past h G F+2*G+total I ≤ B;omega)

theorem run_ok [NeZero b] (s : Mem) (p : Bool) (hp : P.Sound) (hr : P.ready m)
    (hx : Rows C T m r a F c) (hy : Rows C M m r a' F c)
    (hd : 0 < d) (hj : j < G/d) (hc : c ≤ h) (hN : 0<total I)
    (hb : Score.ceiling l G ≤ B) (ht : P.stop ≤ h) (hh : h+buildSize (total I) G F ≤ u)
    (hs : Planes.Space b L B) (he : e ≤ B)
    (hw : Score.readyWidth P (layout C T M (chunk G d j) l) R)
    (hu : u+e*(layout C T M (chunk G d j) l).V ≤ z)
    (hf : z+(layout C T M (chunk G d j) l).V+R ≤ B)
    (A : PowerVec (ZMod b) E e)
    (hi : Packed (layout C T M (chunk G d j) l) m u X) :
    let J := chunk G d j
    let D := layout C T M J l
    ∃ v w, Cmd.Runs m (runRegs s r a a' F h G d j l e L P.base u z p) B
        (runTime P D e F) w (run P.driver) ∧
      Keeps h (buildSize (total I) G F) m v ∧
      Bank.Protect z (D.V+R) u (e*D.V) v w ∧ P.ready w ∧
      Ready C T M J l w h F ∧
      Packed D w u (selectedAction (Clock.pairs M) Jᶜ D.selected A p X) := by
  let J := chunk G d j
  let D := layout C T M J l
  let f := runRegs s r a a' F h G d j l e L P.base u z p
  let q := frame s [e,L,P.base,u,z,p.toNat]
  have hh' : h+buildSize (total I) G F ≤ B := by omega
  have hG : 0 < G := Nat.zero_lt_of_lt (hj.trans_le (Nat.div_le_self G d))
  have env : Room P D B L e (ledgerAt h (total I) G F) u z R :=
    ⟨hs,he,fun i => (hw i).1,by omega,(ledger_le ..).trans hh,hu,hf,fun i => (hw i).2⟩
  obtain ⟨v,rv,kv,yv⟩ := compile_ok q hx hy hd hj hc hh' hb hN
  obtain ⟨w,rw',kw,hr',_,yw⟩ := active_ok env hp f p (hp.stable hr kv ht) yv.ledger A
    (hi.transfer (fun i _ => kv _ (Or.inr (by omega))))
  have ha := hp.header
  have hL := Nat.lt_two_pow_self.le.trans hs.span
  have h₂ := (Score.ceiling_le l G).1.trans hb
  have h₉ := Expr.slot_ok v 9 (s:=f) (x:=e) rfl he
  have h₁₀ := Expr.slot_ok v 10 (s:=f) (x:=L) rfl hL
  have h₁₁ := Expr.slot_ok v 11 (s:=f) (x:=P.base) rfl (show P.base ≤ B by omega)
  have h₁₂ := Expr.slot_ok v 12 (s:=f) (x:=u) rfl (show u ≤ B by omega)
  have h₁₃ := Expr.slot_ok v 13 (s:=f) (x:=z) rfl (show z ≤ B by omega)
  have h₁₄ := Expr.slot_ok v 14 (s:=f) (x:=p.toNat) rfl (show p.toNat ≤ B by cases p <;> simp;omega)
  have h₀ := ledgerE_ok (frame q [d,j,l]) r a a' hG hh' yv.both hN
  have hrun := Cmd.call_ok (.cons h₉ (.cons h₁₀ (.cons h₁₁ (.cons h₀
    (.cons h₁₂ (.cons h₁₃ (.cons h₁₄ .nil))))))) rw'
  refine ⟨v,w,Cmd.seq_ok rv hrun,kv,kw,hr',yv.transfer ?_,
    packed_restrict C (Clock.pairs M) (eligible_hits _ _ _) yw⟩
  intro i hh₁
  exact kw i (Or.inl (by omega)) (Or.inl (by omega))

end BSV2.Appendix.Gen.Emit.Grid.Clock
