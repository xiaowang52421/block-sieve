import BSV2.AppendixScaleTicketWrite

/-! Install a compact monomial ticket by building the full deck, projecting
the selected rows, and publishing the addresses used by the walker. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Moves (Mapping mapSize inverseAt)
variable {b B U l G F r u q g a d c t p h rank mask src coef e : ℕ} {m : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {M : ∀ i, Mono (I i) E}

def installMonoRegs (s : Mem) (U G F r u q g a d t p h N V rank src coef e : ℕ) :=
  frame s [U,G,F,r,u,q,g,a,d,t,p,h,N,V,rank,src,coef,e]

def installMono (b l : ℕ) := Cmd.seq
  (.call [reg 0,reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 8,reg 9,reg 10,reg 11,reg 12]
    (Axis.build b l))
  (.seq
    (.call [reg 0,reg 13,reg 14,op .add (op .add (reg 14) (reg 12)) (lit 1),
      reg 9,reg 10,reg 15,reg 16] project)
    (.call [reg 17,lit 0,reg 15,reg 16] writeTicket))

def installMonoTime (b G U N V : ℕ) := 67+Axis.buildTime b G U N+projectTime U V

theorem installMono_ok [Fact (1<b)] (s : Mem) (hw : Whole J S)
    (setup : Axis.DeckRoom b B l U G F (total I) c t p h)
    (hi : Axis.Input W C M J m r F u q g a d c)
    (hm : Mapping (home C hw) m mask rank)
    (hr : rank+mapSize (total I)≤t) (hs : h+Axis.room U≤src)
    (hp : src+S.card≤coef) (hq : coef+S.card*U≤B) (he : e+3≤t) :
    ∃ v, Cmd.Runs m (installMonoRegs s U G F r u q g a d t p h (total I) S.card rank src coef e)
        B (installMonoTime b G U (total I) S.card) v (installMono b l) ∧
      InstallFrame e t (coef+S.card*U) m v ∧ (Ticket.mono M src coef).Words v e ∧
      (Ticket.mono M src coef).Booked W C hw v (coef+S.card*U) := by
  let f := installMonoRegs s U G F r u q g a d t p h (total I) S.card rank src coef e
  let N := total I
  have hmod := setup.work.fit.space.base
  have hU := setup.work.fit.arithmetic
  have hG := setup.work.arity
  have hF := setup.work.stride
  have hN := setup.work.size
  have hha := hi.inverse
  have hhd := hi.front
  have hct := setup.before
  have htp := setup.sources
  have hph := setup.coeffs
  have hrr := hi.rows.sizes.room
  have huu := hi.rows.sources
  have hqq := hi.rows.factors
  have hgg := hi.mask.room
  have hback : inverseAt rank N≤B := by unfold inverseAt mapSize N at *; omega
  have hsrc : src≤B := by omega
  have hcoef : coef≤B := by omega
  have hV : S.card≤B := by omega
  have aᵣ (x : Mem) (i y : ℕ) (ht : f i=y) (hy : y≤B) := slot_ok x i (s:=f) ht hy
  obtain ⟨m₁,h₁,k₁,hdeck⟩ := setup.build_ok f hi
  have hm₁ := hm.transfer (fun i hlt => k₁ i (Or.inl (by omega)))
  have hroom : ProjectRoom b B N S.card U rank t p src coef :=
    ⟨hmod,by dsimp [N]; omega,by dsimp [N]; omega,by dsimp [N]; omega,hp,by omega⟩
  obtain ⟨m₂,h₂,k₂,hproj⟩ :=
    hroom.project_ok f (axis_closed (home C hw) M hw) hm₁ hdeck
  have hv : (home C hw).V=S.card := rfl
  rw [hv] at h₂ k₂
  let x : Ticket I E := .mono M src coef
  obtain ⟨m₃,h₃,k₃,hw₃⟩ := writeTicket_ok (m:=m₂) f x (show e+3≤B by omega) hsrc hcoef
  have args₁ : Args m f B 26 [U,G,F,r,u,q,g,a,d,t,p,h,N]
      [reg 0,reg 1,reg 2,reg 3,reg 4,reg 5,reg 6,reg 7,reg 8,reg 9,reg 10,reg 11,reg 12] :=
    .cons (aᵣ m 0 U rfl (by omega)) (.cons (aᵣ m 1 G rfl hG)
      (.cons (aᵣ m 2 F rfl hF) (.cons (aᵣ m 3 r rfl (by omega))
        (.cons (aᵣ m 4 u rfl (by omega)) (.cons (aᵣ m 5 q rfl (by omega))
          (.cons (aᵣ m 6 g rfl (by omega)) (.cons (aᵣ m 7 a rfl (by omega))
            (.cons (aᵣ m 8 d rfl (by omega)) (.cons (aᵣ m 9 t rfl (by omega))
              (.cons (aᵣ m 10 p rfl (by omega)) (.cons (aᵣ m 11 h rfl (by omega))
                (.cons (aᵣ m 12 N rfl hN) .nil))))))))))))
  have arank := aᵣ m₁ 14 rank rfl (by omega)
  have aback := add_ok (add_ok arank (aᵣ m₁ 12 N rfl hN) (by unfold inverseAt at hback; omega))
    (lit_ok m₁ f (show 1≤B by omega)) hback
  have args₂ : Args m₁ f B 20 [U,S.card,rank,inverseAt rank N,t,p,src,coef]
      [reg 0,reg 13,reg 14,op .add (op .add (reg 14) (reg 12)) (lit 1),
        reg 9,reg 10,reg 15,reg 16] :=
    .cons (aᵣ m₁ 0 U rfl (by omega)) (.cons (aᵣ m₁ 13 S.card rfl hV)
      (.cons arank (.cons aback (.cons (aᵣ m₁ 9 t rfl (by omega))
        (.cons (aᵣ m₁ 10 p rfl (by omega)) (.cons (aᵣ m₁ 15 src rfl hsrc)
          (.cons (aᵣ m₁ 16 coef rfl hcoef) .nil)))))))
  have args₃ : Args m₂ f B 8 [e,0,src,coef] [reg 17,lit 0,reg 15,reg 16] :=
    .cons (aᵣ m₂ 17 e rfl (by omega)) (.cons (lit_ok m₂ f (Nat.zero_le _))
      (.cons (aᵣ m₂ 15 src rfl hsrc) (.cons (aᵣ m₂ 16 coef rfl hcoef) .nil)))
  refine ⟨m₃,(Cmd.seq_ok (Cmd.call_ok args₁ h₁) (Cmd.seq_ok (Cmd.call_ok args₂ h₂)
    (Cmd.call_ok args₃ h₃))).mono ?_, ?_, hw₃, ?_⟩
  · unfold installMonoTime
    omega
  · intro i hentry htable
    exact (k₃ i hentry).trans ((k₂ i (by omega)).trans (k₁ i (by omega)))
  · exact ⟨by omega,le_rfl,deck_right_of_ticket hproj k₃ (by omega) (by omega)⟩

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain
