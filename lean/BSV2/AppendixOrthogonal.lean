import BSV2.AppendixCoordinates

/-!
Crossing phases on orthogonal directions. Each local phase depends only
on the label, the power a and the auxiliary coordinates. In particular
it is independent of the chosen designated axis j.
-/
namespace BSV2.Appendix
open Finset Matrix
variable {l M : ℕ} [Fact l.Prime] {I K : Type} [Fintype I] [CommRing K]
  {v w : Vec l I} {H G : Space l I}

def localPhase (h x : Twins (Axis l I)) :=
  -(pairing h.1 h.2 + pairing h.1 x.2 + pairing h.2 x.1)

def interaction (h x : Twins (Axis l I)) :=
  pairing h.1 x.2 + pairing h.2 x.1

theorem split_phase (x y h g : Twins (Axis l I))
    (h1 : pairing h.1 g.2 = 0) (h2 : pairing h.2 g.1 = 0) :
    crossing (x+h) (y+g) =
      crossing x y + (localPhase h x + localPhase g y + interaction h y + interaction g x) := by
  simp only [crossing,localPhase,interaction,Prod.fst_add,Prod.snd_add,pair_sub_left,pair_sub,
    pair_add_left,pair_add]
  rw [pair_comm g.1 h.2,h1,h2,pair_comm x.1 g.2,pair_comm x.1 h.2,
    pair_comm y.1 g.2,pair_comm y.1 h.2]
  ring

namespace Cut

noncomputable def phase (S : Cut v H) (a : ZMod l) (x : Frame l M I) :=
  a⁻¹ * localPhase (H.line (S.layout M x).2) (S.zeroAnchor (S.layout M x).1.2)

theorem phase_axis (S : Cut v H) (ho : avoids v H) (a : ZMod l)
    (j : Fin M) (x : Frame l M I) :
    S.phase a x = a⁻¹ * localPhase (H.line (S.layout M x).2) (S.anchor j (S.layout M x).1) := by
  let z := (S.layout M x).2
  have h1 : pairing (H.line z).1 (direction v) = 0 :=
    (pair_comm ..).trans (ho _ (H.line_mem z).1)
  have h2 : pairing (H.line z).2 (direction v) = 0 :=
    (pair_comm ..).trans (ho _ (H.line_mem z).2)
  simp only [phase,localPhase,S.anchor_primary,S.anchor_secondary,pair_add,pair_scale]
  dsimp only [z] at h1 h2
  rw [h1,h2,mul_zero,mul_zero,add_zero,add_zero]

noncomputable def sourceTone (_S : Cut v H) (T : Cut w G)
    (a : ZMod l) (j : Fin M) (y : Base T M) : Modes H :=
  H.tune a (T.anchor j y)

theorem sourceTone_eval (S : Cut v H) (T : Cut w G)
    (a : ZMod l) (j : Fin M) (y : Base T M) (x : Modes H) :
    dot (S.sourceTone T a j y) x = a⁻¹ * interaction (H.line x) (T.anchor j y) :=
  H.tune_eval .. 

theorem crossed (S : Cut v H) (T : Cut w H.perp)
    (hv : dot v v=0) (hw : dot w w=0) (hs : avoids v H) (ht : avoids w H.perp)
    (a : ZMod l) (j : Fin M) (x y : Frame l M I) :
    a⁻¹ * crossing (inPair v j x) (inPair w j y) =
      a⁻¹ * crossing (S.anchor j (S.layout M x).1) (T.anchor j (T.layout M y).1) +
        (S.phase a x + T.phase a y +
        dot (S.sourceTone T a j (T.layout M y).1) (S.layout M x).2 +
        dot (T.sourceTone S a j (S.layout M x).1) (T.layout M y).2) := by
  have h1 := H.line_mem (S.layout M x).2
  have h2 := H.perp.line_mem (T.layout M y).2
  rw [S.split_pair hv hs,T.split_pair hw ht,split_phase _ _ _ _
    (H.perpendicular h1.1 h2.2) (H.perpendicular h1.2 h2.1),
    S.phase_axis hs a j,T.phase_axis ht a j,sourceTone_eval,sourceTone_eval]
  ring

def coefficient (F : Phase K l) (S : Cut v H) (T : Cut w G)
    (a : ZMod l) (j : Fin M) (x : Base S M) (y : Base T M) :=
  if T.parked j y = S.parked j x then
    F.inv^(Fintype.card I+1)*χ F (a⁻¹ * crossing (S.anchor j x) (T.anchor j y))
  else 0

def linkKey (S : Cut v H) (T : Cut w G) (j : Fin M) (p : Base S M × Base T M) :
    Key S T M := (p.1,(p.2.1.1 j,p.2.1.2 j),p.2.2)

theorem link_inj (F : Phase K l) (S : Cut v H) (T : Cut w G)
    (a : ZMod l) (j : Fin M) (x : Base S M) (y : Base T M)
    (x' : Base S M) (y' : Base T M)
    (h : coefficient F S T a j x y ≠ 0) (h' : coefficient F S T a j x' y' ≠ 0)
    (he : linkKey S T j (x,y) = linkKey S T j (x',y')) :
    x=x' ∧ y=y' := by
  obtain ⟨rfl,hk⟩ := Prod.mk.inj he
  obtain ⟨he,hz⟩ := Prod.mk.inj hk
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  have h1 : T.parked j y = S.parked j x := by
    by_contra hn
    exact h (ite_eq_right hn)
  have h2 : T.parked j y' = S.parked j x := by
    by_contra hn
    exact h' (ite_eq_right hn)
  have h3 := h1.trans h2.symm
  refine ⟨rfl,Prod.ext (Prod.ext ?_ ?_) hz⟩
  · funext i
    by_cases h : i=j
    · subst i; exact hx
    · exact congrFun (congrArg Prod.fst h3) ⟨i,h⟩
  · funext i
    by_cases h : i=j
    · subst i; exact hy
    · exact congrFun (congrArg Prod.snd h3) ⟨i,h⟩

end Cut
end BSV2.Appendix
