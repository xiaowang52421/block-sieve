import BSV2.AppendixIndexedRecipe

/-! Two binary words are paired by matching positions. This is the
actual bit order used by Kernel.glue and the replay interpreter. -/
namespace BSV2.Appendix.Gen.Emit
open Kernel RAM.Tape
variable {X K : Type} {Γ : Frame X} {q : ℕ} {r : K ≃ Fin q} {t : X → ℕ}

def twinCode : Twin ≃ Fin (2*2) := prodCode (Equiv.refl _) (Equiv.refl _)

theorem glue_left {t : ℕ} {i : Fin (t+t)} {j : Fin t} (u : Columns t Twin)
    (he : finSumFinEquiv.symm i=Sum.inl j) :
    (u j).1 = Kernel.glue t u i := by
  have e : i=Fin.castAdd t j := finSumFinEquiv.symm_apply_eq.mp he
  rw [e]
  exact (Fin.append_left (fun k => (u k).1) (fun k => (u k).2) j).symm

theorem glue_right {t : ℕ} {i : Fin (t+t)} {j : Fin t} (u : Columns t Twin)
    (he : finSumFinEquiv.symm i=Sum.inr j) :
    (u j).2 = Kernel.glue t u i := by
  have e : i=Fin.natAdd t j := finSumFinEquiv.symm_apply_eq.mp he
  rw [e]
  exact (Fin.append_right (fun k => (u k).1) (fun k => (u k).2) j).symm

theorem Layout.twin (ht : Brief Γ t) (hw : Wide Γ (fun x => 2^t x)) :
    Layout Γ (fun x => wordCode twinCode (t x)) (fun x => cubeCode (t x+t x))
      (fun x => Kernel.glue (t x)) := by
  have hm := ht.add ht
  constructor
  · intro Y Δ f p a ha
    have hn : Wide Γ (fun x => 2^(t x+t x)) :=
      (hw.mul hw).congr (fun _ => (pow_add ..).symm)
    refine Coded.word (hm.scope p) (.const 2) (p.wide hn) _ ?_
    intro Z Ξ g u i hi
    let b := p.trans u
    have hh : Coded Ξ (fun z => sumCode (Equiv.refl (Fin (t (f (g z)))))
        (Equiv.refl (Fin (t (f (g z)))))) (fun z => finSumFinEquiv.symm (i z)) :=
      hi.congr (fun z => congrArg Fin.val (sum_refl (i z)).symm)
    unfold Coded
    apply hh.splitSum (ht.num.scope b)
    · intro U Θ j v s hs he
      have hx := (Coded.scope ha (u.trans v)).letter (ht.scope (b.trans v)) (.const _)
        (i:=s) hs
      exact (Coded.fst hx (.const 2)).num.congr (fun y => congrArg Fin.val (glue_left _ (he y)))
    · intro U Θ j v s hs he
      have hx := (Coded.scope ha (u.trans v)).letter (ht.scope (b.trans v)) (.const _)
        (i:=s) hs
      exact (Coded.snd hx (.const 2)).num.congr (fun y => congrArg Fin.val (glue_right _ (he y)))
  · intro Y Δ f p a ha
    refine Coded.word (ht.scope p) (.const _) (p.wide (fixed_width _ hw)) _ ?_
    intro Z Ξ g u i hi
    let b := p.trans u
    have hl := (Coded.scope ha u).letter (hm.scope b) (.const 2)
      (i:=fun z => Fin.castAdd _ (i z)) hi
    have hr := (Coded.scope ha u).letter (hm.scope b) (.const 2)
      (i:=fun z => Fin.natAdd _ (i z)) ((ht.num.scope b).add hi)
    exact hl.pair hr (.const 2)

theorem Indexed.interleave (ht : Brief Γ t) (hw : Wide Γ (fun x => 2^t x))
    {P : ∀ x, PowerTable K Twin (t x)}
    (h : Indexed Γ r (fun x => wordCode twinCode (t x))
      (fun x => wordCode twinCode (t x)) P) :
    Indexed Γ r (fun x => cubeCode (t x+t x)) (fun x => cubeCode (t x+t x))
      (fun x => Gen.interleave (P x)) := by
  have hu := Layout.twin ht hw
  have hn := (Quick.const 2).power (ht.add ht)
    ((hw.mul hw).congr (fun _ => (pow_add ..).symm))
  exact (h.input hn hu.fwd).post hn hu.inv

end BSV2.Appendix.Gen.Emit
