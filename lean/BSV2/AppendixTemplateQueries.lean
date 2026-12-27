import BSV2.AppendixColumnLayout

/-!
Only the numeric code of the chosen template is needed at runtime.
Success of decoding supplies the typed trail for the proof. The entire
column rectangle is relabelled by actual digit queries.
-/
namespace BSV2.Appendix.Gen.Emit
variable {K : Type} [CommRing K] [DecidableEq K] {l q : ℕ} [NeZero l] {r : K ≃ Fin q}

abbrev Body (q : ℕ) (T : Template K l) :=
  Fin (tapeWidth q (Fintype.card (Plane l T.width)) l T.rows T.rows T.code.size)

def Parsed (r : K ≃ Fin q) (T : Template K l) (b : Body q T) :=
  parseScript l r (alphabet l T.width) (Equiv.refl _) T.code.size (Equiv.refl _) b = some T.code

theorem decoded_fields {z : ℕ} {T : Template K l} (h : decodeTemplate l r z = some T) :
    T.width=(fields z).1 ∧ T.rows=(fields z).2.1 ∧ T.code.size=(fields z).2.2.1 ∧
      ∃ b : Body q T, Parsed r T b ∧ b.val=(fields z).2.2.2 := by
  unfold decodeTemplate at h
  dsimp only at h
  split at h
  · next he =>
    obtain ⟨P,hP,hT⟩ := Option.map_eq_some_iff.mp h
    subst T
    have hn := parse_size _ _ _ _ _ _ _ hP
    refine ⟨rfl,rfl,hn,?_⟩
    have hv (n) (he' : n = (fields z).2.2.1) :
        parseScript l r (alphabet l (fields z).1) (Equiv.refl (Fin (fields z).2.1))
          n (Equiv.refl (Fin (fields z).2.1)) ⟨(fields z).2.2.2,by rw [he'];exact he⟩ = some P := by
      subst n;exact hP
    exact ⟨_,hv _ hn,rfl⟩
  · contradiction

variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {T : X → Template K l} {k z : X → ℕ}

structure Available (Γ : Frame X) (r : K ≃ Fin q) (T : X → Template K l) : Prop where
  width : Brief Γ (fun x => (T x).width)
  rows : Brief Γ (fun x => (T x).rows)
  size : Brief Γ (fun x => (T x).code.size)
  letters : Brief Γ (fun x => l^(T x).width)
  parsed : ∃ b : ∀ x, Body q (T x), (∀ x, Parsed r (T x) (b x)) ∧
    Quick Γ (fun x => (b x).val)

namespace Available

theorem scope (h : Available Γ r T) (p : View Γ Δ f) : Available Δ r (fun y => T (f y)) := by
  obtain ⟨b,hb,hv⟩ := h.parsed
  exact ⟨h.width.scope p,h.rows.scope p,h.size.scope p,h.letters.scope p,
    ⟨fun y => b (f y),fun y => hb (f y),hv.scope p⟩⟩

theorem of_code (hz : Brief Γ z) (h : ∀ x, decodeTemplate l r (z x) = some (T x))
    (hm : Short Γ (fun x => l^(T x).width)) : Available Γ r T := by
  obtain ⟨ha,hw,hn,hb⟩ := hz.header
  have hv := ha.congr (b:=fun x => (T x).width) (fun x => (decoded_fields (h x)).1.symm)
  choose b hp he using (fun x => (decoded_fields (h x)).2.2.2)
  exact ⟨hv,hw.congr (fun x => (decoded_fields (h x)).2.1.symm),
    hn.congr (fun x => (decoded_fields (h x)).2.2.1.symm),
    ⟨(Quick.const l).power hv (hm.larger Γ.le),hm⟩,
    ⟨b,hp,hb.num.congr (fun x => (he x).symm)⟩⟩

variable [Fintype K] {P : ∀ x, DFTTable K l (k x)} {F : Phase K l}

theorem program (h : Available Γ r T) (hk : Brief Γ k)
    (hw : Wide Γ (fun x => l^((T x).width*k x)))
    (hp : Indexed Γ r (fun x => planeOrder l (k x)) (fun x => planeOrder l (k x)) P)
    (hg : ∀ x, (P x).Good (dft F)) :
    Indexed Γ r
      (fun x => prodCode (Equiv.refl (Fin (T x).rows)) (planeOrder l ((T x).width*k x)))
      (fun x => prodCode (Equiv.refl (Fin (T x).rows)) (planeOrder l ((T x).width*k x)))
      (fun x => (T x).program (P x)) := by
  obtain ⟨b,hb,hu⟩ := h.parsed
  let S := fun x => (⟨Fin (T x).rows,(T x).rows,Equiv.refl _,(T x).code,b x,hb x⟩ :
    Trail l r (alphabet l (T x).width) (Equiv.refl (Fin (T x).rows)))
  have hs : OnTrail Γ S := ⟨h.letters.cards,h.rows,h.size,h.rows,hu⟩
  have hd := (Quick.const l).power (h.width.mul hk) hw
  have hn := h.rows.num.mul hd
  have hd' := h.letters.cards.num.power hk (cards_wide hw)
  have hi := hs.indexed (P:=P) (F:=F) ⟨hk,cards_wide hw,hp,hg⟩
  have he := (Layout.identity (fun x => Equiv.refl (Fin (T x).rows))).prod
    (Layout.columns h.width hk h.letters hw) hd hd'
  exact (hi.input hn he.inv).post hn he.fwd

end Available
end BSV2.Appendix.Gen.Emit
