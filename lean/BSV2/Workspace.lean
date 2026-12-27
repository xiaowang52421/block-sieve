import BSV2.PowerDepth

/-! Dirty workspace semantics. Values outside the named coordinates
are arbitrary and must be restored exactly. -/
namespace BSV2.Sync
open Function
variable {E X Y W Z : Type} {a b d c k : ℕ}

open scoped Classical in
noncomputable def onEmbed (j : X ↪ W) (f : Endo E X) : Endo E W :=
  fun x w => if h : ∃ i, j i = w then f (x ∘ j) h.choose else x w

theorem embed_at (j : X ↪ W) (f : Endo E X) (x : W → E) (i : X) :
    onEmbed j f x (j i) = f (x ∘ j) i := by
  have hh : ∃ k, j k=j i := ⟨i,rfl⟩
  rw [onEmbed,dite_eq_left hh,j.injective hh.choose_spec]

theorem embed_off (j : X ↪ W) (f : Endo E X) (x : W → E) {w : W}
    (h : ∀ i, j i ≠ w) : onEmbed j f x w = x w := by
  rw [onEmbed,dite_eq_right (not_exists.mpr h)]

theorem embed_id (j : X ↪ W) : onEmbed j (id : Endo E X) = id := by
  funext x w
  by_cases h : ∃ i, j i=w
  · obtain ⟨i,rfl⟩ := h
    rw [embed_at];rfl
  · rw [embed_off _ _ _ (not_exists.mp h)];rfl

theorem embed_seq (j : X ↪ W) (f g : Endo E X) :
    onEmbed j g ∘ onEmbed j f = onEmbed j (g ∘ f) := by
  funext x w
  rw [Function.comp_apply]
  by_cases h : ∃ i, j i=w
  · obtain ⟨i,rfl⟩ := h
    rw [embed_at,embed_at,Function.comp_apply]
    exact congrFun (congrArg g (funext (fun r => embed_at j f x r))) _
  · rw [embed_off _ _ _ (not_exists.mp h),embed_off _ _ _ (not_exists.mp h),
      embed_off _ _ _ (not_exists.mp h)]

theorem nested (j : X ↪ Y) (i : Y ↪ W) (f : Endo E X) :
    onEmbed i (onEmbed j f) = onEmbed (j.trans i) f := by
  funext x w
  by_cases h : ∃ a, i a=w
  · obtain ⟨a,rfl⟩ := h
    by_cases he : ∃ t, j t=a
    · obtain ⟨t,rfl⟩ := he
      rw [embed_at,embed_at]
      exact (embed_at (j.trans i) f x t).symm
    · rw [embed_at,embed_off _ _ _ (not_exists.mp he)]
      exact (embed_off (j.trans i) f x (fun t ht => (not_exists.mp he t) (i.injective ht))).symm
  · rw [embed_off _ _ _ (not_exists.mp h)]
    exact (embed_off (j.trans i) f x (fun t => not_exists.mp h (j t))).symm

variable [CommRing E]

theorem Depth.embedded {f : Endo E X} (hf : Depth d f) (j : X ↪ W) :
    Depth d (onEmbed j f) := by
  classical
  let e := Equiv.ofInjective j j.injective
  let t := Equiv.sumCompl (fun w => w ∈ Set.range (⇑j))
  let g := (Equiv.sumCongr e (Equiv.refl _)).trans t
  have he : ∀ i, g (.inl i) = j i := fun _ => rfl
  have h := (hf.join (Depth.idle d)).transport g
  apply h.congr
  intro x w
  obtain ⟨(i|v),rfl⟩ := g.surjective w
  · rw [along,Equiv.symm_apply_apply,he,embed_at];rfl
  · rw [along,Equiv.symm_apply_apply,embed_off]
    · rfl
    · exact fun i hi => v.property ⟨i,hi⟩

/-- Including the live coordinates, at least c registers suffice. -/
def Space (d c : ℕ) (f : Endo E X) : Prop :=
  ∀ (W : Type) [Fintype W], c ≤ Fintype.card W → ∀ j : X ↪ W, Depth d (onEmbed j f)

theorem Depth.inplace {f : Endo E X} (hf : Depth d f) (c : ℕ) : Space d c f :=
  fun _ _ _ j => hf.embedded j

namespace Space
variable {f g : Endo E X}
theorem mono (hf : Space a c f) (hd : a ≤ b) (hc : c ≤ k) : Space b k f :=
  fun W _ h j => (hf W (hc.trans h) j).mono hd

theorem seq (hf : Space a c f) (hg : Space b c g) : Space (a+b) c (g ∘ f) := by
  intro W _ h j
  rw [← embed_seq]
  exact (hf W h j).seq (hg W h j)

theorem congr (hf : Space a c f) (he : ∀ x i, f x i = g x i) : Space a c g :=
  (show f=g from funext fun x => funext (he x)) ▸ hf

theorem embed {f : Endo E X} (hf : Space a c f) (j : X ↪ Y) :
    Space a c (onEmbed j f) := by
  intro W _ h i
  rw [nested]
  exact hf W h _

end Space

theorem spare [Fintype X] [Fintype Y] [Fintype W] (i : X ↪ W)
    (h : Fintype.card X + Fintype.card Y ≤ Fintype.card W) :
    ∃ j : Y ↪ W, ∀ x y, i x ≠ j y := by
  classical
  have he : Fintype.card Y ≤ Fintype.card {w // w ∉ Set.range (⇑i)} := by
    rw [Fintype.card_subtype_compl,Fintype.card_range]
    omega
  obtain ⟨a⟩ := Embedding.nonempty_of_card_le he
  exact ⟨⟨fun y => (a y).val,fun _ _ h => a.injective (Subtype.ext h)⟩,
    fun x y h => (a y).property ⟨x,h⟩⟩

def divide (i : X ↪ W) (j : Y ↪ W) (h : ∀ x y, i x ≠ j y) : (X ⊕ Y) ↪ W where
  toFun := Sum.elim i j
  inj' := by
    rintro (x|y) (u|v) hh
    · exact congrArg Sum.inl (i.injective hh)
    · exact (h _ _ hh).elim
    · exact (h _ _ hh.symm).elim
    · exact congrArg Sum.inr (j.injective hh)

end BSV2.Sync

