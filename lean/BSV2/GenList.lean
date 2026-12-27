import BSV2.GenPolynomial

/-! Short lists with computable random access. The entry operation
is used exclusively with an index proved to be in range. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {a n : A → ℕ} {s t : A → List ℕ}

def item (s : List ℕ) (j : ℕ) := s.getD j 0

theorem item_at {s : List ℕ} {i : ℕ} (hi : i<s.length) : item s i = s[i] :=
  List.getD_eq_getElem _ _ hi

theorem item_mem {s : List ℕ} {i : ℕ} (hi : i<s.length) : item s i ∈ s :=
  (item_at hi).symm ▸ List.getElem_mem hi

structure Seq (Γ : Scope A) (s : A → List ℕ) : Prop where
  length : Calc Γ (fun x => (s x).length)
  small : Short Γ.toFrame (fun x => (s x).length)
  atIndex : Table Γ (fun x => (s x).length) (fun x => item (s x))

namespace Seq

theorem scope (h : Seq Γ s) (p : Link Γ Δ f) : Seq Δ (fun y => s (f y)) :=
  ⟨h.length.scope p,p.short h.small,h.atIndex.scope p⟩

theorem get (h : Seq Γ s) (ca : Calc Γ a) (hi : ∀ x, a x<(s x).length) :
    Calc Γ (fun x => item (s x) (a x)) := h.atIndex.get ca hi

theorem congr (h : Seq Γ s) (he : ∀ x, s x=t x) : Seq Γ t := (funext he : s=t) ▸ h

theorem drop (h : Seq Γ s) (ca : Calc Γ a) : Seq Γ (fun x => (s x).drop (a x)) := by
  refine ⟨(h.length.sub ca).congr fun _ => List.length_drop.symm,
    h.small.mono (fun _ => by simp only [List.length_drop]; exact Nat.sub_le ..),?_⟩
  intro B Δ f p j cj hj
  have hi y : a (f y)+j y < (s (f y)).length := by
    have := hj y
    simp only [List.length_drop] at this
    omega
  exact ((h.scope p).get ((ca.scope p).add cj) hi).congr fun _ =>
    by simp only [item,List.getD_eq_getElem?_getD,List.getElem?_drop]

theorem take (h : Seq Γ s) (ca : Calc Γ a) : Seq Γ (fun x => (s x).take (a x)) := by
  refine ⟨(ca.min h.length).congr fun _ => List.length_take.symm,
    h.small.mono (fun _ => List.length_take_le' ..),?_⟩
  intro B Δ f p j cj hj
  have hi y := (hj y).trans_le (List.length_take_le' ..)
  exact ((h.scope p).get cj hi).congr fun y => by simp only [item_at (hj y),List.getElem_take,item_at (hi y)]

theorem append (h : Seq Γ s) (k : Seq Γ t) : Seq Γ (fun x => s x++t x) := by
  refine ⟨(h.length.add k.length).congr fun _ => List.length_append.symm,
    (h.small.add k.small).congr (fun _ => List.length_append.symm),?_⟩
  intro B Δ f p j cj hj
  apply (cj.less (h.length.scope p)).cases
  · intro C Θ g q hl
    exact ((h.scope (p.trans q)).get (cj.scope q) hl).congr fun z =>
      by simp only [item,List.getD_eq_getElem?_getD,List.getElem?_append_left (hl z),
        Function.comp_apply]
  intro C Θ g q hl
  have hu z : j (g z)-(s (f (g z))).length < (t (f (g z))).length := by
    have H := hj (g z)
    simp only [List.length_append] at H
    have := hl z
    omega
  exact ((k.scope (p.trans q)).get ((cj.sub (h.length.scope p)).scope q) hu).congr
    fun z => by simp only [item,List.getD_eq_getElem?_getD,Function.comp_apply,
      List.getElem?_append_right (not_lt.mp (hl z))]

theorem replicate (cn : Calc Γ n) (hn : Short Γ.toFrame n) (ca : Calc Γ a) :
    Seq Γ (fun x => List.replicate (n x) (a x)) := by
  refine ⟨cn.congr (fun _ => List.length_replicate.symm),
    hn.congr (fun _ => List.length_replicate.symm),?_⟩
  intro B Δ f p j _ hj
  exact (ca.scope p).congr fun y => by simp only [item_at (hj y),List.getElem_replicate]

end Seq
end BSV2.RAM.Gen
