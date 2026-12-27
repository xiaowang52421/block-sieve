import BSV2.GenSeed

/-! Products for the selected transform length. Before the length
has been selected we must cap the running product even on failure. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A : Type} {Γ : Scope A} {a w : A → ℕ} {s : A → List ℕ}

theorem prod_take_le (s : List ℕ) (hs : ∀ q ∈ s, 0<q) (i : ℕ) :
    (s.take i).prod ≤ s.prod := by
  have h : 0<(s.drop i).prod :=
    List.prod_pos fun _ hq => hs _ (List.mem_of_mem_drop hq)
  apply (Nat.le_mul_of_pos_right _ h).trans_eq
  rw [← List.prod_append,List.take_append_drop]

theorem Seq.prod (l : Seq Γ s) (hs : ∀ x q, q ∈ s x → 0<q)
    (hw : Wide Γ.toFrame (fun x => (s x).prod)) :
    Calc Γ (fun x => (s x).prod) := by
  let F x i := ((s x).take i).prod
  have h : Calc Γ (fun x => F x (s x).length) := by
    apply l.length.loop (F:=F) l.small hw (fun x i _ => prod_take_le _ (hs x) i)
    · exact .const 1
    intro B Δ f t i ci hi last
    exact (last.mul ((l.scope t).get ci hi)).congr fun y =>
      by simp only [F,List.take_succ_eq_append_getElem (hi y),List.prod_append,
        List.prod_singleton,item_at (hi y)]
  exact h.congr fun _ => by simp only [F,List.take_length]

theorem cap_mul (z q w : ℕ) (hp : 0<q) :
    min (min z w * q) w = min (z*q) w := by
  rcases le_total z w with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,min_eq_right (Nat.le_mul_of_pos_right _ hp),
    min_eq_right (h.trans (Nat.le_mul_of_pos_right _ hp))]

theorem Seq.caps (l : Seq Γ s) (hs : ∀ x q, q ∈ s x → 0<q)
    (ca : Calc Γ a) (cw : Calc Γ w) :
    Table Γ (fun x => (s x).length+1)
      (fun x i => min (a x*((s x).take i).prod) (w x)) := by
  apply l.length.scan l.small cw.wide (fun _ _ _ => min_le_right ..)
  · exact (ca.min cw).congr fun _ => by simp
  intro B Δ f t i ci hi last
  apply ((last.mul ((l.scope t).get ci hi)).min (cw.scope t)).congr
  intro y
  simp only [List.take_succ_eq_append_getElem (hi y),List.prod_append,List.prod_singleton,
    ← Nat.mul_assoc,item_at (hi y),cap_mul _ _ _ (hs _ _ (List.getElem_mem (hi y)))]

end BSV2.RAM.Gen
