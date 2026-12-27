import BSV2.PolyTapeRounds
import BSV2.LunaScalePolyStageQuery

namespace BSV2.Appendix.Product.Tape

open BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Gen.Emit.Frame X} {b l : ℕ}

/-- Every pass of a level has a uniform tap query. -/
theorem passes_query {n c e i o j : X → ℕ} {first last : X → Layer (ZMod b)}
    (hl : l=2 ∨ l=3) (hn : Brief Γ n) (hc : Brief Γ c) (he : Brief Γ e)
    (hpow : ∀ x, n x=l^e x) (hi : Brief Γ i) (ho : Brief Γ o) (hj : Brief Γ j)
    (hf : Query Γ (fun x => first x (o x) (j x)))
    (ht : Query Γ (fun x => last x (o x) (j x))) :
    Query Γ (fun x => passes (n x) (c x) l (e x) (first x) (last x)
      (i x) (o x) (j x)) := by
  classical
  have rest : Query Γ (fun x => if i x ≤ e x then
      butterfly (n x) (c x) l (n x/l^(i x)) (o x) (j x)
      else if i x=e x+1 then last x (o x) (j x) else copy (o x) (j x)) := by
    refine Query.splitOn (hi.num.le he.num) ?_ ?_
    · intro Y Δ f p h
      have hle : ∀ y, l^(i (f y)) ≤ n (f y) := fun y => by
        rw [hpow]
        exact Nat.pow_le_pow_right (by omega) (h y)
      have hpw : Brief Δ (fun y => l^(i (f y))) :=
        ⟨(Quick.const l).pow (hi.scope p).num (hi.scope p).short
          ((hn.scope p).num.wide.mono hle), (hn.scope p).short.mono hle⟩
      have hA := (hn.scope p).div hpw.num
      exact (butterfly_query (hn.scope p) (hc.scope p) l hA (ho.scope p) (hj.scope p)).congr
        (fun y => (ite_eq_left (h y)).symm)
    · intro Y Δ f p h
      have heq := (hi.scope p).num.equal ((he.scope p).num.add (.const 1))
      exact (Query.choose heq (ht.scope p) (Query.copy (ho.scope p) (hj.scope p))).congr
        (fun y => (ite_eq_right (h y)).symm)
  exact (Query.choose (hi.num.equal (.const 0)) hf rest).congr (fun x => by
    unfold passes
    split_ifs <;> rfl)

end BSV2.Appendix.Product.Tape
