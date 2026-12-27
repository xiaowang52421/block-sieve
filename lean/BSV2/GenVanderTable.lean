import BSV2.GenVanderStreams
import BSV2.GenStrip
import BSV2.GenRows
import BSV2.RAMVanderBank

/-! Materialize a rectangular family of computable coefficients consecutively from an arbitrary base address. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]
namespace Curve
open Hankel Coding.Chirp
noncomputable section

variable {b : ℕ} {W : ∀ x, Fin (n x) → ℕ → ZMod b}

theorem table_rect (a : Ready Γ n) (c : Ready Γ m)
    (h : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      ∀ {r : ∀ y, Fin (n (f y))} {i : Y → ℕ},
        Calc Δ (fun y => (r y).val) → Ready Δ i → (∀ y, i y<m (f y)) →
        Residue Δ (fun y => W (f y) (r y) (i y))) :
    Strip Γ (fun x => n x * m x) (fun x j w => StoredAt w j (m x) (W x)) := by
  let F (x : X) (j i : ℕ) := if hj : j<n x then (W x ⟨j,hj⟩ i).val else 0
  have H : Gen.Rows Γ n m F := by
    intro Y Δ f t j cj hj Z Θ g u i ci hi
    have e := h (t.trans u) (r:=fun z => ⟨j (g z),hj (g z)⟩) (cj.scope u)
      ⟨ci,((t.trans u).short c.small).mono fun z => (hi z).le⟩ hi
    exact e.val.congr fun z => by simp only [F,hj _,↓reduceDIte,Function.comp_apply]
  refine ⟨_,⟨a.count.mul c.count,a.small.mul c.small,H.table c.count⟩,?_⟩
  intro x j w hw r i hi
  rw [hw _ (Appendix.Product.Machine.linear_lt r.isLt hi),flat_index hi]
  simp only [F,r.isLt,↓reduceDIte]

end
end Curve

end BSV2.RAM.Gen
