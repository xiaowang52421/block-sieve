import BSV2.LambdaInput
import BSV2.LunaSectionLambdaFunctional
import BSV2.LunaScaleFastRootOK

/-! Standalone form of the functional preparation lemma. Arithmetic parameters are discovered by the command, from the two input words alone. The compressed rows recover the exact modified functional at every extension argument. -/
namespace BSV2.RAM.Gen.LambdaTable
open Appendix.Gen.Emit Supply Cost Filter
variable {p n L S d : ℕ}

open Finset Asymptotics
open scoped Classical
variable [Fact p.Prime]

theorem functional_card (h : Seed.Ready p n L S) (d : ℕ) {k : ℕ}
    (hk : k < Seed.period n p L S) (W : Finset ℕ) :
    (W.image ((h.design d).data.functional n k)).card ≤ 12005 := by
  classical
  let D := (h.design d).data
  let read (f : ℕ → ZMod (p^(d+1))) (z : AdjoinRoot (h.design d).poly) :=
    ∑ i ∈ range (Seed.rank p L), f i * D.coord i z
  have he : D.functional n k = read ∘ D.prepared n k := by
    funext w z
    exact D.prepared_eq (by have := h.resolution.1; omega)
      (period_cap (h.design d) h.resolution) hk w z
  rw [he,← image_image]
  exact card_image_le.trans (D.prepared_card n k W)

theorem lambda_lemma (p d : ℕ) [Fact p.Prime] :
    ∃ (c k : ℕ) (q : Cmd), 0 < c ∧
      (∀ ε : ℝ, 0 < ε → (fun n => (setupTime n:ℝ)) =o[atTop]
        (fun n : ℕ => (n.sqrt:ℝ)^ε)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ S, Resolution n S →
        ∃ (h : Seed.Ready p n (parameter n) S) (w : Mem),
          Cmd.Runs 0 (input n S) (2^wordBits n c-1)
            (setupTime n + Seed.period n p (parameter n) S *
              (H n * Seed.rank p (parameter n) * parameter n)^k) w q ∧
          ArrayAt w 0 (weightSize p d n (parameter n) S) (weights h d) ∧
          ∀ j < Seed.period n p (parameter n) S,
            (∀ W : Finset ℕ, (W.image ((h.design d).data.functional n j)).card ≤ 12005) ∧
            ∀ u, (∀ i < Seed.rank p (parameter n),
              storedCoeff h d w 0 j u i = (h.design d).data.prepared n j u i) ∧
              ∀ z, (h.design d).data.functional n j u z =
                ∑ i ∈ range (Seed.rank p (parameter n)),
                  storedCoeff h d w 0 j u i * (h.design d).data.coord i z := by
  obtain ⟨c,k,q,hc,hq⟩ := of_root p d (r:=fastRoot) (fun m s _ _ hn hb => fastRoot_ok m s hn hb)
  refine ⟨c,k,q,hc,fun _ he => setup_subpower he,?_⟩
  filter_upwards [Seed.ready p,parameter_eventually] with n hn hp
  intro S hs
  have h := hn _ _ hp hs
  obtain ⟨w,hw,ha⟩ := hq ⟨n,S,h⟩
  refine ⟨h,w,hw,ha,fun j hj => ⟨functional_card h d hj,fun u => ?_⟩⟩
  exact ⟨fun _ hi => storedCoeff_eq h d ha hj hi,stored_functional h d ha hj u⟩

end BSV2.RAM.Gen.LambdaTable
