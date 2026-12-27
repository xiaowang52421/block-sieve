import BSV2.LambdaTight

/-! The two preparation lemmas with all startup work included in the
displayed polynomial. The same finite command works for every resolution. -/
namespace BSV2.RAM.Gen.LambdaTable
open Appendix.Gen.Emit Supply Cost Filter
variable {p n L S d : ℕ}

open Finset
open scoped Classical

theorem extension_time (p d : ℕ) [Fact p.Prime] :
    ∃ (c k : ℕ) (q : Cmd), 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ S, Resolution n S →
        ∃ (h : Seed.Ready p n (parameter n) S) (w : Mem),
          Cmd.Runs 0 (input n S) (2^wordBits n c-1)
            ((H n * Seed.rank p (parameter n) * parameter n)^k) w q ∧
          Plan h d 0 w := by
  obtain ⟨q,k,hq⟩ := emit_design p d
  refine ⟨k+3,max 6 (4*k)+1,start fastRoot q,by omega,?_⟩
  filter_upwards [Seed.ready p,parameter_eventually] with n hn hp
  intro S hs
  have h := hn _ _ hp hs
  let x : Request p := ⟨n,S,h⟩
  obtain ⟨w,hw,_,ha⟩ := hq x
  have hu := short_program (x:=x) (r:=k) (k:=4*k) (q:=q) (u:=1)
    (by decide) (w:=w) (by rw [one_mul]; exact hw)
  rw [one_mul] at hu
  exact ⟨h,w,hu,ha⟩

theorem coefficient_time (p d : ℕ) [Fact p.Prime] :
    ∃ (c k : ℕ) (q : Cmd), 0 < c ∧
      ∀ᶠ n : ℕ in atTop, ∀ S, Resolution n S →
        ∃ (h : Seed.Ready p n (parameter n) S) (w : Mem),
          Cmd.Runs 0 (input n S) (2^wordBits n c-1)
            (Seed.period n p (parameter n) S *
              (H n * Seed.rank p (parameter n) * parameter n)^k) w q ∧
          ArrayAt w 0 (weightSize p d n (parameter n) S) (weights h d) ∧
          ∀ j < Seed.period n p (parameter n) S,
            (∀ W : Finset ℕ, (W.image ((h.design d).data.functional n j)).card ≤ 12005) ∧
            ∀ u, (∀ i < Seed.rank p (parameter n),
              storedCoeff h d w 0 j u i = (h.design d).data.prepared n j u i) ∧
              ∀ z, (h.design d).data.functional n j u z =
                ∑ i ∈ range (Seed.rank p (parameter n)),
                  storedCoeff h d w 0 j u i * (h.design d).data.coord i z := by
  obtain ⟨q,k,hq⟩ := emit p d
  refine ⟨k+3,max 6 (15+4*k)+1,start fastRoot q,by omega,?_⟩
  filter_upwards [Seed.ready p,parameter_eventually] with n hn hp
  intro S hs
  have h := hn _ _ hp hs
  let x : Request p := ⟨n,S,h⟩
  obtain ⟨w,hw,ha⟩ := hq x
  refine ⟨h,w,short_program (x:=x) h.length.1 hw,ha,fun j hj => ⟨functional_card h d hj,fun u => ?_⟩⟩
  exact ⟨fun _ hi => storedCoeff_eq h d ha hj hi,stored_functional h d ha hj u⟩

end BSV2.RAM.Gen.LambdaTable
