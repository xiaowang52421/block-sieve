import BSV2.RAMWorkFill

/-! A direct-address set built by writes. Repetition costs one store
per occurrence. An additional end cell can absorb skipped entries. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Finset
variable {X : Type} {Γ : Frame X} {a N r : X → ℕ} {key : X → ℕ → ℕ}

theorem Work.mark (ha : Frozen Γ a) (hN : Quick Γ N) (hr : Frozen Γ r)
    (hkey : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃g : Y → X⦄, Live Γ Δ g →
      ∀ ⦃i : Y → ℕ⦄, Frozen Δ i → (∀ y, i y<r (g y)) →
      (∀ y, Keeps (a (g y)) (N (g y)+1) (Γ.mem (g y)) (Δ.mem y)) →
      Quick Δ (fun y => key (g y) (i y)))
    (he : ∀ x i, i<r x → key x i ≤ N x) :
    Work Γ (fun x => N x+1+r x) (fun x w =>
      Keeps (a x) (N x+1) (Γ.mem x) w ∧
      Sieve.bitmap w (a x) (N x) ((range (r x)).image (key x))) := by
  have h₀ := Work.array (F:=fun _ _ => 0) ha (hN.add (.const 1))
    (fun _ _ _ _ _ _ _ _ => .const 0)
  apply Work.seq (S:=r) h₀
  intro Y Δ g t H
  let I y i w := Keeps (a (g y)) (N (g y)+1) (Γ.mem (g y)) w ∧
    Sieve.bitmap w (a (g y)) (N (g y)) ((range i).image (key (g y)))
  have hz y : I y 0 (Δ.mem y) := by
    refine ⟨(H y).1,fun j hj => ?_⟩
    simpa using (H y).2 j hj
  apply Work.scan (I:=I) (hr t) hz
  intro Z Θ f s i hi hl U
  have h := hkey (t.trans s) hi hl (fun z => (U z).1)
  apply Work.store ((ha (t.trans s)).add h) (.const 1)
  intro z
  have hlt := Nat.lt_succ_of_le (he _ _ (hl z))
  refine ⟨(U z).1.trans (Keeps.write_at (Nat.le_add_right ..) (Nat.add_lt_add_left hlt _) _),?_⟩
  rw [range_add_one,image_insert]
  exact Sieve.bitmap_set (U z).2 _

end BSV2.RAM
