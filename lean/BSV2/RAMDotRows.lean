import BSV2.RAMDotCost

/-! An output routine for a batch of words with a site-dependent number of accumulation terms. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a n m R : X → ℕ} {v w : ∀ x, V b (L x)} {r : X → ZMod b}

open RowMem
variable {K N U : X → ℕ} {D : ∀ x, Rows b (L x) (K x) (N x) (U x)}
  {cost : ∀ x, Fin (N x) → ℕ}

omit [NeZero b] in
theorem Work.pricedRows (hk : Quick Γ K) (hN : Frozen Γ N) (hU : Frozen Γ U)
    (h : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      ∀ ⦃i : ∀ y, Fin (K (f y))⦄ ⦃j : ∀ y, Fin (N (f y))⦄ ⦃l : ∀ y, Fin (U (f y))⦄,
      Frozen Δ (fun y => (i y).val) → Frozen Δ (fun y => (j y).val) →
      Frozen Δ (fun y => (l y).val) →
      (∀ y, Keeps (a (f y)) (K (f y)*(N (f y)*U (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      Work Δ (fun y => cost (f y) (j y)) (fun y w =>
        let ptr := a (f y)+(i y).val*(N (f y)*U (f y))+(j y).val*U (f y)+(l y).val
        Keeps ptr 1 (Δ.mem y) w ∧ Rep (D (f y) (i y) (j y,l y)) (w ptr))) :
    Work Γ (fun x => K x*(∑ j, (cost x j+1))*U x) (fun x w =>
      Keeps (a x) (K x*(N x*U x)) (Γ.mem x) w ∧ PackedRows w (a x) (D x)) := by
  let V x (i : Fin (K x*(N x*U x))) := D x i.divNat (i.modNat.divNat,i.modNat.modNat)
  refine ((Work.indexed (a:=a) (C:=fun x i => cost x i.modNat.divNat)
    (F:=fun x i => Rep (V x i)) (hk.mul (hN.mul hU).num) ?_).post ?_).mono
      (fun _ => (sum_site ..).le)
  · intro Y Δ f t i ci H
    have ci₁ : Frozen Δ (fun y => (i y).divNat.val) :=
      fun _ _ g w => ((ci w).splitDigit (i:=fun z => i (g z)) ((hN.mul hU) (t.trans w))).1
    have ci₂ : Frozen Δ (fun y => (i y).modNat.val) :=
      fun _ _ g w => ((ci w).splitDigit (i:=fun z => i (g z)) ((hN.mul hU) (t.trans w))).2
    have cj : Frozen Δ (fun y => (i y).modNat.divNat.val) :=
      fun _ _ g w => ((ci₂ w).splitDigit (i:=fun z => (i (g z)).modNat) (hU (t.trans w))).1
    have cl : Frozen Δ (fun y => (i y).modNat.modNat.val) :=
      fun _ _ g w => ((ci₂ w).splitDigit (i:=fun z => (i (g z)).modNat) (hU (t.trans w))).2
    refine (h t (i:=fun y => (i y).divNat) (j:=fun y => (i y).modNat.divNat)
      (l:=fun y => (i y).modNat.modNat) ci₁ cj cl
      (fun y => (H y).subset le_rfl (Nat.add_le_add_left (i y).isLt.le _))).post ?_
    intro y w hw
    have eq := congrArg Fin.val (digit_join (i y))
    have eq' := congrArg Fin.val (digit_join (i y).modNat)
    simp only [digit] at eq eq'
    simp only [Nat.add_assoc,eq',eq] at hw
    exact hw
  intro x w hw
  refine ⟨hw.1,fun i j l => ?_⟩
  have q := hw.2 (digit i (digit j l))
  unfold V at q
  rw [(digit_split ..).1,(digit_split ..).2,(digit_split ..).1,(digit_split ..).2] at q
  simpa only [digit,Nat.add_assoc] using q

end BSV2.RAM
