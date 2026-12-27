import BSV2.GenCodeFactors

/-! Compute the residual quotients, stopping time and indexed list by one bounded RAM scheme. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]

theorem Calc.residues (c : Calc Γ n) (h : Short Γ.toFrame n) (hn : ∀ x, 0<n x) :
    Table Γ (fun x => n x + 1) (fun x => residueAfter (n x)) := by
  apply c.scan h c.wide (fun x i _ => (residue_bounds (hn x) i).2) c
  intro Y Δ f t i _ _ last
  have q := last.smallest ((t.short h).mono (fun y => (residue_bounds (hn (f y)) (i y)).2))
    (fun y => (residue_bounds (hn (f y)) (i y)).1)
  exact last.quot q (fun _ => Nat.minFac_pos _)

theorem Calc.chain (c : Calc Γ n) (h : Short Γ.toFrame n) (hn : ∀ x, 0<n x) :
    Seq Γ (fun x => primeChain (n x)) := by
  have tab := c.residues h hn
  have stop : Calc Γ (fun x => stopAt (n x)) := by
    apply c.locate h
    intro Y Δ f t i ci hi
    exact ((tab.scope t).get ci (fun y => (hi y).trans (Nat.lt_succ_self _))).test (.const 1)
  have len (a : ℕ) : (primeChain a).length=stopAt a := by
    simp [primeChain,primesTaken]
  refine ⟨stop.congr (fun _ => (len _).symm),h.mono (fun _ => (len _).le.trans (locate_bound ..)),?_⟩
  intro Y Δ f t i ci hi
  have ht y := ((hi y).trans_eq (len _)).trans_le (locate_bound ..)
  have cr := (tab.scope t).get ci (fun y => (ht y).trans (Nat.lt_succ_self _))
  have qr y := residue_bounds (hn (f y)) (i y)
  apply (cr.smallest ((t.short h).mono (fun y => (qr y).2)) (fun y => (qr y).1)).congr
  intro y
  refine Eq.trans ?_ (item_at (hi y)).symm
  simp only [primeChain,primesTaken,List.getElem_map,List.getElem_range]

end BSV2.RAM.Gen
