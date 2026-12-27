import BSV2.GenEmitLong

/-! Materialize the entire functional table in block 9. Neither
the caller nor a third party supplies any precomputed weights. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Boundary Filter
open Recovery (block context gap)
variable {p : ℕ} [Fact p.Prime]

theorem Case.weight_bound (p d : ℕ) [Fact p.Prime] :
    Case.Linear p (fun x => weightSize p d x.n x.L x.S) := by
  let Γ := Case.addr p 9
  have g : Linear p (fun x => Gen.groups p d x.n x.L x.S) :=
    .of_le fun _ => chunks_bound (lanes_pos ..)
  have c : Short Γ.toFrame (fun _ => 12005) := .const 12005
  have e := Case.address_setup p 9
  have E := e.smooth.seed p e.small
  exact (g.factor (slot:=9) c).factor (slot:=9) E.small

def WeightedAt (p d k : ℕ) [Fact p.Prime] (c : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ (a : ℕ → ℕ) (S : ℕ) (h : Seed.Ready p n (parameter n) S)
    (B : ℕ), (n+2)^(50+k) ≤ B → ∀ (m s : Mem), ∃ w,
      Cmd.Runs m (AtResolution.context s (a n) n S) B (designTime n) w c ∧
      Keeps (block n 9) (gap n) m w ∧
      ArrayAt w (block n 9) (weightSize p d n (parameter n) S) (weights h d)

theorem weight_exec_at (p d : ℕ) [Fact p.Prime] : ∃ (c : Cmd) (k : ℕ), WeightedAt p d k c := by
  have h := Case.address_setup p 9
  have c := Case.height p 9
  have s := Case.small_height p 9
  obtain ⟨q,k,H⟩ := Case.emit (h.weights d c s (Case.span p 9 _))
    (h.weightSize d c s) (Case.weight_bound p d)
  refine ⟨q,k,?_⟩
  filter_upwards [H] with n hn
  intro a S h B hb m s
  exact hn ⟨n,a,m,s,S,h⟩ rfl B hb

def Weighted (p d k : ℕ) [Fact p.Prime] (c : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ (a : ℕ → ℕ) (h : Seed.Ready p n (parameter n) (resolution a n))
    (B : ℕ), (n+2)^(50+k) ≤ B → ∀ (m s : Mem), ∃ w,
      Cmd.Runs m (context s a n) B (designTime n) w c ∧
      Keeps (block n 9) (gap n) m w ∧
      ArrayAt w (block n 9) (weightSize p d n (parameter n) (resolution a n)) (weights h d)

theorem weight_exec (p d : ℕ) [Fact p.Prime] : ∃ (c : Cmd) (k : ℕ), Weighted p d k c := by
  obtain ⟨c,k,h⟩ := weight_exec_at p d
  refine ⟨c,k,?_⟩
  filter_upwards [h] with n hn
  exact fun a => hn a (resolution a n)

theorem Case.weight_fit_at (p d : ℕ) [Fact p.Prime] :
    ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, Seed.Ready p n (parameter n) S →
      weightSize p d n (parameter n) S ≤ n.sqrt := by
  filter_upwards [(weight_bound p d).time 0] with n hn
  intro S h
  have H := hn ⟨n,(fun _ => 0),0,0,S,h⟩ rfl
  rw [pow_zero,mul_one] at H
  exact (Nat.le_succ _).trans H

theorem Case.weight_fit (p d : ℕ) [Fact p.Prime] :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ → ℕ, Seed.Ready p n (parameter n) (resolution a n) →
      weightSize p d n (parameter n) (resolution a n) ≤ n.sqrt := by
  filter_upwards [weight_fit_at p d] with n hn
  exact fun a => hn (resolution a n)

end BSV2.RAM.Gen
