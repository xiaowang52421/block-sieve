import BSV2.APRSharp

/-! Coprime character products give an injection into the nonprincipal
characters at the product modulus. -/
namespace BSV2.Primes
open Finset DirichletCharacter
noncomputable section
open scoped Classical
variable {d r : ℕ} [NeZero d] [NeZero r]

theorem mixed_injective (hc : d.Coprime r) :
    Function.Injective (fun p : Char d × Char r => mixed p.1 p.2) := by
  intro p q hp
  obtain ⟨χ,ρ⟩ := p
  obtain ⟨χ',ρ'⟩ := q
  change mixed χ ρ = mixed χ' ρ' at hp
  have hh : mixed (χ*χ'⁻¹) (ρ*ρ'⁻¹) = 1 := by
    unfold mixed
    simp only [map_mul, map_inv]
    calc
      _ = mixed χ ρ * (mixed χ' ρ')⁻¹ := by unfold mixed; rw [mul_inv_rev]; ac_rfl
      _ = 1 := by rw [hp, mul_inv_cancel]
  have he : χ = χ' := by
    by_contra hn
    exact mixed_ne hc (fun h => hn (mul_inv_eq_one.mp h)) _ hh
  subst χ'
  have hp' := hp
  unfold mixed at hp'
  have hr : ρ = ρ' := changeLevel_injective (r.dvd_mul_left d) (mul_left_cancel hp')
  exact Prod.ext rfl hr

theorem mixed_nonprincipal_sum (X : ℕ) (hc : d.Coprime r) :
    (∑ χ ∈ nonprincipal d, ∑ ρ ∈ nonprincipal r, plusTwist X (mixed χ ρ)) ≤
      overrun X (d*r) := by
  let f : Char d × Char r → Char (d*r) := fun p => mixed p.1 p.2
  let s := nonprincipal d ×ˢ nonprincipal r
  have hf : Function.Injective f := mixed_injective hc
  have hs : s.image f ⊆ nonprincipal (d*r) := by
    rintro ψ hψ
    obtain ⟨⟨χ,ρ⟩,hχρ,rfl⟩ := mem_image.mp hψ
    exact mem_erase.mpr ⟨mixed_ne hc (mem_erase.mp (mem_product.mp hχρ).1).1 ρ,
      mem_univ _⟩
  calc
    _ = ∑ p ∈ s, plusTwist X (f p) := by rw [sum_product]
    _ = ∑ χ ∈ s.image f, plusTwist X χ := (sum_image (fun _ _ _ _ h => hf h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => plusTwist_nonneg ..)

end
end BSV2.Primes

