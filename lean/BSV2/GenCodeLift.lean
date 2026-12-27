import BSV2.GenCodeOrder

/-! Assemble a primitive point in a field of bounded degree and lift the defining polynomial by least residues. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]

namespace Curve
open Polynomial Supply Lifting SparseCount
noncomputable section

def seedPoly (p s : ℕ) [Fact p.Prime] :=
  Seed.assemble p (dim p s) (primeChain (period p s))

theorem model (p s : ℕ) [hp : Fact p.Prime] :
    Model (GaloisField p (dim p s)) (period p s) (seedPoly p s) ∧
      (seedPoly p s).natDegree ≤ dim p s := by
  let _ := Fintype.ofFinite (GaloisField p (dim p s))
  have hd := dim_pos p s
  have hc := GaloisField.card p _ hd.ne'
  rw [Nat.card_eq_fintype_card] at hc
  have ht := (Nat.zero_le s).trans_lt (fits p s)
  have h := assemble_ok (primeChain (period p s))
    (fun _ he => (chain_prime ht he).1) hd hc (by rw [chain_product ht]; exact dvd_rfl)
  rw [chain_product ht] at h
  exact h

def poly (p d s : ℕ) [Fact p.Prime] : (ZMod (p^(d+1)))[X] :=
  monicOf (seedPoly p s).natDegree (fun i => ((seedPoly p s).coeff i).val)

theorem poly_ok (p d s : ℕ) [hp : Fact p.Prime] :
    (poly p d s).Monic ∧ 0<(poly p d s).natDegree ∧ (poly p d s).natDegree ≤ dim p s ∧
    (poly p d s).map (reduce p d)=seedPoly p s := by
  let : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  let _ := Fintype.ofFinite (GaloisField p (dim p s))
  obtain ⟨hm,hr,_⟩ := (model p s).1.basic
  have he : (poly p d s).natDegree=(seedPoly p s).natDegree := (monicOf_ok ..).2
  refine ⟨(monicOf_ok ..).1,hr.trans_eq he.symm,he.le.trans (model p s).2,?_⟩
  ext i
  rw [poly,coeff_map,monicOf_coeff]
  split
  next _ => rw [map_natCast,ZMod.natCast_zmod_val]
  next hi =>
    split
    next he => rw [map_one,he,hm.coeff_natDegree]
    next he => rw [map_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

end
end Curve

end BSV2.RAM.Gen
