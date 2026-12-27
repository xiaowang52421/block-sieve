import BSV2.AppendixEngine

/-!
For each fixed modulus the arithmetic data are finite, chosen only once.
The binary case can use a one-dimensional free module. For residue
characteristic two the underlying module has rank at most six.
-/
namespace BSV2.Appendix.Gen
open Kernel Tensor
variable {p b : ℕ}

def rankOne (R : Type) [CommRing R] : PowerVec R R 1 where
  T := 1
  entry _ := LinearMap.id
  unit i j := by simp [Subsingleton.elim i j]
  cover z := by simp

theorem two_engine (ν : ℕ) : Nonempty (Engine (Scalar 2 ν)) := by
  classical
  obtain ⟨G,hG,hpos,hsmall,⟨B⟩,hl,⟨F⟩,⟨T⟩⟩ := mod2_lift ν
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let D : PowerVec (Scalar 2 ν) (AdjoinRoot G) G.natDegree :=
    PowerVec.ofBasis (AdjoinRoot.powerBasis' hG)
  let : Finite (AdjoinRoot G) := Finite.of_injective D.encode D.encode_injective
  let : Fintype (AdjoinRoot G) := Fintype.ofFinite _
  let r := Fintype.equivFin (AdjoinRoot G)
  obtain ⟨C,hC⟩ := Realizes.ternary_recipe hl T F
  exact ⟨{
    E := AdjoinRoot G
    radix := 3
    base := Or.inr rfl
    rank := G.natDegree
    positive := hpos
    small := hsmall
    coding := r
    phase := F
    paired := C
    leaves := hC.trans_le (by decide)
    scalar := ScalarBlock.scalar D
    restriction := ⟨D,ScalarBlock.scalar_good D⟩
    total := accepted r F B (Or.inr rfl) (by decide)
  }⟩

theorem odd_engine (hp : p.Prime) (hne : p ≠ 2) (ν : ℕ) :
    Nonempty (Engine (Scalar p ν)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hu := Cost.radix_unit ν hp
  rw [Supply.base,ite_eq_right hne,Nat.cast_ofNat] at hu
  obtain ⟨u,hU⟩ := hu.exists_right_inv
  let F := twoPhase u (mul_comm _ _ |>.trans hU)
  have hcop := (Nat.coprime_primes hp (show Nat.Prime 2 by decide)).mpr hne
  let D := rankOne (Scalar p ν)
  let r := Fintype.equivFin (Scalar p ν)
  obtain ⟨C,hC⟩ := Realizes.binary_recipe F rfl
  exact ⟨{
    E := Scalar p ν
    radix := 2
    base := Or.inl rfl
    rank := 1
    positive := le_rfl
    small := by decide
    coding := r
    phase := F
    paired := C
    leaves := hC.le
    scalar := ScalarBlock.scalar D
    restriction := ⟨D,ScalarBlock.scalar_good D⟩
    total := accepted r F (Kernel.primary p ν) (Or.inl rfl) hcop
  }⟩

theorem engine_exists (hp : p.Prime) (ν : ℕ) : Nonempty (Engine (Scalar p ν)) := by
  by_cases he : p=2
  · subst p;exact two_engine ν
  · exact odd_engine hp he ν

abbrev Machines (b : ℕ) := ∀ q : Part b, Engine (ZMod (Part.modulus q))

theorem machines_exist (b : ℕ) : Nonempty (Machines b) :=
  ⟨fun q => Classical.choice (engine_exists (Part.prime q) (Part.exponent q))⟩

theorem engine_size (A : Machines b) (q : Part b) : (A q).size ≤ b^6 := by
  have hq := (Part.prime q).pos
  have hb := (Nat.mem_primeFactors.mp q.property).2.2
  have hm := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (Part.modulus_dvd q)
  let : NeZero (Part.modulus q) := ⟨by unfold Part.modulus;positivity⟩
  have h := (A q).size_bound
  rw [ZMod.card] at h
  exact h.trans (Nat.pow_le_pow_left hm _)

end BSV2.Appendix.Gen
