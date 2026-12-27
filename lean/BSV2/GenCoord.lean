import BSV2.GenResidue
import BSV2.PowerVec

/-! Coordinates in the exact basis used by the Fourier data. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Finset
variable {R : Type} [CommRing R] {Q : R[X]}

noncomputable def coord (h : Q.Monic) (v : AdjoinRoot Q) (i : ℕ) :=
  (modByMonicHom h v).coeff i

namespace coord
variable (h : Q.Monic) (v w : AdjoinRoot Q) (i : ℕ)

theorem basis (j : Fin Q.natDegree) :
    coord h v j = (PowerVec.ofBasis (powerBasis' h)).encode v j := rfl

theorem cover :
    (∑ i ∈ range Q.natDegree, of Q (coord h v i) * root Q ^ i) = v := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (PowerVec.ofBasis (powerBasis' h)).cover v

theorem zero : coord h 0 i = 0 := by rw [coord,map_zero,coeff_zero]

theorem nonzero : v ≠ 0 ↔ ∃ i<Q.natDegree, coord h v i ≠ 0 := by
  constructor
  · contrapose!
    intro hz
    exact (cover h v).symm.trans (sum_eq_zero fun i hi => by rw [hz i (mem_range.mp hi),
      map_zero,zero_mul])
  · rintro ⟨i,_,hi⟩ rfl
    exact hi (zero _ _)

theorem add : coord h (v+w) i = coord h v i + coord h w i := by
  simp only [coord,map_add,coeff_add]

theorem sub : coord h (v-w) i = coord h v i - coord h w i := by
  simp only [coord,map_sub,coeff_sub]

theorem scale (a : R) : coord h (of Q a * v) i = a * coord h v i := by
  change coord h (algebraMap R (AdjoinRoot Q) a * v) i = _
  rw [coord,← Algebra.smul_def,map_smul,Polynomial.smul_eq_C_mul,coeff_C_mul]
  rfl

theorem scalar [Nontrivial R] (hd : 0<Q.natDegree) (a : R) :
    coord h (of Q a) i = if i=0 then a else 0 := by
  change coord h (mk Q (C a)) i = _
  rw [coord,modByMonicHom_mk,(modByMonic_eq_self_iff h).mpr
    (degree_lt_degree (by simpa only [natDegree_C] using hd)),coeff_C]

theorem small [Nontrivial R] : (modByMonicHom h v).degree < Q.degree := by
  obtain ⟨P,rfl⟩ := mk_surjective v
  rw [modByMonicHom_mk]
  exact degree_modByMonic_lt _ h

end coord
end BSV2.RAM.Gen
