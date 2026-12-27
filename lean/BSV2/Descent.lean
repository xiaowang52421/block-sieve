import BSV2.Unpair

/-! Restriction from a fixed power-basis extension back to the prescribed
prime-power ring. The input lives in coordinate zero, which is read back. -/
namespace BSV2.Kernel
open Finset Matrix Appendix Tensor
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {c j u : ℕ} {α : ℝ}

theorem shear_coord (B : PowerVec R E c) (x : BoolGrid j × Fin c → R)
    (y : BoolGrid j) (i : Fin c) :
    B.lift (shearPower j) x (y,i) = shearPower j (fun k => x (k,i)) y := by
  simp only [PowerVec.lift,PowerVec.pack,shearPower,PowerVec.encode_sum]
  refine sum_congr rfl fun z _ => ?_
  split
  · exact congrFun (B.pack_unpack x) (z,i)
  · simp [PowerVec.encode]

theorem shear_back (B : PowerVec R E c) (hc : 0 < c)
    (h : Feasible (R:=E) (shearPower j) u) :
    Feasible (R:=R) (shearPower j) (2*c^2*u) := by
  have he := (Feasible.input (B.expand_net h) Prod.fst).post (fun y => (y,⟨0,hc⟩))
  exact he.congr fun x y => shear_coord B (x ∘ Prod.fst) y ⟨0,hc⟩

theorem descend (B : PowerVec R E c) (hc : 0 < c) (h : Efficient α (U E)) :
    Efficient α (U R) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(2*(c:ℝ)^2)*C,by positivity,fun t => ?_⟩
  obtain ⟨v,hv,he⟩ := h t
  rw [shear_eq] at hv ⊢
  refine ⟨_,shear_back B hc hv,?_⟩
  push_cast
  apply (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2*c^2)).trans
  exact le_of_eq (by ring)

theorem shear_constant (h : Efficient α (U R)) :
    ∃ C : ℕ, ∀ j, ∃ v : ℕ, Feasible (R:=R) (shearPower j) v ∧
      (v:ℝ) ≤ C*(2:ℝ)^j*((j:ℝ)+1)^α := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD⟩ := exists_nat_gt C
  refine ⟨D,fun j => ?_⟩
  obtain ⟨v,hv,he⟩ := h j
  rw [shear_eq] at hv
  rw [Fintype.card_fin] at he
  norm_num only [Nat.cast_ofNat] at he
  exact ⟨v,hv,he.trans (by gcongr)⟩

theorem available (h : Efficient α (U R)) :
    ∃ C : ℕ, ∀ v : ℕ, C ≤ v → Cost.Kernels R v 1 α := by
  obtain ⟨C,h⟩ := shear_constant h
  choose w hw hbound using h
  refine ⟨C,fun v hv => ⟨w,hw,fun j => (hbound j).trans ?_⟩⟩
  rw [pow_one]
  gcongr

end BSV2.Kernel
