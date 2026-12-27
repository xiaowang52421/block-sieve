import BSV2.Monomial

/-! A synchronous product on an arbitrary subset of axes. All contiguous
subprograms and both transpose directions use the same dense bound. -/
namespace BSV2.Tensor
open Finset SparseCount Row Coding
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {G e a q ell : ℕ}
  {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {α : ℝ} {u : ℕ → ℕ}

inductive Piece (I : Fin G → Type) (E : Type)
  | mono (T : ∀ i, Mono (I i) E)
  | shear (P : Pairs I)

def factors : Piece I E → Family I E
  | .mono T => Mono.axes T
  | .shear P => pairFamily P

noncomputable def countStage (e a : ℕ) : Piece I E → Stage I
  | .mono _ => ⟨false, fun i => Pairing.trivial (I i), fun _ => a*e⟩
  | .shear P => ⟨true,P,fun _ => 0⟩

omit [CommRing E] [∀ i, DecidableEq (I i)] in
theorem stage_local (e a : ℕ) (P : Piece I E) : (countStage e a P).Local e a := by
  cases P <;> simp [countStage,Stage.Local]

variable (B : PowerVec R E e)

noncomputable def emit : Piece I E → Step I e R
  | .mono T => Mono.step T B
  | .shear P => shearStep P B

theorem emit_act (P : Piece I E) :
    (emit B P).act = B.expandMatrix (product (factors P)) := by cases P <;> rfl

def chain : List (Piece I E) → Family I E
  | [] => fun _ => 1
  | t::ts => fun i => chain ts i * factors t i

theorem composite_eq (ps : List (Piece I E)) :
    composite (ps.map (emit B)) = B.expandMatrix (product (chain ps)) := by
  induction ps with
  | nil => rw [List.map_nil,composite,chain,product_one,B.expand_one]
  | cons t ts ih =>
    rw [List.map_cons,composite,ih,emit_act,chain,product_mul,B.expand_mul]

theorem cost_one (hA : CheapScale B a) (hu : HasShear R G u) {J : Finset (Fin G)}
    {S : Finset (Address I)} (hs : Whole J S) (t : Piece I E) :
    Feasible (selected (B.expandMatrix (partialOp (factors t) J)) (strip e S))
      (stageWork e u J S (countStage e a t)) := by
  cases t with
  | mono T =>
    rw [factors,Mono.partial_eq]
    exact mono_selected _ B hA S
  | shear P => exact shear_stage hu B P hs

theorem cost_chain (hA : CheapScale B a) (hu : HasShear R G u) {J : Finset (Fin G)}
    {S : Finset (Address I)} (hs : Whole J S) (ps : List (Piece I E)) :
    Feasible (selected (B.expandMatrix (partialOp (chain ps) J)) (strip e S))
      (denseReplay e u J S (ps.map (countStage e a))) := by
  induction ps with
  | nil =>
    have he : partialOp (chain (I:=I) (E:=E) []) J = 1 := by
      unfold partialOp
      rw [← product_one]
      congr 1
      funext i; simp [onlyOn,chain]
    rw [he,B.expand_one]
    refine ((pick_net (R:=R) (strip e S)).mono (Nat.zero_le _)).congr ?_
    intro x i
    rw [selected, Matrix.one_mulVec];rfl
  | cons t ts ih =>
    rw [chain,restrict_mul,B.expand_mul]
    exact selected_comp (keeps B (chain ts) hs) ih (cost_one B hA hu hs t)

theorem dense_all (hA : CheapScale B a) (hu : HasShear R G u) (hk : KernelLaw G a α u)
    (ha : 0 ≤ α) (ps : List (Piece I E)) (hlen : ps.length*a ≤ ell^q) :
    Dense B (chain ps) (denseCap e ell q α) := by
  intro J S hs
  apply (cost_chain B hA hu hs ps).mono
  apply denseReplay_le_cap hk ha (fun _ hc => hs.stable hc)
  · intro P hP
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hP
    exact stage_local e a t
  · rwa [List.length_map]

noncomputable def bound (e ell q : ℕ) (α : ℝ) := both e (denseCap e ell q α)

theorem scannable (hA : CheapScale B a) (hu : HasShear R G u) (hk : KernelLaw G a α u)
    (ha : 0 ≤ α) (ps : List (Piece I E)) (hlen : ps.length*a ≤ ell^q) :
    CanScan (bound e ell q α) (ps.map (emit B)) := by
  induction ps with
  | nil => trivial
  | cons t ts ih =>
    have h1 : ts.length*a ≤ ell^q :=
      (Nat.mul_le_mul_right a (Nat.le_succ ts.length)).trans hlen
    have h2 : [t].length*a ≤ ell^q :=
      (Nat.mul_le_mul_right a (Nat.succ_pos ts.length)).trans hlen
    have h3 := dense_all B hA hu hk ha [t] h2
    have ht : chain [t] = factors t := by
      funext i
      simp [chain]
    rw [ht] at h3
    rw [List.map_cons,CanScan,← List.map_cons,composite_eq,composite_eq,emit_act]
    exact ⟨scan_cost_transpose B _ (dense_all B hA hu hk ha _ hlen),
      scan_cost B _ h3,scan_cost_transpose B _ (dense_all B hA hu hk ha ts h1),ih h1⟩

theorem dense_law (he : 2 ≤ ell) (ha : 0 ≤ α) :
    DenseLaw e ell (q+2) α (bound e ell q α) := by
  intro V d
  have h := denseCap_law e ell q α V d
  unfold bound both
  push_cast
  have he1 : (2:ℝ) ≤ ell := by exact_mod_cast he
  have hu := Real.one_le_rpow (by simp : (1:ℝ) ≤ d+1) ha
  have ha' : 1 ≤ (ell:ℝ)^q := one_le_pow₀ (by linarith)
  have hz : 0 ≤ (ell:ℝ)^q*(e:ℝ)*V*((d:ℝ)+1)^α := by positivity
  have h1 : (V:ℝ)*e ≤ (ell:ℝ)^q*e*V*((d:ℝ)+1)^α := by
    simpa only [one_mul,mul_one,mul_comm,mul_left_comm,mul_assoc] using
      mul_le_mul (mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ (e:ℝ)*V)) hu
        (by norm_num) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ (ell:ℝ)^2 by nlinarith) hz
  rw [pow_add]
  linarith only [h,h1,h2]

end BSV2.Tensor

