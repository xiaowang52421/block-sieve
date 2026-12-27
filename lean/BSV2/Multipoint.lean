import BSV2.Expand

/-! Balanced product/remainder tree for evaluation on arbitrary points over a ring. -/
namespace BSV2.Coding
open Finset Polynomial ShortCost
variable {E : Type} [CommRing E] {s k m l h u : ℕ}

def eval (z : Fin s → E) (x : Fin k → E) (i : Fin s) :=
  ∑ j, x j * z i ^ j.val

theorem eval_at (z : Fin s → E) (x : Fin k → E) (i : Fin s) (hk : 0 < k) :
    eval z x i = aeval (z i) (Poly.polynomial x) := by
  rw [Poly.evaluate (Poly.poly_natural x hk),Poly.vector_poly]
  simp only [eval,Algebra.algebraMap_self,RingHom.id_apply]

noncomputable def nodal (z : Fin m → E) : E[X] := ∏ i, (X - C (z i))

theorem nodal_monic (z : Fin m → E) : (nodal z).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem nodal_degree [Nontrivial E] (z : Fin m → E) : (nodal z).natDegree=m := by
  rw [nodal,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

theorem nodal_root (z : Fin m → E) (i : Fin m) : aeval (z i) (nodal z) = 0 := by
  rw [nodal,map_prod]
  apply prod_eq_zero (mem_univ i)
  simp

noncomputable def down (z : Fin m → E) (x : Fin (m*2) → E) :=
  Poly.vector m (Poly.polynomial x %ₘ nodal z)

theorem down_eval [Nontrivial E] (z : Fin m → E) (x : Fin (m*2) → E) (i : Fin m) :
    eval z (down z x) i = eval z x i := by
  have hp := Nat.zero_lt_of_lt i.isLt
  have he : nodal z ≠ 1 := fun h => by
    have hh := nodal_degree z; rw [h,natDegree_one] at hh; omega
  have hd := (natDegree_modByMonic_lt (Poly.polynomial x) (nodal_monic z) he).trans_eq
    (nodal_degree z)
  rw [eval_at _ _ _ hp,eval_at _ x _ (by omega),down,Poly.poly_vector hd,
    modByMonic_eq_sub_mul_div,map_sub,map_mul,nodal_root,zero_mul,sub_zero]

def nodeFee (l : ℕ) (hl : l=2 ∨ l=3) (m : ℕ) := 2*work l 16000 hl m + m

theorem down_cost [Nontrivial E] (z : Fin m → E) (hp : 0 < m)
    (hl : l=2 ∨ l=3) (hu : IsUnit (l:E)) :
    Feasible (down z) (nodeFee l hl (m*2)) := by
  have hd := nodal_degree z
  have he := Poly.remainder_cost (nodal_monic z) (by omega) (by omega : (nodal z).natDegree < m*2)
    (Short.short_bilinear hl hu (C:=16000) le_rfl _)
  exact he.post (fun i : Fin m => ⟨i.val,by omega⟩)

def treeFee (l : ℕ) (hl : l=2 ∨ l=3) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2*(nodeFee l hl (2^(k+1)) + treeFee l hl k)

theorem eval_power [Nontrivial E] (hl : l=2 ∨ l=3) (hu : IsUnit (l:E))
    (hn : m = 2^h) (z : Fin m → E) :
    Feasible (eval (k:=m) z) (treeFee l hl h) := by
  induction h generalizing m with
  | zero =>
    rw [pow_zero] at hn
    subst m
    exact (Feasible.permute (fun _ : Fin 1 => (0 : Fin 1))).congr (fun x i => by simp [eval])
  | succ h ih =>
    rw [pow_succ] at hn
    subst m
    let M := 2^h
    let points (b : Fin 2) (j : Fin M) := z (finProdFinEquiv (j,b))
    have hp : 0 < M := by unfold M; positivity
    let fee := nodeFee l hl (M*2) + treeFee l hl h
    have sub (b : Fin 2) : Feasible
        (fun x => eval (points b) (down (points b) x)) fee :=
      (down_cost (points b) hp hl hu).seq (ih (m:=M) rfl (points b))
    have ha := Feasible.blocks (fun b x => eval (points b) (down (points b) x)) (fun _ => fee) sub
    have hsel := ha.post (fun i => ((finProdFinEquiv (m:=M) (n:=2)).symm i).swap)
    apply (hsel.mono ?_).congr
    · intro x i
      rw [down_eval]
      have eq := finProdFinEquiv.apply_symm_apply i
      simp only [Prod.swap,eval,points,Prod.mk.eta,eq]
      rfl
    · rw [treeFee,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      unfold fee M
      rw [pow_succ]

def promote (k m : ℕ) (x : Fin k → E) (i : Fin m) := coefficient k x i.val

theorem promote_cost (k m : ℕ) : Feasible (R:=E) (promote k m) 0 := by
  let f (i : Fin m) : Option (Fin k) := if h : i.val < k then some ⟨i.val,h⟩ else none
  apply (Feasible.copy f).congr
  intro x i
  unfold promote coefficient wires f
  split <;> rfl

theorem poly_promote (x : Fin k → E) (h : k ≤ m) :
    Poly.polynomial (promote k m x) = Poly.polynomial x := by
  ext i
  rw [Poly.poly_coeff, Poly.poly_coeff]
  by_cases hi : i < m
  · rw [coefficient_lt _ hi]; rfl
  · simp [coefficient,hi,show ¬ i < k by omega]

theorem eval_cost [Nontrivial E] (hl : l=2 ∨ l=3) (hu : IsUnit (l:E)) (z : Fin s → E)
    (hk : 0 < k) (hs : k ≤ s) :
    Feasible (eval (k:=k) z) (treeFee l hl (Nat.clog 2 s)) := by
  let m := 2^Nat.clog 2 s
  have hsm : s ≤ m := Nat.le_pow_clog (by decide) _
  let a := promote s m z
  let j (i : Fin s) : Fin m := ⟨i.val,i.isLt.trans_le hsm⟩
  have h := ((promote_cost k m).seq (eval_power hl hu rfl a)).post j
  rw [zero_add] at h
  apply h.congr
  intro x i
  rw [eval_at _ _ _ (hk.trans_le (hs.trans hsm)),poly_promote _ (hs.trans hsm),eval_at z _ _ hk]
  have he : a (j i) = z i := coefficient_lt _ i.isLt
  rw [he]

end BSV2.Coding

