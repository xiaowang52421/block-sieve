import BSV2.Parallel

/-! Assemble the assigned sets into the complete exceptional-row primitive. -/
namespace BSV2.Row
open Finset SparseCount Coding
open Boundary (chunks lanes)
variable {R X Y J : Type} [CommRing R] [DecidableEq Y] [Fintype X]
variable {G r e b p ν H ell q β m : ℕ} {I : Fin G → Type}

theorem union_rows {M : Matrix Y X R} (s : Finset J) (S : J → Finset Y) (T : Finset Y)
    (cover : ∀ i ∈ T, ∃ j ∈ s, i ∈ S j) (cost : J → ℕ)
    (h : ∀ j ∈ s, Feasible (batch m (selected M (S j))) (cost j)) :
    Feasible (batch m (selected M T)) (∑ j ∈ s, cost j) := by
  classical
  obtain ⟨P,hp,hs⟩ := Feasible.stack_on (A:=fun _ => Fin m × Y)
    s (fun j => batch m (selected M (S j))) cost h
  let sel (i : Fin m × Y) : Option (Σ _ : J, Fin m × Y) :=
    if he : i.2 ∈ T then some ⟨(cover _ he).choose, i⟩ else none
  refine ⟨P.seq (.finish sel),?_, by rw [Net.size_seq,Net.size,Nat.add_zero];exact hs⟩
  funext x i
  rw [Net.run_seq,Net.run]
  by_cases hT : i.2 ∈ T
  · have hh := (cover _ hT).choose_spec
    simp only [wires,sel,dite_eq_left hT,read_some,hp _ hh.1,batch,selected,ite_eq_left hh.2,
      ite_eq_left hT]
  · simp [batch,selected,wires,sel,hT]

theorem two_masks {M : Matrix Y X R} (T A B : Finset Y)
    (cover : ∀ i ∈ T, i ∈ A ∨ i ∈ B) {a b : ℕ}
    (h1 : Feasible (batch m (selected M A)) a) (h2 : Feasible (batch m (selected M B)) b) :
    Feasible (batch m (selected M T)) (a+b) := by
  obtain ⟨P,hP,hk⟩ := h1.fork h2
  let sel (i : Fin m × Y) : Option ((Fin m × Y) ⊕ (Fin m × Y)) :=
    if i.2 ∈ T then if i.2 ∈ A then some (.inl i) else some (.inr i) else none
  refine ⟨P.seq (.finish sel),?_,by rw [Net.size_seq,Net.size,Nat.add_zero];exact hk⟩
  funext x i
  rw [Net.run_seq,Net.run,hP]
  by_cases hT : i.2 ∈ T
  · by_cases hA : i.2 ∈ A
    · simp [batch,selected,wires,sel,hT,hA]
    · have hB := (cover _ hT).resolve_left hA
      simp [batch,selected,wires,sel,hT,hA,hB]
  · simp [batch,selected,wires,sel,hT]

variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- A scan does not have to materialize any of the other output rows. -/
def Scannable (M : Matrix (Cell I e) (Cell I e) R) (F : ℕ → ℕ → ℕ) :=
  ∀ (w : ∀ j, I j → ℤ) (ell d j : ℕ), 0 < d → j < G/d →
    Feasible (selected M (strip e (hits w (chunk G d j) ell))) (scan F w ell d j)

def charge (F : ℕ → ℕ → ℕ) (w : ∀ j, I j → ℤ) (H ell β e r b p q : ℕ) (i : ℕ) :=
  chunks r (need ell β (2^i) * lanes b H) * group F (evalBudget p) w ell β i e p q

omit [∀ i, DecidableEq (I i)] in
theorem charge_sum (F : ℕ → ℕ → ℕ) (w : ∀ j, I j → ℤ) (H ell β e r b p q : ℕ) :
    3*(∑ i ∈ validScales G ell β, charge F w H ell β e r b p q i) =
    signPacked F (evalBudget p) w H ell β e r b p q := by
  rw [mul_sum]
  unfold signPacked
  refine sum_congr rfl fun i _ => ?_
  unfold scalePacked charge packed
  ring

variable {M : Matrix (Cell I e) (Cell I e) (ZMod (p^(ν+1)))} {F : ℕ → ℕ → ℕ}

theorem sign_rows (s : Scannable M F) (hp : p.Prime) (w : ∀ j, I j → ℤ)
    (hw : Balanced w) (he : 2 ≤ ell) (hb : 0 < β) (hh : H < 2^ell)
    (hg : G ≤ 2*H) (hpow : ∃ q, G=2^q) (hr : 2^root G ell β ≤ G)
    (hq : 2 ≤ q) (r b : ℕ) :
    Feasible (batch (chunks r (lanes b H)) (selected M (strip e (above w univ β))))
      (∑ i ∈ validScales G ell β, charge F w H ell β e r b p q i) := by
  refine union_rows _ (fun i => strip e (assigned w ell β i)) _ ?_ _ ?_
  · intro y hy
    have hx := strip_mem.mp hy
    refine ⟨_,assign_valid w hw (by omega) hb hh hg hpow hr hx, strip_mem.mpr ?_⟩
    exact mem_filter.mpr ⟨hx,rfl⟩
  · intro i hi
    have h₁ := group_circuit hp w hi hh hg hq he M F
      (fun j => s w ell (2^i) j.val (by positivity) j.isLt)
    exact packed_cost (f:=selected M (strip e (assigned w ell β i))) (need_pos ..) h₁ _ _ _

def abnormalCost (F : ℕ → ℕ → ℕ) (P : Layer I) (H ell β e r b p q : ℕ) :=
  if P.shear then
    (∑ i ∈ validScales G ell β, charge F P.w H ell β e r b p q i) +
    ∑ i ∈ validScales G ell β, charge F (signed P.w true) H ell β e r b p q i
  else 0

theorem abnormal_rows (s : Scannable M F) (hp : p.Prime) (P : Layer I)
    (hw : P.Valid) (he : 2 ≤ ell) (hb : 0 < β) (hh : H < 2^ell)
    (hg : G ≤ 2*H) (hpow : ∃ q, G=2^q) (hr : 2^root G ell β ≤ G)
    (hq : 2 ≤ q) (r b : ℕ) :
    Feasible (batch (chunks r (lanes b H)) (selected M (strip e (abnormal P β))))
      (abnormalCost F P H ell β e r b p q) := by
  unfold abnormalCost
  split
  next h =>
    refine two_masks _ (strip e (above P.w univ β)) (strip e (above (signed P.w true) univ β))
      ?_ (sign_rows s hp _ (hw h) he hb hh hg hpow hr hq r b)
        (sign_rows s hp _ (signed_balanced _ (hw h) _) he hb hh hg hpow hr hq r b)
    intro y hy
    simp only [strip_mem] at *
    exact (abnormal_iff h).mp hy
  next h =>
    rw [abnormal_empty (Bool.eq_false_iff.mpr h)]
    exact Feasible.zero.congr (fun _ _ => by simp [batch,selected,strip])

end BSV2.Row

