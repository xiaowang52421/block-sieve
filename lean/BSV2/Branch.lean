import BSV2.Normal

/-! First exit, including the branch that enters an exceptional output from
a normal input. The direct branch never enumerates those outgoing edges. -/
namespace BSV2.Row
open SparseCount Coding Finset
open Boundary (chunks lanes)
variable {R : Type} [CommRing R] {G t g k e β a : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def atInput (M : Op I e R) (S : Finset (Address I)) (x : Cell I e → R) :=
  M.mulVec (pick (strip e S) x)

/-- Exact first-exit identity for the data that are still running at this stage. -/
theorem first_exit {P : Layer I} {A : Op I e R} (ha : Supported P A)
    (Q : Op I e R) (β : ℕ) (S : Finset (Address I)) (x : Cell I e → R) :
    let T := strip e (abnormal P β)
    let y := pick (strip e S) x
    atInput (Q*A) S x =
      (Q*A).mulVec (pick T y) +
      Q.mulVec (pick T (selected A T (pick Tᶜ y))) +
      atInput Q (advance P β S) (goodPart P β A S x) := by
  dsimp only
  unfold atInput
  rw [good_supported,good_eq ha]
  let T := strip e (abnormal P β)
  let y := pick (strip e S) x
  have hsel (v : Cell I e → R) : pick T (selected A T v) = pick T (A.mulVec v) :=
    pick_cancel T (A.mulVec v)
  rw [hsel]
  calc
    _ = (Q*A).mulVec (pick T y + pick Tᶜ y) := by rw [pick_split]
    _ = (Q*A).mulVec (pick T y) + Q.mulVec
        (pick T (A.mulVec (pick Tᶜ y)) + pick Tᶜ (A.mulVec (pick Tᶜ y))) := by
      rw [pick_split T (A.mulVec (pick Tᶜ y)),Matrix.mulVec_add,Matrix.mulVec_mulVec]
    _ = _ := by rw [Matrix.mulVec_add,add_assoc]

theorem run_first_exit {P : Layer I} {A : Op I e R} (ha : Supported P A)
    (Q : Op I e R) (S : Finset (Address I))
    (h0 : Feasible (batch t (selected (Q*A).transpose (strip e (abnormal P β)))) g)
    (h1 : Feasible (batch t (selected A (strip e (abnormal P β)))) g)
    (h2 : Feasible (batch t (selected Q.transpose (strip e (abnormal P β)))) g)
    (rest : Feasible (batch t (atInput Q (advance P β S))) k) :
    Feasible (batch t (atInput (Q*A) S))
      (5*g + 4*t*Fintype.card (Cell I e) + t*(edges P β S*e^2) + k) := by
  let T := strip e (abnormal P β)
  have init := batch_pick (R:=R) t (strip e S)
  have left := init.seq (columns h0)
  have right := ((init.seq (batch_pick t Tᶜ)).seq h1).seq (columns h2)
  have mid := (batch_cost t (good_cost P β A S)).seq rest
  have h := (left.add right).add mid
  apply (h.mono ?_).congr
  · intro x i
    exact congrFun (first_exit ha Q β S (fun j => x (i.1,j))).symm i.2
  · simp only [Fintype.card_prod,Fintype.card_fin]
    exact le_of_eq (by ring)

/-- A concrete product of layers, in execution order. -/
structure Step (I : Fin G → Type) (e : ℕ) (R : Type) [CommRing R]
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] where
  plan : Layer I
  act : Op I e R
  legal : plan.Valid
  live : Supported plan act

def composite : List (Step I e R) → Op I e R
  | [] => 1
  | h::ps => composite ps * h.act

def plans (ps : List (Step I e R)) := ps.map Step.plan

theorem valid_plans (ps : List (Step I e R)) : ∀ P ∈ plans ps, P.Valid := by
  intro P h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  exact s.legal

def CanScan (F : ℕ → ℕ → ℕ) : List (Step I e R) → Prop
  | [] => True
  | h::ps =>
      Scannable (composite (h::ps)).transpose F ∧
      Scannable h.act F ∧ Scannable (composite ps).transpose F ∧ CanScan F ps

variable {p ν H ell q r b : ℕ} {F : ℕ → ℕ → ℕ}

omit [∀ i, DecidableEq (I i)] in
theorem layer_allocation (F : ℕ → ℕ → ℕ) (P : Layer I)
    (H ell β e r b p q : ℕ) :
    5 * abnormalCost F P H ell β e r b p q +
      4 * chunks r (lanes b H) * Fintype.card (Cell I e) ≤
      layerPacked F (evalBudget p) H ell β e r b p q P := by
  rw [Fintype.card_prod,Fintype.card_fin]
  unfold layerPacked abnormalCost sweep packed
  dsimp only
  rw [one_mul]
  split
  next _ =>
    rw [← charge_sum, ← charge_sum]
    ring_nf
    omega
  next _ => ring_nf; omega

theorem all_exits (hp : p.Prime) (he : 2 ≤ ell) (hb : 0 < β) (hh : H < 2^ell)
    (hg : G ≤ 2*H) (hpow : ∃ q, G=2^q) (hr : 2^root G ell β ≤ G)
    (hq : 2 ≤ q) (r b : ℕ)
    (ps : List (Step I e (ZMod (p^(ν+1))))) (hscan : CanScan F ps)
    (S : Finset (Address I)) :
    Feasible (batch (chunks r (lanes b H)) (atInput (composite ps) S))
      (chunks r (lanes b H)*e^2*ticks (plans ps) β S +
        layersPacked F (evalBudget p) H ell β e r b p q (plans ps)) := by
  induction ps generalizing S with
  | nil =>
    refine ((batch_pick (R:=ZMod (p^(ν+1))) (chunks r (lanes b H)) (strip e S)).mono
      (Nat.zero_le _)).congr ?_
    intro x i
    simp [batch,atInput,composite]
  | cons hd ps ih =>
    rw [CanScan] at hscan
    obtain ⟨h0,h1,h2,hhscan⟩ := hscan
    have a := abnormal_rows h0 hp hd.plan hd.legal he hb hh hg hpow hr hq r b
    have a' := abnormal_rows h1 hp hd.plan hd.legal he hb hh hg hpow hr hq r b
    have a'' := abnormal_rows h2 hp hd.plan hd.legal he hb hh hg hpow hr hq r b
    rw [composite]
    refine (run_first_exit hd.live (composite ps) S a a' a''
      (ih hhscan (advance hd.plan β S))).mono ?_
    have htc := Nat.mul_le_mul_left (chunks r (lanes b H) * e^2) (tick_step hd.plan (plans ps) β S)
    have hec := layer_allocation F hd.plan H ell β e r b p q
    simp only [show plans (hd::ps) = hd.plan::plans ps from rfl,layersPacked,List.map_cons,List.sum_cons]
    nlinarith only [htc,hec]

end BSV2.Row

