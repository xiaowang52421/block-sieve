import BSV2.Recover
import BSV2.SparseCountTransform

/-! One scale of batched specified rows. Every decoder uses the first k *actual*
hits of its row. The exact dense-scan circuits are separate arguments. -/
namespace BSV2.Coding
open SparseCount Finset
variable {G ell H β i p ν q e k s c : ℕ} {I : Fin G → Type}
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

abbrev Cell (I : Fin G → Type) (e : ℕ) := Address I × Fin e

def strip (e : ℕ) (T : Finset (Address I)) : Finset (Cell I e) := T ×ˢ univ

omit [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] in
theorem strip_size (e : ℕ) (T : Finset (Address I)) :
    (strip e T).card = T.card*e := by simp [strip]

omit [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] in
theorem strip_mem {T : Finset (Address I)} {x : Cell I e} :
    x ∈ strip e T ↔ x.1 ∈ T := by simp [strip]

def atScan (w : ∀ j, I j → ℤ) (ell i e : ℕ) (j : Fin (G/2^i)) :=
  strip e (hits w (chunk G (2^i) j.val) ell)

omit [∀ j, DecidableEq (I j)] in
theorem distinct_samples (w : ∀ j, I j → ℤ) (hi : 1 ≤ i)
    (o : ↥(strip e (assigned w ell β i))) :
    ∃ pick : Fin (need ell β (2^i)) → Fin (G/2^i),
      Function.Injective pick ∧ ∀ k, o.val ∈ atScan w ell i e (pick k) := by
  let xs := firstHits w ell (2^i) (need ell β (2^i)) o.val.1
  obtain ⟨h1,h2,h3⟩ := assigned_hits w hi (strip_mem.mp o.property)
  let f (j : Fin (need ell β (2^i))) := xs.get (Fin.cast h1.symm j)
  have h (j) := h3 (f j) (xs.get_mem _)
  refine ⟨fun j => ⟨f j,(h j).1⟩,?_,fun j => strip_mem.mpr (h j).2⟩
  intro j k he
  have hx : f j = f k := congrArg Fin.val he
  exact Fin.cast_injective h1.symm (h2.get_inj_iff.mp hx)

theorem interpolation_charge (hc : c ≤ ell^q) (t e n : ℕ) :
    t*e*k*(k*c) ≤ t*(ell^q*e*interpolationLoops n k) := by
  have h : k*k ≤ interpolationLoops n k := by
    rw [interpolationLoops_eq]
    nlinarith
  calc
    _ = t*(c*e*(k*k)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) h)

theorem rank_le (hp : 2 ≤ p) (hh : H < 2^ell) (hg : G ≤ 2*H)
    (hq : 2 ≤ q) (he : 2 ≤ ell) (i : ℕ) :
    extDegree p (G/2^i) ≤ ell^q := by
  have h := extDegree_le hp hh ((Nat.div_le_self G (2^i)).trans hg)
  exact h.trans ((by nlinarith : ell+1 ≤ ell^2).trans (Nat.pow_le_pow_right (by omega) hq))

theorem group_circuit (hp : p.Prime) (w : ∀ j, I j → ℤ) (hi : i ∈ validScales G ell β)
    (hh : H < 2^ell) (hg : G ≤ 2*H) (hq : 2 ≤ q) (he : 2 ≤ ell)
    (M : Matrix (Cell I e) (Cell I e) (ZMod (p^(ν+1)))) (F : ℕ → ℕ → ℕ)
    (hscan : ∀ j : Fin (G/2^i),
      Feasible (selected M (atScan w ell i e j)) (scan F w ell (2^i) j.val)) :
    Feasible (batchRows (k:=need ell β (2^i)) M (strip e (assigned w ell β i)))
      (group F (evalBudget p) w ell β i e p q) := by
  have h1 := (mem_validScales.mp hi).1.1
  have h2 := (mem_validScales.mp hi).2
  let s := G/2^i
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A⟩ := code_field p ν s
  choose pick hpi hhits using distinct_samples (e:=e) (β:=β) (ell:=ell) w h1
  have hcode := code_bound A hp (need_pos ..) h2
  have circuit := encode_scan_recover A.basis A.pos A.good M (atScan w ell i e)
    (strip e (assigned w ell β i)) pick hpi hhits hcode hscan
  apply circuit.mono
  rw [group,strip_size,Fintype.card_prod,Fintype.card_fin, recoverWork_eq _ _ _ _ _ h1]
  dsimp only [encodeWork,scanWork]
  rw [Fin.sum_univ_eq_sum_range (scan F w ell (2^i))]
  have hs := Nat.mul_le_mul_right (∑ j ∈ range s, scan F w ell (2^i) j) A.small
  have hr := interpolation_charge (k:=need ell β (2^i))
    (A.small.trans (rank_le hp.two_le hh hg hq he i)) (assigned w ell β i).card e s
  unfold s at *
  omega

end BSV2.Coding

