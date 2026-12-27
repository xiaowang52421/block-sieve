import BSV2.Bilinear
import BSV2.Algorithm
import Mathlib.Logic.Equiv.Fin.Basic

/-! Sparse linear reductions by transposition. -/
namespace BSV2
open Finset
variable {R I J O : Type} [CommRing R] [Fintype I] [Fintype O]

def gather [DecidableEq O] (s : I → Option O) (u : I → R) (x : I → R) (o : O) :=
  ∑ i, if s i = some o then u i * x i else 0

theorem gather_pair [DecidableEq O] (s : I → Option O) (u x : I → R) (y : O → R) :
    pairing (fun i => u i * read y (s i)) x = pairing y (gather s u x) := by
  simp only [pairing,gather,mul_sum]
  rw [sum_comm (s:= (univ : Finset O))]
  apply sum_congr rfl
  intro i _
  cases h : s i with
  | none => simp
  | some o => simp [mul_ite]; ring

theorem gather_feasible [DecidableEq O] (s : I → Option O) (u : I → R) :
    Feasible (gather s u) (3*Fintype.card I) := by
  have h := ((Feasible.copy (R:=R) s).mul u).transpose
    (g:=gather s u) (fun y x => gather_pair s u x y)
  exact h.mono (by omega)

theorem fold_feasible [DecidableEq O] (s : I → Option O) :
    Feasible (R:=R) (gather s (fun _ => 1)) (Fintype.card I) := by
  have h := (Feasible.copy (R:=R) s).transpose
    (g:=gather s (fun _ => 1)) (fun y x => by
      change pairing (fun i => read y (s i)) x = _
      simpa only [one_mul] using gather_pair s (fun _ => 1) x y)
  exact h.mono (by omega)

def deposit [DecidableEq O] (s : I → O) (x : I → R) (o : O) :=
  ∑ i, if s i = o then x i else 0

theorem deposit_feasible [DecidableEq O] (s : I → O) :
    Feasible (R:=R) (deposit s) (Fintype.card I) :=
  (fold_feasible (some ∘ s)).congr fun _ _ => by simp [deposit,gather]

theorem deposit_sum [DecidableEq O] (s : I → O) (x : I → R) (w : O → R) :
    ∑ o, deposit s x o * w o = ∑ i, x i * w (s i) := by
  simp only [deposit,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype I] in
theorem Feasible.sum_rows [Fintype J] {f : J → (I → R) → O → R} {a : J → ℕ}
    (hf : ∀ j, Feasible (f j) (a j)) :
    Feasible (fun x o => ∑ j, f j x o) (∑ j, (a j + Fintype.card O)) := by
  have h := (Feasible.blocks f a hf).seq
    (Feasible.sparse_rows (fun _ : O => univ) (fun _ _ => (1:R))
      (fun o (j:J) => some (j,o)))
  simpa [sum_add_distrib,smul_eq_mul,mul_comm] using h

def coefficient (m : ℕ) (x : Fin m → R) (i : ℕ) := if h : i < m then x ⟨i,h⟩ else 0

theorem coefficient_lt {m i : ℕ} (x : Fin m → R) (h : i < m) :
    coefficient m x i = x ⟨i,h⟩ := by rw [coefficient,dite_eq_left h]

theorem coefficient_eq_collect (m : ℕ) (x : Fin m → R) :
    coefficient m x = fun i => ∑ j : Fin m, if j.val=i then x j else 0 := by
  funext i
  by_cases h : i<m
  · rw [coefficient_lt x h]
    have he (j : Fin m) : j.val=i ↔ j=⟨i,h⟩ := ⟨fun he => Fin.ext he, fun he => by rw [he]⟩
    simp [he]
  · rw [coefficient,dite_eq_right h]
    symm
    refine sum_eq_zero fun j _ => ite_eq_right ?_
    intro hj
    exact h (hj ▸ j.isLt)

/-- The output length is twice the padded input length. -/
def linearProduct (m : ℕ) (x y : Fin m → R) (k : Fin (2*m)) :=
   ∑ i : Fin m, ∑ j : Fin m, if i.val+j.val = k.val then x i * y j else 0

def destination {m : ℕ} (ij : Fin m × Fin m) : Fin (2*m) :=
  ⟨ij.1.val+ij.2.val, by omega⟩

theorem linearProduct_bilinear (m : ℕ) :
    Bilinear (R:=R) (linearProduct m) (2*m^2) := by
  have h := Bilinear.wires (R:=R) (I:=Fin m) (J:=Fin m) (fun p => some p.1) (fun p => some p.2)
    (fold_feasible (fun p : Fin m × Fin m => some (destination p)))
  refine (h.mono ?_).congr ?_
  · simp [Fintype.card_prod]
    nlinarith
  · intro x y o
    simp only [gather,Fintype.sum_prod_type,Option.some.injEq,one_mul,read_some,
      Fin.ext_iff,destination,linearProduct]

end BSV2

