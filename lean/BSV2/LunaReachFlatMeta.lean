import BSV2.GenGridAtlas
import BSV2.GenTable

/-! A single flat header contains the clock length, axis count, degree,
    axis sizes, and the low coefficients of the monic polynomial. -/
namespace BSV2.RAM.Gen.FlatMeta
open Polynomial Appendix.Gen.Emit
variable {A B : Type} {b : ℕ} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {n g : A → ℕ} {Q : A → (ZMod b)[X]} {a : A → ℕ → ℕ}

def size (g : A → ℕ) (Q : A → (ZMod b)[X]) (x : A) :=
  3 + g x + (Q x).natDegree

def words (n g : A → ℕ) (Q : A → (ZMod b)[X])
    (a : A → ℕ → ℕ) (x : A) (i : ℕ) : ℕ :=
  if i = 0 then n x else if i = 1 then g x else
  if i = 2 then (Q x).natDegree else
  if i < 3 + g x then a x (i-3) else
    ((Q x).coeff (i-(3+g x))).val

theorem words_length (x : A) : words n g Q a x 0 = n x := by
  simp [words]

theorem words_groups (x : A) : words n g Q a x 1 = g x := by
  simp [words]

theorem words_rank (x : A) : words n g Q a x 2 = (Q x).natDegree := by
  simp [words]

theorem words_axis (x : A) (i : ℕ) (hi : i < g x) :
    words n g Q a x (3+i) = a x i := by
  simp [words, show 3+i ≠ 1 by omega,
    show 3+i ≠ 2 by omega, show 3+i < 3+g x by omega]

theorem words_coeff (x : A) (i : ℕ) :
    words n g Q a x (3+g x+i) = ((Q x).coeff i).val := by
  simp [words, show 3+g x+i ≠ 1 by omega,
    show 3+g x+i ≠ 2 by omega, show ¬ 3+g x+i < 3+g x by omega]

theorem from_values (raw : A → ℕ → ℕ)
    (h : Table Γ (size g Q) raw)
    (he : ∀ x i, i < size g Q x → raw x i = words n g Q a x i) :
    Table Γ (size g Q) (words n g Q a) :=
  h.congr (fun _ => le_rfl) he

theorem from_memory {addr W : A → ℕ}
    (ca : Read Γ addr) (hb : ∀ x, addr x + size g Q x ≤ Γ.free x)
    (he : ∀ x i, i < size g Q x → Γ.mem x (addr x+i) = words n g Q a x i)
    (hw : Wide Γ.toFrame W)
    (hv : ∀ x i, i < size g Q x → words n g Q a x i ≤ W x) :
    Table Γ (size g Q) (words n g Q a) :=
  Table.read ca hb he hw hv
theorem length_calc (h : Table Γ (size g Q) (words n g Q a)) : Calc Γ n :=
  (h.get (.const 0) (fun x => by unfold size; omega)).congr
    (fun x => words_length x)

theorem groups_calc (h : Table Γ (size g Q) (words n g Q a)) : Calc Γ g :=
  (h.get (.const 1) (fun x => by unfold size; omega)).congr
    (fun x => words_groups x)

theorem rank_calc (h : Table Γ (size g Q) (words n g Q a)) :
    Calc Γ (fun x => (Q x).natDegree) :=
  (h.get (.const 2) (fun x => by unfold size; omega)).congr
    (fun x => words_rank x)

theorem axis_calc (h : Table Γ (size g Q) (words n g Q a))
    (t : Link Γ Δ f) {i : B → ℕ} (ci : Calc Δ i)
    (hi : ∀ y, i y < g (f y)) : Calc Δ (fun y => a (f y) (i y)) := by
  have cj : Calc Δ (fun y => 3+i y) := (Calc.const 3).add ci
  have hj : ∀ y, 3+i y < size g Q (f y) := by
    intro y
    unfold size
    have := hi y
    omega
  exact (((h.scope t).get cj hj).congr (fun y => words_axis (f y) (i y) (hi y)))

theorem coeffs (h : Table Γ (size g Q) (words n g Q a)) :
    Digits Γ (fun x => (Q x).natDegree) (fun x => (Q x).coeff) := by
  intro B Δ f t i ci hi
  have cj : Calc Δ (fun y => 3+g (f y)+i y) :=
    ((Calc.const 3).add ((groups_calc h).scope t)).add ci
  have hj : ∀ y, 3+g (f y)+i y < size g Q (f y) := by
    intro y
    exact Nat.add_lt_add_left (hi y) (3+g (f y))
  exact ((h.scope t).get cj hj).congr (fun y => words_coeff (f y) (i y))

theorem extension (h : Table Γ (size g Q) (words n g Q a))
    (hm : ∀ x, (Q x).Monic) (hp : ∀ x, 0 < (Q x).natDegree)
    (hs : Short Γ.toFrame (fun x => (Q x).natDegree)) : Ext Γ Q :=
  ⟨hm,hp,hs,rank_calc h,coeffs h⟩

theorem atlas {I : ∀ x, Fin (g x) → Type} [∀ x i, Fintype (I x i)]
    {U : ∀ x, Radix.Letters (I x)}
    (h : Table Γ (size g Q) (words n g Q a))
    (hg : Short Γ.toFrame g)
    (ha : ∃ d : ℕ, ∀ x i, i < g x → a x i ≤ Γ.control x ^ d)
    (hc : ∀ x i, Fintype.card (I x i) = a x i.val) :
    Atlas Γ (m:=g) (I:=I) U := by
  refine ⟨groups_calc h,hg,?_⟩
  intro B Δ f t j cj
  have ca := axis_calc h t cj (fun y => (j y).isLt)
  refine ⟨ca.congr (fun y => (hc (f y) (j y)).symm),?_⟩
  obtain ⟨d,hd⟩ := ha
  exact ⟨d,fun y => ((hc (f y) (j y)).le.trans (hd _ _ (j y).isLt)).trans_eq
    (congrArg (fun v : ℕ => v^d) (t.toLive.time y).symm)⟩

end BSV2.RAM.Gen.FlatMeta





