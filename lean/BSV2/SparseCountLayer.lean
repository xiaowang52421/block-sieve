import BSV2.SparseCountBlocks

/-!
A layer can be a shear or a single-destination monomial map. On a shear, a
nontrivial local move must decrease the score by exactly two. The proof of
the support property for a particular matrix is external to this interface.
-/
namespace BSV2.SparseCount
open Finset
variable {G b : ℕ} {I : Fin G → Type}

structure Layer (I : Fin G → Type) where
  shear : Bool
  w : ∀ i, I i → ℤ
  move : ∀ i, I i → I i
  mono : Address I → Address I

namespace Layer

def Valid [∀ i, Fintype (I i)] (P : Layer I) : Prop :=
  P.shear = true → Balanced P.w

def normal (P : Layer I) (b : ℕ) (x : Address I) : Prop :=
  P.shear = true → -(b:ℤ) ≤ score P.w univ x ∧ score P.w univ x ≤ b

def link (P : Layer I) (x y : Address I) : Prop :=
  if P.shear then
    ∀ i, y i = x i ∨ (y i = P.move i (x i) ∧ P.w i (x i) = P.w i (y i)+2)
  else y = P.mono x

def good (P : Layer I) (b : ℕ) (x y : Address I) : Prop :=
  P.normal b x ∧ P.link x y ∧ P.normal b y

instance (P : Layer I) (b : ℕ) (x : Address I) : Decidable (P.normal b x) := by
  unfold normal
  infer_instance

instance [∀ i, DecidableEq (I i)] (P : Layer I) (x y : Address I) :
    Decidable (P.link x y) := by
  unfold link
  infer_instance

instance [∀ i, DecidableEq (I i)] (P : Layer I) (b : ℕ) (x y : Address I) :
    Decidable (P.good b x y) := by
  unfold good
  infer_instance

theorem mono_normal {P : Layer I} (h : P.shear = false) (x : Address I) (b : ℕ) :
    P.normal b x := by simp [normal,h]

theorem mono_link {P : Layer I} (h : P.shear = false) (x y : Address I) :
    P.link x y ↔ y = P.mono x := by simp [link,h]

theorem shear_link {P : Layer I} (h : P.shear = true) (x y : Address I) :
    P.link x y ↔ ∀ i, y i = x i ∨
      (y i = P.move i (x i) ∧ P.w i (x i) = P.w i (y i)+2) := by simp [link,h]

end Layer

variable [∀ i, DecidableEq (I i)]

def changes (x y : Address I) : Finset (Fin G) := univ.filter fun i => y i ≠ x i

theorem score_drop {P : Layer I} {x y : Address I} (h : P.shear = true) (hx : P.link x y) :
    score P.w univ x = score P.w univ y + 2*((changes x y).card:ℤ) := by
  have hd : score P.w univ x - score P.w univ y =
      ∑ i, (if y i ≠ x i then (2:ℤ) else 0) := by
    rw [score,score,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : y i = x i
    · simp [hi]
    · have hs := ((Layer.shear_link h x y).mp hx i).resolve_left hi
      rw [ite_eq_left hi,hs.2]
      omega
  rw [← sum_filter,sum_const,Int.nsmul_eq_mul,mul_comm] at hd
  unfold changes
  omega

theorem changed_le {P : Layer I} {x y : Address I} (h : P.shear = true)
    (hx : P.good b x y) : (changes x y).card ≤ b :=
  BlockSieve.normal_step _ _ _ _ (hx.1 h).2 (hx.2.2 h).1 (score_drop h hx.2.1)

end BSV2.SparseCount
