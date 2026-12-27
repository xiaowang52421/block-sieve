import BSV2.SparseCountLayer

/-!
Canonical change lists. An address is generated from b optional axis numbers.
Repeated and noncanonical encodings are charged in the enumeration budget,
but are not permitted to contribute the same path twice.
-/
namespace BSV2.SparseCount
open Finset
variable {G b : ℕ} {I : Fin G → Type}

abbrev Code (G b : ℕ) := Fin b → Option (Fin G)

theorem code_card (G b : ℕ) : Fintype.card (Code G b) = (G+1)^b := by
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]

def encode (b : ℕ) (S : Finset (Fin G)) : Code G b :=
  fun j => (S.sort (· ≤ ·))[j.val]?

def codeSet (c : Code G b) : Finset (Fin G) :=
  univ.filter fun i => ∃ j : Fin b, c j = some i

theorem codeSet_encode {S : Finset (Fin G)} (h : S.card ≤ b) :
    codeSet (encode b S) = S := by
  ext i
  rw [codeSet,mem_filter]
  constructor
  · rintro ⟨_,j,hj⟩
    exact (mem_sort (· ≤ ·)).mp (List.mem_iff_getElem?.mpr ⟨j.val,hj⟩)
  · intro hi
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ((mem_sort (· ≤ ·)).mpr hi)
    have hlt := (List.getElem?_eq_some_iff.mp hj).choose
    rw [length_sort] at hlt
    exact ⟨mem_univ _,⟨j,hlt.trans_le h⟩,hj⟩

def next (P : Layer I) (x : Address I) (c : Code G b) : Address I :=
  if P.shear then
    fun i => if i ∈ codeSet c then P.move i (x i) else x i
  else P.mono x

variable [∀ i, DecidableEq (I i)]

def canonical (P : Layer I) (b : ℕ) (x y : Address I) : Code G b :=
  if P.shear then encode b (changes x y) else fun _ => none

theorem next_canonical {P : Layer I} {x y : Address I} (h : P.good b x y) :
    next P x (canonical P b x y) = y := by
  cases hs : P.shear with
  | false =>
    have hm := (Layer.mono_link hs x y).mp h.2.1
    simpa only [next,hs,Bool.false_eq_true,ite_false] using hm.symm
  | true =>
    rw [next,ite_eq_left hs,canonical,ite_eq_left hs,codeSet_encode (changed_le hs h)]
    funext i
    by_cases hi : y i = x i
    · simp [changes,hi]
    · have hm := (((Layer.shear_link hs x y).mp h.2.1 i).resolve_left hi).1
      rw [ite_eq_left (show i ∈ changes x y from mem_filter.mpr ⟨mem_univ _,hi⟩)]
      exact hm.symm

def choices (P : Layer I) (b : ℕ) (x : Address I) : Finset (Code G b) :=
  univ.filter fun c =>
    P.good b x (next P x c) ∧ canonical P b x (next P x c) = c

theorem mem_choices {P : Layer I} {x : Address I} {c : Code G b} :
    c ∈ choices P b x ↔
      P.good b x (next P x c) ∧ canonical P b x (next P x c) = c := by
  rw [choices,mem_filter,and_iff_right (mem_univ _)]

theorem choice_unique {P : Layer I} {x y : Address I} (h : P.good b x y) :
    ∃! c ∈ choices P b x, next P x c = y := by
  refine ⟨canonical P b x y,⟨mem_choices.mpr ?_,next_canonical h⟩,?_⟩
  · rw [next_canonical h]
    exact ⟨h,rfl⟩
  · rintro c ⟨hc,he⟩
    exact ((mem_choices.mp hc).2.symm).trans (by rw [he])

theorem choices_inj (P : Layer I) (x : Address I) (b : ℕ) :
    Set.InjOn (next (b:=b) P x) ↑(choices P b x) := by
  intro c hc d hd he
  exact ((mem_choices.mp hc).2.symm).trans ((congrArg (canonical P b x) he).trans
    (mem_choices.mp hd).2)

theorem choices_card (P : Layer I) (x : Address I) (b : ℕ) :
    (choices P b x).card ≤ (G+1)^b := by
  rw [← code_card]
  exact card_le_univ _

variable [∀ i, Fintype (I i)]

def successors (P : Layer I) (b : ℕ) (x : Address I) :=
  (univ : Finset (Address I)).filter fun y => P.good b x y

theorem choices_exact (P : Layer I) (x : Address I) (b : ℕ) :
    (choices P b x).image (next P x) = successors P b x := by
  ext y
  rw [mem_image,successors,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact (mem_choices.mp hc).1
  · intro h
    exact (choice_unique h).exists

theorem successors_card (P : Layer I) (x : Address I) (b : ℕ) :
    (successors P b x).card ≤ (G+1)^b := by
  rw [← choices_exact,card_image_of_injOn (choices_inj ..)]
  exact choices_card .. 

theorem successors_sum {R : Type} [AddCommMonoid R]
    (P : Layer I) (x : Address I) (b : ℕ) (f : Address I → R) :
    ∑ y ∈ successors P b x, f y = ∑ c ∈ choices P b x, f (next P x c) := by
  rw [← choices_exact,sum_image (choices_inj ..)]

end BSV2.SparseCount
