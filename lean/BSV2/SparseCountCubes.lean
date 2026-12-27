import BSV2.SparseCountProfile

/-!
A coordinate is an actual disjoint union of singletons and pairs. The
resulting product of cubes is counted exactly, both on the full grid and
on the hit rows kept before transforming the complementary axes.
-/
namespace BSV2.SparseCount
open Finset
variable {G : ℕ} {I : Fin G → Type}

structure Pairing (A : Type) where
  size : ℕ
  dim : Fin size → ℕ
  dim_le : ∀ j, dim j ≤ 1
  split : A ≃ Σ j : Fin size, Fin (2^(dim j))

noncomputable def Pairing.trivial (A : Type) [Fintype A] : Pairing A where
  size := Fintype.card A
  dim := fun _ => 0
  dim_le := fun _ => Nat.zero_le _
  split :=
    { toFun := fun x => ⟨Fintype.equivFin A x,⟨0,by decide⟩⟩
      invFun := fun x => (Fintype.equivFin A).symm x.1
      left_inv := fun x => (Fintype.equivFin A).symm_apply_apply x
      right_inv := by
        rintro ⟨j,y⟩
        dsimp
        rw [Equiv.apply_symm_apply]
        exact congrArg (Sigma.mk j) (Subsingleton.elim _ _) }

abbrev Pairs (I : Fin G → Type) := ∀ i, Pairing (I i)
abbrev Tags (P : Pairs I) := (i : Fin G) → Fin (P i).size
abbrev Bits (P : Pairs I) (z : Tags P) :=
  (i : Fin G) → Fin (2^((P i).dim (z i)))

def regroup (P : Pairs I) :
    ((i : Fin G) → Σ j : Fin (P i).size, Fin (2^((P i).dim j))) ≃
      Σ z : Tags P, Bits P z where
  toFun := fun x => ⟨fun i => (x i).1,fun i => (x i).2⟩
  invFun := fun x i => ⟨x.1 i,x.2 i⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def cubes (P : Pairs I) : Address I ≃ Σ z : Tags P, Bits P z :=
  (Equiv.piCongrRight fun i => (P i).split).trans (regroup P)

def decode (P : Pairs I) (z : Tags P) (a : Bits P z) : Address I :=
  (cubes P).symm ⟨z,a⟩

def origin (P : Pairs I) (z : Tags P) : Bits P z :=
  fun _ => ⟨0,by positivity⟩

def dim (P : Pairs I) (z : Tags P) := ∑ i, (P i).dim (z i)

theorem cube_card (P : Pairs I) (z : Tags P) :
    Fintype.card (Bits P z) = 2^(dim P z) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin,prod_pow_eq_pow_sum,dim]

/-- All axes outside J are singletons. -/
def confined (P : Pairs I) (J : Finset (Fin G)) :=
  ∀ i ∉ J, ∀ z, (P i).dim z = 0

theorem dim_le {P : Pairs I} {J : Finset (Fin G)} (hc : confined P J) (z : Tags P) :
    dim P z ≤ J.card := by
  calc
    _ = ∑ i ∈ J, (P i).dim (z i) :=
      (sum_subset (subset_univ J) fun i _ hn => hc i hn _).symm
    _ ≤ ∑ _i ∈ J, 1 := sum_le_sum fun i _ => (P i).dim_le _
    _ = _ := (card_eq_sum_ones J).symm

theorem decode_fixed {P : Pairs I} {J : Finset (Fin G)} (hc : confined P J)
    (z : Tags P) (a a' : Bits P z) {i : Fin G} (hi : i ∉ J) :
    decode P z a i = decode P z a' i := by
  have h : a i = a' i := by
    apply Fin.ext
    have h1 := (a i).isLt
    have h2 := (a' i).isLt
    have h0 : 2^((P i).dim (z i)) = 1 := by rw [hc i hi,pow_zero]
    omega
  change (P i).split.symm ⟨z i,a i⟩ = (P i).split.symm ⟨z i,a' i⟩
  rw [h]

variable [∀ i, Fintype (I i)]

noncomputable def restrict (P : Pairs I) (J : Finset (Fin G)) : Pairs I :=
  fun i => if i ∈ J then P i else Pairing.trivial (I i)

theorem restrict_confined (P : Pairs I) (J : Finset (Fin G)) :
    confined (restrict P J) J := by
  intro i hi
  rw [restrict,ite_eq_right hi]
  exact fun _ => rfl

def stable (P : Pairs I) (S : Finset (Address I)) :=
  ∀ z a a', decode P z a ∈ S ↔ decode P z a' ∈ S

def kept [∀ i, DecidableEq (I i)] (P : Pairs I) (S : Finset (Address I)) :=
  (univ : Finset (Tags P)).filter fun z => decode P z (origin P z) ∈ S

theorem stable_all (P : Pairs I) : stable P univ :=
  fun _ _ _ => iff_of_true (mem_univ _) (mem_univ _)

theorem stable_hits {P : Pairs I} {J : Finset (Fin G)} (hc : confined P Jᶜ)
    (w : ∀ i, I i → ℤ) (ell : ℕ) : stable P (hits w J ell) := by
  intro z a a'
  have hs : score w J (decode P z a) = score w J (decode P z a') := by
    refine sum_congr rfl fun i hi => ?_
    exact congrArg (w i) (decode_fixed hc z a a' (by simpa using hi))
  simp only [hits,above,mem_filter,mem_univ,hs]

omit [∀ i, Fintype (I i)] in
theorem keep_iff [∀ i, DecidableEq (I i)] {P : Pairs I} {S : Finset (Address I)} (z : Tags P) :
    z ∈ kept P S ↔ decode P z (origin P z) ∈ S := by simp [kept]

theorem cube_volume [∀ i, DecidableEq (I i)] {P : Pairs I} {S : Finset (Address I)} (h : stable P S) :
    (∑ z ∈ kept P S, 2^dim P z) = S.card := by
  let f : Address I → ℕ := fun x => if x ∈ S then 1 else 0
  calc
    _ = ∑ z, ∑ a : Bits P z, f (decode P z a) := by
      rw [kept,sum_filter]
      refine sum_congr rfl fun z _ => ?_
      have he : ∀ a : Bits P z, f (decode P z a) = f (decode P z (origin P z)) := by
        intro a
        simp only [f,h z a (origin P z)]
      rw [sum_congr rfl (fun a _ => he a),sum_const,card_univ,cube_card,smul_eq_mul]
      unfold f
      split <;> simp
    _ = ∑ x, f x := by
      rw [← Fintype.sum_sigma' (fun z a => f (decode P z a))]
      exact (cubes P).symm.sum_comp f
    _ = _ := by simp only [f,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]

end BSV2.SparseCount
