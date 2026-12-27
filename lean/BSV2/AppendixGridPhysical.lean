import BSV2.AppendixGridMapping

/-! Dense storage in the lexicographic order given by Radix.code,
one full physical row per extension coordinate. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
namespace Moves
variable {X : Coding.Cell I e → V b L}

def Physical (C : Radix.Letters I) (m : Mem) (u : ℕ) (X : Coding.Cell I e → V b L) :=
  ∀ (j : Fin e) (x : Address I),
    Rep (X (x,j)) (m (u+j.val*total I+(Radix.code C x).val))

theorem flat_lt {i j e N : ℕ} (hj : j<e) (hi : i<N) : j*N+i < e*N := by
  have h : j*N+N ≤ e*N := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

theorem flat_pos {i N : ℕ} (hi : i<e*N) : 0<N := by
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hi

theorem flat_cover {i N : ℕ} (hi : i<e*N) : ∃ (j : Fin e) (x : Fin N), j.val*N+x.val=i := by
  have hp := flat_pos hi
  exact ⟨⟨i/N,(Nat.div_lt_iff_lt_mul hp).mpr hi⟩,⟨i%N,Nat.mod_lt _ hp⟩,
    by dsimp;rw [Nat.mul_comm,Nat.div_add_mod]⟩

theorem flat_parts (j : ℕ) (x : Fin N) :
    (j*N+x.val)/N=j ∧ (j*N+x.val)%N=x.val := by
  have hp : 0<N := Nat.zero_lt_of_lt x.isLt
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt x.isLt,
    Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt x.isLt]
  exact ⟨rfl,rfl⟩

omit [∀ i, DecidableEq (I i)] in
theorem Physical.transfer (hx : Physical C m u X) (hk : ∀ i < e*total I, w (u+i)=m (u+i)) :
    Physical C w u X := by
  intro j x
  rw [Nat.add_assoc,hk _ (flat_lt j.isLt (Fin.isLt _)),← Nat.add_assoc]
  exact hx j x

theorem physical_iff (hd : D.selected=univ) :
    Physical D.letters m u X ↔ Packed D m u X := by
  constructor
  · intro h j x
    change Rep (X (x.val,j)) (m (u+j.val*D.V+(D.index x).val))
    rw [all_index hd,all_size hd]
    exact h j x.val
  · intro h j x
    let y : D.Site := ⟨x,by rw [hd];exact mem_univ _⟩
    have hh := h.atSite j y
    rw [all_index hd,all_size hd] at hh
    exact hh

omit [∀ i, DecidableEq (I i)] in
theorem compact_cover (D : Layout I) (hi : i<e*D.V) :
    ∃ (j : Fin e) (x : D.Site), j.val*D.V+(D.index x).val=i := by
  obtain ⟨j,y,he⟩ := flat_cover hi
  obtain ⟨x,rfl⟩ := D.index_bijective.2 y
  exact ⟨j,x,he⟩

omit [∀ i, DecidableEq (I i)] in
theorem physical_cover (D : Layout I) (hi : i<e*total I) :
    ∃ (j : Fin e) (x : Address I), j.val*total I+D.siteKey x=i := by
  obtain ⟨j,y,he⟩ := flat_cover hi
  obtain ⟨x,rfl⟩ := D.code.surjective y
  exact ⟨j,x,he⟩

end Moves
end BSV2.Appendix.Gen.Emit.Grid
