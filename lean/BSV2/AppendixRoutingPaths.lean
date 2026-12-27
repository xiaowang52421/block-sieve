import BSV2.AppendixColumnPaths

/-!
The same row channels as in AppendixChannel / AppendixShared with their
finite instruction factorizations retained. No appeal to an arbitrary
f-dependent circuit is allowed in these stronger certificates.
-/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K X V A I : Type} [CommRing K] {l M d : ℕ}

section
variable [NeZero l] [Fintype X] {F : Phase K l} {U : Matrix X X K}

theorem Path.fast (h : Path F d U) : Fast F (Fintype.card X) d U := by
  induction h with
  | sparse p => exact fast_sparse F _ p.val.2 p.property le_rfl
  | call e =>
    have h := (fast_digit F).repeat_right (Nat.le_refl (Fintype.card (Fin (Fintype.card X/l))))
    have he : Fintype.card (Fin (Fintype.card X/l)) * l = Fintype.card X := by
      have he := (Fintype.card_congr e).symm
      change Fintype.card (Fin (Fintype.card X/l) × ZMod l) = Fintype.card X at he
      rwa [Fintype.card_prod,ZMod.card] at he
    rw [he] at h
    exact h.reindex e e
  | mul _ _ h g => exact h.mul g
  | mono _ hd h => exact h.mono hd

structure LowPaths (F : Phase K l) (C : Route X V K) (d : ℕ) where
  core : Common F C d
  src : ∀ v, Path F 0 (core.src v)
  dst : ∀ v, Path F 0 (core.dst v)
  work : Path F d core.common

structure HighPaths [DecidableEq V] (F : Phase K l) (C : A → Route X V K)
    (r : Rect K V) (d : ℕ) where
  core : Shared F C r d
  src : ∀ v, Path F (endpointWork r.src d v) (core.src v)
  dst : ∀ v, Path F (endpointWork r.dst d v) (core.dst v)
  link : ∀ a v w, Path F 0 (core.middle a v w)

end

variable [Fact l.Prime] [Fintype I] [DecidableEq I]

def lowPaths (F : Phase K l) (V : Type) (v : V → Vec l I) (u : Input l M) :
    LowPaths F (fun i j => cross F (v i) (v j) u) (2*(Fintype.card I+1)) where
  core := common_cross F V v u
  src := fun _ => thin_scatter ..
  dst := fun _ => thin_sel ..
  work := path_axisKernel F u

variable [DecidableEq V] {a : ZMod l}

theorem high_nonzero (F : Phase K l) (r : Rect K V) (z : V → Vec l I)
    (hi : ∀ i, dot (z i) (z i)=0)
    (ho : ∀ i ∈ r.src, ∀ j ∈ r.dst, 1+dot (z i) (z j)=0) (ha : a≠0) :
    Nonempty (HighPaths F (fun (k : Fin M) i j => cross F (z i) (z j) (k,a)) r
      (2*(Fintype.card I+1))) := by
  let H := targetSpace z r
  have h1 : ∀ i ∈ r.src, avoids (z i) H := fun _ h => avoids_source ho h
  have h2 : ∀ j ∈ r.dst, avoids (z j) H.perp := fun _ h => avoids_target z h
  let S := fun i (h : i ∈ r.src) => Classical.choice (cut_exists H (hi i) (h1 i h))
  let T := fun j (h : j ∈ r.dst) => Classical.choice (cut_exists H.perp (hi j) (h2 j h))
  let src := fun i => if h : i ∈ r.src then Cut.enter F (S i h) a M else 1
  let dst := fun j => if h : j ∈ r.dst then Cut.exit F (T j h) a M else 1
  let mid := fun (k : Fin M) i j => if h : i ∈ r.src ∧ j ∈ r.dst then
    Cut.bridge F (S i h.1) (T j h.2) a k else 1
  have hs : ∀ i, Path F (endpointWork r.src (2*(Fintype.card I+1)) i) (src i) := by
    intro i
    unfold endpointWork src
    split
    · exact path_enter ..
    · exact thin_one _
  have ht : ∀ j, Path F (endpointWork r.dst (2*(Fintype.card I+1)) j) (dst j) := by
    intro j
    unfold endpointWork dst
    split
    · exact path_exit ..
    · exact thin_one _
  have hm : ∀ k i j, Path F 0 (mid k i j) := by
    intro k i j
    unfold mid
    split
    · exact path_bridge ..
    · exact thin_one _
  refine ⟨⟨⟨src,dst,mid,fun i => (hs i).fast,fun j => (ht j).fast,
    fun k i j => (hm k i j).fast,?_⟩,hs,ht,hm⟩⟩
  intro k i j hi' hj'
  simp only [src,dst,mid,dite_eq_left hi',dite_eq_left hj',dite_eq_left (And.intro hi' hj')]
  exact Cut.routed F (S i hi') (T j hj') (hi i) (hi j) (h1 _ hi') (h2 _ hj') ha k

theorem highPaths (F : Phase K l) (r : Rect K V) (z : V → Vec l I)
    (hi : ∀ i, dot (z i) (z i)=0)
    (ho : ∀ i ∈ r.src, ∀ j ∈ r.dst, 1+dot (z i) (z j)=0) (a : ZMod l) :
    Nonempty (HighPaths F (fun (k : Fin M) i j => cross F (z i) (z j) (k,a)) r
      (2*(Fintype.card I+1))) := by
  by_cases h : a=0
  · subst a
    refine ⟨⟨⟨fun _ => 1,fun _ => 1,fun _ _ _ => 1,
      fun _ => (fast_one F le_rfl).mono (Nat.zero_le _),
      fun _ => (fast_one F le_rfl).mono (Nat.zero_le _),
      fun _ _ _ => fast_one F le_rfl,?_⟩,
      fun _ => (thin_one F).mono (Nat.zero_le _),
      fun _ => (thin_one F).mono (Nat.zero_le _),fun _ _ _ => thin_one F⟩⟩
    intro k i j _ _
    simp [cross]
  · exact high_nonzero F r z hi ho h

end BSV2.Appendix.Gen
