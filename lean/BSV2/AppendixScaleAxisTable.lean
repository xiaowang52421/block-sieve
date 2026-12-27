import BSV2.AppendixScalePrefix

/-! Raw tick tables. For axis i and letter j the source is a zero-based
index at u+i*F+j. The raw scale begins at q+(i*F+j)*U. Either a binary
axis mask or the arities themselves can serve as the enables. -/
namespace BSV2.Appendix.Product.Machine.Scale.Axis
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B L U l N n k a d p t u h r q w j i F G c g f o R : ℕ}
  {m s v z : Mem}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
  {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Mono (I i) E}
  {J : Finset (Fin G)} {x : Address I}


def slot (C : Radix.Letters I) (F : ℕ) (i : Fin G) (y : I i) :=
  i.val*F+(C i y).val

structure Rows (W : PowerVec (ZMod b) E U) (C : Radix.Letters I) (M : ∀ i, Mono (I i) E)
    (m : Mem) (r F u q c : ℕ) : Prop where
  sizes : Grid.Clock.Radices I m r F c
  sources : u+G*F≤c
  factors : q+G*F*U≤c
  letter : ∀ i y, m (u+slot C F i y)=(C i ((M i).perm.symm y)).val
  coeff : ∀ i y, Raw m (q+slot C F i y*U) (W.encode ((M i).scale y))

structure Mask (J : Finset (Fin G)) (m : Mem) (g c : ℕ) : Prop where
  room : g+G≤c
  bound : ∀ i : Fin G, m (g+i.val)≤c
  set : ∀ i : Fin G, m (g+i.val)≠0 ↔ i∈J

theorem Rows.slot_lt (hr : Rows W C M m r F u q c) (i : Fin G) (y : I i) :
    slot C F i y<G*F :=
  Grid.Moves.flat_lt i.isLt ((C i y).isLt.trans_le (hr.sizes.bound i))

theorem Rows.end_le (hr : Rows W C M m r F u q c) (i : Fin G) (y : I i) :
    q+slot C F i y*U+U≤c := by
  have h := Nat.mul_le_mul_right U (show slot C F i y+1≤G*F from hr.slot_lt i y)
  rw [Nat.succ_mul] at h
  have := hr.factors
  omega

theorem Rows.transfer (hr : Rows W C M m r F u q c)
    (hv : ∀ j, j<c → v j=m j) : Rows W C M v r F u q c := by
  refine ⟨hr.sizes.transfer hv,hr.sources,hr.factors,?_,?_⟩
  · intro i y
    rw [hv _ ((Nat.add_lt_add_left (hr.slot_lt i y) _).trans_le hr.sources)]
    exact hr.letter i y
  intro i y j
  rw [hv _ (by have := hr.end_le i y;omega)]
  exact hr.coeff i y j

theorem Mask.transfer (hm : Mask J m g c) (hv : ∀ j, j<c → v j=m j) : Mask J v g c := by
  have h (i : Fin G) := hv _ ((Nat.add_lt_add_left i.isLt _).trans_le hm.room)
  exact ⟨hm.room,fun i => by rw [h];exact hm.bound i,
    fun i => by rw [h];exact hm.set i⟩

theorem full_mask (hr : Grid.Clock.Radices I m r F c) (hf : F≤c)
    (hn : 0<total I) : Mask (G:=G) univ m r c := by
  exact ⟨hr.room,fun i => by rw [hr.reads];exact (hr.bound i).trans hf,fun i => by
    simp [hr.reads,(positions hn i).2.2.ne']⟩

def shifted (M : ∀ i, Mono (I i) E) (J : Finset (Fin G)) (x : Address I) :=
  (Mono.parallel (Mono.mask M J)).perm.symm x

omit [∀ i, Fintype (I i)] in
theorem shifted_on (M : ∀ i, Mono (I i) E) (x : Address I) {i : Fin G} (hi : i∈J) :
    shifted M J x i=(M i).perm.symm (x i) := by
  change (Mono.mask M J i).perm.symm (x i)=_
  rw [Mono.mask,ite_eq_left hi]

omit [∀ i, Fintype (I i)] in
theorem shifted_off (M : ∀ i, Mono (I i) E) (x : Address I) {i : Fin G} (hi : i∉J) :
    shifted M J x i=x i := by
  change (Mono.mask M J i).perm.symm (x i)=_
  rw [Mono.mask,ite_eq_right hi]
  rfl

end BSV2.Appendix.Product.Machine.Scale.Axis
