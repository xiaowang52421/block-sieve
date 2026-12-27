import BSV2.AxisSupply

/-! Undo the CRT relabelling by changing only source and output wires. -/
namespace BSV2
open Matrix Finset Row Coding
variable {X Y E R : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {t e k : ℕ} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem equiv_image (S : Finset X) {g : X → Y} (hg : Function.Injective g) {i : X} :
    g i ∈ S.image g ↔ i ∈ S :=
  ⟨fun h => by obtain ⟨j,hj,he⟩ := mem_image.mp h; exact hg he ▸ hj,
   fun h => mem_image_of_mem _ h⟩

theorem reindex_action {M : Matrix X X R} {N : Matrix Y Y R} (f : X ≃ Y)
    (h : ∀ i j, N (f i) (f j)=M i j) (S : Finset X) (x : X → R) (i : X) :
    N.mulVec (pick (S.image f) (x ∘ f.symm)) (f i) = M.mulVec (pick S x) i := by
  rw [Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct, ← Equiv.sum_comp f]
  apply sum_congr rfl
  intro j _
  have he : f j ∈ S.image f ↔ j ∈ S := equiv_image _ f.injective
  simp only [pick,he,Function.comp_apply,Equiv.symm_apply_apply,h]

theorem reindex_budget {M : Matrix X X R} {N : Matrix Y Y R} (f : X ≃ Y)
    (h : ∀ i j, N (f i) (f j)=M i j) (S : Finset X)
    (hq : Feasible (batch t (fun x => N.mulVec (pick (S.image f) x))) k) :
    Feasible (batch t (fun x => M.mulVec (pick S x))) k := by
  let go (i : Fin t × X) := (i.1,f i.2)
  let undo (i : Fin t × Y) := (i.1,f.symm i.2)
  exact ((hq.input undo).post go).congr fun x i =>
    reindex_action f h S (fun j => x (i.1,j)) i.2

def maskedTransform (B : PowerVec R E e) (M : Matrix X X E) (S : Finset X)
    (x : X × Fin e → R) :=
  (B.expandMatrix M).mulVec (pick (S ×ˢ univ) x)

theorem reindex_expanded {M : Matrix X X E} {N : Matrix Y Y E} (B : PowerVec R E e)
    (f : X ≃ Y) (h : ∀ i j, N (f i) (f j)=M i j) (S : Finset X)
    (hq : Feasible (batch t (maskedTransform B N (S.image f))) k) :
    Feasible (batch t (maskedTransform B M S)) k := by
  let g := Equiv.prodCongr f (Equiv.refl (Fin e))
  have he : (S ×ˢ univ).image g = S.image f ×ˢ (univ : Finset (Fin e)) := by
    ext p
    obtain ⟨x,a⟩ := p
    obtain ⟨i,rfl⟩ := f.surjective x
    change g (i,a) ∈ (S ×ˢ univ).image g ↔ _
    rw [equiv_image _ g.injective, mem_product,mem_product,equiv_image _ f.injective]
  have hh : ∀ i j, B.expandMatrix N (g i) (g j) = B.expandMatrix M i j := by
    intro i j
    simp [g, PowerVec.expandMatrix,h]
  refine reindex_budget (M:=B.expandMatrix M) g hh (S ×ˢ univ) ?_
  rw [he]
  exact hq

end BSV2

