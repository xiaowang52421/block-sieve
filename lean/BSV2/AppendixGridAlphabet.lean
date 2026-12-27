import BSV2.AppendixGridRoute

/-!
Physical per-axis tables. Three metadata words per axis give its
radix, the product of earlier radices and a pointer. Three words per
letter give lower-letter code, dimension and current digit. A separate
mask enables the axes of J. Disabled axes need no letter-table reads.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}

def singleton (x : ℕ) (f : Fin 3) := ![x,0,0] f

def token {X : Type} (R : X ≃ Fin n) (P : Pairing X) (x : X) (f : Fin 3) :=
  ![(R (Tensor.lower P x)).val,P.dim (P.split x).1,Tensor.digit P (P.split x)] f

def label (C : Radix.Letters I) (Q : Pairs I) (i : Fin G) (x : I i) (f : Fin 3) :=
  token (C i) (Q i) x f

def pointer (m : Mem) (h i : ℕ) := m (h+3*i+2)

structure Directory (I : Fin G → Type) [∀ i, Fintype (I i)] (m : Mem) (h c : ℕ) : Prop where
  frame : h+3*G ≤ c
  radix : ∀ i : Fin G, m (h+3*i.val) = Radix.sizes I i
  stride : ∀ i : Fin G, m (h+3*i.val+1) = Radix.weight (Radix.sizes I) i
  room : ∀ i : Fin G, pointer m h i.val + 3*Radix.sizes I i ≤ c

structure Alphabet (C : Radix.Letters I) (Q : Pairs I) (m : Mem) (h c : ℕ) : Prop where
  directory : Directory I m h c
  cell : ∀ i : Fin G, ∀ x : I i, ∀ f : Fin 3,
    m (pointer m h i.val+3*(C i x).val+f.val) = label C Q i x f

structure Axes (D : Layout I) (m : Mem) (h g c : ℕ) : Prop where
  directory : Directory I m h c
  gates : g+G ≤ c
  enabled : ∀ i : Fin G, m (g+i.val) ≤ 1
  entry : ∀ i : Fin G, ∀ x : I i, ∀ f : Fin 3,
    (if m (g+i.val) = 0 then singleton (D.letters i x).val f
      else m (pointer m h i.val+3*(D.letters i x).val+f.val)) = label D.letters D.pairs i x f

structure Mask [∀ i, DecidableEq (I i)] (D : Layout I) (m : Mem) (v c : ℕ) : Prop where
  room : v+total I ≤ c
  atSite : ∀ x, m (v+D.siteKey x) = if x ∈ D.selected then 1 else 0

theorem label_trivial (C : Radix.Letters I) (i : Fin G) (x : I i) (f : Fin 3) :
    label C (fun j => Pairing.trivial (I j)) i x f = singleton (C i x).val f := by
  change singleton (C i ((Fintype.equivFin (I i)).symm (Fintype.equivFin (I i) x))).val f = _
  rw [Equiv.symm_apply_apply]

theorem Alphabet.forFull (ha : Alphabet C Q m h c) (hg : g+G ≤ c)
    (on : ∀ i : Fin G, m (g+i.val)=1) :
    Axes (Layout.full C Q) m h g c := by
  refine ⟨ha.directory,hg,fun i => (on i).le,?_⟩
  intro i x f
  rw [on,ite_eq_right (by decide)]
  exact ha.cell i x f

theorem Alphabet.forAxes [∀ i, DecidableEq (I i)]
    (ha : Alphabet C Q m h c) {S : Finset (Address I)} {J : Finset (Fin G)}
    (hs : eligible S J) (hg : g+G ≤ c)
    (on : ∀ i : Fin G, m (g+i.val) = if i ∈ J then 1 else 0) :
    Axes (Layout.restrictTo C Q hs) m h g c := by
  refine ⟨ha.directory,hg,fun i => by rw [on];split <;> decide,?_⟩
  intro i x f
  by_cases hi : i ∈ J
  · simp only [on,hi,ite_true,one_ne_zero,ite_false,Layout.restrictTo,label,
      SparseCount.restrict]
    exact ha.cell i x f
  · simp only [on,hi,ite_false,ite_true,Layout.restrictTo,label,SparseCount.restrict]
    exact (label_trivial C i x f).symm

end BSV2.Appendix.Gen.Emit.Grid
