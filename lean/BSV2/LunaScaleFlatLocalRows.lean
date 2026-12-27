import BSV2.LunaReachGenericVisible
import BSV2.GenRows

/-! Fixed-stride words for the local table. The source and mate are
axis ordinals, with the arity denoting an absent mate. The remaining
words are the base-ring coordinates of the scale. -/
namespace BSV2.RAM.Gen

open Appendix.Gen.Emit Polynomial AdjoinRoot Sync Tensor

def localWords (n m f e : ℕ) := ((n*m)*f)*(e+2)

def localCell (m f e a j i c : ℕ) := (((a*m+j)*f+i)*(e+2))+c

private theorem digit_bound {a j n m : ℕ} (ha : a<n) (hj : j<m) :
    a*m+j<n*m := by
  calc
    a*m+j < a*m+m := Nat.add_lt_add_left hj _
    _ = (a+1)*m := by ring
    _ ≤ n*m := Nat.mul_le_mul_right _ ha

theorem localCell_lt {n m f e a j i c : ℕ} (ha : a<n) (hj : j<m)
    (hi : i<f) (hc : c<e+2) : localCell m f e a j i c < localWords n m f e :=
  digit_bound (digit_bound (digit_bound ha hj) hi) hc

variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {g : B → A}
  {n m f e a j i c : A → ℕ} {v : A → ℕ → ℕ}

theorem localCell_get (t : Table Γ (fun x => localWords (n x) (m x) (f x) (e x)) v)
    (cm : Calc Γ m) (cf : Calc Γ f) (ce : Calc Γ e)
    (ca : Calc Γ a) (cj : Calc Γ j) (ci : Calc Γ i) (cc : Calc Γ c)
    (ha : ∀ x, a x<n x) (hj : ∀ x, j x<m x)
    (hi : ∀ x, i x<f x) (hc : ∀ x, c x<e x+2) :
    Calc Γ (fun x => v x (localCell (m x) (f x) (e x) (a x) (j x) (i x) (c x))) :=
  t.get (((((ca.mul cm).add cj).mul cf).add ci).mul (ce.add (.const 2)) |>.add cc)
    (fun x => localCell_lt (ha x) (hj x) (hi x) (hc x))

def mateWord {I : Type} [Fintype I] (key : I ≃ Fin (Fintype.card I)) (o : Option I) :=
  o.elim (Fintype.card I) (fun i => (key i).val)

variable {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {m f : A → ℕ} {I : ∀ x, Fin (m x) → Type} [∀ x j, Fintype (I x j)]
  {U : ∀ x, Radix.Letters (I x)}
  {ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x)))} {v : A → ℕ → ℕ}

/-- Correctness of the three fields of each legal rectangular record. -/
structure LocalWords (E : Ext Γ Q) (U : ∀ x, Radix.Letters (I x))
    (ps : ∀ x, List (Piece (I x) (AdjoinRoot (Q x))))
    (f : A → ℕ) (v : A → ℕ → ℕ) : Prop where
  source : ∀ x (a : Fin (ps x).length) (j : Fin (m x)) (i : I x j),
    v x (localCell (m x) (f x) (Q x).natDegree a.val j.val ((U x j i).val) 0) =
      (U x j ((localSchedule ps x j a.val).src i)).val
  mate : ∀ x (a : Fin (ps x).length) (j : Fin (m x)) (i : I x j),
    v x (localCell (m x) (f x) (Q x).natDegree a.val j.val ((U x j i).val) 1) =
      mateWord (U x j) ((localSchedule ps x j a.val).combine.get i)
  scalar : ∀ x (a : Fin (ps x).length) (j : Fin (m x)) (i : I x j) (c : ℕ),
    c < (Q x).natDegree →
    v x (localCell (m x) (f x) (Q x).natDegree a.val j.val ((U x j i).val) (2+c)) =
      (coord (E.monic x) ((localSchedule ps x j a.val).scale i) c).val

theorem localWords_read
    (tab : Table Γ (fun x => localWords (ps x).length (m x) (f x) (Q x).natDegree) v)
    (cm : Calc Γ m) (cf : Calc Γ f) (ce : Calc Γ (fun x => (Q x).natDegree))
    (hf : ∀ x j, Fintype.card (I x j) ≤ f x)
    (t : Link Γ Δ g)
    {a : B → ℕ} (ca : Calc Δ a) (ha : ∀ y, a y < (ps (g y)).length)
    {j : ∀ y, Fin (m (g y))} (cj : Calc Δ (fun y => (j y).val))
    {i : ∀ y, I (g y) (j y)} (ci : Calc Δ (fun y => ((U (g y) (j y)) (i y)).val))
    {c : B → ℕ} (cc : Calc Δ c) (hc : ∀ y, c y < (Q (g y)).natDegree+2) :
    Calc Δ (fun y => v (g y) (localCell (m (g y)) (f (g y)) (Q (g y)).natDegree
      (a y) (j y).val ((U (g y) (j y) (i y)).val) (c y))) :=
  localCell_get (tab.scope t) (cm.scope t) (cf.scope t) (ce.scope t)
    ca cj ci cc ha (fun y => (j y).isLt)
    (fun y => (U (g y) (j y) (i y)).isLt.trans_le (hf _ _)) hc

theorem LocalWords.tables {h : Atlas Γ U} (w : LocalWords E U ps f v)
    (tab : Table Γ (fun x => localWords (ps x).length (m x) (f x) (Q x).natDegree) v)
    (cf : Calc Γ f) (hf : ∀ x j, Fintype.card (I x j) ≤ f x)
    (cn : Calc Γ (fun x => (ps x).length)) : LocalTables h E ps := by
  refine ⟨cn,?_,?_,?_⟩
  · intro B Δ g t j cj a ca ha i hi
    have ci : Calc Δ (fun y => ((U (g y) (j y)) (i y)).val) := hi
    exact (localWords_read tab h.count cf E.degree hf t ca ha cj ci (.const 0)
      (fun _ => by omega)).congr (fun y => w.source (g y) ⟨a y,ha y⟩ (j y) (i y))
  · intro B Δ g t j cj a ca ha i hi
    apply Elt.make
    intro C Θ k u c cc hc
    have ci : Calc Θ (fun z => ((U (g (k z)) (j (k z))) (i (k z))).val) := hi.scope u
    have hw := localWords_read tab h.count cf E.degree hf (t.trans u) (ca.scope u)
      (fun z => ha (k z)) (cj.scope u) ci (cc.add (.const 2))
      (fun z => by change c z+2 < (Q (g (k z))).natDegree+2; have := hc z; omega)
    exact hw.congr (fun z => by
      simpa only [Function.comp_apply, Nat.add_comm (c z) 2] using
        (w.scalar (g (k z)) ⟨a (k z),ha (k z)⟩ (j (k z)) (i (k z)) (c z) (hc z)))
  · intro B Δ g t j cj a ca ha i hi
    have ci : Calc Δ (fun y => ((U (g y) (j y)) (i y)).val) := hi
    exact (localWords_read tab h.count cf E.degree hf t ca ha cj ci (.const 1)
      (fun _ => by omega)).congr (fun y => w.mate (g y) ⟨a y,ha y⟩ (j y) (i y))

end BSV2.RAM.Gen
