import BSV2.AppendixSumCode

/-! Decoding the fixed-alphabet matrix and permutation fields. -/
namespace BSV2.Appendix.Gen
open RAM Matrix
variable {K X Y : Type} {A : X → Type} {s : X → Mem} {t : Y → Mem} {f : Y → X}
  {n : X → ℕ} {e : ∀ x, A x ≃ Fin (n x)}
  {l q : ℕ} {r : K ≃ Fin q}

def matrixCode {I : Type} {v : ℕ} (r : K ≃ Fin q) (e : I ≃ Fin v) :
    Matrix I I K ≃ Fin ((q^v)^v) := Matrix.of.symm.trans (funCode e (funCode e r))

def sparseWidth (q v : ℕ) := (q^v)^v*v^(v*v)

def sparseCode {I : Type} {v : ℕ} (r : K ≃ Fin q) (e : I ≃ Fin v) :
    (Matrix I I K × (I × I → I)) ≃ Fin (sparseWidth q v) :=
  prodCode (matrixCode r e) (funCode (prodCode e e) e)

def splitCode (I : Type) [Fintype I] (l : ℕ) [NeZero l] :
    Split I l ≃ Fin (Fintype.card I/l*l) :=
  prodCode (Equiv.refl _) (digitEquiv l).symm

def permCode {I : Type} [Fintype I] (l : ℕ) [NeZero l] (e : I ≃ Fin (Fintype.card I)) :=
  prodCode (funCode e (splitCode I l)) (funCode (splitCode I l) e)

theorem Can.sparseWidth (hn : Can s n) (q : ℕ) : Can s (fun x => Gen.sparseWidth q (n x)) :=
  (((Can.const q).pow hn).pow hn).mul (hn.pow (hn.mul hn))

theorem Can.splitWidth (hn : Can s n) (l : ℕ) : Can s (fun x => n x/l*l) :=
  (hn.div (.const l)).mul (.const l)

theorem Given.entry {D : ∀ x, Matrix (A x) (A x) K} {i j : ∀ x, A x}
    (hd : Given s (fun x => matrixCode r (e x)) D) (hn : Can s n)
    (hi : Given s e i) (hj : Given s e j) :
    Known s r (fun x => D x (i x) (j x)) := by
  have h : Given s (fun x => funCode (e x) (funCode (e x) r)) (fun x => Matrix.of.symm (D x)) :=
    hd
  exact (h.atArg hi ((Can.const q).pow hn)).atArg hj (.const q)

variable [∀ x, Fintype (A x)] [NeZero l]
  {a : ∀ x, A x ≃ Fin (Fintype.card (A x))} {u : ∀ x, Draft K (A x) l}
  {v : X → ℕ}

theorem Given.draft (hu : Given s (fun x => rawCode (l:=l) r (a x)) u)
    (hn : Can s (fun x => Fintype.card (A x)))
    (lin : ∀ {Y : Type} {t : Y → Mem} {f : Y → X}, Access s t f →
      ∀ {p : Y → K × K}, Given t (fun _ => prodCode r r) p →
      (∀ y, u (f y) = .inl (p y)) → Can t (fun y => v (f y)))
    (sparse : ∀ {Y : Type} {t : Y → Mem} {f : Y → X}, Access s t f →
      ∀ {p : ∀ y, Matrix (A (f y)) (A (f y)) K × (A (f y) × A (f y) → A (f y))},
      Given t (fun y => sparseCode r (a (f y))) p →
      (∀ y, u (f y) = .inr (.inl (p y))) → Can t (fun y => v (f y)))
    (perm : ∀ {Y : Type} {t : Y → Mem} {f : Y → X}, Access s t f →
      ∀ {p : ∀ y, (A (f y) → Split (A (f y)) l) × (Split (A (f y)) l → A (f y))},
      Given t (fun y => permCode l (a (f y))) p →
      (∀ y, u (f y) = .inr (.inr (p y))) → Can t (fun y => v (f y))) :
    Can s v := by
  refine Given.splitSum (c:=fun _ => prodCode r r)
    (d:=fun x => sumCode (sparseCode r (a x)) (permCode l (a x))) (p:=u)
    hu (Can.const _) lin ?_
  intro Y t f p w hw he
  refine hw.splitSum ((hn.scope p).sparseWidth q) ?_ ?_
  · exact fun {_ _ _} z {_} h he' => sparse (p.trans z) h
      (fun y => (he _).trans (congrArg Sum.inr (he' y)))
  · exact fun {_ _ _} z {_} h he' => perm (p.trans z) h
      (fun y => (he _).trans (congrArg Sum.inr (he' y)))

end BSV2.Appendix.Gen
