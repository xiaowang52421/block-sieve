import BSV2.AppendixColumnJump

/-!
One gate for each contribution. The previous pointer reads the partial sum
for the same destination; the last pointer is the output wire. Both may
be absent, which means the zero wire.
-/
namespace BSV2.Appendix.Gen
open Finset
variable {K X Y I : Type} [CommRing K] {n : ℕ} {s : X ≃ Fin n} {t : X → Y}

def pointer (s : X ≃ Fin n) (p : Option X) : Ref I :=
  p.map (fun i => Sum.inr (s i).val)

def scatterGate (p : Jump s t) (w : X → K) (g : X → I) (i : X) :
    Gate K (I ⊕ ℕ) :=
  ⟨w i,some (.inl (g i)),1,pointer s (p.prev i)⟩

def scatter (p : Jump s t) (w : X → K) (g : X → I) : DAG K I Y :=
  ⟨n,fun a => scatterGate p w g (s.symm a),fun y => pointer s (p.last y)⟩

omit [CommRing K] in
theorem pointer_bound (p : Option X) (h : ∀ x, p=some x → (s x).val < n) :
    Before n (pointer (I:=I) s p) := by
  intro j hj
  obtain ⟨x,hx,e⟩ := Option.map_eq_some_iff.mp hj
  exact (Sum.inr.inj e) ▸ h x hx

theorem scatter_safe (p : Jump s t) (w : X → K) (g : X → I) :
    (scatter p w g).Safe := by
  refine ⟨fun a => ?_,fun y => pointer_bound _ (fun x _ => (s x).isLt)⟩
  refine ⟨by intro j; simp [scatter,scatterGate],?_⟩
  change Fin n at a
  intro j hj
  obtain ⟨x,hx,e⟩ := Option.map_eq_some_iff.mp hj
  have hi := p.prev_spec (s.symm a)
  rw [hx] at hi
  have hu := hi.1.2
  rw [Equiv.apply_symm_apply] at hu
  exact (Sum.inr.inj e) ▸ hu

variable [Fintype X] [DecidableEq Y]

def accum (s : X ≃ Fin n) (t : X → Y) (v : X → K) (y : Y) (b : ℕ) :=
  ∑ i, if t i=y ∧ (s i).val<b then v i else 0

def scatterFn (t : X → Y) (w : X → K) (g : X → I) (x : I → K) (y : Y) :=
  ∑ i, if t i=y then w i*x (g i) else 0

def partials (s : X ≃ Fin n) (t : X → Y) (v : X → K) (i : ℕ) : K :=
  if h : i<n then accum s t v (t (s.symm ⟨i,h⟩)) (i+1) else 0

theorem partials_apply (v : X → K) (x : X) :
    partials s t v (s x).val = accum s t v (t x) ((s x).val+1) := by
  rw [partials,dite_eq_left (s x).isLt,Fin.eta,Equiv.symm_apply_apply]

theorem accum_step (v : X → K) (x : X) :
    accum s t v (t x) ((s x).val+1) = v x + accum s t v (t x) (s x).val := by
  classical
  unfold accum
  rw [← Fintype.sum_ite_eq' x v,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i=x
  · subst i; simp
  · have he : (s i).val ≠ (s x).val := fun h => hi (s.injective (Fin.ext h))
    rw [ite_eq_right hi,zero_add]
    simp only [show (s i).val < (s x).val+1 ↔ (s i).val < (s x).val by omega]

theorem pointer_read (v : X → K) (x : I → K) {y : Y} {b : ℕ} {p : Option X}
    (h : Top s (fun a => t a=y ∧ (s a).val<b) p) :
    read (Sum.elim x (partials s t v)) (pointer s p) = accum s t v y b := by
  cases p with
  | none =>
    exact (sum_eq_zero fun a _ => ite_eq_right (h a)).symm
  | some i =>
    change partials s t v (s i).val = _
    rw [partials_apply,h.1.1]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : t a=y
    · have he : (s a).val < (s i).val+1 ↔ (s a).val<b := by
        exact ⟨fun h' => lt_of_le_of_lt (Nat.le_of_lt_succ h') h.1.2,
          fun h' => Nat.lt_succ_of_le (h.2 a ⟨ha,h'⟩)⟩
      simp only [he]
    · simp [ha]

theorem scatter_good (p : Jump s t) (w : X → K) (g : X → I) :
    (scatter p w g).Good (scatterFn t w g) := by
  refine ⟨scatter_safe p w g,fun x => ?_⟩
  let v := fun a => w a * x (g a)
  refine ⟨partials s t v,fun i => ?_,fun y => ?_⟩
  · obtain ⟨a,rfl⟩ := s.surjective i
    simp only [scatter,Equiv.symm_apply_apply,scatterGate,Gate.run,read_some,
      Sum.elim_inl,one_mul]
    rw [pointer_read v x (p.prev_spec a),partials_apply,accum_step]
  · have hp : Top s (fun a => t a=y ∧ (s a).val<n) (p.last y) := by
      have he : (fun a => t a=y ∧ (s a).val<n) = (fun a => t a=y) :=
        funext fun i => propext (and_iff_left (s i).isLt)
      rw [he]
      exact p.last_spec y
    refine (pointer_read v x hp).trans ?_
    exact sum_congr rfl fun a _ => by simp only [and_iff_left (s a).isLt,v]

end BSV2.Appendix.Gen
