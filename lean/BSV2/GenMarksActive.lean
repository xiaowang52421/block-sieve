import BSV2.GenMarksWindow

/-! Test signed sums with nonnegative registers, then build the ordered list of all hits at a scale. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Grid.Clock Grid.Clock.Mirror Sync Tensor SparseCount Finset
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m n : A → ℕ} {J : A → Type} {D : Book Γ J}
  {i : ∀ x, J x} {M : ∀ x, Match (J x)}

variable {w : A → ℕ → ℤ} {a r j l : A → ℕ} {neg : A → Bool}

theorem Marks.hit (h : Marks Γ m w) (cr : Calc Γ r) (cl : Calc Γ l) (cj : Calc Γ j)
    (hr : ∀ x, 0<r x) (hj : ∀ x, j x<m x/r x) :
    Detect Γ (fun x => (line (l x) (r x):ℤ) < windowSum (w x) (j x*r x) (r x)) := by
  have room x := chunk_end (hr x) (hj x)
  have c := (h.window_run (cj.mul cr) cr room).sub cr
  apply ((((Calc.const (64^2)).mul cr).mul cl).less (c.mul c)).congr
  intro x
  have he := h.window_eq x (room x)
  rw [← Nat.sqrt_lt]
  unfold line
  omega

theorem Marks.full (h : Marks Γ m w) (cl : Calc Γ l) :
    Detect Γ (fun x => (l x:ℤ) < ∑ i ∈ range (m x), w x i) := by
  have c := h.window_run (.const 0) h.count (fun _ => (zero_add _).le)
  apply ((cl.add h.count).less c).congr
  intro x
  have he := h.window_eq x (a:=0) (r:=m x) (zero_add _).le
  simp only [windowSum,zero_add] at he
  omega

variable {I : ∀ x, Fin (m x) → Type}
  {W : ∀ x i, I x i → ℤ} {Y : ∀ x, Address (I x)}

theorem Marks.hits_list (h : Marks Γ m (fun x => axisValue (W x) (Y x)))
    (cr : Calc Γ r) (cl : Calc Γ l) (hr : ∀ x, 0<r x) :
    Seq Γ (fun x => (active (W x) (l x) (r x) (Y x)).sort (· ≤ ·)) := by
  unfold active
  apply Criteria.sorted _ (h.count.quot cr hr) (h.small.mono fun _ => Nat.div_le_self ..)
  intro B Δ f t j cj hj
  exact ((h.scope t).hit (cr.scope t) (cl.scope t) cj (fun _ => hr _) hj).congr
    fun y => by rw [← score_chunk (W (f y)) (Y (f y)) (hr (f y)) (hj y)]

end BSV2.RAM.Gen
