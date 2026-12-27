import BSV2.SeedScreen

/-! Bounded search for the first successful index. The exclusive
bound is reserved as the failure index. Both uses below exclude it. -/
namespace BSV2.Seed
open Polynomial Finset
variable {p J D d i k : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
  {Q : (ZMod p)[X]} {v : AdjoinRoot Q}

noncomputable section
open Classical

def locate (k : ℕ) (P : ℕ → Prop) :=
  (insert k ((range k).filter P)).min' (insert_nonempty _ _)

theorem locate_le {P : ℕ → Prop} (hi : i<k) (h : P i) : locate k P ≤ i :=
  min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr hi,h⟩))

theorem locate_ok {P : ℕ → Prop} (h : ∃ j < k, P j) : locate k P < k ∧ P (locate k P) := by
  obtain ⟨j,hj,h⟩ := h
  have hl := (locate_le hj h).trans_lt hj
  have hx : locate k P ∈ insert k ((range k).filter P) := min'_mem _ _
  exact ⟨hl,(mem_filter.mp ((mem_insert.mp hx).resolve_left hl.ne)).2⟩

def size (v : AdjoinRoot Q) (D : ℕ) :=
  locate D (fun i => test p v (AdjoinRoot.root Q) (i+1)=0) + 1

theorem Live.size_ok (h : Live K J v) (hj : 0<J) (hD : 0<D) (hd : J ∣ p^D-1) :
    size v D ≤ D ∧ Period p v (AdjoinRoot.root Q) (size v D) := by
  have hl : ∃ i < D, test p v (AdjoinRoot.root Q) (i+1)=0 :=
    ⟨D-1,by omega,by rw [Nat.sub_add_cancel hD]; exact (h.test_iff hj _).mpr hd⟩
  obtain ⟨hb,hh⟩ := locate_ok hl
  refine ⟨hb,⟨Nat.succ_pos _,hh,fun i hi ht => ?_⟩⟩
  by_cases hi' : i ≤ D
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact Nat.succ_le_succ (locate_le (P:=fun i => test p v (AdjoinRoot.root Q) (i+1)=0) hi' ht)
  · exact (show size v D ≤ D from hb).trans (le_of_not_ge hi')

def digit (w : AdjoinRoot Q) (d i : ℕ) :=
  locate p (fun j => screen w d i (j:ZMod p) ≠ 0)

def advance (d i : ℕ) (s : AdjoinRoot Q × (ℕ → ZMod p)) :=
  let c : ZMod p := digit s.1 d i
  (screen s.1 d i c,Function.update s.2 i c)

def collect (v : AdjoinRoot Q) (d : ℕ) : ℕ → AdjoinRoot Q × (ℕ → ZMod p)
  | 0 => (v,0)
  | j+1 => advance d j (collect v d j)

theorem Live.collect_ok (h : Live K J v) (hj : 0<J)
    (hd : Period p v (AdjoinRoot.root Q) d) (i : ℕ) :
    Agrees K J d (collect v d i).1 i (collect v d i).2 := by
  induction i with
  | zero => exact h.agrees hj hd
  | succ i ih =>
    have hc := (locate_ok ih.possible).2
    exact ih.refine_at hc

end
end BSV2.Seed
