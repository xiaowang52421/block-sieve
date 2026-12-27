import BSV2.AppendixParameters

/-! The memory invariant for bottom-up Fourier compilation. Each
completed page has its count, fields and links in the declared format. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {R : Type} [CommRing R] {A : Engine R}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {J : X → Job A}
  {i : X → ℕ}

def FourierPage (J : Job A) (i : ℕ) (m : Mem) :=
  Stored A.coding (planeOrder A.radix i) (planeOrder A.radix i)
    (J.table i) m (J.addr i) J.size

def Stock (J : Job A) (n : ℕ) (m : Mem) := ∀ i < n, FourierPage J i m

namespace Stock
variable {J : Job A} {m v : Mem} {n : ℕ}

theorem left (h : Stock J n m) (hk : Keeps (J.addr n) (J.size+1) m v) :
    Stock J n v :=
  fun i hi => (h i hi).left hk (page_disjoint _ _ _ hi)

theorem right (h : Stock J n m) (hk : Keeps J.t (J.size+1) m v) :
    Stock J n v :=
  fun i hi => (h i hi).right hk (page_right _ _ _ i)

theorem extend (h : Stock J n m) (hb : FourierPage J n m) : Stock J (n+1) m := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
  · exact h _ hlt
  · exact hb

end Stock

namespace Job

theorem within (J : Job A) {i : ℕ} (hi : i < widths J.k) :
    J.t ≤ J.addr i ∧ J.addr i+(J.size+1) ≤ J.t+space J.v J.k := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  change page J.t J.v J.k i+(span J.v J.k+1) ≤ page J.t J.v J.k (widths J.k)
  exact page_disjoint _ _ _ hi

end Job

namespace Parameters

theorem read (h : Parameters Γ J) (hi : Brief Γ i)
    (he : ∀ x, i x < Emit.widths (J x).k)
    (hs : ∀ x, FourierPage (J x) (i x) (Γ.mem x)) :
    Indexed Γ A.coding (fun x => planeOrder A.radix (i x))
      (fun x => planeOrder A.radix (i x)) (fun x => (J x).table (i x)) := by
  have hn := (Quick.const A.radix).power hi (h.volume he)
  have ht := h.t.num.add ((hi.num.add (.const 1)).mul (h.size.num.add (.const 1)))
  exact Stored.indexed hs hn hn ht h.size.num (fun x => ((J x).correct _).1)

theorem step (h : Parameters Γ J) (hi : Brief Γ i)
    (he : ∀ x, i x < Emit.widths (J x).k)
    (hs : ∀ x, Stock (J x) (i x) (Γ.mem x)) :
    Indexed Γ A.coding (fun x => planeOrder A.radix (i x))
      (fun x => planeOrder A.radix (i x)) (fun x => (J x).table (i x)) := by
  refine h.available.compile A.phase hi (h.volume he) h.reserve
    (fun x => (J x).valid.1) (fun x => (J x).valid.2.1) (fun x => (J x).template_ok) ?_
  intro Y Δ f t j hj hlt
  refine (h.scope t.live).read hj (fun y => (hlt y).trans (he _)) ?_
  intro y
  rw [t.memory]
  exact hs _ _ (hlt y)

theorem write (h : Parameters Γ J) (hi : Frozen Γ i)
    (he : ∀ x, i x < Emit.widths (J x).k)
    (hs : ∀ x, Stock (J x) (i x) (Γ.mem x)) :
    Task Γ (fun x => (J x).scale) (fun x v =>
      Keeps ((J x).addr (i x)) ((J x).size+1) (Γ.mem x) v ∧ FourierPage (J x) (i x) v) := by
  have hn := h.widths.short.mono (g:=i) (fun x => (he x).le)
  refine Task.emit (h.page hi) h.size (fun x => (J x).scale_pos) h.pageCost
    (fun x => (J x).table_fit _ (he x)) ?_
  intro Y Δ f t hk
  exact (h.scope t).step ⟨hi t,t.short hn⟩ (fun y => he (f y))
    (fun y => (hs (f y)).left (hk y))

end Parameters
end BSV2.Appendix.Gen.Emit
