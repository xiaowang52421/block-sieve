import BSV2.LunaScaleFlatLocalSource
import BSV2.LunaSpaceFiniteHeap

/-! A fixed program with two scalar arguments, absolute addressing and no
input array. The initial memory is arbitrary. Time and private storage are
bounded by powers of the control size, while arithmetic may use wide words.
Replaying it gives uniformly addressable entries in any larger context. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A : Type} {Γ : Scope A} {u d n : A → ℕ} {F : A → ℕ → ℕ}

def WritesArray (Γ : Scope A) (u d n : A → ℕ) (F : A → ℕ → ℕ) :=
  ∃ (q : Cmd) (c k : ℕ), ∀ x m, ∃ v,
    Cmd.Runs m (frame 0 [u x,d x]) (Γ.words x^c) (Γ.control x^k) v q ∧
    Keeps 0 (Γ.control x^k) m v ∧ ∀ i, i < n x → v i = F x i

theorem WritesArray.short (h : WritesArray Γ u d n F) : Short Γ.toFrame n := by
  obtain ⟨q,c,k,h⟩ := h
  refine ⟨k,fun x => ?_⟩
  by_contra! hx
  obtain ⟨v,_,hk,hr⟩ := h x (fun i => F x i+1)
  have he := hk (Γ.control x^k) (Or.inr (by omega))
  rw [hr _ hx] at he
  exact Nat.ne_of_lt (Nat.lt_succ_self _) he

theorem WritesArray.table (h : WritesArray Γ u d n F)
    (cu : Calc Γ u) (cd : Calc Γ d) : Table Γ n F := by
  obtain ⟨q,c,k,h⟩ := h
  have src : SourceRuns (fun _ _ => True) u d (fun x => Γ.words x^c)
      (fun x => Γ.control x^k) q (fun x v => ∀ i, i < n x → v i=F x i) := by
    intro x m _
    obtain ⟨v,hv,_,hr⟩ := h x m
    exact ⟨v,hv,hr⟩
  have init : InputBlock Γ (fun _ => 0) (fun _ _ => True) :=
    Strip.pad (.const 0) (.const 0)
  have ht : Short Γ.toFrame (fun x => Γ.control x^k) := ⟨k,fun _ => le_rfl⟩
  have hw : Wide Γ.toFrame (fun x => Γ.words x^c) := ⟨c,fun _ => le_rfl⟩
  refine src.table init cu cd hw ht ht hw ?_ (fun _ _ h => h) ?_
  · intro x i hi
    obtain ⟨v,hv,_,hr⟩ := h x 0
    rw [← hr i hi]
    have he := FiniteWords.runs_heap (fun _ _ => Nat.zero_le _) hv
    rcases le_or_gt i (Γ.words x^c) with hle|hgt
    · exact he.1 _ hle
    · rw [he.2 _ hgt]
      exact Nat.zero_le _
  · intro x m v _ hv _
    obtain ⟨w,hw',hk,_⟩ := h x m
    exact (hw'.1.symm.trans hv.1) ▸ hk

end BSV2.RAM.Gen
