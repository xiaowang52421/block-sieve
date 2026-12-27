import BSV2.RAMBatchRoute

/-! Test support in the original site numbering during either direction of a transfer. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes RowMem
open Appendix.Product.Machine.Scale (Groups)
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a z k N M U : X → ℕ}

def Flags {N : ℕ} (m : Mem) (a : ℕ) (S : Finset (Fin N)) :=
  ∀ i : Fin N, m (a+i.val) = if i ∈ S then 1 else 0

theorem Flags.retain {n a t r : ℕ} {S : Finset (Fin n)} {m w : Mem}
    (h : Flags m a S) (hk : Keeps t r m w) (e : Separate a n t r) :
    Flags w a S := fun i =>
  (e.keep hk _ (Nat.le_add_right ..) (Nat.add_lt_add_left i.isLt _)).trans (h i)

theorem Flags.test {S : ∀ x, Finset (Fin (N x))} {i : ∀ x, Fin (N x)}
    (h : ∀ x, Flags (Γ.mem x) (a x) (S x))
    (ha : Quick Γ a) (hi : Quick Γ (fun x => (i x).val)) :
    Test Γ (fun x => i x ∈ S x) := by
  unfold Test
  refine (ha.add hi).read (fun x => (h x (i x)).trans ?_) ((Bound.const 1).mono ?_)
  · by_cases h : i x ∈ S x <;> simp [Appendix.Gen.bit,h]
  intro x
  unfold Appendix.Gen.bit
  split <;> decide

def allows {N : ℕ} (skip : Bool) (S : Finset (Fin N)) (i : Fin N) := skip=true ∨ i∈S

instance {N : ℕ} {skip : Bool} {S : Finset (Fin N)} (i : Fin N) :
    Decidable (allows skip S i) :=
  inferInstanceAs (Decidable (skip=true ∨ i∈S))

end BSV2.RAM
