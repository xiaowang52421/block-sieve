import BSV2.AppendixCubeLaw

/-!
All component constants are fixed before n. They can either remain as
the outer multiplier or be absorbed by ell² for direct use in the
existing exponent bookkeeping, uniformly over every component.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM RAM.Tape RAM.Planes Tensor
variable {b k L B a d t n S i j N : ℕ} {m s w : Mem}
  {x : BoolGrid k → V b L}
variable {P : Plan b} {M r : ℕ}
variable {F : Fin M → Job b}
open Cost SparseCount Filter Finset
variable {A : Machines b} {D : Suite A}

def oneConstant (q : Part b) :=
  max (classicConstant (Part.modulus q)) (531+perGate (Part.modulus q))

def fixedConstant (b : ℕ) := (univ : Finset (Part b)).sup oneConstant

theorem uniform_constants (q : Part b) (v : ℕ) (hv : 1 ≤ v) :
    classicConstant (Part.modulus q) ≤ fixedConstant b ∧
      fastConstant (Part.modulus q) v ≤ fixedConstant b*v := by
  have hc : oneConstant q ≤ fixedConstant b := le_sup (f:=oneConstant) (mem_univ _)
  refine ⟨(le_max_left ..).trans hc,?_⟩
  apply le_trans _ (Nat.mul_le_mul_right v ((le_max_right ..).trans hc))
  unfold fastConstant
  nlinarith only [hv]

theorem standard_uniform (q : Part b) (t K : ℕ) :
    Paid (standard (Part.modulus q) t K) (fixedConstant b) 1 :=
  (standard_paid ..).mono (uniform_constants q 1 le_rfl).1

theorem Cache.uniform (h : Cache D n S t m) (q : Part b) (hv : 1 ≤ ell n) :
    Paid (optimized D q n S t) (fixedConstant b*ell n) (stageRate (stage D.registry.spent n)) :=
  (h.paid q).mono (uniform_constants q _ hv).2

theorem eventual_compatibility (b : ℕ) : ∀ᶠ n in atTop,
    (∀ q : Part b, ∀ t K, Paid (standard (Part.modulus q) t K) (ell n^2) 1) ∧
    ∀ {A : Machines b} (D : Suite A) {S t m}, Cache D n S t m →
      ∀ q : Part b, Paid (optimized D q n S t) (ell n^2)
        (stageRate (stage D.registry.spent n)) := by
  filter_upwards [ell_to_top.eventually (eventually_ge_atTop (fixedConstant b+1))] with n hn
  have h₁ : 1 ≤ ell n := by omega
  have h₂ : fixedConstant b*ell n ≤ ell n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨fun q t K => (standard_uniform q t K).mono
      ((Nat.le_mul_of_pos_right _ h₁).trans h₂),
    fun {_} _ {_ _ _} h q => (h.uniform q h₁).mono h₂⟩

theorem installed_compatibility (b : ℕ) : ∀ᶠ n in atTop,
    ShearAt b n 2 1 ∧
    ∀ {A : Machines b} (D : Suite A) {S t m}, Cache D n S t m →
      ShearAt b n 2 (stageRate (stage D.registry.spent n)) := by
  filter_upwards [eventual_compatibility b] with n hn
  exact ⟨fun q => (hn.1 q 0 0).kernels le_rfl,fun {_} D {_ _ _} h q => (hn.2 D h q).kernels le_rfl⟩

end BSV2.Appendix.Gen.Emit.Bank
