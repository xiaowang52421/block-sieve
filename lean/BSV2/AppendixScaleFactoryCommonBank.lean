import BSV2.AppendixScaleFactoryJoint

/-! One command, word length and physical cache for the entire CRT
decomposition. The compiler and the word exponent precede all inputs. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
variable {b G F N U n k X a R L p r m S d t : ℕ}

namespace Provider
variable {A : Gen.Machines b} (D : Gen.Suite A) (M : ∀ i, Bank.Component A i)

def commonPower (c : ℕ) :=
  max (Bank.wordPower M (c+2+2))
    ((univ : Finset (Part b)).sup (fun i => (adaptive D M i).power c))

theorem commonPower_le (i : Part b) (c : ℕ) :
    (adaptive D M i).power c≤commonPower D M c :=
  (le_sup (f:=fun i => (adaptive D M i).power c) (mem_univ i)).trans (le_max_right ..)

theorem shared (c r : ℕ) :
    ∀ᶠ m in atTop, ∀ S, Resolution m S → ∀ p, commonPower D M c≤p →
      Bank.total D M m S*H m^r≤S ∧ Bank.length b m S*H m^r≤S ∧
      (∀ t, t≤(m+2)^c → ∀ u s : Mem, ∃ v,
        Cmd.Runs u (Bank.params s t (ell m) S) (2^RAM.wordBits m (p+2)-1)
          (Bank.total D M m S) v (Bank.install D M) ∧
        Keeps t (Bank.length b m S) u v ∧ Bank.Cache D m S t v) ∧
      ∀ i : Part b, ∀ u e L, Smooth m L → ∀ Z : Supply.Design u e m L S,
      ∀ G ≤ 2*H m, ∀ F ≤ Z.layout.N,
        (adaptive D M i).Calibrated m S c p r 4 G F Z.layout.N Z.layout.e (axisTicks m) := by
  filter_upwards [Bank.installed D M c r,
    eventually_all.mpr (fun i => (adaptive_valid D M i).for_design c r)] with m h hb
  intro S hs p hp
  obtain ⟨ht,hl,hr⟩ := h S hs
  refine ⟨ht,hl,?_,fun i => hb i S hs p ((commonPower_le D M i c).trans hp)⟩
  intro t ht u s
  have he : Bank.wordPower M (c+2+2)≤p := (le_max_left ..).trans hp
  have hw := Nat.pow_le_pow_right (show 0<m+2 by omega)
    (show Bank.wordPower M (c+2+2)≤p+2 by omega)
  exact hr t _ ht (Nat.le_sub_one_of_lt (hw.trans_lt
    (word_fits m (by omega : 0<p+2)))) u s

theorem providers :
    ∃ M : ∀ i, Bank.Component A i, ∀ i : Part b,
      (adaptive D M i).Valid ∧ (adaptive D M i).denominator=Cost.den D.registry.spent ∧
      (adaptive D M i).command=Bank.install D M ∧ (adaptive D M i).driver=Bank.rapid i := by
  obtain ⟨M⟩ := Bank.compilers A
  exact ⟨M,fun i => ⟨adaptive_valid D M i,rfl,rfl,rfl⟩⟩

end Provider

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

