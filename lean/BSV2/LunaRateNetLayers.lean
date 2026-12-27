import BSV2.LunaRateNetRows
import BSV2.LunaRatePolyCostLinear

namespace BSV2.Appendix.Product.Tape

open Finset
variable {R : Type} [CommRing R]

/-- The six taps of one layer, with out-of-range inputs routed to zero. -/
def layerNet (W : ℕ) (L : Layer R) : Net R (Fin W) (Fin W) :=
  Net.dotRows W 6 (fun o j => (L o.val j).coeff) (fun o j =>
    if h : (L o.val j).src < W then some ⟨(L o.val j).src,h⟩ else none)

theorem run_layerNet (W : ℕ) (L : Layer R) (x : Fin W → R) (o : Fin W) :
    (layerNet W L).run x o = act W L (clip x) o.val := by
  rw [layerNet, Net.run_dotRows]
  unfold act
  apply sum_congr rfl
  intro j _
  by_cases h : (L o.val j).src < W
  · simp only [h,dite_true,read_some,Tap.eval,ite_true,clip]
  · simp only [h,dite_false,read_zero,Tap.eval,ite_false,clip,mul_zero]

@[simp] theorem size_layerNet (W : ℕ) (L : Layer R) :
    (layerNet W L).size = W*6 := Net.size_dotRows ..

/-- Apply the first `n` layers in their supplied order. -/
def runNet (W : ℕ) (L : ℕ → Layer R) : ℕ → Net R (Fin W) (Fin W)
  | 0 => .finish some
  | n+1 => (runNet W L n).seq (layerNet W (L n))

theorem run_runNet (W : ℕ) (L : ℕ → Layer R) (n : ℕ) (x : Fin W → R) (o : Fin W) :
    (runNet W L n).run x o = run W L (clip x) n o.val := by
  induction n generalizing x o with
  | zero => simp only [runNet,Net.run,wires,read_some,run,clip,o.isLt,dite_true]
  | succ n ih =>
    rw [runNet,Net.run_seq,run_layerNet]
    change act W (L n) (clip ((runNet W L n).run x)) o.val =
      act W (L n) (run W L (clip x) n) o.val
    apply act_agree
    intro i hi
    simpa only [clip,hi,dite_true] using (ih x ⟨i,hi⟩)

theorem size_runNet (W : ℕ) (L : ℕ → Layer R) (n : ℕ) :
    (runNet W L n).size ≤ n*(W*6) := by
  induction n with
  | zero => simp only [runNet,Net.size,Nat.zero_mul,le_refl]
  | succ n ih =>
    rw [runNet,Net.size_seq,size_layerNet,Nat.succ_mul]
    exact Nat.add_le_add_right ih _

end BSV2.Appendix.Product.Tape

