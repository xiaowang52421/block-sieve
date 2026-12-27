import BSV2.LunaSectionPolyReadBase
import BSV2.LunaSectionPolyReadIndex

/-! Reconstruct the circuit from the materialized words. -/
namespace BSV2.Appendix.Product.Tape
variable {b : ℕ}

def readTap (m : ℕ → ℕ) (w i o j : ℕ) : Tap (ZMod b) :=
  ⟨(m (2 + (((i*w+o)*6+j)*2+0)) : ZMod b), m (2 + (((i*w+o)*6+j)*2+1))⟩

def readPair (m : ℕ → ℕ) (w d o j : ℕ) : ℕ × ℕ :=
  (m (2+(3*d*w*6)*2+((o*2^32+j)*2+0)), m (2+(3*d*w*6)*2+((o*2^32+j)*2+1)))

def reconstructedPlan (m : ℕ → ℕ) : Plan (ZMod b) where
  width := m 0
  depth := m 1
  front := fun i o j => readTap m (m 0) i o j
  pairs := readPair m (m 0) (m 1)
  back := fun i o j => readTap m (m 0) (2*(m 1)+i) o j

namespace Plan
variable {R : Type} {P : Plan R}
theorem layer_front {i : ℕ} (hi : i < P.depth) : P.layer i = P.front i := by
  simp only [layer, show i < 2*P.depth by omega, ↓reduceIte, Nat.mod_eq_of_lt hi]

theorem layer_back (i : ℕ) : P.layer (2*P.depth+i) = P.back i := by
  simp only [layer, show ¬2*P.depth+i < 2*P.depth by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

end Plan

namespace Plan
variable {P : Plan (ZMod b)} {m : ℕ → ℕ}
  (hm : ∀ i < P.length, m i = P.datum i)
include hm

theorem read_width : m 0 = P.width := by
  have h := hm 0 (show 0<P.length by unfold length; omega)
  simpa only [datum, ↓reduceIte] using h

theorem read_depth : m 1 = P.depth := by
  have h := hm 1 (show 1<P.length by unfold length; omega)
  simpa only [datum, Nat.one_ne_zero, ↓reduceIte] using h

theorem readTap_eq [NeZero b] {i o j : ℕ} (hi : i < 3*P.depth) (ho : o < P.width) (hj : j < 6) :
    readTap m P.width i o j = P.layer i o j := by
  have h0 : m (P.layerAddr i o j 0) = (P.layer i o j).coeff.val := by
    exact (hm _ (P.layerAddr_lt hi ho hj (by decide))).trans
      (by simpa only [↓reduceIte] using P.datum_layer hi ho hj (by decide : 0<2))
  have h1 : m (P.layerAddr i o j 1) = (P.layer i o j).src := by
    exact (hm _ (P.layerAddr_lt hi ho hj (by decide))).trans
      (by simpa only [Nat.one_ne_zero, ↓reduceIte] using P.datum_layer hi ho hj (by decide : 1<2))
  change (⟨(m (P.layerAddr i o j 0) : ZMod b), m (P.layerAddr i o j 1)⟩ : Tap (ZMod b)) = _
  rw [h0, h1, ZMod.natCast_zmod_val]

theorem readPair_eq {o j : ℕ} (ho : o < P.width) (hj : j < 2^32) :
    readPair m P.width P.depth o j = P.pairs o j := by
  have h0 : m (P.pairAddr o j 0) = (P.pairs o j).1 := by
    exact (hm _ (P.pairAddr_lt ho hj (by decide))).trans
      (by simpa only [↓reduceIte] using P.datum_pair hj (by decide : 0<2))
  have h1 : m (P.pairAddr o j 1) = (P.pairs o j).2 := by
    exact (hm _ (P.pairAddr_lt ho hj (by decide))).trans
      (by simpa only [Nat.one_ne_zero, ↓reduceIte] using P.datum_pair hj (by decide : 1<2))
  change (m (P.pairAddr o j 0), m (P.pairAddr o j 1)) = _
  rw [h0, h1]

theorem reconstructed_eval [NeZero b] (x y : ℕ → ZMod b) :
    ∀ o < P.width, (reconstructedPlan m).eval x y o = P.eval x y o := by
  have hw := read_width hm
  have hd := read_depth hm
  have he : ∀ o < P.width, P.eval x y o = (reconstructedPlan m).eval x y o := by
    apply eval_agree
    · exact hw.symm
    · exact hd.symm
    · intro i hi o ho j hj
      change P.front i o j = readTap m (m 0) i o j
      rw [hw, P.readTap_eq hm (by omega : i < 3*P.depth) ho hj, P.layer_front hi]
    · intro i hi o ho j hj
      change P.back i o j = readTap m (m 0) (2*(m 1)+i) o j
      rw [hw, hd, P.readTap_eq hm (by omega : 2*P.depth+i < 3*P.depth) ho hj,
        P.layer_back]
    · intro o ho j hj
      change P.pairs o j = readPair m (m 0) (m 1) o j
      rw [hw, hd, P.readPair_eq hm ho hj]
  exact fun o ho => (he o ho).symm

end Plan
end BSV2.Appendix.Product.Tape