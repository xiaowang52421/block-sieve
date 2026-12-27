import BSV2.AppendixProductProbe

/-! Radix and degree instructions, including both branches of the
cutoff. No root table or recursive timetable is supplied. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost

def small (i : ℕ) := op .lt (reg i) (lit (2^32))
def descendSize (l : ℕ) := branch (small 0) (reg 0) (degreeE l (baseE l))
def descendRows (l : ℕ) := branch (small 0) (reg 1) (op .mul (reg 1) (baseE l))

theorem exponent_ok (m s : Mem) (hl : l=2 ∨ l=3) (hu : 32<bits u)
    (hb : 144*u+144≤B) :
    Runs m (push s u) B (36*(bits u)^2) (radixExp l u) (exponent l) := by
  have h₀ : 0<u := by have := large_input hu;omega
  have h₁ := radixExp_le_bits hl hu
  have h₂ := bits_le h₀
  have hv := slot_ok m 0 (s:=push s u) (x:=u) rfl (show u≤B by omega)
  have h := seek_ok hv (h₁.trans h₂) (by omega) (fun i hi => probe_ok m s hl hu hb hi)
  exact h.mono (by nlinarith only [hu,h₁,Nat.zero_le (radixExp l u)])

theorem baseE_ok (m s : Mem) (hl : l=2 ∨ l=3) (hu : 32<bits u)
    (hb : 144*u+144≤B) :
    Runs m (push s u) B (48*(bits u)^2) (radix l u) (baseE l) := by
  have h₀ := radix_lt hl hu
  have h₁ := radixExp_le_bits hl hu
  have h₂ := power_ok (exponent_ok m s hl hu hb) (show 0<l by omega)
    (by omega) (show radix l u≤B by omega)
  exact h₂.mono (by nlinarith only [hu,h₁])

theorem degreeE_ok (hl : l=2 ∨ l=3) (h₀ : l≤B)
    (he : Runs m s B t (radix l u) e) :
    Runs m s B (t+4) (degree l u) (degreeE l e) :=
  (mul_ok (lit_ok _ _ (show l-1≤B by omega)) (div_ok he (lit_ok _ _ h₀) (by omega))
    ((degree_le hl u).trans (result_le he))).mono (by omega)

theorem small_ok (he : s i=u) (m : Mem) (hu : 0<u) (ht : 2^32≤B) (hb : u≤B) :
    Runs m s B 3 (if bits u≤32 then 1 else 0) (small i) := by
  have h := lt_ok (slot_ok m i he hb) (lit_ok m s ht) (by omega)
  simp only [small_iff hu] at h
  exact h

theorem descendSize_ok (m s : Mem) (hl : l=2 ∨ l=3) (hU : 0<U)
    (ht : 2^32≤B) (hb : 144*U+144≤B) (i : ℕ) :
    Runs m (push s (size l U i)) B (56*(bits U)^2) (size l U (i+1)) (descendSize l) := by
  obtain ⟨hu,hi⟩ := size_bound hl hU i
  have he := small_ok (u:=size l U i) (s:=push s (size l U i)) (i:=0) rfl m hu ht (by omega)
  have hv : 1≤(bits U)^2 := Nat.one_le_pow _ _ (bits_pos U)
  by_cases ha : bits (size l U i)≤32
  · rw [ite_eq_left ha] at he
    rw [size_small ha]
    exact (yes_ok he one_ne_zero (slot_ok m 0 (x:=size l U i) rfl (by omega)) _).mono (by omega)
  rw [ite_eq_right ha] at he
  rw [size_large (lt_of_not_ge ha)]
  have hm := Nat.pow_le_pow_left (bits_mono hi) 2
  have h₁ := baseE_ok (B:=B) m s hl (lt_of_not_ge ha) (by omega)
  exact (no_ok he _ (degreeE_ok hl (by omega) h₁)).mono (by omega)


end BSV2.Appendix.Product.Machine
