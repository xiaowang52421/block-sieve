import BSV2.RadixRecover
import BSV2.RAMTrim

/-! Coupling the short product program to exact integer coefficients.
The ZMod computation in the middle cannot wrap around. -/
namespace BSV2.RAM.Short
open BSV2.Dyadic DFT Radix Finset
variable {ι : Type*} {X K R W A D P B : ℕ} {J : Job}
variable {f g : ℕ → ℕ} {s : Finset ι} {x y e : ι → ℕ} {m : Mem}

theorem reduce_raw (K X : ℕ) (f g : ℕ → ℕ) (q : ℕ) :
    product K (fun i => (f i : Ring X)) (fun i => (g i : Ring X)) q =
      (raw K f g q : Ring X) := by
  simp only [product,raw,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero]

theorem natural (v : Mem) (h : Valid J D P B)
    (hf : ∀ i < J.K, f i < modulus J.X) (hg : ∀ i < J.K, g i < modulus J.X)
    (hu : ∀ i < J.T, raw J.K f g i < modulus J.X)
    (a : ArrayAt m J.a J.K f) (b : ArrayAt m J.b J.K g) :
    ∃ w, Cmd.Runs m (J.regs v) B (duration D J.h J.K) w (program D) ∧
      Keeps J.u (P-J.u) m w ∧ ArrayAt w J.u J.T (raw J.K f g) := by
  have F : ArrayAt m J.a J.K (values (X:=J.X) (fun i => (f i : Ring J.X))) := by
    intro i hi
    rw [values,ZMod.val_natCast,Nat.mod_eq_of_lt (hf _ hi),a i hi]
  have G : ArrayAt m J.b J.K (values (X:=J.X) (fun i => (g i : Ring J.X))) := by
    intro i hi
    rw [values,ZMod.val_natCast,Nat.mod_eq_of_lt (hg _ hi),b i hi]
  obtain ⟨w,hw,hk,hs⟩ := program_ok D v m h _ _ F G
  refine ⟨w,hw,hk,fun i hi => ?_⟩
  rw [hs _ hi,values,reduce_raw,ZMod.val_natCast,Nat.mod_eq_of_lt (hu _ hi)]

theorem exact_rows (v : Mem) (h : Valid J D P B) (hW : 0<W) (hl : Light R A s x y)
    (he : ∀ i ∈ s, e i < J.K*W) (hr : R^(2*W) ≤ modulus J.X)
    (a : ArrayAt m J.a J.K (chunk R W s x e)) (b : ArrayAt m J.b J.K (chunk R W s y e)) :
    ∃ w, Cmd.Runs m (J.regs v) B (duration D J.h J.K) w (program D) ∧
      Keeps J.u (P-J.u) m w ∧ ArrayAt w J.u J.T (exactRow R W s x y e) := by
  have ht := hl.room
  have hw := (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hl.base)
    (show W ≤ 2*W by omega)).trans hr
  have h₁ := hl.first
  have h₂ := hl.second
  have hx := fun i => (chunk_lt hW (h₁.trans_le (by omega : A ≤ R)) e i).trans_le hw
  have hy := fun i => (chunk_lt hW (h₂.trans_le (by omega : A ≤ R)) e i).trans_le hw
  have eq := funext fun q => raw_eq hW he R q x y
  rw [← eq]
  exact natural v h (fun i _ => hx i) (fun i _ => hy i)
    (fun i _ => by rw [eq]; exact (hl.raw_lt hW e i).trans_le hr) a b

end BSV2.RAM.Short
