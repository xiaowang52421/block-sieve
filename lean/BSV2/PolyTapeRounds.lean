import BSV2.PolyTapePlan
import BSV2.LunaScalePolyStage
import BSV2.LunaSectionPolyProject
import BSV2.LunaEdgesPolyEndsLeave
import BSV2.LunaRatePolyWidth

/-! A level takes one packing or reduction layer, followed by the radix butterfly passes. An inverse level ends with collapse and scaling. Unused slots are identity layers. -/
namespace BSV2.Appendix.Product.Tape
open Finset ShortCost
variable {R : Type} [CommRing R] {U W q u l n c A k w i d : ℕ}
  {x y : ℕ → R} {X Y : Grid R}

def passes (n c l e : ℕ) (first last : Layer R) (i : ℕ) : Layer R :=
  if i=0 then first else if i≤e then butterfly n c l (n/l^i)
    else if i=e+1 then last else copy

def downRound (l u : ℕ) : ℕ → Layer R :=
  if 32 < bits u then
    passes (radix l u) (degree l u) l (radixExp l u)
      (enterLayer u (halfWidth l u) (radix l u) (degree l u)) copy
  else fun _ => copy

def upRound (l u : ℕ) (z : R) : ℕ → Layer R :=
  if 32 < bits u then
    passes (radix l u) (degree l u) l (radixExp l u)
      (projectLayer (radix l u) (degree l u))
      (leaveLayer u (halfWidth l u) (radix l u) (degree l u) (z^radixExp l u))
  else fun _ => copy

theorem passes_wave {e : ℕ} {first last : Layer R}
    (hl : l=2 ∨ l=3) (hn : n=l^e) (hi : i ≤ e) (hx : Holds W (q*n) c (act W first x) X) :
    Holds W (q*n) c (run W (passes n c l e first last) x (i+1)) (waves n c l X i) := by
  induction i with
  | zero =>
    simpa only [run,passes,↓reduceIte,waves] using hx
  | succ i ih =>
    have hn' : n = n/l^(i+1)*(l^i*l) := by
      rw [← pow_succ]
      exact (Nat.div_mul_cancel (hn.symm ▸ pow_dvd_pow l hi : l^(i+1) ∣ n)).symm
    rw [run, waves, show passes n c l e first last (i+1)=
      butterfly n c l (n/l^(i+1)) by rw [passes,ite_eq_right (by omega),ite_eq_left hi]]
    exact butterfly_ok hl hn' (hn.symm ▸ Nat.pow_pos (by omega)) (ih (by omega))

theorem passes_ok {e D v d : ℕ} {first last : Layer R} {Y : Grid R}
    (hl : l=2 ∨ l=3) (hn : n=l^e) (he : e+2 ≤ D)
    (hx : Holds W (q*n) c (act W first x) X)
    (hy : ∀ y, Holds W (q*n) c y (waves n c l X e) → Holds W v d (act W last y) Y) :
    Holds W v d (run W (passes n c l e first last) x D) Y := by
  have hw := passes_wave (last:=last) hl hn le_rfl hx
  have h₀ : Holds W v d (run W (passes n c l e first last) x (e+2)) Y := by
    rw [run,show passes n c l e first last (e+1) = last by
      rw [passes,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]]
    exact hy _ hw
  exact h₀.idle he fun i hi _ => by
    rw [passes,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem copies (hx : Holds W q u x X) (D : ℕ) :
    Holds W q u (run W (fun _ => copy) x D) X := by
  apply Holds.idle (m:=0) _ (Nat.zero_le _) (fun _ _ _ => rfl)
  exact hx

end BSV2.Appendix.Product.Tape
