import BSV2.GenRadixStage

/-! Invariant after j stages. At the two endpoints it is exactly
the identity and the entire transform on the given Fin n, respectively. -/
namespace BSV2.RAM.Gen.Radix
open Sync
variable {m l n s k : ℕ} {T : Type} [CommRing T]

theorem first (z : T) : initialAxes (one_mul n) z = id := by
  funext a i
  obtain ⟨⟨b,j⟩,rfl⟩ := (zip (one_mul n)).surjective i
  rw [initialAxes_at,dft_single]
  rfl

theorem last (z : T) : initialAxes (mul_one n) z = dft n z := by
  have he (b : Fin 1) (j : Fin n) : zip (mul_one n) (b,j) = j := by
    apply Fin.ext
    rw [zip_val,Fin.val_eq_zero,zero_add,one_mul]
  funext a i
  exact (show initialAxes (mul_one n) z a i = _ from by
    simpa only [he,pow_one] using initialAxes_at (mul_one n) z a 0 i)

theorem power (h : n=l^k) (j : ℕ) (e : j≤k) : l^j*l^(k-j)=n := by
  rw [← pow_add,Nat.add_sub_of_le e,h]

def cut (h : n=l^k) (z : T) (j : ℕ) : Endo T (Fin n) :=
  if e : j≤k then initialAxes (power h j e) z else id

theorem cut_zero (h : n=l^k) (z : T) : cut h z 0 = id := by
  subst n
  rw [cut,dite_eq_left (Nat.zero_le _)]
  exact first z

theorem same {r t : ℕ} (z : T) {h : m*s=n} {v : r*t=n} (e : m=r) (g : s=t) :
    initialAxes h z=initialAxes v z := by
  subst r t
  rfl

theorem cut_all (h : n=l^k) (z : T) : cut h z k = dft n z := by
  subst n
  rw [cut,dite_eq_left le_rfl]
  exact (same z rfl (by simp)).trans (last (n:=l^k) z)

theorem factor (h : n=l^k) (j : Fin k) : l^j.val*l*l^(k-(j.val+1))=n := by
  rw [← pow_succ]
  exact power h _ j.isLt

theorem cut_next (h : n=l^k) (z : T) (hl : 0<l) (hz : z^n=1) (j : Fin k) :
    cut h z (j.val+1) = step (factor h j) z ∘ cut h z j.val := by
  rw [cut,dite_eq_left (show j.val+1 ≤ k from j.isLt),cut,dite_eq_left j.isLt.le]
  have e := advance (factor h j) (Nat.pow_pos hl) z hz
  have er : l*l^(k-(j.val+1))=l^(k-j.val) := by
    rw [← pow_succ',show k-(j.val+1)+1=k-j.val by omega]
  exact (same z (pow_succ ..) rfl).trans (e.trans
    (congrArg (fun f => step (factor h j) z ∘ f) (same z rfl er)))

end BSV2.RAM.Gen.Radix
