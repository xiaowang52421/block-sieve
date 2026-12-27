import BSV2.LunaRateRadixArea
import BSV2.RAMRules

/-! Publish the count of a stored Fourier page without copying its gates. -/
namespace BSV2.Appendix.Gen.Emit.Radix
open BSV2.Appendix.Gen RAM RAM.Expr
noncomputable section

structure Listing {K I : Type} {q p : ℕ} (r : K ≃ Fin q) (e : I ≃ Fin p)
    (P : DAG K I I) (w : Mem) : Prop where
  count : w 0 = P.count
  gates : ∀ i : Fin P.count, ∀ j < 4,
    w (4*i.val+j+1) = field r e (P.gate i) j
  outputs : ∀ o, w (4*P.count+(e o).val+1) = Tape.offset e (P.output o)

theorem Listing.ofStored {K I : Type} {q p S : ℕ} {r : K ≃ Fin q} {e : I ≃ Fin p}
    {P : DAG K I I} {m : Mem} (h : Stored r e e P m 1 S) :
    Listing r e P (write m 0 (m (1+S))) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [write, ↓reduceIte] using h.count
  · intro i j hj
    have hg := h.gate i j hj
    simpa only [write, show 4*i.val+j+1 ≠ 0 by omega, ↓reduceIte,
      show 1+4*i.val+j = 4*i.val+j+1 by omega] using hg
  · intro o
    have ho := h.output o
    simpa only [write, show 4*P.count+(e o).val+1 ≠ 0 by omega, ↓reduceIte,
      show 1+4*P.count+(e o).val = 4*P.count+(e o).val+1 by omega] using ho

private def powerE (l : ℕ) (e : Expr) :=
  Expr.fold e (lit 1) (op .mul (reg 0) (lit l))

private theorem powerE_ok {m s : Mem} {B t k l : ℕ} {e : Expr}
    (he : Expr.Runs m s B t k e) (hl : 0 < l) (hlB : l ≤ B) (hp : l^k ≤ B) :
    Expr.Runs m s B (t+3+6*k) (l^k) (powerE l e) := by
  have h₁ := Expr.lit_ok m s (show 1 ≤ B by omega)
  have h₂ (j : ℕ) (hj : j < k) :
      Expr.Runs m (push (push s j) (l^j)) B 3 (l^(j+1)) (op .mul (reg 0) (lit l)) := by
    have h₃ := (Nat.pow_le_pow_right hl hj.le).trans hp
    have h₄ := (Nat.pow_le_pow_right hl hj).trans hp
    rw [pow_succ] at h₄ ⊢
    exact Expr.op_ok .mul (Expr.reg_ok m 0 h₃) (Expr.lit_ok _ _ hlB) h₄
  exact (Expr.fold_ok he h₁ (Expr.result_le he) (fun j => l^j) (pow_zero l) h₂).mono (by omega)

private def location (v : ℕ) := op .add (lit 1)
  (op .add (op .mul (lit 4) (op .mul (op .mul (lit v) (reg 0))
    (op .add (reg 1) (lit 1)))) (reg 0))

private theorem location_ok {m s : Mem} {B k p v : ℕ} (h₀ : s 0 = p) (h₁ : s 1 = k)
    (hk : k+1 ≤ B) (hp : p ≤ B) (hv : v ≤ B) (h4 : 4 ≤ B)
    (hb : 1+(4*(v*p*(k+1))+p) ≤ B) :
    Expr.Runs m s B 13 (1+(4*(v*p*(k+1))+p)) (location v) := by
  have h₀' : Expr.Runs m s B 1 p (reg 0) := by
    simpa only [h₀] using Expr.reg_ok m 0 (show s 0 ≤ B by omega)
  have h₁' : Expr.Runs m s B 1 k (reg 1) := by
    simpa only [h₁] using Expr.reg_ok m 1 (show s 1 ≤ B by omega)
  have hm : v*p*(k+1) ≤ B := by omega
  have hvp : v*p ≤ B := (Nat.le_mul_of_pos_right _ (by omega : 0 < k+1)).trans hm
  have h := Expr.op_ok .mul (Expr.lit_ok m s hv) h₀' hvp
  have h' := Expr.op_ok .add h₁' (Expr.lit_ok m s (show 1 ≤ B by omega))
    (show k+1 ≤ B by omega)
  have h'' := Expr.op_ok .mul h h' hm
  have h''' := Expr.op_ok .mul (Expr.lit_ok m s h4) h'' (show 4*(v*p*(k+1)) ≤ B by omega)
  have h'''' := Expr.op_ok .add h''' h₀' (show 4*(v*p*(k+1))+p ≤ B by omega)
  exact Expr.op_ok .add (Expr.lit_ok m s (show 1 ≤ B by omega)) h'''' hb

def publish (l v : ℕ) : Cmd :=
  .save (powerE l (reg 0)) (.store (lit 0) (.load (location v)))

private theorem publish_run {m : Mem} {B k l v : ℕ} (hl : 0 < l) (hlB : l ≤ B)
    (hv : v ≤ B) (hk : k+1 ≤ B) (h4 : 4 ≤ B) (hb : 1+area l v k ≤ B)
    (hcount : m (1+area l v k) ≤ B) :
    Cmd.Runs m (push 0 k) B (21+6*k) (write m 0 (m (1+area l v k))) (publish l v) := by
  have hp : l^k ≤ B := by unfold area at hb; omega
  have hpow := powerE_ok (Expr.reg_ok m 0 (s:=push 0 k) (show k ≤ B by omega)) hl hlB hp
  have hloc := location_ok (m:=m) (s:=push (push 0 k) (l^k)) rfl rfl hk hp hv h4 hb
  have hs := Cmd.store_ok (Expr.lit_ok m (push (push 0 k) (l^k)) (Nat.zero_le B))
    (Expr.load_ok hloc hcount)
  exact (Cmd.save_ok hpow hs).mono (by dsimp only [push]; omega)

theorem publish_ok (l v : ℕ) (hl : 0 < l) :
    ∃ c : ℕ, ∀ {K I : Type} {q k : ℕ} (r : K ≃ Fin q) (e : I ≃ Fin (l^k))
      (P : DAG K I I) {m : Mem}, Stored r e e P m 1 (area l v k) →
      ∃ w, Cmd.Runs m (push 0 k) (((k+2)*l^k)^c) ((k+2)^c) w (publish l v) ∧
        Listing r e P w := by
  refine ⟨l+v+10,?_⟩
  intro K I q k r e P m h
  let Q := (k+2)*l^k
  have hk : k+2 ≤ Q := Nat.le_mul_of_pos_right _ (pow_pos hl _)
  have hQ : 2 ≤ Q := by omega
  have hQp : 0 < Q := by omega
  have hp : l^k ≤ Q := Nat.le_mul_of_pos_left _ (by omega : 0 < k+2)
  have hv : v ≤ Q^v := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hQ _)
  have hterm : v*l^k*(k+1) ≤ Q^(v+2) := by
    calc
      _ ≤ Q^v*Q*Q := Nat.mul_le_mul (Nat.mul_le_mul hv hp) (by omega)
      _ = _ := by rw [pow_add]; ring
  have hsmall : l^k ≤ Q^(v+2) :=
    hp.trans (Nat.le_self_pow (by omega : v+2 ≠ 0) _)
  have hone : 1 ≤ Q^(v+2) := Nat.one_le_pow _ _ hQp
  have harea : 1+area l v k ≤ Q^(v+5) := by
    calc
      _ ≤ 6*Q^(v+2) := by unfold area; omega
      _ ≤ Q^3*Q^(v+2) := Nat.mul_le_mul_right _
        ((by decide : 6 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left hQ _))
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hB : 1+area l v k ≤ Q^(l+v+10) :=
    harea.trans (Nat.pow_le_pow_right hQp (by omega))
  have hlB : l ≤ Q^(l+v+10) :=
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hQ l)).trans
      (Nat.pow_le_pow_right hQp (by omega))
  have hvB : v ≤ Q^(l+v+10) := hv.trans (Nat.pow_le_pow_right hQp (by omega))
  have hkB : k+1 ≤ Q^(l+v+10) :=
    (by omega : k+1 ≤ Q).trans (Nat.le_self_pow (by omega : l+v+10 ≠ 0) _)
  have h4 : 4 ≤ Q^(l+v+10) :=
    ((by decide : 4 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left hQ _)).trans
      (Nat.pow_le_pow_right hQp (by omega))
  have ht : 21+6*k ≤ (k+2)^(l+v+10) := by
    calc
      _ ≤ (k+2)*2^4 := by norm_num; omega
      _ ≤ (k+2)*(k+2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (k+2)^5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hc : m (1+area l v k) ≤ Q^(l+v+10) := by
    rw [h.count]
    have := h.fit
    omega
  refine ⟨_, (publish_run hl hlB hvB hkB h4 hB hc).mono ht, Listing.ofStored h⟩

end
end BSV2.Appendix.Gen.Emit.Radix
