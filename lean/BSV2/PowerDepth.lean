import BSV2.AtomicDFT

namespace BSV2.Sync
open Finset
variable {E : Type} [CommRing E] {l k n m : ℕ}

def peel (n l : ℕ) : Fin (n*l) ≃ Fin n × Fin l :=
  ((finCongr (Nat.mul_comm n l)).trans finProdFinEquiv.symm).trans (Equiv.prodComm _ _)

theorem peel_val (i : Fin (n*l)) :
    (peel n l i).1.val + n*(peel n l i).2.val = i.val :=
  Nat.mod_add_div i.val n

theorem peel_mod (hn : 0 < n) (i : Fin (n*l)) :
    (peel n l i).1 = remIndex hn i := rfl

def stage (z : E) (x : Fin n × Fin l → E) :=
  let a := along (Equiv.prodComm (Fin l) (Fin n)) (copies (dft n (z^l))) x
  let b := fun i : Fin n × Fin l => z^(i.1.val*i.2.val)*a i
  copies (dft l (z^n)) b

theorem stage_exact (hn : 0 < n) (z : E) (hz : z^(n*l) = 1)
    (x : Fin (n*l) → E) (i : Fin (n*l)) :
    stage z (x ∘ finProdFinEquiv) (peel n l i) = dft (n*l) z x i := by
  rw [dft_product hn z hz]
  unfold stage copies dft
  refine sum_congr rfl fun j _ => ?_
  let a := (peel n l i).1
  let b := (peel n l i).2
  have ht : (z^n)^(b.val*j.val) * z^(a.val*j.val) = z^(i.val*j.val) := by
    rw [← pow_mul, ← pow_add, ← Nat.mul_assoc, ← Nat.add_mul, Nat.add_comm, peel_val]
  rw [← mul_assoc,ht]
  rfl

theorem stage_depth (hE : Local E) (hl : l=2 ∨ l=3) {d : ℕ} {z : E}
    (h : Depth d (dft n (z^l))) :
    Depth (d+1+38) (stage (n:=n) (l:=l) z) := by
  have ha := (h.copies (X:=Fin l)).transport (Equiv.prodComm _ _)
  have hb := Depth.scale (fun i : Fin n × Fin l => z^(i.1.val*i.2.val))
  exact (ha.seq hb).seq (atomic hE hl (z^n)).copies

theorem power_depth (hE : Local E) (hl : l=2 ∨ l=3) (hn : n=l^k)
    (z : E) (hz : z^n=1) : Depth (40*k) (dft n z) := by
  induction k generalizing n z with
  | zero =>
    rw [pow_zero] at hn
    subst n
    exact (Depth.idle _).congr (fun x i => (dft_single _ _ _).symm)
  | succ k ih =>
    rw [pow_succ] at hn
    subst n
    let m := l^k
    have hm : 0 < m := Nat.pow_pos (by omega)
    have hh := ih (n:=m) rfl (z^l) (by rw [← pow_mul,Nat.mul_comm]; exact hz)
    have hs := (stage_depth hE hl hh).transport finProdFinEquiv
    have hp := Depth.perm (E:=E) ((peel m l).trans finProdFinEquiv)
    refine ((hs.seq hp).mono (by omega)).congr ?_
    intro x i
    simp only [Function.comp_apply,along,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact stage_exact hm _ hz _ _

theorem axis_depth (A : Phase E n) (hE : Local E) (hl : l=2 ∨ l=3) (hn : n=l^k) :
    Depth (40*k) A.forwardMatrix.mulVec ∧ Depth (40*k+1) A.backwardMatrix.mulVec := by
  have h : Depth (40*k) A.forwardMatrix.mulVec := power_depth hE hl hn _ A.periodic
  let flip : Equiv.Perm (Fin n) :=
    ⟨A.mirror,A.mirror,A.mirror_invol,A.mirror_invol⟩
  refine ⟨h,(h.seq (Depth.move flip (fun _ => A.inv))).congr ?_⟩
  intro x i
  change A.inv * A.forwardMatrix.mulVec x (A.mirror i) = _
  simp only [Matrix.mulVec,dotProduct,mul_sum,A.inverse_entry,mul_assoc]

end BSV2.Sync

