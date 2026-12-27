import BSV2.Partition

/-! There are enough prime axes to group into a dyadic number of nonempty
blocks, each containing three to six distinct odd primes. -/
namespace BSV2.Supply.Design
open Axis Tensor Sync SparseCount
variable {p d n L S : ℕ} (D : Supply.Design p d n L S)

def moduliList := Supply.primes n p L S D.layout.e

theorem list_mem (x : ℕ) (hx : x ∈ D.moduliList) : x ∈ usable p L :=
  chosen_mem hx

theorem list_large (x : ℕ) (hx : x ∈ D.moduliList) : 5 ≤ x := by
  obtain ⟨hp,_,_,ha,hb,_⟩ := good (D.list_mem x hx)
  have ho := hp.eq_two_or_odd.resolve_left ha
  have := hp.two_le
  omega

def moduli : Moduli (Fin D.moduliList.length) D.layout.N where
  q := D.moduliList.get
  prime i := (good (D.list_mem _ (D.moduliList.get_mem i))).1
  large i := D.list_large _ (D.moduliList.get_mem i)
  different := List.nodup_iff_injective_get.mp (chosen_nodup ..)
  total := by rw [← List.prod_ofFn,List.ofFn_get]; exact D.selected.symm

theorem axis_le (i) : D.moduli.q i ≤ L+1 :=
  (good (D.list_mem _ (D.moduliList.get_mem i))).2.2.1

theorem length_le (hs : S ≤ n.sqrt) : D.moduliList.length ≤ H n := by
  have he := D.layout.rankPos
  have hp : 0 < padding n := by unfold padding; positivity
  have hN : D.layout.N ≤ n.sqrt :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp he)).trans (D.padOK.trans hs)
  have hg : 2^D.moduliList.length ≤ D.layout.N := by
    have h : (∏ _ : Fin D.moduliList.length, (2:ℕ)) ≤ ∏ i, D.moduli.q i :=
      Finset.prod_le_prod (fun i _ => (D.moduli.prime i).two_le)
    simpa only [D.moduli.total, Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hg.trans_lt (hN.trans_lt (Boundary.power_height (H:=H n) rfl)))).le

theorem length_ge (hl : Cost.Smooth n L) (hn : 2^(3*ell n^8) ≤ D.layout.N) :
    3 ≤ D.moduliList.length := by
  have he := D.moduliList.prod_le_pow_length (L+1)
    (fun x hx => (good (D.list_mem x hx)).2.2.1)
  change D.moduliList.prod ≤ _ at he
  have hs : D.layout.N ≤ (L+1)^D.moduliList.length := D.selected.le.trans he
  by_contra! h
  have h₁ := (hn.trans hs).trans ((Nat.pow_le_pow_left hl.2.2 _).trans
    (Nat.pow_le_pow_right (by positivity) (by omega : D.moduliList.length ≤ 2)))
  rw [← pow_mul] at h₁
  have h₂ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₁
  have h₃ := Cost.ell_power n (show 3 ≤ 8 by decide)
  have hp := Nat.pow_pos (n:=8) (Cost.ell_pos n)
  omega

theorem count_le (hs : S ≤ n.sqrt) (ht : 3 ≤ D.moduliList.length) :
    Axis.count D.moduliList.length ≤ 2*H n := by
  have h1 := D.length_le hs
  have h2 := (count_bounds ht).1
  omega

theorem small_axis (hl : Cost.Smooth n L) (hE : Local (AdjoinRoot D.poly))
    (i : Fin D.moduliList.length) :
    Space (1920*(ell n^3+1)+489) (16*D.moduli.q i)
      (D.moduli.axisPhase D.data.F i).forwardMatrix.mulVec := by
  let Q := D.moduli.q i
  have h0 : 5 ≤ Q := D.moduli.large _
  have ho : Q%2=1 := (D.moduli.prime i).eq_two_or_odd.resolve_left (by omega)
  let l := base p
  have hl' : l=2 ∨ l=3 := Cost.radix_choice p
  have hq : Q ≤ L+1 := D.axis_le i
  let k := Nat.clog l (2*Q)
  have hk1 : 2*Q ≤ l^k := Nat.le_pow_clog (by omega) _
  have hk2 : l^k < 6*Q := by
    have h := Nat.pow_pred_clog_lt_self l (by omega : 1 < 2*Q)
    have hp : 0 < k := Nat.clog_pos (by omega) (by omega)
    have hh := Nat.mul_lt_mul_of_pos_right h (show 0 < l by omega)
    rw [← pow_succ,← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos hp] at hh
    exact hh.trans_le (by have h3 : l ≤ 3 := by omega
                          nlinarith only [Nat.mul_le_mul_left (2*Q) h3])
  have hk3 : k ≤ ell n^3 + 1 := by
    apply (Nat.clog_le_iff_le_pow (by omega : 1 < l)).mpr
    apply le_trans _ (Nat.pow_le_pow_left (by omega : 2 ≤ l) _)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (hq.trans hl.2.2)
  have hd : l^k ∣ aux p L :=
    Nat.pow_dvd_pow _ (Nat.clog_mono_right _ (by omega))
  obtain ⟨A⟩ := D.roots _ (by omega : 0 < l^k) (dvd_mul_of_dvd_left hd _)
  exact (odd_axis (D.moduli.axisPhase D.data.F i) A hE ho hl' rfl hk1 hk2).mono (by omega) le_rfl

theorem synchronized (hl : Cost.Smooth n L) (hE : Local (AdjoinRoot D.poly))
    (ht : 3 ≤ D.moduliList.length) :
    let A := groupBy ht
    ∃ ps : List (Piece (A.Block D.moduli) (AdjoinRoot D.poly)),
      ps.length=372*(1920*(ell n^3+1)+489) ∧ ∀ x y : Fin D.layout.N,
      product (chain ps) (A.label D.moduli y) (A.label D.moduli x) = D.data.F.forwardMatrix y x :=
  (groupBy ht).joint D.moduli D.data.F (D.small_axis hl hE)

end BSV2.Supply.Design

