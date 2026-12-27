import BSV2.BundleLaunch

/-! Turn the local instruction count into the traversal charge which
has already been summed over the two boundary intervals. -/
namespace BSV2.RAM.Packets
open Finset BSV2.Bundle
open BSV2.Bundle renaming cap → packetCap
variable {n b v W : ℕ}

def nodes (n v : ℕ) := Boundary.traversalAt n.sqrt v (packetCap n)

theorem nodes_sum (l : Large n b) (hv : 0<v) :
    (∑ i ∈ range (rootCount n v), visits n v (cutRank n v) (root n v i)) = nodes n v :=
  (root_sum n hv (visits n v (cutRank n v))).trans (root_tasks l v hv)

theorem nodes_ge (l : Large n b) (hv : 0<v) : rootCount n v ≤ nodes n v := by
  rw [← nodes_sum l hv]
  refine (card_range _).symm.le.trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun _ _ => visits_pos ..

theorem iteration_le (n v i : ℕ) :
    iteration n v i+3 ≤ 200000*ell n^2*visits n v (cutRank n v) (root n v i) := by
  let k := visits n v (cutRank n v) (root n v i)
  have hp : 1 ≤ k := visits_pos ..
  have he : 1 ≤ ell n := Nat.succ_pos _
  have h₁ : 99+3*pickTime n+rootTime n 0+2*(visitTime n 51+7) ≤ 200000*ell n^2 := by
    unfold pickTime decodeTime rootTime travelTime burstTime visitTime expandTime childTime
    nlinarith
  calc
    _ = (99+3*pickTime n+rootTime n 0)+2*(visitTime n 51+7)*k := by
      unfold iteration rootTime travelTime burstTime k; ring
    _ ≤ (99+3*pickTime n+rootTime n 0+2*(visitTime n 51+7))*k := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hp) _
    _ ≤ _ := Nat.mul_le_mul_right _ h₁

theorem batch_le (l : Large n b) (hv : 0<v) :
    batchTime n v ≤ 3+200000*ell n^2*nodes n v := by
  rw [batchTime,← nodes_sum l hv,mul_sum]
  exact Nat.add_le_add_left (sum_le_sum (fun i _ => iteration_le n v i)) _

def ordinaryFactor := 800000+6*Short.factor 30

theorem ordinary_le (l : Large n b) (hv : 0<v) :
    ordinaryTime n v ≤ ordinaryFactor*ell n^2*nodes n v := by
  have hp : 0<rootCount n v := Boundary.tau_pos (front_cut n hv).right
  have hr := nodes_ge l hv
  have hn : 0<nodes n v := hp.trans_le hr
  have hK : rows n v ≤ 2*nodes n v := (padded_le hp).trans (Nat.mul_le_mul_left _ hr)
  have he := h_eq n
  have hl : 1 ≤ ell n := Nat.succ_pos _
  have hX : setupTime n + singleTime n + 250 ≤ 150000*ell n^2 := by
    unfold setupTime chooseTime singleTime pickTime decodeTime
    nlinarith
  have hY := hX.trans (Nat.le_mul_of_pos_right _ hn)
  have hZ : rows n v ≤ 2*ell n^2*nodes n v := hK.trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))
  have hD : Short.duration 30 (h n) (rows n v) ≤ 6*Short.factor 30*ell n^2*nodes n v := by
    calc
      _ ≤ Short.factor 30*(3*ell n^2)*(2*nodes n v) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by nlinarith)) hK
      _ = _ := by ring
  have hc := batch_le l hv
  unfold ordinaryTime coreTime inputTime loadTime ordinaryFactor
  linarith only [hY,hZ,hD,hc,Nat.zero_le (ell n^2*nodes n v)]

theorem ordinary_sum (l : Large n b) (hw : n.sqrt ≤ W) :
    (∑ v ∈ Boundary.regular n n.sqrt W (H n) (ell n), ordinaryTime n v) ≤
      ordinaryFactor*402703310*W*ell n^9 := by
  have he := Boundary.cap_domain (H:=H n) (ell:=ell n) rfl (by have := l.size; omega)
  have ht := Boundary.traversal_le rfl rfl rfl hw he
  calc
    _ ≤ ordinaryFactor*ell n^2*Boundary.traversal n n.sqrt W (H n) (ell n) := by
      rw [Boundary.traversal,mul_sum]
      exact sum_le_sum fun _ hi => ordinary_le l (Boundary.v_pos (Boundary.mem_regular.mp hi).1)
    _ ≤ ordinaryFactor*ell n^2*(402703310*W*ell n^7) := Nat.mul_le_mul_left _ ht
    _ = _ := by ring

end BSV2.RAM.Packets
