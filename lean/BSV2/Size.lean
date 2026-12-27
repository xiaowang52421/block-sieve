import BSV2.Supply

/-! Longest feasible prefix, occupied capacity, and the common extension. -/
namespace BSV2.Supply
open Finset Polynomial
variable {p d L n b S G e : ℕ}

def takeProduct (S : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | b, q::qs => if b*q ≤ S then q :: takeProduct S (b*q) qs else []

theorem prefix_sub (S b : ℕ) (qs : List ℕ) : takeProduct S b qs <+: qs := by
  induction qs generalizing b with
  | nil => exact List.prefix_refl _
  | cons q qs ih =>
    rw [takeProduct]
    split
    · obtain ⟨u,hu⟩ := ih (b*q)
      exact ⟨u, by simp only [List.cons_append,hu]⟩
    · exact List.nil_prefix

theorem prefix_bounds {qs : List ℕ} (h : ∀ q ∈ qs, 0 < q ∧ q ≤ L+1)
    (hb : b ≤ S) (ht : S < b * qs.prod) :
    b * (takeProduct S b qs).prod ≤ S ∧ S < b * (takeProduct S b qs).prod * (L+1) := by
  induction qs generalizing b with
  | nil => simp at ht; omega
  | cons q qs ih =>
    have hq := h _ (List.mem_cons_self ..)
    rw [List.prod_cons, ← Nat.mul_assoc] at ht
    rw [takeProduct]
    split
    next he =>
      rw [List.prod_cons,← Nat.mul_assoc]
      exact ih (fun _ hh => h _ (List.mem_cons_of_mem q hh)) he ht
    next he =>
      rw [List.prod_nil, Nat.mul_one]
      exact ⟨hb,lt_of_lt_of_le (not_le.mp he) (Nat.mul_le_mul_left _ hq.2)⟩

def chosen (p L S G e : ℕ) := takeProduct S (G*e) ((usable p L).sort (· ≤ ·))

theorem chosen_mem {q : ℕ} (h : q ∈ chosen p L S G e) : q ∈ usable p L :=
  (mem_sort (· ≤ ·)).mp ((prefix_sub _ _ _).subset h)

theorem chosen_nodup (p L S G e : ℕ) : (chosen p L S G e).Nodup :=
  (prefix_sub ..).sublist.nodup (sort_nodup _ _)

theorem chosen_pos (p L S G e : ℕ) : 0 < (chosen p L S G e).prod :=
  List.prod_pos (fun _ hq => (good (chosen_mem hq)).1.pos)

theorem sorted_prod (s : Finset ℕ) : (s.sort (· ≤ ·)).prod = ∏ q ∈ s, q := by
  have he := List.prod_toFinset id (s.sort_nodup (· ≤ ·))
  rw [sort_toFinset,List.map_id_fun] at he
  exact he.symm

theorem chosen_dvd (p L S G e : ℕ) : (chosen p L S G e).prod ∣ order p L := by
  obtain ⟨xs,h⟩ := prefix_sub S (G*e) ((usable p L).sort (· ≤ ·))
  have hu : goodPrimes p L = (chosen p L S G e).prod * xs.prod := by
    rw [goodPrimes, ← sorted_prod, ← h, List.prod_append]
    rfl
  exact dvd_mul_of_dvd_right (by rw [hu]; exact dvd_mul_right _ _) _

theorem choose_bounds (hg : 0 < G) (he : 0 < e) (h1 : G*e ≤ S) (h2 : S < goodPrimes p L) :
    G*e*(chosen p L S G e).prod ≤ S ∧ S < G*e*(chosen p L S G e).prod*(L+1) := by
  apply prefix_bounds _ h1
  · rw [sorted_prod]
    exact h2.trans_le (Nat.le_mul_of_pos_left _ (Nat.mul_pos hg he))
  · intro q hq
    have h := good ((mem_sort (· ≤ ·)).mp hq)
    exact ⟨h.1.pos,h.2.2.1⟩

def batches (S z : ℕ) := (32*S + z - 1)/z

theorem batches_bounds {z : ℕ} (hz : 0 < z) (he : z ≤ S) :
    32*S ≤ z*batches S z ∧ z*batches S z ≤ 33*S := by
  have h := Nat.lt_mul_div_succ (32*S+z-1) hz
  rw [Nat.mul_add, Nat.mul_one] at h
  have h' := Nat.mul_div_le (32*S+z-1) z
  unfold batches
  omega

theorem lane_bounds {z : ℕ} (hz : 0 < z) (hg : 0 < G)
    (h1 : G*z ≤ S) (h2 : S < G*z*(L+1)) :
    32*S ≤ z*batches S z ∧ z*batches S z ≤ 33*S ∧ G ≤ batches S z ∧
      batches S z ≤ 33*G*(L+1) := by
  obtain ⟨ha,hb⟩ := batches_bounds hz ((Nat.le_mul_of_pos_left _ hg).trans h1)
  refine ⟨ha,hb,Nat.le_of_mul_le_mul_left ?_ hz,Nat.le_of_mul_le_mul_left ?_ hz⟩
  · rw [Nat.mul_comm z]; omega
  · calc
      _ ≤ 33*S := hb
      _ ≤ 33 * (G*z*(L+1)) := Nat.mul_le_mul_left _ h2.le
      _ = _ := by ring

def padding (n : ℕ) := 2^((ell n)^8)
def primes (n p L S e : ℕ) := chosen p L S (padding n) e

/-- Constructed with the exact length ceiling and the degree of the lifted polynomial. -/
structure Design (p d n L S : ℕ) where
  poly : (ZMod (p^(d+1)))[X]
  monic : poly.Monic
  layout : Layout S
  rank : layout.e = poly.natDegree
  small_rank : layout.e ≤ 18*(L+1)^2
  selected : layout.N = (primes n p L S layout.e).prod
  batched : layout.r = batches S (layout.e * layout.N)
  lengthLo : 32*S ≤ layout.e * layout.r * layout.N
  lengthHi : layout.e * layout.r * layout.N ≤ 33*S
  manyRows : padding n ≤ layout.r
  fewRows : layout.r ≤ 33 * padding n * (L+1)
  padOK : padding n * layout.e * layout.N ≤ S
  close : S < padding n * layout.e * layout.N * (L+1)
  data : FourierData (ZMod (p^(d+1))) (AdjoinRoot poly) layout
  roots : ∀ u, 0 < u → u ∣ order p L → Nonempty (Phase (AdjoinRoot poly) u)

theorem choose_local (p d : ℕ) [hp : Fact p.Prime] (hm : 6*p ≤ n.sqrt) (hs : S ≤ n.sqrt)
    (hl : 0 < L) (hapr : n.sqrt^4 < allPrimes L) (henough : padding n * (18*(L+1)^2) ≤ S) :
    ∃ D : Design p d n L S, ∀ x : AdjoinRoot D.poly, IsUnit x ∨ IsUnit (1+x) := by
  obtain ⟨F,hF,hpF,hbF,hlocal,hroots⟩ := Lifting.local_common_extension p d
    (degree_bounds p hl).1 (order_dvd hp.out L)
  let e := F.natDegree
  have he : e ≤ 18*(L+1)^2 := hbF.trans (degree_bounds p hl).2
  have h1 := (Nat.mul_le_mul_left (padding n) he).trans henough
  have hg : 0 < padding n := by unfold padding; positivity
  have h2 := supply_large hp.out hm hs hapr
  have hb := choose_bounds hg hpF h1 h2
  let N := (primes n p L S e).prod
  have hN : 0 < N := chosen_pos ..
  have hN1 : padding n * e * N ≤ S := hb.1
  have hN2 : S < padding n * e * N * (L+1) := hb.2
  have hh := lane_bounds (Nat.mul_pos hpF hN) hg (by rw [← Nat.mul_assoc]; exact hN1)
    (by rw [← Nat.mul_assoc (padding n) _ N]; exact hN2 : S < padding n * (e*N) * (L+1))
  let r := batches S (e*N)
  have hr : 0 < r := hg.trans_le hh.2.2.1
  have hlen : 32*S ≤ e*r*N ∧ e*r*N ≤ 33*S := by
    rw [show e*r*N = e*N*r by ring]
    exact ⟨hh.1,hh.2.1⟩
  let P := Layout.from_length e r N hpF hr hN hlen.1
  obtain ⟨phase⟩ := hroots N hN (chosen_dvd p L S (padding n) e)
  exact ⟨⟨F,hF,P,rfl,he,rfl,rfl,hlen.1,hlen.2,hh.2.2.1,hh.2.2.2,hN1,hN2,
    Lifting.fromBasis phase (AdjoinRoot.powerBasis' hF) rfl,hroots⟩,hlocal⟩

theorem choose (p d : ℕ) [hp : Fact p.Prime] (hm : 6*p ≤ n.sqrt) (hs : S ≤ n.sqrt)
    (hl : 0 < L) (hapr : n.sqrt^4 < allPrimes L) (henough : padding n * (18*(L+1)^2) ≤ S) :
    Nonempty (Design p d n L S) := by
  obtain ⟨D,_⟩ := choose_local p d hm hs hl hapr henough
  exact ⟨D⟩

end BSV2.Supply

