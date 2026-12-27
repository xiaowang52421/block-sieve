import BSV2.SparseCountForest
import BSV2.SparseCountPathCost

/-!
Integral scale selection. The root exponent is computed by a ceiling
logarithm; all thresholds need only integer arithmetic. In the sparse
branch every exceptional address has a qualifying scale.
-/
namespace BSV2.SparseCount
open Finset
variable {G g H ell i j d n b k h D : ℕ} {I : Fin G → Type}

def padded (g : ℕ) := 2^(Nat.clog 2 g)

theorem padded_le (hh : 1 ≤ H) (hg : g ≤ H) : padded g ≤ 2*H := by
  by_cases h : g ≤ 1
  · have hn := Nat.clog_le_of_le_pow (b:=2) (y:=0) (show g ≤ 2^0 by omega)
    rw [padded,show Nat.clog 2 g=0 by omega,pow_zero]
    omega
  have ht : 0 < Nat.clog 2 g := Nat.clog_pos (by decide) (by omega)
  have hp := Nat.pow_pred_clog_lt_self 2 (show 1 < g by omega)
  calc
    _ = 2 * 2^(Nat.clog 2 g).pred := by
      rw [padded,← pow_succ',show (Nat.clog 2 g).pred+1 = Nat.clog 2 g from Nat.succ_pred_eq_of_pos ht]
    _ ≤ _ := Nat.mul_le_mul_left _ (hp.le.trans hg)

theorem padded_cover (g : ℕ) : g ≤ padded g := Nat.le_pow_clog (by decide) _

def mass (G ell : ℕ) := (4*64)^2 * G^2 * ell

def root (G ell b : ℕ) := Nat.clog 2 (Boundary.chunks (mass G ell) (b^2))

theorem root_minimal (G ell : ℕ) (hb : 0 < b) (j : ℕ) :
    root G ell b ≤ j ↔ mass G ell ≤ 2^j*b^2 := by
  rw [root,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Boundary.chunk_minimal _ _ (by positivity)]

theorem root_cover (G ell : ℕ) (hb : 0 < b) : mass G ell ≤ 2^root G ell b*b^2 :=
  (root_minimal G ell hb _).mp le_rfl

theorem root_upper (hb : 0 < b) (hn : 0 < root G ell b) :
    2^root G ell b*b^2 < 2*mass G ell := by
  have h1 : 2^(root G ell b-1)*b^2 < mass G ell :=
    Nat.lt_of_not_ge (fun he => (Nat.not_le_of_lt (show root G ell b-1 < root G ell b by omega))
      ((root_minimal G ell hb _).mpr he))
  calc
    _ = 2*(2^(root G ell b-1)*b^2) := by
      rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hn]
    _ < _ := Nat.mul_lt_mul_of_pos_left h1 (by decide)

theorem depth_le (hH : H < 2^ell) (hG : G ≤ 2*H) (hn : 2^n ≤ G) : n ≤ ell := by
  have hl : 2^n < 2^(ell+1) := by rw [pow_succ]; omega
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl)

theorem depth_dvd (hpow : ∃ q : ℕ, G = 2^q) (hn : 2^n ≤ G) :
    G/2^n*2^n=G := by
  obtain ⟨q,rfl⟩ := hpow
  exact Nat.div_mul_cancel (Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hn))

def need (ell b d : ℕ) := 1 + Nat.sqrt ((b^2-1)/((8*64)^2*ell^3*d))

theorem need_pos (ell b d : ℕ) : 0 < need ell b d := by unfold need; omega

theorem need_le_iff (he : 0 < ell) (hb : 0 < b) (hd : 0 < d) (k : ℕ) :
    need ell b d ≤ k ↔ b^2 ≤ (8*64)^2*ell^3*d*k^2 := by
  let A := (8*64)^2*ell^3*d
  have ha : 0 < A := by unfold A; positivity
  constructor
  · intro hk
    have h1 : Nat.sqrt ((b^2-1)/A)+1 ≤ k := by
      rw [add_comm]
      exact hk
    have h2 : (b^2-1)/A < k^2 := by
      rw [sq k]
      exact (Nat.lt_succ_sqrt _).trans_le (Nat.mul_le_mul h1 h1)
    have h3 := (Nat.div_lt_iff_lt_mul ha).mp h2
    rw [mul_comm (k^2)] at h3
    change b^2 ≤ A*k^2
    omega
  · exact BlockSieve.integer_threshold b A k hb ha

theorem need_squared (he : 0 < ell) (hb : 0 < b) (hd : 0 < d) :
    b^2 ≤ (8*64)^2*ell^3*d*(need ell b d)^2 :=
  (need_le_iff he hb hd _).mp le_rfl

def scales (w : ∀ i, I i → ℤ) (ell b : ℕ) (x : Address I) :=
  (Icc 1 (root G ell b)).filter fun i =>
    need ell b (2^i) ≤ (active w ell (2^i) x).card

def firstScale (w : ∀ i, I i → ℤ) (ell b : ℕ) (x : Address I) :=
  if hs : (scales w ell b x).Nonempty then (scales w ell b x).min' hs else 0

theorem firstScale_mem (w : ∀ i, I i → ℤ) (x : Address I)
    (hs : (scales w ell b x).Nonempty) :
    firstScale w ell b x ∈ scales w ell b x := by
  rw [firstScale,dite_eq_left hs]
  exact min'_mem _ hs

theorem firstScale_min (w : ∀ i, I i → ℤ) (x : Address I)
    (hs : j ∈ scales w ell b x) : firstScale w ell b x ≤ j := by
  rw [firstScale,dite_eq_left (show (scales w ell b x).Nonempty from ⟨j,hs⟩)]
  exact min'_le _ _ hs

variable [∀ i, Fintype (I i)]

theorem exceptional_located (w : ∀ i, I i → ℤ) (hw : Balanced w) (x : Address I)
    (he : 1 ≤ ell) (hb : 0 < b) (hH : H < 2^ell) (hG : G ≤ 2*H)
    (hpow : ∃ q : ℕ, G = 2^q) (hr : 2^root G ell b ≤ G)
    (hx : (b:ℤ) < score w univ x) : (scales w ell b x).Nonempty := by
  let n := root G ell b
  let m := G/2^n
  let ts := addressForest w hw x m n
  have hg : m*2^n = G := depth_dvd hpow hr
  have hlen : ts.length = m := mkForest_length .. 
  have hn : n ≤ 2*ell := (depth_le hH hG hr).trans (by omega)
  have hbudget : (4*64)^2 * (ts.length * 2^n)^2 * ell ≤ 2^n * b^2 := by
    rw [hlen,hg]
    exact root_cover _ _ hb
  have hscore : (b:ℤ) < (ts.map BlockSieve.Tree.score).sum :=
    hx.trans_eq (addressForest_score w hw x hg).symm
  obtain ⟨i,hi,hin,hcount⟩ := BlockSieve.threshold_at_some_scale ts ell b he hb hn hbudget hscore
  refine ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,hin⟩,?_⟩⟩
  exact hcount.trans_eq (addressForest_hits w hw x ell hg hi hin)

end BSV2.SparseCount
