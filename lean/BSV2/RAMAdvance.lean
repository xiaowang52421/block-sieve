import BSV2.RAMPost

/-! The same finite update handles the first copy of p, each further
power, and the optional final factor larger than the square root. -/
namespace BSV2.RAM.Factors
open Expr Boundary
variable {s m : Mem} {B A i j k l v g r p : ℕ}

def recover (i k : ℕ) := op .sub (load (reg i)) (op .lt (lit 1) (reg k))
def newProduct (l : ℕ) := op .mul (reg (l+2)) (load (reg 0))
def newTau (k : ℕ) := op .mul (nextE (k+3)) (load (nextE 1))
def advance (i j k l : ℕ) : Cmd :=
  .save (recover i k) (.save (lineE (i+1) 0)
    (.save (newProduct l) (.save (newTau k)
      (.save (nextE 3) (post (i+5) 0 2 1 (j+5) (k+5))))))

theorem current_bound (hv : 0 < v) (hn : Next v r p) (g : ℕ) :
    rank v r + used g ≤ v := by
  have h := rank_bound hv p
  rw [rank_next hn] at h
  unfold used
  split <;> omega

theorem recover_ok (hc : Current m A v r p g) (hi : s i = A) (hk : s k = g+1)
    (ha : A ≤ B) (h1 : g+1 ≤ B) (hb : rank v r+used g ≤ B) :
    Runs m s B 7 (rank v r) (recover i k) := by
  have c := read_ok (slot_ok m i hi ha) hc.count hb
  have e := lt_ok (lit_ok _ _ (by omega : 1 ≤ B)) (slot_ok m k hk h1) (by omega)
  have he : (if 1 < g+1 then 1 else 0) = used g := by
    unfold used
    split_ifs <;> omega
  rw [he] at e
  have h := sub_ok c e
  rw [Nat.add_sub_cancel] at h
  exact h

theorem advance_ok (hc : Current m A v r p g) (hi : s i = A) (hj : s j = p)
    (hk : s k = g+1) (hl : s l = p^(g+1)) (hv : 0 < v) (hn : Next v r p)
    (hg : g+1 ≤ v.factorization p) (hw : line A v+4 ≤ B) :
    ∃ w, Cmd.Runs m s B 65 w (advance i j k l) ∧ Current w A v r p (g+1) ∧
      Keeps A (4*v+5) m w := by
  let u := push s (rank v r)
  let z := line A (rank v r)
  let b := push u z
  let x := p^(g+1)*prefixProd v r
  let y := (g+1+1)*tau (prefixProd v r)
  let f := push b x
  let o := push f y
  let q := push o (rank v r+1)
  have hp := Nat.prime_of_mem_primeFactors hn.1
  have hP := Nat.le_of_dvd hv (Nat.mem_primeFactors.mp hn.1).2.1
  have hE := exponent_le hv hp
  have hL := power_le hv hp hg
  have hN := rank_bound hv p
  rw [rank_next hn] at hN
  obtain ⟨hx,hy⟩ := partial_le hv hn hg
  have ha : A+v ≤ B := by unfold line at hw; omega
  have hb : z+4 ≤ B := by unfold z line; unfold line at hw; omega
  have hA : line A (rank v r+1)+4 ≤ A+(4*v+5) := by unfold line; omega
  have hB : A+(4*v+5) ≤ B := by unfold line at hw; omega
  have a₀ := recover_ok (B:=B) hc hi hk (by omega) (by omega) ((current_bound hv hn g).trans (by omega))
  have a₁ := line_ok m (s:=u) (i:=i+1) (j:=0) (a:=rank v r) hi rfl hb
  have a₂ := mul_ok (slot_ok m (l+2) (s:=b) hl (by omega : p^(g+1) ≤ B))
    (read_ok (slot_ok m 0 (s:=b) (x:=z) rfl (by omega)) hc.lastProd
      ((prefix_le hv _).trans (by omega))) (hx.trans (by omega))
  have l₁ := add_ok (slot_ok m 1 (s:=f) (x:=z) rfl (by omega : z ≤ B))
    (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)
  have e := add_ok (slot_ok m (k+3) (s:=f) hk (by omega : g+1 ≤ B))
    (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)
  have a₃ := mul_ok e (read_ok l₁ hc.lastTau ((count_le hv _).trans (by omega))) (hy.trans (by omega))
  have a₄ := add_ok (slot_ok m 3 (s:=o) (x:=rank v r) rfl (by omega : rank v r ≤ B))
    (lit_ok _ _ (show 1 ≤ B by omega)) (by omega)
  obtain ⟨w,hc',hpost⟩ := post_ok m (s:=q) (i:=i+5) (j:=0) (X:=2) (Y:=1) (P:=j+5) (E:=k+5)
    (a:=rank v r+1) (x:=x) (y:=y) hi rfl rfl rfl hj hk (hA.trans hB)
    (hx.trans (by omega)) (hy.trans (by omega)) (by omega) (by omega)
  exact ⟨w,Cmd.save_ok a₀ (Cmd.save_ok a₁ (Cmd.save_ok a₂ (Cmd.save_ok a₃
    (Cmd.save_ok a₄ hc')))),Posted.advance hc.toPast hpost,hpost.keeps le_rfl hA⟩

end BSV2.RAM.Factors
