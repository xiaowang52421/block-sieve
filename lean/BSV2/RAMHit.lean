import BSV2.RAMDepth

/-! Applying the row update at a genuine hit. The other pages keep their
own state, and all memory outside the page array is preserved. -/
namespace BSV2.RAM.Factors
open Expr Boundary Sieve
variable {n lo hi d t B r g i v : ℕ} {s m u : Mem}

structure Space (n lo hi t d B : ℕ) : Prop extends Segment n lo hi t B where
  below : t+(n.sqrt+1) ≤ d
  pages : d+span n ≤ B

def regs (s : Mem) (d n lo hi t : ℕ) := segmentRegs (push s d) n lo hi t
def applyHit : Cmd := .save (pageE 13 10 0) (advance 0 6 4 3)

def Walking (m : Mem) (d n lo hi r g i : ℕ) (u : Mem) :=
  Keeps d (span n) m u ∧ ∀ v, lo < v → v ≤ hi →
    Current u (address d n v) v r (r+1) (depth lo n (r+1) g i v)

theorem hit_ok (s : Mem) (h : Space n lo hi t d B) (hp : (r+1).Prime)
    (hv : v = atVisit lo (capped n (r+1) (g+1)) i) (hl : lo < v) (hu : v ≤ hi)
    (hc : Current u (address d n v) v r (r+1) (depth lo n (r+1) g i v)) :
    ∃ w, Cmd.Runs u (hitRegs (regs s d n lo hi t) n r g i v) B 75 w applyHit ∧
      Current w (address d n v) v r (r+1) (depth lo n (r+1) g (i+1) v) ∧
      Keeps (address d n v) (4*v+5) u w := by
  let z := hitRegs (regs s d n lo hi t) n r g i v
  have hb := hu.trans h.high
  have hvp : 0 < v := by omega
  obtain ⟨he,he',hg,hq⟩ := depth_hit hp hv hb
  rw [he] at hc
  rw [he']
  have hf : r+1 ∈ v.primeFactors :=
    Finsupp.mem_support_iff.mpr (show v.factorization (r+1) ≠ 0 by omega)
  have hn : Next v r (r+1) := ⟨hf,by omega,by intro q _ h'; omega⟩
  have ad := page_ok (s:=z) (i:=13) (j:=10) (l:=0) (v:=v) u rfl rfl rfl hb h.pages
  obtain ⟨w,hw,hf'⟩ := advance_ok (s:=push z (address d n v)) (i:=0) (j:=6) (k:=4)
    (l:=3) hc rfl rfl rfl hq hvp hn hg (room h.pages hb)
  exact ⟨w,Cmd.save_ok ad hw,hf'⟩

theorem single (m s : Mem) (h : Space n lo hi t d B) (hp : (r+1).Prime) (g : ℕ) :
    SinglePower applyHit (regs s d n lo hi t) 75 n lo hi r g B
      (Walking m d n lo hi r g) := by
  intro i hi' u hu
  let v := atVisit lo (capped n (r+1) (g+1)) i
  have hl : lo < v ∧ v ≤ hi := inside (capped_pos hp.pos) hi'
  have hv := hl.2.trans h.high
  obtain ⟨w,hw,hc,hk⟩ := hit_ok (i:=i) (v:=v) s h hp rfl hl.1 hl.2 (hu.2 _ hl.1 hl.2)
  refine ⟨w,hw,hu.1.trans (zone hv hk),?_⟩
  intro z hz hz'
  rcases eq_or_ne z v with rfl|hne
  · exact hc
  have hx : 0 < z := by omega
  have hb := hz'.trans h.high
  rw [depth_else hp hne]
  exact current_else hne.symm hk hv hx hb (depth_le hp hx hb) (hu.2 z hz hz') rfl

end BSV2.RAM.Factors
