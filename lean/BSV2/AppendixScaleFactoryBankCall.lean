import BSV2.AppendixScaleFactoryBankFrame

/-! One register convention for installing a bank below any board.
The call reads S, ell and the cache base from the enclosing frame. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
open Gen.Emit.Grid (total)
open Gen.Emit.Grid.Clock.Mirror (weights)
variable {b G F N U n k X a R L p r m S d t c l j D B : ℕ}
variable {u v s : Mem} {f : Provider b} {P : Bank.Plan b}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {C : Radix.Letters I} {T : ∀ i, Sync.Match (I i)}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}
variable {A : ∀ i, ℕ → Sync.Tick E (I i)} {M : Tensor.Family I E}

namespace Provider

def init (f : Provider b) (slot : ℕ) := Cmd.call [reg slot,reg 30,reg 4] f.command

theorem Prepared.init_ok (h : f.Prepared m S c p r) (ht : t≤(m+2)^c)
    (u s : Mem) {slot : ℕ} (hs : s slot=S) (he : s 30=ell m) (hb : s 4=(f.plan m S t).base) :
    ∃ v, Cmd.Runs u s (2^RAM.wordBits m (p+2)-1) (6+f.time m S) v (f.init slot) ∧
      Keeps t (f.length m S) u v ∧ (f.plan m S t).ready v := by
  let B := 2^RAM.wordBits m (p+2)-1
  have hw : (m+2)^(p+2) ≤ B :=
    Nat.le_sub_one_of_lt (word_fits m (by omega : 0<p+2))
  have hn : m≤B := (Nat.le_add_right m 2).trans
    ((Nat.le_self_pow (by omega : p+2≠0) _).trans hw)
  have ht' := ((h.sound t).header.trans (h.bound ht)).trans
    ((Nat.pow_le_pow_right (by omega : 0<m+2) (by omega : p≤p+2)).trans hw)
  rw [f.base] at hb ht'
  have ha : Args u s B 6 [S,ell m,t] [reg slot,reg 30,reg 4] :=
    .cons (slot_ok u slot hs (h.large.S_le.trans hn))
      (.cons (slot_ok u 30 he (h.large.ell_le.trans hn))
        (.cons (slot_ok u 4 hb ht') .nil))
  obtain ⟨v,hv,hk,hr⟩ := h.prepare t ht u s
  exact ⟨v,Cmd.call_ok ha hv,hk,hr⟩

theorem Calibrated.overhead (h : f.Calibrated m S c p r d G F N U n) :
    6+f.time m S+S/H m^(r+1)≤S/H m^r := by
  have h₁ := (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos m))).mpr h.bank.time
  have h₂ := h.small.cheap
  have hx : 6≤S/H m^(r+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos m))).mpr
    exact (Nat.mul_le_mul (by omega : 6≤setup b G N U (2*n)+116)
      (Nat.pow_le_pow_right (H_pos m) (by omega : r+1≤r+2))).trans h₂
  have hh := h.bank.large.height
  have h₃ := Nat.mul_le_mul_left (S/H m^(r+1)) (show 3≤H m by omega)
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (H_pos m))).mpr
  apply le_trans _ (Nat.div_mul_le_self S (H m^(r+1)))
  calc
    _ ≤ (S/H m^(r+1)*H m)*H m^r := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [Nat.mul_assoc,← pow_succ']

end Provider

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

