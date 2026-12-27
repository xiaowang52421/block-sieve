import BSV2.AppendixGridDuplex

/-! For a positive axis count the last metadata entry determines
the original grid volume. The caller does not supply that product. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G n r i j k b B t a u N F h c : ℕ} {m s w : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)]
  {C : Radix.Letters I} {M : ∀ i, Sync.Match (I i)}
variable [∀ i, DecidableEq (I i)]
variable {T : ∀ i, Sync.Match (I i)} {a' : ℕ}

theorem last_product (v : Fin G → ℕ) (i : Fin G) (hi : i.val+1 = G) :
    v i * Radix.weight v i = ∏ j, v j := by
  have he : (univ.filter fun j => j < i) = univ.erase i := by
    ext j
    have := j.isLt
    simp only [mem_filter,mem_erase,mem_univ,true_and,and_true,Fin.lt_def]
    omega
  rw [Radix.weight_eq,← prod_filter,he,mul_prod_erase _ _ (mem_univ i)]

def lastRead (k : ℕ) := Expr.load
  (op .sub (op .add (reg 4) (op .mul (lit 3) (reg 5))) (lit k))
def volume := op .mul (lastRead 3) (lastRead 2)

omit [∀ i, DecidableEq (I i)] in
theorem lastRead_ok (s m : Mem) (r a a' : ℕ) (hG : 0<G) (hh : past h G F ≤ B)
    (hk : k ≤ 3) (hv : m (h+3*G-k) ≤ B) :
    Runs m (duplexRegs s r a a' F h G) B 9 (m (h+3*G-k)) (lastRead k) := by
  let u := duplexRegs s r a a' F h G
  unfold past extent at hh
  have h₄ := Expr.slot_ok m 4 (s:=u) (x:=h) rfl (show h ≤ B by omega)
  have h₅ := Expr.slot_ok m 5 (s:=u) (x:=G) rfl (show G ≤ B by omega)
  have h₀ := add_ok h₄ (mul_ok (lit_ok m u (show 3 ≤ B by omega)) h₅ (by omega)) (by omega)
  exact load_ok (sub_ok h₀ (lit_ok m u (show k ≤ B by omega))) hv

theorem volume_ok (s : Mem) (r a a' : ℕ) (hG : 0<G) (hh : past h G F ≤ B)
    (hx : Both C T M m h F) (hN : 0 < total I) (hn : total I ≤ B) :
    Runs m (duplexRegs s r a a' F h G) B 19 (total I) volume := by
  let i : Fin G := ⟨G-1,by omega⟩
  have hi : i.val+1=G := by unfold i;dsimp;omega
  have he := hx.source.directory.radix i
  have hw := hx.source.directory.stride i
  rw [show h+3*i.val=h+3*G-3 by omega] at he
  rw [show h+3*i.val+1=h+3*G-2 by omega] at hw
  have hp := (last_product (Radix.sizes I) i hi).trans (Radix.size_eq I)
  have hg : 0 < ∏ i, Radix.sizes I i := (Radix.size_eq I).symm ▸ hN
  have hb := (Nat.le_mul_of_pos_right _ (Radix.weight_pos hg i)).trans (hp.le.trans hn)
  have h₁ := lastRead_ok s m r a a' hG hh (k:=3) le_rfl (he.le.trans hb)
  have h₂ := lastRead_ok s m r a a' hG hh (k:=2) (by decide)
    (hw.le.trans (stride_le hN hn i))
  rw [he] at h₁
  rw [hw] at h₂
  have hmul := mul_ok h₁ h₂ (hp.le.trans hn)
  rw [hp] at hmul
  exact hmul

end BSV2.Appendix.Gen.Emit.Grid.Clock
