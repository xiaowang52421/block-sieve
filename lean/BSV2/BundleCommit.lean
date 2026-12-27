import BSV2.BundleMultiply

/-! The reverse table and the distinguished outer coefficient are
both derived from the same full product before the next packet. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
open Prefix (capacity Account total account_fixed)
variable {n b v D B a r w x y p k i j : ℕ} {m u : Mem} {F G : ℕ → ZMod b}

structure Done (n v a w : ℕ) (F G : ℕ → ZMod b) (m u : Mem) : Prop where
  writes : Twin a (capacity n) w (scratchSize n) m u
  pending : Account b n a u
  outer : u w = (dirMul F G v).val
  sum : ∀ t ≤ n.sqrt, total b n a u t = total b n a m t + contribution v F G t

theorem Twin.enlarge (h : Twin a i p k m u) (hx : w≤p) (hy : p+k≤w+j) :
    Twin a i w j m u := fun t ht hk => h t ht (by omega)

theorem save_first (m : Mem) (w n x : ℕ) :
    Keeps w (scratchSize n) m (write m w x) := by
  have hh : 0<scratchSize n := by unfold scratchSize room; omega
  intro j hj
  exact ite_eq_right (by omega)

def commit : Cmd :=
  .call (toSheet 18 22 (reg 19)) (.seq sendRows (.store (reg 36) singleE))

theorem Zone.commit_ok [NeZero b] (z : Zone n b v D a r w B)
    (hp : Factors.Book m D v v) (ha : Account b n a m) (hr : Prefix.reducer n b r m)
    (hR : haveRows n v (result n v w) F G m) (s : Mem) (x y : ℕ) :
    ∃ u, Cmd.Runs m (panel s n v D x y a r w) B (34+batchTime n v+singleTime n) u commit ∧
      Done n v a w F G m u := by
  let f := panel s n v D x y a r w
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := z.addresses
  have hw : stackBase n w+room n = w+scratchSize n := Nat.add_assoc ..
  have hl : w≤stackBase n w := by unfold stackBase; omega
  have hc := z.cells
  have hd := z.page
  have ht := z.trim
  obtain ⟨u,U,hu,ha',he⟩ := send_rows z.fit hp hd (by omega) ha hr ht hR (by omega) f
  have hu' : Twin a (capacity n) w (scratchSize n) m u := hu.enlarge hl hw.le
  have H := hu'.prefix hc
  have hp' := book_left hp z.fit.reg.pos z.fit.reg.le H hd
  have hr' := ArrayAt.left hr H ht
  have hR' : haveRows n v (result n v w) F G u := hu.middle hR (by omega) (by omega)
  have Y := single_ok z.fit hp' hR' (by omega) hr' (by omega) f a
  have A := slot_ok u 36 (s:=sheet f n v D (stackBase n w) a (result n v w) r)
    (x:=w) rfl (by omega : w≤B)
  have R := slot_ok m 19 (s:=f) (x:=r) rfl (by omega : r≤B)
  have C := z.sheet_call (i:=18) (j:=22) (s:=s) (x:=x) (y:=y) hp rfl rfl
    (by omega : a≤B) (by omega : result n v w≤B) R (Cmd.seq_ok U (Cmd.store_ok A Y))
  have hk := save_first u w n (dirMul F G v).val
  have h := account_fixed ha' hk hc
  refine ⟨_,C.mono (by omega),hu'.right hk,h.1,ite_eq_left rfl,fun t ht' => ?_⟩
  rw [h.2,he _ ht']

end BSV2.RAM.Packets
