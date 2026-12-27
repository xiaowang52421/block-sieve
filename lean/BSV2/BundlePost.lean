import BSV2.BundleInitial

/-! An executable scatter-add on one clean prefix word. The reduction
table is shared by the collection step and the reverse scan. -/
namespace BSV2.RAM.Prefix
open Expr BSV2.Bundle Radix
open BSV2.Bundle renaming limit → packetLimit, slots → packetSlots
variable {n b a i j d v f B t u r w : ℕ} {m s : Mem} {e g p : Expr}

def postCell (p g e : Expr) : Cmd := .store g (trimMerge p (load g) e)

theorem post_ok (l : Large n b) (h : Account b n a m) (hv : Legal n v i)
    (ha : f+packetLimit n ≤ B) (hp : ArrayAt m f (packetLimit n) (trim (base n) b))
    (hg : Runs m s B t (location a n v i) g) (he : Runs m s B u w e)
    (hr : Runs m s B r f p) (hw : Clean (base n) b (packetSlots n) w) :
    Cmd.Runs m s B (2*t+u+r+5) (post b n a v i w m) (postCell p g e) := by
  have hx := h v i hv
  have hb : packetLimit n ≤ B := (Nat.le_add_left ..).trans ha
  have hm := load_ok hg (hx.1.le.trans hb)
  exact (Cmd.store_ok hg (trim_merge l.radix ha hp hr hm he hx hw)).mono (by omega)

theorem post_keeps (h : Legal n v i) (a b w : ℕ) (m : Mem) :
    Keeps a (capacity n) m (post b n a v i w m) :=
  Keeps.write_at (h.location a).1 (h.location a).2 _

theorem lower_before (h : Legal n v (i+1)) :
    Prefix.location a n (lower v i) (down v i) < Prefix.location a n v (i+1) :=
  Nat.add_lt_add_left (key_step (lower_bound h.pos h.2).2 h.down.level) _

theorem upper_before (a n v i : ℕ) : location a n v i < location a n v (i+1) := by
  unfold location key
  omega

def splitWord (n v i x : ℕ) := x/base n^jump n v i
def transfer (b n a v i : ℕ) (m : Mem) :=
  let x := m (location a n v (i+1))
  let w := post b n a (lower v i) (down v i) (splitWord n v i x) m
  write (post b n a v i x w) (location a n v (i+1)) 0

theorem transfer_later (hv : Legal n v (i+1)) (m : Mem) (b : ℕ)
    (hj : location a n v (i+1) ≤ j) :
    transfer b n a v i m j = if j=location a n v (i+1) then 0 else m j := by
  have h₁ := (lower_before hv).trans_le hj
  have h₂ := (upper_before a n v i).trans_le hj
  simp only [transfer,post,write,ite_eq_right h₁.ne',ite_eq_right h₂.ne']

theorem transfer_total (l : Large n b) (h : Account b n a m) (hv : Legal n v (i+1)) :
    Account b n a (transfer b n a v i m) ∧
    total b n a (transfer b n a v i m) = total b n a m := by
  have hx := h v (i+1) hv
  obtain ⟨hw,hw'⟩ := h.posted l hv.down (hx.right (jump n v i))
  obtain ⟨hy,hy'⟩ := hw.posted l hv.prev hx
  refine ⟨hy.write_cell (Clean.zero (base_pos _) (by have := l.positive; omega) _),?_⟩
  funext t
  have ht := lower_before hv (a:=a)
  have hu := upper_before a n v i
  unfold transfer splitWord
  dsimp only
  rw [account_write hv,hy',hw']
  simp only [post,write,ite_eq_right ht.ne',ite_eq_right hu.ne']
  rw [show give b n v (i+1) 0 t = 0 from return_zero ..,give_step b n _ t hv.pos hv.2]
  unfold jump
  ring

end BSV2.RAM.Prefix
