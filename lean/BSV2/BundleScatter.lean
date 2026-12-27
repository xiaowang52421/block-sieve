import BSV2.BundleGather

/-! Reverse visitor. The invariant holds separately for every legal
small output. It permits the temporary stack and the reduction table
to be separated by arbitrary read-only inputs or outputs. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle
open BSV2.Bundle renaming limit → packetLimit, slots → packetSlots
open Prefix (capacity Account total)
variable {n b v D p B q a r x : ℕ} {m s w : Mem} {u : Node} {F : ℕ → ZMod b}

def Scattering (b n v a p x : ℕ) (F : ℕ → ZMod b) (m : Mem) (q : ℕ) (f : Forest) (w : Mem) :=
  Twin a (capacity n) p (room n) m w ∧ Account b n a w ∧
  ∀ t ≤ n.sqrt, total b n a w t + pending q f (fun u => Node.back b n v x u t) = F t

theorem scatter_visitor (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hd : D+1+4*n+4 ≤ a) (ha : a+capacity n ≤ p) (hs : s 2=a) (hs' : s 3=x)
    (ht' : s 4=bits n) (hr : s 5=r) (hf : Prefix.reducer n b r m) (hr' : r+packetLimit n ≤ a)
    (hx : Radix.Clean (base n) b (packetSlots n) x) (F : ℕ → ZMod b) :
    Visitor n v D p B 51 s true scatterLeaf (Scattering b n v a p x F m) := by
  have H (w : Mem) (hk : Twin a (capacity n) p (room n) m w) : Factors.Book w D v v :=
    book_left hp h.reg.pos h.reg.le (hk.prefix ha) hd
  refine ⟨fun i => H _ i.1,?_,?_,?_,?_⟩
  · intro q f w z i k
    obtain ⟨hw,ht⟩ := Prefix.account_fixed i.2.1 k ha
    exact ⟨i.1.right k,hw,fun t ht' => by rw [ht]; exact i.2.2 t ht'⟩
  · intro q f w i _ he
    refine ⟨i.1,i.2.1,fun t ht => ?_⟩
    have hh := i.2.2 t ht
    rw [pending_last] at hh
    simp only [Node.miss_back he ht,add_zero] at hh
    exact hh
  · intro q f w i hv hc
    refine ⟨i.1,i.2.1,fun t ht => ?_⟩
    rw [spawn_eq hv hc (fun _ hu he => Node.back_step hu.depth he b n x t)]
    exact i.2.2 t ht
  · intro q f w i hv he
    have hb := h.right
    have T := ArrayAt.left hf (i.1.prefix ha) hr'
    have A := scatter_ok h (H w i.1) hv.top he i.2.1 (by omega) hs hs' ht' hr T hr' hx q
    have hn := legal hv.top he
    have hk := Prefix.post_keeps hn a b (x/base n^(f q).shift) w
    obtain ⟨hw,hw'⟩ := i.2.1.posted h.large hn (hx.right (f q).shift)
    refine ⟨_,A,⟨i.1.left hk,hw,fun t ht => ?_⟩,fun j hj => hk _ (Or.inr (ha.trans hj))⟩
    have hh := i.2.2 t ht
    rw [pending_last] at hh
    change total b n a w t + (_ + Node.back b n v x (f q) t) = _ at hh
    rw [Node.back_hit hv.top] at hh
    rw [scatterAt,hw',add_assoc,add_comm (give ..)]
    exact hh

end BSV2.RAM.Packets
