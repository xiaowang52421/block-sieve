import BSV2.BundleScan

/-! Costed traversal of one factor page with an arbitrary command
at each occupied row. -/
namespace BSV2.RAM.Prefix
open Expr BSV2.Bundle Finset
variable {n d a L t z v B : ℕ} {s m : Mem} {c : Cmd} {rev : Bool}

structure Walk (s : Mem) (n d a B : ℕ) : Prop where
  length : s 0 = n.sqrt
  pages : s 1 = d
  number : s 2 = n
  left : d+Factors.span n ≤ a
  room : a ≤ B

def localTime (t v : ℕ) := 24+(degree v+1)*(t+8)

theorem group_ok (h : Walk s n d a B) (hz : z < n.sqrt) (he : v = order rev n.sqrt z)
    (hf : Factors.Book m (Factors.address d n v) v v)
    (Q : ℕ → Mem → Prop) (h₀ : Q 0 m)
    (step : ∀ r < degree v + 1, ∀ w, Keeps a L m w → Q r w →
      ∃ u, Cmd.Runs w (rowRegs s d n z v r (order rev (degree v+1) r-1)) B t u c ∧
        Keeps a L w u ∧ Q (r+1) u) :
    ∃ w, Cmd.Runs m (push s z) B (localTime t v) w (group rev c) ∧
      Keeps a L m w ∧ Q (degree v+1) w := by
  obtain ⟨hv,hm⟩ : 0<v ∧ v ≤ n.sqrt := by rw [he]; exact order_bounds rev hz
  have hn := hm.trans (Nat.sqrt_le_self _)
  have he₁ := h.left.trans h.room
  have he₂ := Factors.room he₁ hn
  unfold Factors.line at he₂
  have hcard : degree v ≤ v := Factors.card_le hv
  have hb : n.sqrt ≤ B := by
    have h₁ := Factors.room he₁ (Nat.sqrt_le_self _)
    unfold Factors.line at h₁
    omega
  let r := push (push s z) v
  let r' := push r (Factors.address d n v)
  let R := push r' (degree v)
  have A := walkValue_ok m rev h.length hb hz
  rw [← he] at A
  have P := Factors.page_ok m (s:=r) (i:=3) (j:=4) (l:=0) h.pages h.number rfl hn he₁
  have hd : m (Factors.address d n v) = degree v := hf.count.trans (rank_full _)
  have D := read_ok (slot_ok m 0 (s:=r') (B:=B) (x:=Factors.address d n v) rfl (by omega)) hd (by omega)
  have U := slot_ok m 0 (s:=R) (x:=degree v) rfl (by omega : degree v ≤ B)
  have N := add_ok U (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)
  let I (i : ℕ) (w : Mem) := Keeps a L m w ∧ Q i w
  have init : I 0 m := ⟨Keeps.refl _ _ _,h₀⟩
  have hs (i : ℕ) (hi : i < degree v+1) (w : Mem) (hw : I i w) :
      ∃ u, Cmd.Runs w (push R i) B (t+5) u (.save (walkIndex rev) c) ∧ I (i+1) u := by
    obtain ⟨u,hu,hk,hq⟩ := step i hi w hw.1 hw.2
    have E := walkIndex_ok w rev (s:=R) (N:=degree v) (B:=B) rfl (by omega) (Nat.le_of_lt_succ hi)
    exact ⟨u,(Cmd.save_ok E hu).mono (by omega),hw.1.trans hk,hq⟩
  obtain ⟨w,hw,hk⟩ := Cmd.repeat_const N I init hs
  refine ⟨w,(Cmd.save_ok A (Cmd.save_ok P (Cmd.save_ok D hw))).mono ?_,hk⟩
  unfold localTime
  rw [Nat.add_assoc t 5 3]
  omega

end BSV2.RAM.Prefix
