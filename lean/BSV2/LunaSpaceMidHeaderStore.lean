import BSV2.LunaSpaceMidHeaderCode

namespace BSV2.RAM.Lookup
open Expr Grid
variable {s : Mem} {i j B d n : ℕ}

theorem mid_words (n : ℕ) (hb : (midSize n+2)^6 ≤ B) :
    H n+1 ≤ B ∧ midBits n ≤ B ∧ midSize n ≤ B := by
  have h : (midSize n+2)^2 ≤ B :=
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6)).trans hb
  have hj : midBits n ≤ midSize n := (Nat.lt_two_pow_self).le
  have hh : H n ≤ 2*midBits n := by unfold midBits; omega
  have hn : 2*(midSize n+1) ≤ B := (show 2*(midSize n+1) ≤ (midSize n+2)^2 by nlinarith).trans h
  exact ⟨by omega,by omega,by omega⟩

theorem mid_store_ok (m : Mem) (hd : s j = d)
    (h0 : s 0 = midSize n) (h1 : s 1 = midBits n) (h2 : s 2 = H n)
    (ha : d+3+(midSize n+1)+(midSize n+1) ≤ B) (hb : (midSize n+2)^6 ≤ B) :
    ∃ w, Cmd.Runs m s B (60+126*(midSize n+1)) w (midStore j) ∧
      Keeps d (3+((midSize n+1)+(midSize n+1))) m w ∧ MidReady w d n := by
  obtain ⟨hh,hj,hn⟩ := mid_words n hb
  have x := slot_ok m j hd (show d ≤ B by omega)
  have y := slot_ok m 2 h2 (show H n ≤ B by omega)
  have z := slot_ok m 1 h1 hj
  have v := slot_ok m 0 h0 hn
  have x1 := add_ok x (lit_ok _ _ (show 1 ≤ B by omega)) (show d+1 ≤ B by omega)
  have x2 := add_ok x (lit_ok _ _ (show 2 ≤ B by omega)) (show d+2 ≤ B by omega)
  have x3 := add_ok x (lit_ok _ _ (show 3 ≤ B by omega)) (show d+3 ≤ B by omega)
  let m3 := write (write (write m d (H n)) (d+1) (midBits n)) (d+2) (midSize n)
  obtain ⟨w,hw,hk,hl,hm⟩ := mid_tables_ok m3 (s:=push s (d+3)) (i:=0) (j:=1)
    (by omega : d+3+(midSize n+1)+(midSize n+1) ≤ B) hb rfl h0
  have hkeep : Keeps d (3+((midSize n+1)+(midSize n+1))) m w := by
    intro a h
    rw [hk a (by omega : a < d+3 ∨ d+3+((midSize n+1)+(midSize n+1)) ≤ a)]
    have h' : a ≠ d ∧ a ≠ d+1 ∧ a ≠ d+2 := by omega
    simp only [m3,write,h'.1,h'.2.1,h'.2.2,ite_false]
  have ready : MidReady w d n := by
    refine ⟨?_,?_,?_,hl,hm⟩
    · rw [hk _ (Or.inl (by omega : d < d+3))]
      simp [m3,write]
    · rw [hk _ (Or.inl (by omega : d+1 < d+3))]
      simp [m3,write]
    · rw [hk _ (Or.inl (by omega : d+2 < d+3))]
      simp [m3,write]
  refine ⟨w,?_,hkeep,ready⟩
  exact (Cmd.seq_ok (Cmd.store_ok x y)
    (Cmd.seq_ok (Cmd.store_ok x1 z)
      (Cmd.seq_ok (Cmd.store_ok x2 v) (Cmd.save_ok x3 hw)))).mono (by omega)

end BSV2.RAM.Lookup


