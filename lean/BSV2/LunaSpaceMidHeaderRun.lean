import BSV2.LunaSpaceMidHeaderStore

namespace BSV2.RAM.Lookup
open Expr Grid
variable {s : Mem} {i j B d n : ℕ}

theorem heightE_ok (m : Mem) (hi : s i = n) (hn : 0<n) (hb : 2*(n+2) ≤ B) :
    Runs m s B (8*Nat.log 2 n+32) (H n) (heightE i) := by
  have hl := log_le n
  have ha := floor_ok m hi hn hb
  have a := slot_ok m 0 (s:=push s (Nat.log 2 n)) (x:=Nat.log 2 n) rfl (by omega : Nat.log 2 n ≤ B)
  have b := div_ok a (lit_ok _ _ (by omega : 2 ≤ B)) (by decide)
  have c := add_ok b (lit_ok _ _ (by omega : 1 ≤ B)) (by
    have := Nat.div_le_self (Nat.log 2 n) 2
    omega : Nat.log 2 n / 2+1 ≤ B)
  rw [← height_log n hn] at c
  exact (save_ok ha c).mono (by omega)

theorem bitsE_ok (m : Mem) (hi : s 0 = H n) (hb : (midSize n+2)^6 ≤ B) :
    Runs m s B 12 (midBits n) bitsE := by
  obtain ⟨hh,hj,_⟩ := mid_words n hb
  have a := slot_ok m 0 hi (by omega : H n ≤ B)
  have b := add_ok a (lit_ok _ _ (by omega : 1 ≤ B)) hh
  have c := div_ok b (lit_ok _ _ (by
    have : 8 ≤ midBits n := by unfold midBits; omega
    omega : 2 ≤ B)) (by decide)
  have h8 : 8 ≤ B := by
    have : 8 ≤ midBits n := by unfold midBits; omega
    omega
  have h := add_ok c (lit_ok _ _ h8) (show (H n+1)/2+8 ≤ B from hj)
  exact h.mono (by decide)

theorem sizeE_ok (m : Mem) (hi : s 0 = midBits n) (hb : (midSize n+2)^6 ≤ B) :
    Runs m s B 3 (midSize n) (op .shl (lit 1) (reg 0)) := by
  obtain ⟨_,hj,hn⟩ := mid_words n hb
  have h1 : 1 ≤ B := by
    have : 8 ≤ midBits n := by unfold midBits; omega
    omega
  have a := slot_ok m 0 hi hj
  have hsh : 1 <<< midBits n ≤ B := by rw [Nat.one_shiftLeft]; exact hn
  have h := op_ok .shl (lit_ok _ _ h1) a hsh
  change Runs m s B _ (1 <<< midBits n) _ at h
  rw [Nat.one_shiftLeft] at h
  exact h.mono (by decide)

def midHeaderTime (n : ℕ) := 16*H n+150+126*(midSize n+1)

theorem mid_header_ok (m : Mem) (hi : s i = n) (hj : s j = d)
    (hn : 0<n) (hB : 2*(n+2) ≤ B) (ha : d+3+(midSize n+1)+(midSize n+1) ≤ B)
    (hb : (midSize n+2)^6 ≤ B) :
    ∃ w, Cmd.Runs m s B (midHeaderTime n) w (midHeader i j) ∧
      Keeps d (3+((midSize n+1)+(midSize n+1))) m w ∧ MidReady w d n := by
  let s1 := push s (H n)
  let s2 := push s1 (midBits n)
  let s3 := push s2 (midSize n)
  have a := heightE_ok m hi hn hB
  have b := bitsE_ok m (s:=s1) rfl hb
  have c := sizeE_ok m (s:=s2) rfl hb
  obtain ⟨w,hw,hk,hr⟩ := mid_store_ok m (s:=s3) (j:=j+3)
    (by change s j = d; exact hj) rfl rfl rfl ha hb
  refine ⟨w,?_,hk,hr⟩
  exact (Cmd.save_ok a (Cmd.save_ok b (Cmd.save_ok c hw))).mono (by
    unfold midHeaderTime
    have h := log_n_le hn
    omega)

end BSV2.RAM.Lookup


