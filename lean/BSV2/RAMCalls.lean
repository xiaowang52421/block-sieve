import BSV2.RAMAddresses

/-! The two calls read their endpoints and page bases from registers.
Addresses below the start of the arrays are preserved. -/
namespace BSV2.RAM.Preparation
open Expr Lookup Factors Sieve
variable {n d S i j lo hi a B : ℕ} {m w : Mem} {e : Expr}

def invoke (i j : ℕ) (e : Expr) : Cmd :=
  .save (reg i) (.save (reg (j+1)) (.save e (.save (reg 13)
    (.save (reg 13) (.save (reg 12) (.save (reg 11) factor))))))

def lower : Cmd := invoke 4 7 (lit 0)
def upper : Cmd := invoke 2 10 (reg 2)
def segments : Cmd := .seq lower upper

theorem invoke_ok (s : Mem) (hf : Primes m (bitmapBase d n) n.sqrt) (hh : 2048 ≤ H n)
    (h : Factors.Space n lo hi (bitmapBase d n) a B)
    (ha : fullRegs s d n S i = a) (hj : fullRegs s d n S j = hi)
    (he : Runs m (push (push (fullRegs s d n S) a) hi) B 1 lo e) :
    ∃ w, Cmd.Runs m (fullRegs s d n S) B (14+duration n lo hi) w (invoke i j e) ∧
      Keeps a (span n) m w ∧ Complete w a n lo hi := by
  let u := fullRegs s d n S
  let b := push u a
  let r := push (push b hi) lo
  let p := push r n
  let q := push p (H n)
  let f := push q n.sqrt
  have hn := (scale_small h.word).2.2
  have hm := Nat.sqrt_le_self n
  have hH := height_le h.positive
  have hg := h.high
  have hb := h.pages
  have ht := h.bitmap
  have a₀ := slot_ok m i ha (by omega : a ≤ B)
  have a₁ := slot_ok m (j+1) (s:=b) hj (by omega : hi ≤ B)
  have a₂ := slot_ok m 13 (s:=r) (x:=n) rfl (by omega : n ≤ B)
  have a₃ := slot_ok m 13 (s:=p) (x:=H n) rfl (by omega : H n ≤ B)
  have a₄ := slot_ok m 12 (s:=q) (x:=n.sqrt) rfl (by omega : n.sqrt ≤ B)
  have a₅ := slot_ok m 11 (s:=f) (x:=bitmapBase d n) rfl (by omega : bitmapBase d n ≤ B)
  obtain ⟨w,hw,hp⟩ := factor_ok u h hf hh
  exact ⟨w,(Cmd.save_ok a₀ (Cmd.save_ok a₁ (Cmd.save_ok he (Cmd.save_ok a₂ (Cmd.save_ok a₃
    (Cmd.save_ok a₄ (Cmd.save_ok a₅ hw))))))).mono (by omega),hp⟩

theorem lower_ok (s : Mem) (hf : Primes m (bitmapBase d n) n.sqrt) (hh : 2048 ≤ H n)
    (hn : 0 < n) (hw : (n+2)^3 ≤ B) (hd : limitAddr d n ≤ B) :
    ∃ w, Cmd.Runs m (fullRegs s d n S) B (14+duration n 0 n.sqrt) w lower ∧
      Keeps (bottom d n) (span n) m w ∧ Complete w (bottom d n) n 0 n.sqrt := by
  have h : bottom d n+span n ≤ B := (Nat.le_add_right _ _).trans hd
  have he := bottom_eq d n
  have hs : Factors.Space n 0 n.sqrt (bitmapBase d n) (bottom d n) B :=
    ⟨⟨hn,Nat.zero_le _,Nat.sqrt_le_self _,by omega,hw⟩,he.ge,h⟩
  exact invoke_ok (i:=4) (j:=7) s hf hh hs rfl rfl (lit_ok _ _ (Nat.zero_le _))

theorem upper_ok (s : Mem) (hf : Primes m (bitmapBase d n) n.sqrt) (hh : 2048 ≤ H n)
    (hn : 0 < n) (hw : (n+2)^3 ≤ B) (hd : limitAddr d n ≤ B) :
    ∃ w, Cmd.Runs m (fullRegs s d n S) B (14+duration n (n-width n S) n) w upper ∧
      Keeps (top d n) (span n) m w ∧ Complete w (top d n) n (n-width n S) n := by
  have ht : bitmapBase d n+(n.sqrt+1) ≤ top d n := by
    rw [← bottom_eq]; exact Nat.le_add_right _ _
  have hs : Factors.Space n (n-width n S) n (bitmapBase d n) (top d n) B :=
    ⟨⟨hn,Nat.sub_le _ _,le_rfl,ht.trans ((Nat.le_add_right _ _).trans hd),hw⟩,ht,hd⟩
  exact invoke_ok (i:=2) (j:=10) s hf hh hs rfl rfl
    (slot_ok _ 2 (x:=n-width n S) rfl ((Nat.sub_le ..).trans
      ((Nat.le_add_right n 2).trans (scale_small hw).2.2)))

end BSV2.RAM.Preparation
