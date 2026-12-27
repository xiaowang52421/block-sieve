import BSV2.RAMLastPrime

/-! One pass over (lo,hi] used both to create empty pages and to append
the residual factor after sieving. Each pass charges the entire address
calculation again, including calls on pages that need no final append. -/
namespace BSV2.RAM.Factors
open Expr Boundary Sieve
variable {n lo hi t d B i v A T : ℕ} {s m : Mem} {c : Cmd}

def empty (i : ℕ) : Cmd :=
  .save (lit 0) (.save (lit 1) (post (i+2) 1 0 0 1 1))

theorem empty_ok (m : Mem) (hi : s i = A) (v : ℕ) (hb : line A v+4 ≤ B) :
    ∃ w, Cmd.Runs m s B 35 w (empty i) ∧ Book w A v 0 ∧ Keeps A (4*v+5) m w := by
  let u := push (push s 0) 1
  have h₀ : line A 0+4 ≤ B := by unfold line at hb ⊢; omega
  have h₁ : 1 ≤ B := by omega
  obtain ⟨w,hw,hp⟩ := post_ok m (s:=u) (a:=0) (x:=1) (y:=1) (p:=0) (e:=0) (i:=i+2) (j:=1) (X:=0) (Y:=0) (P:=1) (E:=1)
    hi rfl rfl rfl rfl rfl h₀ h₁ h₁ (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨w,Cmd.save_ok (lit_ok m s (Nat.zero_le _)) (Cmd.save_ok (lit_ok _ _ h₁) hw),
    book_empty v hp.count hp.row,hp.keeps le_rfl (by unfold line; omega)⟩

def pass (c : Cmd) : Cmd :=
  .repeatN (op .sub (reg 5) (reg 4))
    (.save (op .add (reg 5) (nextE 0)) (.save (pageE 8 5 0) c))

def Pages (d n lo hi : ℕ) (f : ℕ → ℕ) (m : Mem) :=
  ∀ v, lo < v → v ≤ hi → Book m (address d n v) v (f v)

def Needs (d n : ℕ) (f : Option (ℕ → ℕ)) (v : ℕ) (m : Mem) :=
  ∀ g, f = some g → Book m (address d n v) v (g v)

def pageRegs (s : Mem) (n lo hi t d i : ℕ) :=
  let v := lo+(i+1)
  push (push (push (regs s d n lo hi t) i) v) (address d n v)

theorem pass_ok (h : Space n lo hi t d B) (s : Mem) (f : Option (ℕ → ℕ)) (g : ℕ → ℕ)
    (hz : ∀ v, lo < v → v ≤ hi → Needs d n f v m)
    (step : ∀ i < hi-lo, let v := lo+(i+1)
      ∀ u, Needs d n f v u →
        ∃ w, Cmd.Runs u (pageRegs s n lo hi t d i) B T w c ∧ Book w (address d n v) v (g v) ∧
          Keeps (address d n v) (4*v+5) u w) :
    ∃ w, Cmd.Runs m (regs s d n lo hi t) B (6+(hi-lo)*(T+19)) w (pass c) ∧
      Keeps d (span n) m w ∧ Pages d n lo hi g w := by
  let P (i : ℕ) (u : Mem) := Keeps d (span n) m u ∧
    ∀ v, lo < v → v ≤ hi →
      (v ≤ lo+i → Book u (address d n v) v (g v)) ∧ (lo+i < v → Needs d n f v u)
  have base : P 0 m := ⟨Keeps.refl _ _ _,fun v hl hu =>
    ⟨fun he => False.elim (by omega),fun _ => hz _ hl hu⟩⟩
  let z := regs s d n lo hi t
  have hb := (scale_small h.word).2.2
  have hu := h.high
  have hl := h.low
  have a := slot_ok m 5 (s:=z) (x:=hi) rfl (show hi ≤ B by omega)
  have b := slot_ok m 4 (s:=z) (x:=lo) rfl (show lo ≤ B by omega)
  have loop (i : ℕ) (hi' : i < hi-lo) (u : Mem) (hp : P i u) :
      ∃ w, Cmd.Runs u (push z i) B (T+16) w
        (.save (op .add (reg 5) (nextE 0)) (.save (pageE 8 5 0) c)) ∧ P (i+1) w := by
    let v := lo+(i+1)
    have hx : v ≤ n := by unfold v; omega
    have hv : v ≤ hi := by unfold v; omega
    have hr : lo+i < v := by unfold v; omega
    let y := push z i
    have x := slot_ok u 0 (s:=y) (x:=i) rfl (by omega : i ≤ B)
    have l := slot_ok u 5 (s:=y) (x:=lo) rfl (by omega : lo ≤ B)
    have e := add_ok l (add_ok x (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)) (by omega)
    have p := page_ok (s:=push y v) (i:=8) (j:=5) (l:=0) (v:=v) u rfl rfl rfl hx h.pages
    obtain ⟨w,hw,hg,hk⟩ := step i hi' u ((hp.2 v (by omega) hv).2 hr)
    refine ⟨w,(Cmd.save_ok e (Cmd.save_ok p hw)).mono (by omega),hp.1.trans (zone hx hk),?_⟩
    intro y hy hy'
    have hpos : 0 < y := by omega
    have hh := hp.2 y hy hy'
    change (y ≤ v → _) ∧ (v < y → _)
    constructor
    · intro he
      rcases he.eq_or_lt with h'|h'
      · subst y; exact hg
      · exact book_else h'.ne' hk hx hpos (by omega) (hh.1 (by unfold v at h'; omega))
    · intro he g' hf
      exact book_else he.ne hk hx hpos (by omega) (hh.2 (by omega) g' hf)
  obtain ⟨w,hw,hk,hp⟩ := Cmd.repeat_const (sub_ok a b) P base loop
  exact ⟨w,hw.mono (le_of_eq (by ring)),hk,fun v hl' hu' => (hp v hl' hu').1 (by omega)⟩

end BSV2.RAM.Factors
