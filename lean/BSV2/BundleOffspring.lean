import BSV2.BundleStackCode

/-! Expanding the last stack entry overwrites that entry. The parent
has already been saved in registers before any child is written. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
variable {n B b v D p q j : ℕ} {m s : Mem} {u : Node} {f : Forest}

theorem Fit.facts (h : Fit n b v D p B) (hu : Node.Sound n v u) (he : 0<u.level) :
    0 < prime v u.level ∧ prime v u.level ≤ n ∧
    exponent v u.level ≤ n ∧ exponent v u.level ≤ 80*ell n := by
  have hd := hu.depth
  generalize u.level = i at *
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  exact ⟨(part_after hd).prime.pos,h.prime_le hd,h.exp_le hd,h.reg.small i hd⟩

def childTime (n : ℕ) := 24+480*ell n

theorem offspring_ok (h : Fit n b v D p B) (hu : Node.Sound n v u)
    (he : 0<u.level) (hj : j<Node.arity v u) (m s : Mem) (rev : Bool) (addr : ℕ) :
    Runs m (push (childRegs s n v u addr) j) B (childTime n)
      (pack n (Node.kid rev n v u j)) (offspring rev) := by
  let r := push (childRegs s n v u addr) j
  let val := if rev then exponent v u.level-j else j
  have hn := h.n_le
  have hb := low h.word
  have hb' : 3*n ≤ B := by unfold radix at hb; omega
  have hw := hu.child rev he hj
  obtain ⟨hp,hp',ha,hs⟩ := h.facts hu he
  obtain ⟨hi,hc,hx⟩ := hu.bounds h.large h.reg.le
  have hu' := hw.bounds h.large h.reg.le
  have hj' : j ≤ exponent v u.level := Nat.le_of_lt_succ hj
  have J := slot_ok m 0 (s:=r) (B:=B) (x:=j) rfl (by omega)
  have C := slot_ok m 3 (s:=r) (B:=B) (x:=u.tail) rfl (by omega)
  have W := slot_ok m 1 (s:=r) (B:=B) (x:=radix n) rfl hb
  have I := slot_ok m 2 (s:=r) (B:=B) (x:=u.level-1) rfl (by omega)
  have X := slot_ok m 4 (s:=r) (B:=B) (x:=u.shift) rfl (by omega)
  have A := slot_ok m 6 (s:=r) (B:=B) (x:=exponent v u.level) rfl (by omega)
  have G := slot_ok m 7 (s:=r) (B:=B) (x:=Prefix.jump n v (u.level-1)) rfl
    ((h.hop hu he).trans (by omega))
  have T : Runs m r B 4 val (if rev then op .sub (reg 6) (reg 0) else reg 0) := by
    cases rev
    · exact J.mono (by decide)
    · exact sub_ok A J
  have HH : u.shift+val*Prefix.jump n v (u.level-1) ≤ B := hu'.2.2.trans hb'
  have Y := add_ok X (mul_ok T G (by omega)) HH
  have HP := timesPow_ok (i:=5) (x:=prime v u.level) (d:=j) (a:=u.tail) (s:=r) (B:=B) rfl hp (hp'.trans (by omega)) J C (hu'.2.1.trans (by omega))
  exact (encode_ok (fits h.word h.large h.reg.le hw) W I HP Y).mono (by unfold childTime; omega)

def expand (rev : Bool) := stream 7 8 (offspring rev)
def expandTime (n : ℕ) := 3+(80*ell n+1)*(childTime n+7)

theorem expand_ok (h : Fit n b v D p B) (hu : Node.Sound n v u)
    (he : 0<u.level) (m s : Mem) (rev : Bool) {addr : ℕ}
    (ha : addr+Node.arity v u ≤ B) :
    ∃ w, Cmd.Runs m (childRegs s n v u addr) B (expandTime n) w (expand rev) ∧
      Keeps addr (Node.arity v u) m w ∧
      ArrayAt w addr (Node.arity v u) (fun j => pack n (Node.kid rev n v u j)) := by
  obtain ⟨w,hc,hk,hw⟩ := stream_data (i:=7) (j:=8) (s:=childRegs s n v u addr)
    (m:=m) ha rfl rfl (fun j => pack n (Node.kid rev n v u j))
    (fun _ hj w _ _ => offspring_ok h hu he hj w s rev addr)
  have hb := Nat.succ_le_succ (h.facts hu he).2.2.2
  exact ⟨w,hc.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _),hk,hw⟩

end BSV2.RAM.Packets
