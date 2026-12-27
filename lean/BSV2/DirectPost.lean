import BSV2.DirectCall

/-! The exceptional branch posts one scalar at rank zero for each
requested divisor t. For t beyond the input range no store is made. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr
open Boundary (tau)
open Prefix (capacity Legal Account total)
variable {n b v D B a r w x y i t W : ℕ} {m : Mem} {F G : ℕ → ZMod b} {mode : Bool}

def deliver (mode : Bool) (b : ℕ) : Cmd :=
  .branch (op .lt (reg 7) (reg 0)) .skip
    (Prefix.postCell (reg 15) (firstCell (reg 14) (reg 6) (reg 0)) (localE mode b))

def scalarStep (mode : Bool) (b : ℕ) : Cmd :=
  .save (query false (reg 0) (reg 3)) (deliver mode b)

def directStepTime (n v : ℕ) := 45+directTime n+coeffTime n v

theorem Site.deliver_ok [NeZero b] (z : Site n b D a r w B)
    (d : Data mode n v D x y a r F G m) (hv : v ∈ Boundary.V n n.sqrt W)
    (ht : t ∈ v.divisors) (s : Mem) (i : ℕ) :
    ∃ u, Cmd.Runs m (push (push (sample s n b v D x y a r w) i) t)
        B (40+coeffTime n v) u (deliver mode b) ∧
      Keeps a (capacity n) m u ∧ Account b n a u ∧
      ∀ j ≤ n.sqrt, total b n a u j = total b n a m j + oneTerm v F G t j := by
  let f := push (push (sample s n b v D x y a r w) i) t
  have hp := z.asPage d hv
  have hb := z.bounds
  have hs := Nat.sqrt_le_self n
  have hy := (Nat.le_of_dvd hp.pos (Nat.dvd_of_mem_divisors ht)).trans hp.le
  have M := slot_ok m 7 (s:=f) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
  have T := slot_ok m 0 (s:=f) (x:=t) rfl (by omega : t≤B)
  have H := lt_ok M T (by omega)
  by_cases h : n.sqrt<t
  · rw [ite_eq_left h] at H
    have S : Cmd.Runs m f B 1 m .skip := Trace.good_pay _ (Nat.zero_le B) _
    refine ⟨m,(Cmd.yes_ok H one_ne_zero S _).mono (by omega),fun _ _ => rfl,d.table,fun j hj => ?_⟩
    rw [oneTerm,ite_eq_right (by omega : t ≠ j),add_zero]
  · rw [ite_eq_right h] at H
    have hh : Legal n t 0 := ⟨mem_initial.mpr ⟨Nat.pos_of_mem_divisors ht,by omega⟩,Nat.zero_le _⟩
    have N := slot_ok m 6 (s:=f) (x:=n) rfl (by omega : n≤B)
    have A := slot_ok m 14 (s:=f) (x:=a) rfl (by omega : a≤B)
    have R := slot_ok m 15 (s:=f) (x:=r) rfl (by omega : r≤B)
    have L := firstCell_ok hb.2.2.1 hh A N T
    have C := z.local_ok d hv ht s i
    have he := scalar_clean z.large (dirMul F G (v/t))
    have P := Prefix.post_ok z.large d.table hh hb.2.2.2.1 d.trim L C R he
    have ht' := d.table.posted z.large hh he
    refine ⟨_,(Cmd.no_ok H _ P).mono (by omega),Prefix.post_keeps hh _ _ _ _,ht'.1,fun j _ => ?_⟩
    rw [ht'.2 j,scalar_give z.large hh.pos]
    rfl

theorem Site.scalarStep_ok [NeZero b] (z : Site n b D a r w B)
    (d : Data mode n v D x y a r F G m) (hv : v ∈ Boundary.V n n.sqrt W)
    (hi : i<tau v) (s : Mem) :
    ∃ u, Cmd.Runs m (push (sample s n b v D x y a r w) i) B (directStepTime n v) u
        (scalarStep mode b) ∧
      Keeps a (capacity n) m u ∧ Account b n a u ∧
      ∀ j ≤ n.sqrt, total b n a u j = total b n a m j + oneTerm v F G (divisor v i) j := by
  let f := push (sample s n b v D x y a r w) i
  have hp := z.asPage d hv
  have hb := hp.room
  have ht : tau v ≤ n := (Nat.card_divisors_le_self v).trans hp.le
  have I := slot_ok m 0 (s:=f) (x:=i) rfl (by omega : i≤B)
  have A := slot_ok m 3 (s:=f) (x:=D) rfl (by omega : D≤B)
  have Q : Runs m f B (4+directTime n) (divisor v i) (query false (reg 0) (reg 3)) :=
    query_ok hp (full_budget hv) false I A
  obtain ⟨u,U,hu⟩ := z.deliver_ok d hv (divisor_mem hp.pos hi) s i
  exact ⟨u,(Cmd.save_ok Q U).mono (by unfold directStepTime; omega),hu⟩

end BSV2.RAM.Packets
