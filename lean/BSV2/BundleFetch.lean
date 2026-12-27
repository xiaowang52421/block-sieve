import BSV2.BundleOffspring

/-! Reading and decoding the last stack cell before branching. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
variable {n b v D p B q t : ℕ} {m s w : Mem} {f : Forest} {c : Cmd}

def args (s : Mem) (n D p : ℕ) :=
  frame s [p,D,n.sqrt,n,radix n,step n]

def inside (s : Mem) (n D p q : ℕ) (u : Node) :=
  frame (args s n D p) [u.level,u.tail,u.shift,D,pack n u,q]

def unpack (c : Cmd) : Cmd :=
  .save (op .sub (load (reg 0)) (lit 1))
    (.save (load (op .add (op .add (reg 1) (lit 1)) (reg 0)))
      (.call [op .mod (reg 0) (reg 6),
        op .mod (op .div (reg 0) (reg 6)) (reg 6),
        op .div (op .div (reg 0) (reg 6)) (reg 6),reg 3] c))

theorem unpack_ok (h : Fit n b v D p B) (ht : Stack n p (q+1) f m)
    (hu : Node.Sound n v (f q)) (hq : q+1 ≤ 2*n)
    (hc : Cmd.Runs m (inside s n D p q (f q)) B t w c) :
    Cmd.Runs m (args s n D p) B (31+t) w (unpack c) := by
  have hn := h.n_le
  have hf := h.left
  have hr := h.right
  unfold room at hr
  let r := args s n D p
  let x := pack n (f q)
  have A := slot_ok m 0 (B:=B) (s:=r) (x:=p) rfl (by omega)
  have Z := sub_ok (read_ok A ht.1 (by omega)) (lit_ok _ _ (by omega : 1 ≤ B))
  have I := slot_ok m 0 (B:=B) (s:=push r q) (x:=q) rfl (by omega)
  have P := slot_ok m 1 (B:=B) (s:=push r q) (x:=p) rfl (by omega)
  have L := add_ok (add_ok P (lit_ok _ _ (by omega : 1 ≤ B)) (by omega)) I (by omega)
  have hx := fits h.word h.large h.reg.le hu
  have X := read_ok L (ht.2 q (by omega)) hx
  let y := push (push r q) x
  have U := slot_ok m 0 (s:=y) (x:=x) rfl hx
  have V := slot_ok m 6 (s:=y) (x:=radix n) rfl (low h.word)
  have G := slot_ok m 3 (B:=B) (s:=y) (x:=D) rfl (by omega)
  have R := div_ok U V (radix_pos n)
  have M := mod_ok U V (radix_pos n)
  have C := mod_ok R V (radix_pos n)
  have T := div_ok R V (radix_pos n)
  obtain ⟨h₁,h₂,h₃⟩ := decode h.large h.reg.le hu
  change x%radix n = _ at h₁
  change x/radix n%radix n = _ at h₂
  change x/radix n/radix n = _ at h₃
  rw [h₁] at M
  rw [h₂] at C
  rw [h₃] at T
  have HH := Cmd.call_ok (.cons M (.cons C (.cons T (.cons G .nil)))) hc
  exact (Cmd.save_ok Z (Cmd.save_ok X HH)).mono (by omega)

end BSV2.RAM.Packets
