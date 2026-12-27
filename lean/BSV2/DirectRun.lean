import BSV2.DirectScale

/-! Public register interface for a single boundary product. All free
length parameters are the same for every product in the sweep. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr
open Boundary (tau)
variable {n b v D B a r w x y W : ℕ} {m : Mem} {F G : ℕ → ZMod b} {mode : Bool}

def point (s : Mem) (n v D x y a r w : ℕ) :=
  frame s [x,v,n,D,n.sqrt,H n,ell n,y,a,r,w]

def pointArgs (b : ℕ) :=
  [reg 0,Prefix.fieldE 1 (load (reg 3)),reg 3,reg 1,reg 2,reg 4,reg 5,reg 6,
   capE (reg 5) (reg 6),stepE (reg 6),bitsE (reg 6),reg 7,reg 8,reg 9,reg 10,lit b,
   heightE (reg 6),orderE (reg 6),radixE (reg 2),stackE (reg 10) (reg 2)]

def process (mode : Bool) (b : ℕ) := Cmd.call (pointArgs b) (dispatch mode b)
def pointTime (n W v : ℕ) := 100+dispatchTime n W v

theorem Site.process_ok [NeZero b] (z : Site n b D a r w B)
    (d : Data mode n v D x y a r F G m) (hv : v ∈ Boundary.V n n.sqrt W) (s : Mem) :
    ∃ u, Cmd.Runs m (point s n v D x y a r w) B (pointTime n W v) u (process mode b) ∧
      Done n v a w F G m u := by
  let f := point s n v D x y a r w
  have hp := z.asPage d hv
  have hz : Scale n b B := ⟨z.large,z.word⟩
  have hb := z.bounds
  have hh := hz.limits
  have hu := hp.le
  have hd := d.before
  have hm := Nat.sqrt_le_self n
  have hx := supplied_le (B:=B) d.first z.large (by omega) (by omega)
  have X := slot_ok m 0 (s:=f) (x:=x) rfl hx
  have V := slot_ok m 1 (s:=f) (x:=v) rfl (by omega : v≤B)
  have N := slot_ok m 2 (s:=f) (x:=n) rfl (by omega : n≤B)
  have P := slot_ok m 3 (s:=f) (x:=D) rfl (by omega : D≤B)
  have M := slot_ok m 4 (s:=f) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
  have L := slot_ok m 5 (s:=f) (x:=H n) rfl (by omega : H n≤B)
  have E := slot_ok m 6 (s:=f) (x:=ell n) rfl (by omega : ell n≤B)
  have Y := slot_ok m 7 (s:=f) (x:=y) rfl (by omega : y≤B)
  have A := slot_ok m 8 (s:=f) (x:=a) rfl (by omega : a≤B)
  have R := slot_ok m 9 (s:=f) (x:=r) rfl (by omega : r≤B)
  have U := slot_ok m 10 (s:=f) (x:=w) rfl (by omega : w≤B)
  have B' := lit_ok m f z.modFits.base
  obtain ⟨C,S,I,J,O⟩ := hz.scale_values L E
  obtain ⟨G',W'⟩ := hz.addresses z.scratch U N
  have T := hp.count (s:=f) rfl (hp.length (j:=3) rfl) le_rfl
  rw [part_full hp.pos] at T
  have H' : Args m f B 100
      [x,tau v,D,v,n,n.sqrt,H n,ell n,BSV2.Bundle.cap n,step n,bits n,y,a,r,w,b,h n,
        order n,radix n,stackBase n w] (pointArgs b) := by
    exact .cons X (.cons T (.cons P (.cons V (.cons N (.cons M (.cons L (.cons E
      (.cons C (.cons S (.cons I (.cons Y (.cons A (.cons R (.cons U (.cons B'
      (.cons J (.cons O (.cons G' (.cons W' .nil)))))))))))))))))))
  obtain ⟨u,Ru,hu'⟩ := z.dispatch_ok d hv f
  exact ⟨u,Cmd.call_ok H' Ru,hu'⟩

end BSV2.RAM.Packets
