import BSV2.BundleSheet

/-! The root word, output address and all arguments of the single-root
traversal are formed by a fixed expression list at each loop iteration. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr
variable {n b v D p B a o r k t i j x : ℕ} {m s : Mem} {e g : Expr} {u : Node}

def nodeE (rev : Bool) :=
  encode (reg 5) (reg 9) (tailE false (reg 0))
    (if rev then lit 0 else tailE true (reg 0))
def nodeAt (rev : Bool) (n v k : ℕ) :=
  if rev then backNode n v k else forwardNode n v k

theorem node_ok (rev : Bool) (h : Fit n b v D p B) (hp : Factors.Book m D v v)
    (hk : k<rootCount n v) (s : Mem) (a o r : ℕ) :
    Runs m (sheetAt s n v D p a o r k) B (19+2*pickTime n)
      (pack n (nodeAt rev n v k)) (nodeE rev) := by
  let z := sheetAt s n v D p a o r k
  have hb := h.n_le
  have ht := (h.reg.length_bound n).2.1
  have hd := (cutRank_le n v).trans (h.asPage hp).depth
  have I := slot_ok m 0 (s:=z) (x:=k) rfl (by omega : k≤B)
  have W := slot_ok m 5 (s:=z) (x:=radix n) rfl (low h.word)
  have D' := slot_ok m 9 (s:=z) (x:=cutRank n v) rfl (by omega : cutRank n v≤B)
  have C := tail_ok h hp false rfl rfl I hk
  have O := tail_ok h hp true rfl rfl I hk
  cases rev with
  | false =>
    have hw := fits h.word h.large h.reg.le (forward_sound h.large h.reg.toOrdinary hk)
    exact (encode_ok hw W D' C O).mono (by omega)
  | true =>
    have hw := fits h.word h.large h.reg.le (back_sound h.large h.reg.toOrdinary hk)
    exact (encode_ok hw W D' C (lit_ok _ _ (Nat.zero_le _))).mono (by omega)

def rootArgs (g e : Expr) := [reg 2,reg 1,reg 4,reg 3,reg 5,reg 6,reg 7,g,reg 13,e,reg 8,reg 15]

theorem args_ok (h : Fit n b v D p B) (ha : a≤B) (hr : r≤B)
    (hg : Runs m (sheetAt s n v D p a o r k) B i (pack n u) g)
    (he : Runs m (sheetAt s n v D p a o r k) B j x e) :
    Args m (sheetAt s n v D p a o r k) B (2+ (2+ (2+ (2+ (2+ (2+ (2+
        (i+1+(2+(j+1+(2+(2+0))))))))))))
      [p,D,n.sqrt,n,radix n,step n,ell n+1,pack n u,a,x,bits n,r] (rootArgs g e) := by
  let z := sheetAt s n v D p a o r k
  have hb := h.n_le
  have hd := h.page
  have hp := h.right
  obtain ⟨hl,ht,_,_⟩ := h.params
  have hs := Nat.sqrt_le_self n
  have P := slot_ok m 2 (s:=z) (x:=p) rfl (by omega : p≤B)
  have D' := slot_ok m 1 (s:=z) (x:=D) rfl (by omega : D≤B)
  have M := slot_ok m 4 (s:=z) (x:=n.sqrt) rfl (by omega : n.sqrt≤B)
  have N := slot_ok m 3 (s:=z) (x:=n) rfl (by omega : n≤B)
  have W := slot_ok m 5 (s:=z) (x:=radix n) rfl (low h.word)
  have J := slot_ok m 6 (s:=z) (x:=step n) rfl (by omega : step n≤B)
  have E := slot_ok m 7 (s:=z) (x:=ell n+1) rfl h.cap_bound.2.2
  have A := slot_ok m 13 (s:=z) (x:=a) rfl ha
  have L := slot_ok m 8 (s:=z) (x:=bits n) rfl (by omega : bits n≤B)
  have R := slot_ok m 15 (s:=z) (x:=r) rfl hr
  exact .cons P (.cons D' (.cons M (.cons N (.cons W (.cons J (.cons E
    (.cons hg (.cons A (.cons he (.cons L (.cons R .nil)))))))))))

end BSV2.RAM.Packets
