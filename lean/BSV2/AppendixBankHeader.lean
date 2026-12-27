import BSV2.AppendixBankProgram

/-! Two header words make all later address computations constant
time. They hold v and K, so no replay computes a logarithm or calls the
selector. The memory before and after the installation is arbitrary. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
attribute [local instance] part_ne
variable {S c : ℕ} (D : Suite A) (M : ∀ q, Component A q)

def length (b n S : ℕ) := 2+area b n S

structure Header (m : Mem) (t v K : ℕ) : Prop where
  cap : m t=v
  high : m (t+1)=K

structure Cache (n S t : ℕ) (m : Mem) : Prop where
  head : Header m t (ell n) (topWidth (ell n) S)
  pages : allSaved D n S (t+2) m

theorem Cache.left (h : Cache D n S t m) (hk : Keeps a d m w)
    (he : t+length b n S ≤ a) : Cache D n S t w := by
  unfold length at he
  exact ⟨⟨(hk _ (Or.inl (by omega))).trans h.head.cap,
    (hk _ (Or.inl (by omega))).trans h.head.high⟩,allSaved.left D h.pages hk (by omega)⟩

theorem Cache.right (h : Cache D n S t m) (hk : Keeps a d m w)
    (he : a+d ≤ t) : Cache D n S t w := by
  exact ⟨⟨(hk _ (Or.inr he)).trans h.head.cap,
    (hk _ (Or.inr (by omega))).trans h.head.high⟩,allSaved.right D h.pages hk (by omega)⟩

def header : Cmd :=
  .seq (.store (.reg 2) (.reg 1))
    (.store (.op .add (.reg 2) (.lit 1)) (.save (limitExpr (.reg 1) (.reg 0)) (floorE 0)))

theorem header_ok (h : Large n S) (hb : (n+2)^3 ≤ B) (ht : t+2 ≤ B) (m s : Mem) :
    ∃ w, Cmd.Runs m (params s t (ell n) S) B (8*topWidth (ell n) S+51) w header ∧
      Keeps t 2 m w ∧ Header w t (ell n) (topWidth (ell n) S) := by
  let u := params s t (ell n) S
  let g := write m t (ell n)
  let a := push u (limit (ell n) S)
  have h₁ := h.S_le
  have h₂ := h.ell_le
  have h₃ := (scale_small hb).2.1
  have h₄ := Large.limit_le n S
  have h₅ : 2^(ell n^8) ≤ S := h.padded
  have first := Cmd.store_ok (Expr.slot_ok m 2 (s:=u) (x:=t) rfl (show t ≤ B by omega))
    (Expr.slot_ok m 1 (s:=u) (x:=ell n) rfl (show ell n ≤ B by omega))
  have rv := Expr.slot_ok g 1 (s:=u) (x:=ell n) rfl (show ell n ≤ B by omega)
  have rs := Expr.slot_ok g 0 (s:=u) (x:=S) rfl (show S ≤ B by omega)
  have rt := Expr.slot_ok g 2 (s:=u) (x:=t) rfl (show t ≤ B by omega)
  have ra := Expr.add_ok rt (Expr.lit_ok _ _ (by omega : 1 ≤ B)) (by omega)
  have rn := limit_ok rv rs (by omega)
  have rk := floor_ok g (B:=B) (s:=a) (i:=0) (x:=limit (ell n) S) rfl h.limit_pos (by omega)
  have second := Cmd.store_ok ra (Expr.save_ok rn rk)
  refine ⟨_,(Cmd.seq_ok first second).mono (by unfold topWidth;omega),?_,?_⟩
  · exact ((Keeps.refl t 0 m).write_next _).write_next _
  · constructor <;> simp [g,write,topWidth]

def install : Cmd :=
  .seq header (.call [.reg 0,.reg 1,.op .add (.reg 2) (.lit 2)] (build D M))

def total (n S : ℕ) := 8*topWidth (ell n) S+59+buildTime D M n S

theorem install_ok (hc : Checked D M n S (t+2) B) (h : Large n S)
    (hb : (n+2)^3 ≤ B) (s m : Mem) :
    ∃ w, Cmd.Runs m (params s t (ell n) S) B (total D M n S) w (install D M) ∧
      Keeps t (length b n S) m w ∧ Cache D n S t w := by
  have ht : t+2 ≤ B := (Nat.le_add_right ..).trans hc.range
  obtain ⟨v,hv,hk,h0⟩ := header_ok h hb ht m s
  let u := params s t (ell n) S
  obtain ⟨w,hw,hkw,h1⟩ := build_ok D M hc h hb u v
  have h₂ := h.S_le
  have h₃ := h.ell_le
  have h₄ := (scale_small hb).2.1
  have re := Expr.slot_ok v 1 (s:=u) (x:=ell n) rfl (show ell n ≤ B by omega)
  have rs := Expr.slot_ok v 0 (s:=u) (x:=S) rfl (show S ≤ B by omega)
  have rt := Expr.slot_ok v 2 (s:=u) (x:=t) rfl (show t ≤ B by omega)
  have ra := Expr.add_ok rt (Expr.lit_ok _ _ (by omega : 2 ≤ B)) ht
  have he := Cmd.call_ok (.cons rs (.cons re (.cons ra .nil))) hw
  exact ⟨w,(Cmd.seq_ok hv he).mono (by unfold total;omega),hk.adjacent hkw,
    ⟨⟨(hkw _ (Or.inl (by omega))).trans h0.cap,
      (hkw _ (Or.inl (by omega))).trans h0.high⟩,h1⟩⟩

end BSV2.Appendix.Gen.Emit.Bank
