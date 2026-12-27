import BSV2.AppendixGridHorner

/-! A completed column holds one word per physical grid address.
The preprocessing input can be arbitrary memory outside the table. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
open Expr
variable {q : Query} {p : ℕ}

def Column (D : Layout I) (m : Mem) (a : ℕ) (q : Query) :=
  ∀ x, m (a+D.siteKey x) = q.value D x

theorem Column.transfer (hw : Column D m a q)
    (hk : ∀ i < a+total I, w i=m i) : Column D w a q := by
  intro x
  exact (hk (a+D.siteKey x) (Nat.add_lt_add_left (Fin.isLt _) _)).trans (hw x)

theorem Column.read {r t : ℕ} {z : Expr} {x : Address I}
    (hk : Column D m a q) (ha : a+total I ≤ B) (hr : s r = a)
    (hz : Runs m s B t (D.siteKey x) z) :
    Runs m s B (t+3) (q.value D x) (indexE r z) := by
  have hi : D.siteKey x < total I := Fin.isLt _
  have h₁ := Expr.slot_ok m r hr (show a ≤ B by omega)
  have hh := add_ok h₁ hz (by omega)
  exact (Expr.read_ok hh (hk x) (((q.value_lt D x).le).trans
    ((Nat.le_add_left ..).trans ha))).mono (by omega)

def columnRegs (s : Mem) (a N h g G : ℕ) := frame s [h,g,G,a,N]

def fill (q : Query) := stream 3 4 q.scan

def columnTime (N G : ℕ) := 3+N*(4+G*87+7)

theorem fill_ok (q : Query) (s : Mem) (hx : Axes D m h g c)
    (hc : c ≤ a) (ha : a+total I ≤ B) :
    ∃ w, Cmd.Runs m (columnRegs s a (total I) h g G) B
        (columnTime (total I) G) w (fill q) ∧
      Keeps a (total I) m w ∧ Column D w a q := by
  let u := columnRegs s a (total I) h g G
  let f := fun i => if hi : i<total I then q.value D (D.code.symm ⟨i,hi⟩) else 0
  have step (i : ℕ) (hi : i<total I) (v : Mem) (hv : Keeps a i m v) (_ : ArrayAt v a i f) :
      Runs v (push u i) B (4+G*87) (f i) q.scan := by
    have hw := hx.transfer (w:=v) (fun j hj => hv j (Or.inl (hj.trans_le hc)))
    have he : D.siteKey (D.code.symm ⟨i,hi⟩) = i := by
      rw [Layout.siteKey,Equiv.apply_symm_apply]
    simp only [f,hi,dite_true]
    exact q.scan_ok hw (by omega) (by omega) he.symm rfl rfl rfl
  obtain ⟨w,hw,hk,hv⟩ := stream_data (s:=u) (i:=3) (j:=4) ha rfl rfl f step
  refine ⟨w,hw,hk,fun x => ?_⟩
  have hi : D.siteKey x < total I := Fin.isLt _
  rw [hv _ hi]
  simp only [f,Fin.isLt,dite_true,Layout.siteKey,Fin.eta,Equiv.symm_apply_apply]

def atColumn (q : Query) (j : ℕ) :=
  Cmd.call [reg 0,reg 1,reg 2,op .add (reg 3) (op .mul (lit j) (reg 4)),reg 4] (fill q)

theorem atColumn_ok (q : Query) (s : Mem) (hx : Axes D m h g c)
    (hc : c ≤ a) (ha : a+j*total I+total I ≤ B) (hj : j ≤ B) :
    ∃ w, Cmd.Runs m (columnRegs s a (total I) h g G) B
        (14+columnTime (total I) G) w (atColumn q j) ∧
      Keeps (a+j*total I) (total I) m w ∧ Column D w (a+j*total I) q := by
  let u := columnRegs s a (total I) h g G
  have hh := hx.directory.frame
  have hg := hx.gates
  have h₀ := Expr.slot_ok m 0 (s:=u) (x:=h) rfl (show h ≤ B by omega)
  have h₁ := Expr.slot_ok m 1 (s:=u) (x:=g) rfl (show g ≤ B by omega)
  have h₂ := Expr.slot_ok m 2 (s:=u) (x:=G) rfl (show G ≤ B by omega)
  have h₃ := Expr.slot_ok m 3 (s:=u) (x:=a) rfl (show a ≤ B by omega)
  have h₄ := Expr.slot_ok m 4 (s:=u) (x:=total I) rfl (show total I ≤ B by omega)
  have hd := add_ok h₃ (mul_ok (lit_ok _ _ hj) h₄ (by omega)) (by omega)
  obtain ⟨w,hw,hk,hv⟩ := fill_ok q u hx (by omega : c ≤ a+j*total I) ha
  exact ⟨w,Cmd.call_ok (.cons h₀ (.cons h₁ (.cons h₂ (.cons hd (.cons h₄ .nil))))) hw,hk,hv⟩

end BSV2.Appendix.Gen.Emit.Grid
