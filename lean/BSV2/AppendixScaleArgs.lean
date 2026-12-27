import BSV2.AppendixScaleCode

/-! Calls in a row traverse no axes. The precomputed source is loaded
once in each direction. -/
namespace BSV2.Appendix.Product.Machine.Scale
open Finset RAM RAM.Expr RAM.Planes Tensor ShortCost
variable {b B L U l N n k a d p t u h r q w j i F G : ℕ}
  {m s v z : Mem} {P : Polynomial (ZMod b)}
variable {E X : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {T : Mono X E} {C : X ≃ Fin N}
  {A : X × Fin U → V b L}

namespace Ready
variable (env : Ready b B L l U N a d t p u h)
include env


theorem args [NeZero b] (s : Mem) (rev : Bool) (i : X) (hc : Deck W C T m t p) :
    let g := stamp s L U N a d t p u h rev (C i).val
    Args m g B 33 [L,U,a,d,p+(C i).val*U,u+(C (src T rev i)).val*U,h+N*U,rev.toNat]
      calcArgs ∧ Args m g B 21 [U,h+N*U+U,h+(C (dst T rev i)).val*U] moveArgs := by
  let g := stamp s L U N a d t p u h rev (C i).val
  obtain ⟨hn,hu,h₂,hh⟩ := env.limits
  have ha := env.inverse
  have hd := env.front
  have hp := env.scales
  have hx := env.data
  have := row_end p C i U
  have := row_end u C (src T rev i) U
  have := row_end h C (dst T rev i) U
  have c₀ := slot_ok m 0 (s:=g) (x:=(C i).val) rfl (show (C i).val≤B by omega)
  have c₁ := slot_ok m 1 (s:=g) (x:=L) rfl env.fit.space.lanes
  have c₂ := slot_ok m 2 (s:=g) (x:=U) rfl hu
  have c₃ := slot_ok m 3 (s:=g) (x:=N) rfl hn
  have c₄ := slot_ok m 4 (s:=g) (x:=a) rfl (show a≤B by omega)
  have c₅ := slot_ok m 5 (s:=g) (x:=d) rfl (show d≤B by omega)
  have c₇ := slot_ok m 7 (s:=g) (x:=p) rfl (show p≤B by omega)
  have c₈ := slot_ok m 8 (s:=g) (x:=u) rfl (show u≤B by omega)
  have c₉ := slot_ok m 9 (s:=g) (x:=h) rfl (show h≤B by omega)
  have c₁₀ := slot_ok m 10 (s:=g) (x:=rev.toNat) rfl
    (show rev.toNat≤B by cases rev <;> simp;omega)
  obtain ⟨si,di⟩ := env.indices s rev i hc
  have save := add_ok c₉ (mul_ok c₃ c₂ (by omega)) (by omega)
  have x := add_ok c₇ (mul_ok c₀ c₂ (by omega)) (by omega)
  have y := add_ok c₈ (mul_ok si c₂ (by omega)) (by omega)
  have z := add_ok c₉ (mul_ok di c₂ (by omega)) (by omega)
  exact ⟨.cons c₁ (.cons c₂ (.cons c₄ (.cons c₅ (.cons x (.cons y
    (.cons save (.cons c₁₀ .nil))))))),.cons c₂ (.cons (add_ok save c₂ hh) (.cons z .nil))⟩

theorem single_ok [Fact (1<b)] [NeZero L] (s : Mem) (rev : Bool) (i : X)
    (ht : Tables m a d U W.relation) (hc : Deck W C T m t p) (hx : Data C m u A) :
    ∃ v z, Cmd.Runs m (stamp s L U N a d t p u h rev (C i).val)
          B (service b U) z (single b l) ∧ Keeps (h+N*U) (constSize U) m v ∧
      Keeps (h+(C (dst T rev i)).val*U) U v z ∧
      Vector z (h+(C (dst T rev i)).val*U) (value W T rev A i) := by
  let g := stamp s L U N a d t p u h rev (C i).val
  have ag := (env.args s rev i hc).1
  obtain ⟨v,hv,hk,hxv⟩ := constant_ok (env.cell C T rev i) g rev env.total
    ht (hc.coeff i) (hx (src T rev i))
  have r₁ := Cmd.call_ok ag hv
  have hc' := hc.transfer hk (env.source.trans (Nat.le_add_right ..))
    (env.scales.trans (Nat.le_add_right ..))
  have hg := (env.args s rev i hc').2
  have hl := row_end h C (dst T rev i) U
  have he := env.total
  unfold constSize extSize at he
  obtain ⟨z,hz,kz,hy⟩ := copy_ok (h:=h+(C (dst T rev i)).val*U) g env.fit.space
    (by omega) (by omega) (Or.inr (by omega)) hxv
  have r₂ := Cmd.call_ok hg hz
  refine ⟨v,z,(Cmd.seq_ok r₁ r₂).mono (by unfold service;omega),hk,kz,?_⟩
  have hu := (env.cell C T rev i).order
  have eq : extensionResult W.relation rev (spread L (W.encode (T.scale i)))
      (row A (src T rev i)) = value W T rev A i := by
    funext j r
    have h := act_lanes W hu rev (spread L (W.encode (T.scale i))) (row A (src T rev i)) r
    rw [show lane (spread L (W.encode (T.scale i))) r=W.encode (T.scale i) by rfl,
      W.decode_encode] at h
    exact congrFun h j
  rwa [← eq]

end Ready

end BSV2.Appendix.Product.Machine.Scale
