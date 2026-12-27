import BSV2.AppendixRepairScript

/-! Relabelling the single-column alphabet acts instruction by instruction.
No table depending on the recursion depth is introduced. -/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K X Y I J O : Type} [CommRing K] [Fintype X] [Fintype Y] {l n : ℕ}

def transfer (r : Y ≃ X) (e : X ≃ Split X l) : Y ≃ Split Y l :=
  let u := finCongr (congrArg (· / l) (Fintype.card_congr r).symm)
  (r.trans e).trans (u.prodCongr (Equiv.refl _))

def transport (r : Y ≃ X) (p : Sparse K X) : Sparse K Y :=
  ⟨(p.val.1.submatrix r r,fun q => r.symm (p.val.2 (r q.1,r q.2))),by
    intro i j a b h1 h2 h3
    have h := p.property (r i) (r j) (r a) (r b) h1 h2 (r.symm.injective h3)
    exact ⟨r.injective h.1,r.injective h.2⟩⟩

def relabel (r : Y ≃ X) (w : Op K X l) : Op K Y l :=
  w.map id (Sum.map (transport r) (transfer r))

def renamed (r : Y ≃ X) (g : Instr K X l I) : Instr K Y l I := (relabel r g.1,g.2)

theorem axis_transfer (F : Phase K l) (r : Y ≃ X) (e : X ≃ Split X l) :
    axis F (transfer r e) = (axis F e).submatrix r r := by
  ext i j
  simp [axis,transfer,cartesian,Matrix.one_apply]

omit [Fintype X] [Fintype Y] in
theorem take_relabel (r : Y ≃ X) {f : ℕ} (x : RowsAt K Y I f) (i : Option I) :
    takeRow (fun a => x a ∘ (columnsEquiv r f).symm) i =
      takeRow x i ∘ (columnsEquiv r f).symm := by cases i <;> rfl

theorem gate_relabel (F : Phase K l) (r : Y ≃ X) (f : ℕ) (g : Instr K X l I)
    (x : RowsAt K Y I f) (y : Columns f Y) :
    runGate F f (renamed r g) x y =
      runGate F f g (fun a => x a ∘ (columnsEquiv r f).symm) (columnsEquiv r f y) := by
  rw [runGate,runGate,take_relabel,take_relabel]
  rcases g with ⟨(w|(p|e)),i,j⟩
  · simp [renamed,relabel,applyOp]
  · change (power (p.val.1.submatrix r r) f).mulVec (takeRow x i) y =
      (power p.val.1 f).mulVec (takeRow x i ∘ (columnsEquiv r f).symm) (columnsEquiv r f y)
    rw [power_submatrix,submatrix_mulVec_equiv]
    rfl
  · change (power (axis F (transfer r e)) f).mulVec (takeRow x i) y =
      (power (axis F e) f).mulVec (takeRow x i ∘ (columnsEquiv r f).symm) (columnsEquiv r f y)
    rw [axis_transfer,power_submatrix,submatrix_mulVec_equiv]
    rfl

def Script.reindex {I : Type} (r : Y ≃ X) : Script K X l I O → Script K Y l I O
  | .done s => .done s
  | .put g p => .put (renamed r g) (p.reindex r)

theorem Script.calls_reindex (P : Script K X l I O) (r : Y ≃ X) :
    (P.reindex r).calls = P.calls := by
  induction P with
  | done => rfl
  | put g p ih =>
    rw [reindex,calls,calls,ih]
    rcases g with ⟨(_|(_|_)),_,_⟩ <;> rfl

theorem Script.run_reindex (P : Script K X l I O) (r : Y ≃ X) (F : Phase K l)
    (f : ℕ) (x : RowsAt K Y I f) (o : O) (y : Columns f Y) :
    (P.reindex r).run F f x o y =
      P.run F f (fun a => x a ∘ (columnsEquiv r f).symm) o (columnsEquiv r f y) := by
  induction P with
  | done s =>
    simp only [reindex,run,wire,take_relabel,Function.comp_apply,Equiv.symm_apply_apply]
  | put g p ih =>
    rw [reindex,run,run,ih]
    congr 3
    funext i z
    cases i with
    | some => rfl
    | none =>
      change runGate F f (renamed r g) x ((columnsEquiv r f).symm z) = _
      rw [gate_relabel,Equiv.apply_symm_apply]
      rfl

def Applies (F : Phase K l) (J : Type) (A : Matrix X X K) (n : ℕ) :=
  Has F (X:=X) (I:=J) (fun f x j => (power A f).mulVec (x j)) n

namespace Applies
variable {F : Phase K l} {A : Matrix X X K} [Fintype J]

omit [Fintype J] in
theorem relab (h : Applies F J A n) (r : Y ≃ X) :
    Applies F J (A.submatrix r r) n := by
  obtain ⟨P,hp,he⟩ := h
  refine ⟨P.reindex r,by rw [Script.calls_reindex];exact hp,fun f => ?_⟩
  funext x o y
  rw [Script.run_reindex,he]
  dsimp only
  rw [power_submatrix,submatrix_mulVec_equiv]
  rfl

theorem before (h : Applies F J A n) {D : Matrix X X K} (hd : Path F 0 D) :
    Applies F J (A*D) n := by
  have ht := Has.seq (hd.copies (I:=J)) h
  rw [mul_zero,zero_add] at ht
  exact ht.congr fun _ _ _ _ => by rw [power_mulVec]

theorem after (h : Applies F J A n) {D : Matrix X X K} (hd : Path F 0 D) :
    Applies F J (D*A) n := by
  have ht := Has.seq h (hd.copies (I:=J))
  rw [mul_zero,add_zero] at ht
  exact ht.congr fun _ _ _ _ => by rw [power_mulVec]

omit [Fintype J] in
theorem unwrap {r : X ≃ Y} {D : Matrix Y Y K} (h : Applies F J (D.submatrix r r) n) :
    Applies F J D n := by
  have h1 := h.relab r.symm
  rwa [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] at h1

theorem reindex (h : Applies F J A n) (r s : Y ≃ X) :
    Applies F J (A.submatrix r s) n := by
  classical
  let u := fun y => r.symm (s y)
  have hm := ((h.relab r).before (thin_scatter F u)).after (thin_sel F (id : Y → Y))
  rw [selected_matrix,submatrix_submatrix] at hm
  have he : r ∘ u = s := by funext y; simp [u]
  rwa [he,Function.comp_id] at hm

omit [Fintype J] in
theorem rows (h : Applies F J A n) (e : I ≃ J) : Applies F I A n := by
  have he := (Has.input h e.symm).post e
  exact he.congr fun _ _ _ _ => by simp

end Applies
end BSV2.Appendix.Gen
