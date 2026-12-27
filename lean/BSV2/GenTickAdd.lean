import BSV2.GenTickRelease

/-! Effective composition of reversible adders by four updates with
one borrowed bank. The signs are implemented by two diagonal ticks. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

open Matrix Function
variable [∀ x, Fintype (I x)] {c : A → ℕ}
  {M : ∀ x, Matrix (J x) (I x) (AdjoinRoot (Q x))}
  {N : ∀ x, Matrix (K x) (J x) (AdjoinRoot (Q x))}

def Plus (D : Book Γ I) (U : Book Γ J) (E : Ext Γ Q) (n c : A → ℕ)
    (M : ∀ x, Matrix (J x) (I x) (AdjoinRoot (Q x))) :=
  Room (D.sum U) E n c (fun x => increment (M x))

variable [Fact (1<b)]

theorem Plus.negative (h : Plus D U E n c M) (cn : Calc Γ n) :
    Plus D U E (fun x => n x+2) c (fun x => -M x) := by
  have g : Room (D.sum U) E (fun _ => 1) c
      (fun x => negateRight (AdjoinRoot (Q x)) (I x) (J x)) :=
    (Tape.scale (((Elt.one E).broadcast D).join ((Elt.one E).neg.broadcast U))).inplace _
  have a := (g.seq h).seq g ((Calc.const 1).add cn)
  apply (a.grow (m:=fun x => n x+2) (fun _ => by omega)
    (((Calc.const 1).add cn).add (.const 1))).congr
  intro x v w
  have eq : negateRight _ _ _ v ∘ Sum.inl = v ∘ Sum.inl := by
    funext i
    simp [negateRight]
  cases w with
  | inl => simp [negateRight,increment]
  | inr j =>
    simp only [Function.comp_apply,increment,Sum.elim_inr,Pi.add_apply,neg_mulVec,Pi.neg_apply,
      negateRight,neg_mul,one_mul]
    change -(-v (.inr j) + (M x).mulVec (negateRight _ _ _ v ∘ Sum.inl) j) = _
    rw [eq]
    ring

theorem Plus.compose [∀ x, Fintype (J x)] (h : Plus D U E n c M) (k : Plus U V E m c N)
    (cn : Calc Γ n) (cm : Calc Γ m) (hs : ∀ x, D.size x+V.size x+U.size x≤c x) :
    Plus D V E (fun x => 2*(n x+m x)+4) c (fun x => N x*M x) := by
  intro L W hw j hj
  obtain ⟨t,ht,he⟩ := hj.spare (r:=j) U (fun x => (hs x).trans (hw x))
  let i x : I x ↪ L x := Embedding.inl.trans (j x)
  let o x : K x ↪ L x := Embedding.inr.trans (j x)
  have hit x a z : i x a≠t x z := he x (.inl a) z
  have hto x z b : t x z≠o x b := (he x (.inr b) z).symm
  let l x := divide (i x) (t x) (hit x)
  let r x := divide (t x) (o x) (hto x)
  have hl : (D.sum U).Sends W (fun x => l x) := ((Book.Sends.inl D V).comp hj).join ht
  have hr : (U.sum V).Sends W (fun x => r x) := ht.join ((Book.Sends.inr D V).comp hj)
  have a := h W hw (r:=l) hl
  have b₁ := k W hw (r:=r) hr
  have a' := h.negative cn W hw (r:=l) hl
  have b' := k.negative cm W hw (r:=r) hr
  have v := a.seq (b₁.seq (a'.seq b' (cn.add (.const 2))) cm) cn
  have hc := cn.add (cm.add ((cn.add (.const 2)).add (cm.add (.const 2))))
  apply (v.grow (m:=fun x => 2*(n x+m x)+4) (fun _ => by omega) hc).congr
  intro x y w
  have hio : ∀ a b, i x a ≠ o x b := fun _ _ he => by cases (j x).injective he
  have eq := (add_comp (M x) (N x) (i x) (o x) (t x) hio (hit x) (hto x)).trans
    (add_identity (N x*M x) (j x)).symm
  exact congrFun (congrFun eq y) w

end BSV2.RAM.Gen
