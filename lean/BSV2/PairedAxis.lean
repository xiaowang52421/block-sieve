import BSV2.Adder

namespace BSV2.Sync
open Function Matrix
variable {E X Y W : Type} [CommRing E] {a b c n m k l : ℕ}

omit [CommRing E] in
theorem embed_change (j : Y ↪ W) (e : X ≃ Y) (f : Endo E X) :
    onEmbed j (along e f) = onEmbed (e.toEmbedding.trans j) f := by
  rw [← nested]
  suffices along e f = onEmbed e.toEmbedding f from by rw [← this]
  funext x i
  obtain ⟨u,rfl⟩ := e.surjective i
  rw [along,Equiv.symm_apply_apply]
  exact (embed_at e.toEmbedding f x u).symm

theorem Space.transport {f : Endo E X} (h : Space a c f) (e : X ≃ Y) :
    Space a c (along e f) := by
  intro W _ hw j
  rw [embed_change]
  exact h W hw _

theorem spare_release [Fintype X] [Fintype Y] {f : Endo E X}
    (h : Space a c (either f (id : Endo E Y))) (hc : Fintype.card X + Fintype.card Y ≤ c) :
    Space a c f := by
  intro W _ hW j
  obtain ⟨i,hi⟩ := spare (Y:=Y) j (hc.trans hW)
  have h1 := h W hW (divide j i hi)
  apply h1.congr
  intro x w
  by_cases hj : ∃ y, j y=w
  · obtain ⟨y,rfl⟩ := hj
    rw [embed_at j]
    exact embed_at (divide j i hi) _ x (.inl y)
  · rw [embed_off j _ _ (not_exists.mp hj)]
    by_cases hv : ∃ z, i z=w
    · obtain ⟨z,rfl⟩ := hv
      exact embed_at (divide j i hi) _ x (.inr z)
    · apply embed_off
      rintro (y|z)
      · exact not_exists.mp hj y
      · exact not_exists.mp hv z

def up [Fintype X] (A : Matrix X X E) : Endo E (X ⊕ X) :=
  along (Equiv.sumComm X X) (increment A)

def turn (X E : Type) [CommRing E] : Endo E (X ⊕ X) :=
  fun x i => (Sum.elim (fun _ => (-1:E)) (fun _ => 1) i) * x ((Equiv.sumComm X X) i)

theorem swapBlocks (X E : Type) [CommRing E] : Depth 1 (turn X E) := Depth.move _ _

variable [Fintype X]

theorem diagonal_pair {A B : Matrix X X E} (ha : Adder a c A) (hb : Adder a c B)
    [DecidableEq X] (h : A*B=1) (g : B*A=1) :
    Space (3*a+3) c (either A.mulVec B.mulVec) := by
  have ht : Space 1 c (turn X E) := (swapBlocks ..).inplace _
  have hu : Space a c (up A) := Space.transport ha (Equiv.sumComm X X)
  have hl : Space (a+2) c (increment (-B)) := hb.negative
  have hh := ((ht.seq hu).seq hl).seq hu
  apply (hh.mono (by omega) le_rfl).congr
  intro x i
  let y := x ∘ (Sum.inr : X → X ⊕ X)
  let z := x ∘ (Sum.inl : X → X ⊕ X)
  have ht₁ : turn X E x ∘ Sum.inl = -y := by funext j; simp [turn,y]
  have ht₂ : turn X E x ∘ Sum.inr = z := by funext j; simp [turn,z]
  have hu₁ : up A (turn X E x) ∘ Sum.inl = -y + A.mulVec z := by
    change turn X E x ∘ Sum.inl + A.mulVec (turn X E x ∘ Sum.inr) = _
    rw [ht₁,ht₂]
  have hu₂ : up A (turn X E x) ∘ Sum.inr = z := ht₂
  have hl₁ : increment (-B) (up A (turn X E x)) ∘ Sum.inl = -y + A.mulVec z := hu₁
  have hl₂ : increment (-B) (up A (turn X E x)) ∘ Sum.inr = B.mulVec y := by
    change (up A (turn X E x) ∘ Sum.inr) + (-B).mulVec (up A (turn X E x) ∘ Sum.inl) = _
    rw [hu₂,hu₁,neg_mulVec,mulVec_add,mulVec_neg, Matrix.mulVec_mulVec,g,one_mulVec]
    rw [neg_add,neg_neg,add_left_comm,add_neg_cancel,add_zero]
  cases i with
  | inr i => exact congrFun hl₂ i
  | inl i =>
    let s := increment (-B) (up A (turn X E x))
    change (s ∘ Sum.inl + A.mulVec (s ∘ Sum.inr)) i = (A.mulVec z) i
    unfold s
    rw [hl₁,hl₂,Matrix.mulVec_mulVec,h,one_mulVec,add_comm (-y), add_assoc,neg_add_cancel,add_zero]

theorem forward_adder (F : Phase E n) (A : Phase E m) (hE : Local E)
    (ho : n%2=1) (hl : l=2 ∨ l=3) (hm : m=l^k) (hs : 2*n ≤ m) (hu : m < 6*n) :
    Adder (320*k+80) (16*n) F.forwardMatrix := by
  let i : Fin n ↪ Fin m := ⟨Phase.leftPort hs,Phase.left_inj hs⟩
  let j : Fin n ↪ Fin m := ⟨Phase.rightPort hs,Phase.right_inj hs⟩
  let w := fun z : Fin n => F.undo z.val
  have h := restricted_circular (c:=16*n) A hE hl hm (F.kernel m) i j w w (by omega) (by omega)
  have he : take i w * (A.circular (F.kernel m) * (take j w).transpose) = F.forwardMatrix := by
    ext x y
    rw [sandwich_entry]
    exact F.chirp_submatrix A ho hs x y
  rwa [he] at h

theorem backward_adder (F : Phase E n) (A : Phase E m) (hE : Local E)
    (ho : n%2=1) (hl : l=2 ∨ l=3) (hm : m=l^k) (hs : 2*n ≤ m) (hu : m < 6*n) :
    Adder (320*k+80) (16*n) F.backwardMatrix := by
  let i : Fin n ↪ Fin m :=
    ⟨Phase.leftPort hs ∘ F.mirror, (Phase.left_inj hs).comp F.mirror_invol.injective⟩
  let j : Fin n ↪ Fin m := ⟨Phase.rightPort hs,Phase.right_inj hs⟩
  let w := fun z : Fin n => F.undo z.val
  let v := fun z : Fin n => F.inv * w (F.mirror z)
  have h := restricted_circular (c:=16*n) A hE hl hm (F.kernel m) i j v w (by omega) (by omega)
  have he : take i v * (A.circular (F.kernel m) * (take j w).transpose) = F.backwardMatrix := by
    ext x y
    rw [sandwich_entry,F.inverse_entry,← F.chirp_submatrix A ho hs]
    change F.inv * w (F.mirror x) * _ * _ = _
    simp only [mul_assoc]
    rfl
  rwa [he] at h

end BSV2.Sync

