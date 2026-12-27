import BSV2.Workspace

/-! Four updates realize y ← y + B A x with a nonzero temporary vector. -/
namespace BSV2.Sync
open Function Matrix
variable {E X Y Z T W : Type} [CommRing E] {a b c k : ℕ}
  [Fintype X] [Fintype Z]

def increment (A : Matrix Y X E) : Endo E (X ⊕ Y) :=
  fun v => Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr + A.mulVec (v ∘ Sum.inl))

def Adder (a c : ℕ) (A : Matrix Y X E) := Space a c (increment A)

def negateRight (E X Y : Type) [CommRing E] : Endo E (X ⊕ Y) :=
  fun v w => Sum.elim (fun _ => (1:E)) (fun _ => -1) w * v w

theorem Adder.negative {A : Matrix Y X E} (h : Adder a c A) :
    Adder (a+2) c (-A) := by
  have hn : Depth 1 (negateRight E X Y) := Depth.scale _
  have hneg := hn.inplace c
  have he := (hneg.seq h).seq hneg
  refine (he.mono (b:=a+2) (by omega) le_rfl).congr ?_
  intro v w
  have eq : negateRight E X Y v ∘ Sum.inl = v ∘ Sum.inl := by
    funext x; simp [negateRight]
  cases w with
  | inl => simp [negateRight,increment]
  | inr y =>
    simp only [Function.comp_apply,increment,Sum.elim_inr,Pi.add_apply,neg_mulVec,Pi.neg_apply,
      negateRight,neg_mul,one_mul]
    change -( -v (.inr y) + A.mulVec (negateRight E X Y v ∘ Sum.inl) y) = _
    rw [eq]
    ring

noncomputable def addAt (A : Matrix Y X E) (i : X ↪ W) (j : Y ↪ W)
    (h : ∀ x y, i x ≠ j y) := onEmbed (divide i j h) (increment A)

theorem add_target (A : Matrix Y X E) (i : X ↪ W) (j : Y ↪ W)
    (h : ∀ x y, i x ≠ j y) (v : W → E) :
    (addAt A i j h v ∘ j) = v ∘ j + A.mulVec (v ∘ i) := by
  funext y
  exact embed_at (divide i j h) (increment A) v (.inr y)

theorem add_rest (A : Matrix Y X E) (i : X ↪ W) (j : Y ↪ W)
    (h : ∀ x y, i x ≠ j y) (v : W → E) (w : W) (hw : ∀ y, j y ≠ w) :
    addAt A i j h v w = v w := by
  by_cases h' : ∃ x, i x=w
  · obtain ⟨x,rfl⟩ := h'
    exact embed_at (divide i j h) (increment A) v (.inl x)
  · refine embed_off _ _ _ ?_
    rintro (x|y)
    · exact not_exists.mp h' x
    · exact hw y

theorem add_other (A : Matrix Y X E) (i : X ↪ W) (j : Y ↪ W)
    (h : ∀ x y, i x ≠ j y) (v : W → E) (m : T ↪ W) (hm : ∀ x y, m x ≠ j y) :
    addAt A i j h v ∘ m = v ∘ m :=
  funext fun x => add_rest _ _ _ _ _ _ (fun y => (hm x y).symm)

theorem add_identity (A : Matrix Y X E) (j : X ⊕ Y ↪ W) :
    onEmbed j (increment A) =
      addAt A (Embedding.inl.trans j) (Embedding.inr.trans j)
        (fun _ _ he => by cases j.injective he) := by
  have he : divide (Embedding.inl.trans j) (Embedding.inr.trans j)
        (fun _ _ he => by cases j.injective he) = j := by ext v; cases v <;> rfl
  unfold addAt
  rw [he]

theorem add_comp (A : Matrix Z X E) (B : Matrix Y Z E)
    (i : X ↪ W) (j : Y ↪ W) (t : Z ↪ W)
    (hij : ∀ x y, i x ≠ j y) (hit : ∀ x z, i x ≠ t z) (htj : ∀ z y, t z ≠ j y) :
    addAt (-B) t j htj ∘ addAt (-A) i t hit ∘ addAt B t j htj ∘ addAt A i t hit =
      addAt (B*A) i j hij := by
  funext v
  let x1 := addAt A i t hit v
  let x2 := addAt B t j htj x1
  let x3 := addAt (-A) i t hit x2
  let x4 := addAt (-B) t j htj x3
  have hji := fun y z => (htj z y).symm
  have h1 := add_target A i t hit v
  have h1i := add_other A i t hit v i hit
  have h2t := add_other B t j htj x1 t htj
  have h2i := add_other B t j htj x1 i hij
  have h3t : x3 ∘ t = v ∘ t := by
    unfold x3
    rw [add_target,h2t,h2i]
    unfold x1
    rw [h1,h1i,neg_mulVec,add_neg_cancel_right]
  have h4j : x4 ∘ j = v ∘ j + (B*A).mulVec (v ∘ i) := by
    unfold x4
    rw [add_target,h3t]
    unfold x3
    rw [add_other _ _ _ _ _ _ hji]
    unfold x2
    rw [add_target]
    unfold x1
    rw [h1,add_other _ _ _ _ _ _ hji,mulVec_add,mulVec_mulVec,neg_mulVec]
    rw [← add_assoc,add_right_comm _ ((B*A).mulVec _),add_neg_cancel_right]
  have h4t : x4 ∘ t = v ∘ t := (add_other _ _ _ _ _ t htj).trans h3t
  funext w
  change x4 w = _
  by_cases hy : ∃ y, j y=w
  · obtain ⟨y,rfl⟩ := hy
    exact congrFun (h4j.trans (add_target (B*A) i j hij v).symm) y
  · rw [add_rest _ _ _ _ _ w (not_exists.mp hy)]
    by_cases hz : ∃ z, t z=w
    · obtain ⟨z,rfl⟩ := hz
      exact congrFun h4t z
    · unfold x4 x3 x2 x1
      rw [add_rest _ _ _ _ _ _ (not_exists.mp hy),add_rest _ _ _ _ _ _ (not_exists.mp hz),
        add_rest _ _ _ _ _ _ (not_exists.mp hy),add_rest _ _ _ _ _ _ (not_exists.mp hz)]

theorem Adder.compose [Fintype Y] {A : Matrix Z X E} {B : Matrix Y Z E}
    (ha : Adder a c A) (hb : Adder b c B)
    (hs : Fintype.card X+Fintype.card Y+Fintype.card Z ≤ c) :
    Adder (2*(a+b)+4) c (B*A) := by
  intro W _ h j
  obtain ⟨t,ht⟩ := spare (Y:=Z) j (by rw [Fintype.card_sum];exact hs.trans h)
  let i : X ↪ W := Embedding.inl.trans j
  let o : Y ↪ W := Embedding.inr.trans j
  have hit : ∀ x z, i x ≠ t z := fun x => ht (.inl x)
  have hto : ∀ z y, t z ≠ o y := fun z y => (ht (.inr y) z).symm
  let l := divide i t hit
  let r := divide t o hto
  have ha' : Depth a (addAt A i t hit) := ha W h l
  have hb' : Depth b (addAt B t o hto) := hb W h r
  have hc : Depth (a+2) (addAt (-A) i t hit) := ha.negative W h l
  have hd : Depth (b+2) (addAt (-B) t o hto) := hb.negative W h r
  rw [add_identity, ← add_comp A B i o t _ hit hto]
  exact (ha'.seq (hb'.seq (hc.seq hd))).mono (by omega)

end BSV2.Sync

