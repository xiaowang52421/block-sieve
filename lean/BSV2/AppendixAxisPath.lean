import BSV2.AppendixScript

/-!
Factoring a square single-column matrix into the two tensor instructions.
For an axis call the coding of an address into a passive part and one
active digit is part of the instruction.
-/
namespace BSV2.Appendix.Gen
open Matrix Finset
variable {K X Y Z U : Type} [CommRing K] {l a b : ℕ} [Fintype X] [Fintype Y]

inductive Path (F : Phase K l) : ℕ → Matrix X X K → Prop where
  | sparse (p : Sparse K X) : Path F 0 p.val.1
  | call (e : X ≃ Split X l) : Path F 1 (axis F e)
  | mul {A B : Matrix X X K} {a b : ℕ} :
      Path F a A → Path F b B → Path F (a+b) (A*B)
  | mono {A : Matrix X X K} {a b : ℕ} : Path F a A → a ≤ b → Path F b A

theorem thin [Fintype Z] (F : Phase K l) (A : Matrix X X K) (s : X × X → Z)
    (h : ∀ y x z w, A y x ≠ 0 → A z w ≠ 0 → s (y,x) = s (z,w) → y=z ∧ x=w)
    (hz : Fintype.card Z ≤ Fintype.card X) : Path F 0 A := by
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le hz
  exact Path.sparse ⟨(A,t ∘ s),fun y x z w h1 h2 e => h y x z w h1 h2 (t.injective e)⟩

theorem thin_rows (F : Phase K l) (A : Matrix X X K)
    (h : ∀ y x w, A y x ≠ 0 → A y w ≠ 0 → x=w) : Path F 0 A := by
  refine thin F A Prod.fst ?_ le_rfl
  rintro y x _ w h1 h2 rfl
  exact ⟨rfl,h y x w h1 h2⟩

theorem thin_diagonal [DecidableEq X] (F : Phase K l) (d : X → K) :
    Path F 0 (diagonal d) := by
  refine thin_rows F _ (fun y x w h1 h2 => ?_)
  exact (not_ne_iff.mp (fun he => h1 (diagonal_apply_ne _ he))).symm.trans
    (not_ne_iff.mp (fun he => h2 (diagonal_apply_ne _ he)))

theorem thin_one [DecidableEq X] (F : Phase K l) : Path F 0 (1 : Matrix X X K) :=
  thin_diagonal F (fun _ => 1)

theorem thin_sel [DecidableEq X] (F : Phase K l) (s : X → X) :
    Path F 0 (select s) := by
  refine thin_rows F _ (fun y x w hx hw => ?_)
  have ha : s y=x := by by_contra h; exact hx (by simp [select,h])
  have hb : s y=w := by by_contra h; exact hw (by simp [select,h])
  exact ha.symm.trans hb

theorem thin_scatter [DecidableEq X] (F : Phase K l) (s : X → X) :
    Path F 0 (select s).transpose := by
  refine thin F _ Prod.snd ?_ le_rfl
  rintro y x z _ h h' rfl
  have ha : s x=y := by by_contra he; exact h (by simp [select,he])
  have hb : s x=z := by by_contra he; exact h' (by simp [select,he])
  exact ⟨ha.symm.trans hb,rfl⟩

variable [NeZero l] {F : Phase K l} {A : Matrix X X K}

theorem path_axis [Fintype U] [DecidableEq U] (F : Phase K l)
    (r : X ≃ U × ZMod l) :
    Path F 1 ((cartesian (1 : Matrix U U K) (digitMatrix F)).submatrix r r) := by
  have he : Fintype.card X = Fintype.card U*l := by
    rw [Fintype.card_congr r,Fintype.card_prod,ZMod.card]
  let t := Fintype.equivFinOfCardEq (α:=U) (Nat.div_eq_of_eq_mul_left F.pos he).symm
  let e := r.trans (t.prodCongr (Equiv.refl _))
  have heq : axis F e = (cartesian (1 : Matrix U U K) (digitMatrix F)).submatrix r r := by
    ext y x
    simp [axis,e,cartesian,Matrix.one_apply]
  rw [← heq]
  exact .call _

theorem path_digit (F : Phase K l) : Path F 1 (digitMatrix F) := by
  let e : ZMod l ≃ Unit × ZMod l := (Equiv.punitProd _).symm
  have h := path_axis F e
  have he : (cartesian (1 : Matrix Unit Unit K) (digitMatrix F)).submatrix e e = digitMatrix F := by
    ext y x
    simp [cartesian,e]
  rwa [he] at h

namespace Path

theorem relab (h : Path F a A) (s : Y ≃ X) : Path F a (A.submatrix s s) := by
  induction h with
  | sparse p =>
    refine thin F _ (fun q => p.val.2 (s q.1,s q.2)) ?_ (Fintype.card_congr s).symm.le
    intro y x z w h1 h2 e
    obtain ⟨hy,hx⟩ := p.property _ _ _ _ h1 h2 e
    exact ⟨s.injective hy,s.injective hx⟩
  | call e => exact path_axis F (s.trans e)
  | mul _ _ i j => rw [← submatrix_mul_equiv _ _ s s s]; exact i.mul j
  | mono _ ha ih => exact ih.mono ha

theorem reindex (h : Path F a A) (r s : Y ≃ X) : Path F a (A.submatrix r s) := by
  classical
  let u := fun y => r.symm (s y)
  have hm := ((thin_sel F (id : Y → Y)).mul ((h.relab r).mul (thin_scatter F u)))
  rw [selected_matrix,submatrix_submatrix,zero_add,add_zero] at hm
  have he : r ∘ u = s := by funext y; simp [u]
  rwa [he,Function.comp_id] at hm

theorem repeat_right [DecidableEq Y] (h : Path F a A) :
    Path F a (cartesian (1 : Matrix Y Y K) A) := by
  induction h with
  | sparse p =>
    refine thin F _ (fun z : (Y × X) × (Y × X) => (z.1.1,p.val.2 (z.1.2,z.2.2))) ?_ le_rfl
    rintro ⟨y,i⟩ ⟨x,j⟩ ⟨z,k⟩ ⟨w,m⟩ h1 h2 h3
    simp only [cartesian,of_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul] at h1 h2
    have hy : y=x := by by_contra h; exact h1 (ite_eq_right h)
    have hz : z=w := by by_contra h; exact h2 (ite_eq_right h)
    subst x w
    simp only [ite_true] at h1 h2
    obtain ⟨hi,hj⟩ := p.property i j k m h1 h2 (congrArg Prod.snd h3)
    have h4 : y=z := congrArg Prod.fst h3
    exact ⟨Prod.ext h4 hi,Prod.ext h4 hj⟩
  | call e =>
    let u := ((Equiv.refl Y).prodCongr e).trans (Equiv.prodAssoc ..).symm
    have he : cartesian (1 : Matrix Y Y K) (axis F e) =
        (cartesian (1 : Matrix (Y × Fin (Fintype.card X/l)) _ K) (digitMatrix F)).submatrix u u := by
      ext ⟨y,i⟩ ⟨z,j⟩
      simp only [cartesian,of_apply,Matrix.one_apply,axis,submatrix_apply,u,Equiv.trans_apply,
        Equiv.prodCongr_apply,Equiv.prodAssoc_symm_apply,Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [he]
    exact path_axis F u
  | mul _ _ i j =>
    have h := i.mul j
    rwa [cartesian_mul,Matrix.one_mul] at h
  | mono _ ha ih => exact ih.mono ha

theorem repeat_left [DecidableEq Y] (h : Path F a A) :
    Path F a (cartesian A (1 : Matrix Y Y K)) := by
  have hp := (h.repeat_right (Y:=Y)).relab (Equiv.prodComm ..)
  have he : (cartesian (1 : Matrix Y Y K) A).submatrix (Equiv.prodComm X Y)
      (Equiv.prodComm X Y) = cartesian A (1 : Matrix Y Y K) := by
    ext i j
    exact mul_comm .. 
  rwa [he] at hp

theorem product [DecidableEq X] [DecidableEq Y] {B : Matrix Y Y K}
    (ha : Path F a A) (hb : Path F b B) :
    Path F (a+b) (cartesian A B) := by
  have h := (ha.repeat_left (Y:=Y)).mul (hb.repeat_right (Y:=X))
  rwa [cartesian_mul,Matrix.mul_one,Matrix.one_mul] at h

end Path
end BSV2.Appendix.Gen
