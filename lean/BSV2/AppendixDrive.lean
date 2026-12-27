import BSV2.AppendixEigen

/-! Row pencils act frequency by frequency, including all dependent tensor coordinates. -/
namespace BSV2.Appendix
open Matrix Finset
variable {X Y Z J D E : Type} [CommRing E] {l M : ℕ}

def along [Fintype X] (A : Matrix Y X E) (x : J × X → E) (p : J × Y) :=
  A.mulVec (row x p.1) p.2

theorem along_row [Fintype X] (A : Matrix Y X E) (x : J × X → E) (j : J) :
    row (along A x) j = A.mulVec (row x j) := rfl

theorem along_apply [Fintype X] (A : Matrix Y X E) (x : J × X → E) (j : J) (i : Y) :
    along A x (j,i) = A.mulVec (row x j) i := rfl

theorem along_mul [Fintype X] [Fintype Y] (A : Matrix Z Y E) (B : Matrix Y X E)
    (x : J × X → E) : along A (along B x) = along (A*B) x := by
  funext p
  rw [along,along_row,mulVec_mulVec]
  rfl

theorem along_one [Fintype X] [DecidableEq X] (x : J × X → E) :
    along (1 : Matrix X X E) x = x := by
  funext p
  rw [along,one_mulVec]
  rfl

theorem along_add [Fintype X] (A : Matrix Y X E) (x y : J × X → E) :
    along A (x+y) = along A x + along A y := by
  funext ⟨j,i⟩
  exact congrFun (mulVec_add A (row x j) (row y j)) i

theorem along_sub [Fintype X] (A : Matrix Y X E) (x y : J × X → E) :
    along A (x-y) = along A x - along A y := by
  funext ⟨j,i⟩
  exact congrFun (mulVec_sub A (row x j) (row y j)) i

theorem along_inj [Fintype X] {A : Matrix Y X E} (ha : Function.Injective A.mulVec) :
    Function.Injective (fun x : J × X → E => along A x) := by
  intro x y h
  funext ⟨j,i⟩
  have he : A.mulVec (row x j) = A.mulVec (row y j) := congrArg (fun u => row u j) h
  exact congrFun (ha he) i

theorem column_mix [Fintype J] (R : X → Matrix D J E) (x : J × X → E) (i : X) :
    column (mix R x) i = (R i).mulVec (column x i) := rfl

theorem along_mix [Fintype X] [Fintype J] (A : Matrix Y X E) (H : Matrix D J E)
    (x : J × X → E) (i : Y) :
    column (along A (mix (fun _ => H) x)) i = H.mulVec (column (along A x) i) := by
  funext j
  simp only [column,along,row,mix,Matrix.mulVec,dotProduct,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j' _ => sum_congr rfl fun i' _ => mul_left_comm .. 

def perCell (a : X → E) (x : J × X → E) (p : J × X) := a p.2 * x p

theorem column_perCell (a : X → E) (x : J × X → E) (i : X) :
    column (perCell a x) i = a i • column x i := rfl

theorem column_sub (x y : J × X → E) (i : X) :
    column (x-y) i = column x i - column y i := rfl

theorem column_add (x y : J × X → E) (i : X) :
    column (x+y) i = column x i + column y i := rfl

variable [NeZero l] [Fintype X] [Fintype J]

def drive (Q : Input l M → Matrix X X E) (B : Input l M → Matrix J J E)
    (x : J × X → E) (p : J × X) :=
  ∑ u, ∑ j, B u p.1 j * (Q u).mulVec (row x j) p.2

variable [DecidableEq X] {F : Phase E l}

theorem drive_spec (P : Spectrum F X M) (B : Input l M → Matrix J J E)
    (x : J × X → E) (i : X) :
    column (along P.S (drive P.op B x)) i =
      (matrixPencil F B (P.key i)).mulVec (column (along P.S x) i) := by
  funext j
  change (∑ z, P.S i z * ∑ u, ∑ a, B u j a * (P.op u).mulVec (row x a) z) =
    ∑ a, (∑ u, B u j a * feature F (P.key i) u)*P.S.mulVec (row x a) i
  simp only [mul_sum,sum_mul]
  rw [sum_comm,sum_comm (s:=(univ : Finset J))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_assoc,← (P.op_law u).point]
  simp only [Matrix.mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm .. 

theorem iterate_spec [DecidableEq J] (P : Spectrum F X M) (B : Input l M → Matrix J J E)
    (n : ℕ) (x : J × X → E) (i : X) :
    column (along P.S ((drive P.op B)^[n] x)) i =
      ((matrixPencil F B (P.key i))^n).mulVec (column (along P.S x) i) := by
  induction n with
  | zero => rw [Function.iterate_zero_apply,pow_zero,one_mulVec]
  | succ n ih => rw [Function.iterate_succ_apply',drive_spec,ih,mulVec_mulVec,← pow_succ']

omit [NeZero l] [Fintype J] in
theorem goal_spec (P : Spectrum F X M) (x : J × X → E) (i : X) :
    column (along P.S (along P.goal x)) i =
      phaseProduct F (P.key i) • column (along P.S x) i := by
  funext j
  exact P.goal_law.point (row x j) i

end BSV2.Appendix
