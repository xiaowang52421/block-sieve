import BSV2.AppendixProductTime

/-! Finite input and output views. The inverse is the computable
inverse of a fixed residue, not a parameter of each call. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}

def multiply (b l : ℕ) := product (l:ZMod b)⁻¹ l
def Vectors (m : Mem) (a : ℕ) (x : Fin Q → Fin U → V b L) :=
  ∀ i : Fin Q, ∀ j : Fin U, Rep (x i j) (m (a+i.val*U+j.val))
def Vector (m : Mem) (a : ℕ) (x : Fin U → V b L) :=
  ∀ i : Fin U, Rep (x i) (m (a+i.val))
def extend (x : Fin Q → Fin U → V b L) (i j : ℕ) :=
  if hi : i<Q then if hj : j<U then x ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem Vectors.stored {x : Fin Q → Fin U → V b L} (hx : Vectors m a x) :
    Stored m a Q U (extend x) := by
  intro i hi j hj
  rw [extend,dite_eq_left hi,dite_eq_left hj]
  exact hx ⟨i,hi⟩ ⟨j,hj⟩

theorem Vector.single {x : Fin U → V b L} (hx : Vector m a x) :
    Vectors m a (fun _ : Fin 1 => x) := by
  intro i j
  simpa only [Fin.val_eq_zero,zero_mul,add_zero] using hx j

theorem take_extend (x : Fin Q → Fin U → V b L) (i : Fin Q) :
    takeAt U (extend x i.val) = x i := by
  funext j
  simp only [takeAt,extend,dite_eq_left i.isLt,dite_eq_left j.isLt]

theorem convolve_vectors (x y : Fin Q → Fin U → V b L)
    (hx : Stored m a Q (2*U) (convolve U (extend x) (extend y))) :
    Vectors m a (fun i => linearProduct U (x i) (y i)) := by
  intro i j
  have h := hx i.val i.isLt j.val j.isLt
  rw [convolve_eq,take_extend,take_extend] at h
  exact h

theorem lane_product (x y : Fin U → V b L) (j : Fin (2*U)) (r : Fin L) :
    linearProduct U x y j r =
      linearProduct U (fun i => x i r) (fun i => y i r) j := by
  simp only [linearProduct,RAM.Planes.V,Finset.sum_apply,ite_apply,Pi.mul_apply,Pi.zero_apply]

theorem Arena.multiply_ok [Fact (1<b)] [NeZero L] (env : Arena b L B Q U l h)
    (s : Mem) (hl : IsUnit (l:ZMod b)) (src : Sources B Q U h a d)
    {x y : Fin Q → Fin U → V b L} (hx : Vectors m a x) (hy : Vectors m d y) :
    ∃ v, Cmd.Runs m (regs s L Q U a d h) B (Q*(coefficient b*U*(bits U)^32)) v
        (multiply b l) ∧
      Keeps h (storage Q U) m v ∧ Vectors v h (fun i => linearProduct U (x i) (y i)) := by
  obtain ⟨v,hv,hk,hr⟩ := env.fast s _ (ZMod.inv_mul_of_unit _ hl) src hx.stored hy.stored
  exact ⟨v,hv,hk,convolve_vectors x y hr⟩

theorem Arena.single [Fact (1<b)] [NeZero L] (env : Arena b L B 1 U l h)
    (s : Mem) (hl : IsUnit (l:ZMod b)) (src : Sources B 1 U h a d)
    {x y : Fin U → V b L} (hx : Vector m a x) (hy : Vector m d y) :
    ∃ v, Cmd.Runs m (regs s L 1 U a d h) B (coefficient b*U*(bits U)^32) v
        (multiply b l) ∧
      Keeps h (9*U^2) m v ∧ Vector v h (linearProduct U x y) := by
  obtain ⟨v,hv,hk,hr⟩ := env.multiply_ok s hl src hx.single hy.single
  rw [one_mul] at hv
  rw [storage,volume,one_mul] at hk
  exact ⟨v,hv,hk,fun i => by simpa only [Fin.val_zero,zero_mul,add_zero] using hr 0 i⟩


end BSV2.Appendix.Product.Machine
