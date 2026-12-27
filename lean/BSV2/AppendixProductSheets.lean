import BSV2.AppendixProductFrequencyZero

/-! Consecutive rows of packed words, and a traversal lemma for a
row command allowed to borrow scratch to the right of its output. -/
namespace BSV2.Appendix.Product.Machine.Freq
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}
variable {xs ys : Fin U → V b L} {zs : Fin (2*U) → V b L}
variable {C : Fin U → ZMod b}
open Monic
variable {P : Polynomial (ZMod b)}
variable {D : Fin U → ZMod b}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {W : PowerVec (ZMod b) E U}
variable {R : Type} [CommRing R]
variable {A D₁ : Plane Q U → V b L} {T : Plane (2*Q) U → V b L}
variable {Y₁ : Plane (2*(2*Q)) U → V b L}


def Sheet (m : Mem) (p : ℕ) (x : Plane Q U → V b L) :=
  ∀ i : Fin Q, Vector m (p+i.val*U) (fun j => x (i,j))

theorem row_end (p U : ℕ) (hi : i<Q) : p+i*U+U≤p+Q*U := by
  have h := Nat.mul_le_mul_right U (show i+1≤Q from hi)
  rw [Nat.succ_mul] at h
  omega

theorem Sheet.transfer (hx : Sheet m p A) (hv : Keeps h n m v)
    (hp : Apart p (Q*U) h n) : Sheet v p A := by
  intro i
  refine (hx i).transfer hv ?_
  have := row_end p U i.isLt
  unfold Apart at *
  omega

def Sheet.row (x : Plane Q U → V b L) (i : Fin Q) (j : Fin U) := x (i,j)
def linear (x : Plane Q U → V b L) (j : Fin (Q*U)) := x (finProdFinEquiv.symm j)

theorem Sheet.flatten (hx : Sheet m p A) : Vector m p (linear A) := by
  intro i
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [linear,Equiv.symm_apply_apply]
  change Rep (A (i,j)) (m (p+(j.val+U*i.val)))
  rw [Nat.mul_comm U,Nat.add_comm j.val,← Nat.add_assoc]
  exact hx i j

theorem Sheet.unflatten (hx : Vector m p (linear A)) : Sheet m p A := by
  intro i j
  have h := hx (finProdFinEquiv (i,j))
  rw [linear,Equiv.symm_apply_apply] at h
  change Rep (A (i,j)) (m (p+(j.val+U*i.val))) at h
  rw [Nat.mul_comm U,Nat.add_comm j.val,← Nat.add_assoc] at h
  exact h

theorem Sheet.product {x : Fin (2*(2*U*Q)) → V b L} (hx : Vector m p x) :
    Sheet m p (fun i : Plane (2*Q) (2*U) => x (Kronecker.block i.1 i.2)) := by
  intro i j
  have h := hx (Kronecker.block i j)
  change Rep _ (m (p+(j.val+2*U*i.val))) at h
  rw [Nat.mul_comm (2*U),Nat.add_comm j.val,← Nat.add_assoc] at h
  exact h

theorem Sheet.lifted (hx : Sheet m p (fun i : Plane (2*Q) (2*U) =>
    liftRow L P U (fun a => T (i.1,a)) i.2)) : Vector m p (liftAll P T) := by
  intro j
  obtain ⟨⟨i,k⟩,rfl⟩ := (box Q U).surjective j
  rw [box_apply,liftAll_apply]
  change Rep _ (m (p+(k.val+2*U*i.val)))
  rw [Nat.mul_comm (2*U),Nat.add_comm k.val,← Nat.add_assoc]
  exact hx i k

theorem Sheet.crop (hx : Sheet m p T) : Sheet m p (PowerVec.crop T) :=
  fun i => hx ⟨i.val,by omega⟩

theorem writeRows {body : Cmd} (hn : Runs m s B t Q e)
    (step : ∀ i : Fin Q, ∀ v, Keeps h n m v →
      ∃ w, Cmd.Runs v (push s i.val) B u w body ∧
        Keeps (h+i.val*U) k v w ∧
        Vector w (h+i.val*U) (Sheet.row A i))
    (hk : Q*U+k≤n) :
    ∃ v, Cmd.Runs m s B (t+(2+Q*(u+3))) v (.repeatN e body) ∧
      Keeps h n m v ∧ Sheet v h A := by
  let J (j : ℕ) (v : Mem) := Keeps h n m v ∧
    ∀ i : Fin Q, i.val<j → Vector v (h+i.val*U) (Sheet.row A i)
  have init : J 0 m := ⟨Keeps.refl _ _ _,fun _ h => by omega⟩
  have next (i : ℕ) (hi : i<Q) (v : Mem) (hv : J i v) :
      ∃ w, Cmd.Runs v (push s i) B u w body ∧ J (i+1) w := by
    obtain ⟨w,hw,hf,hy⟩ := step ⟨i,hi⟩ v hv.1
    have hq := Nat.mul_le_mul_right U hi.le
    refine ⟨w,hw,hv.1.trans (hf.subset (by omega) (by simp only;omega)),?_⟩
    intro j hj
    by_cases he : j.val=i
    · rw [show j=⟨i,hi⟩ from Fin.ext he]
      exact hy
    exact (hv.2 j (by omega)).transfer hf (Or.inl (row_end h U (Q:=i) (by omega)))
  obtain ⟨v,hv,hf,hy⟩ := Cmd.repeat_const hn J init next
  exact ⟨v,hv,hf,fun i => hy i i.isLt⟩

end BSV2.Appendix.Product.Machine.Freq
