import BSV2.RAMOneLane
import BSV2.Route
import BSV2.RAMMark

/-! A prefix of a scatter adds all contributions with matching
physical word and lane. The update is exact even under collisions. -/
namespace BSV2.RAM.Scatter
open Finset Planes
variable {m D L b a : ℕ} {z : Mem}
  (s : Fin m → Fin D × Fin L) (v : Fin m → ZMod b)

def accum (t : ℕ) (d : Fin D) (l : Fin L) :=
  ∑ j : Fin m, if j.val<t ∧ s j=(d,l) then v j else 0

theorem zero (d : Fin D) : accum s v 0 d = fun _ => 0 := by
  funext l
  simp [accum]

theorem done (d : Fin D) (l : Fin L) : accum s v m d l = deposit s v (d,l) := by
  simp [accum,deposit]

theorem successor (i : Fin m) (d : Fin D) (l : Fin L) :
    accum s v (i.val+1) d l = accum s v i.val d l +
      if s i = (d,l) then v i else 0 := by
  let u := if s i = (d,l) then v i else 0
  have he : (∑ j : Fin m, if j=i then u else 0) = u := by simp
  unfold accum
  change _ = _ + u
  conv_rhs => rhs; rw [← he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j=i
  · subst j; simp [u]
  have h' : j.val < i.val+1 ↔ j.val < i.val := by
    have hn : j.val ≠ i.val := fun he => h (Fin.ext he)
    omega
  simp [h,h']

theorem same (i : Fin m) :
    accum s v (i.val+1) (s i).1 =
      Function.update (accum s v i.val (s i).1) (s i).2
        (accum s v i.val (s i).1 (s i).2+v i) := by
  funext l
  rw [successor]
  by_cases h : l=(s i).2
  · subst l; simp
  · simp [Function.update_of_ne h,Prod.ext_iff,Ne.symm h]

theorem other (i : Fin m) {d : Fin D} (hd : d ≠ (s i).1) :
    accum s v (i.val+1) d = accum s v i.val d := by
  funext l
  rw [successor]
  simp [Prod.ext_iff,Ne.symm hd]

def Stored (a t : ℕ) (z : Mem) :=
  ∀ d : Fin D, Rep (accum s v t d) (z (a+d.val))

def put (i : Fin m) (z : Mem) (a : ℕ) :=
  let u := accum s v i.val (s i).1 (s i).2
  write z (a+(s i).1.val) (Planes.replace (z (a+(s i).1.val)) (s i).2 u (u+v i))

theorem update [NeZero b] (i : Fin m) (h : Stored s v a i.val z) :
    Keeps a D z (put s v i z a) ∧ Stored s v a (i.val+1) (put s v i z a) := by
  refine ⟨Keeps.write_at (Nat.le_add_right ..) (Nat.add_lt_add_left (s i).1.isLt _) _,?_⟩
  intro d
  by_cases hd : d=(s i).1
  · rw [hd,same]
    simp only [put,write,ite_true]
    exact (h _).replace _ _
  rw [other s v i hd]
  have ne : a+d.val ≠ a+(s i).1.val := fun e => hd (Fin.ext (Nat.add_left_cancel e))
  simpa only [put,write,ne,ite_false] using h d

end BSV2.RAM.Scatter
