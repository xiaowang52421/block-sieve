import BSV2.AppendixInterp

/-!
Each shift test on a single digit is an affine pencil in the allowed
spectral powers. Constant terms use the zero power of any one input axis.
-/
namespace BSV2.Appendix
open Finset
variable {K E : Type} [CommRing K] [CommRing E] {l M : ℕ} [NeZero l]

abbrev Input (l M : ℕ) := Fin M × ZMod l

def feature (F : Phase K l) (k : Plane l M) (u : Input l M) := χ F (u.2 * k u.1)

def pencil (F : Phase K l) (c : Input l M → K) (k : Plane l M) :=
  ∑ u, c u * feature F k u

def Affine (F : Phase K l) (g : Plane l M → K) : Prop := ∃ c, ∀ k, pencil F c k = g k

theorem inverse_digit (F : Phase K l) (g : ZMod l → K) (x : ZMod l) :
    (∑ a : ZMod l, (∑ z : ZMod l, g z*F.inv*χ F (-(a*z))) * χ F (a*x)) = g x := by
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ z, if x = z then g z else 0 := by
      refine sum_congr rfl fun z _ => ?_
      calc
        _ = g z * (F.inv * ∑ a, χ F (a*(x-z))) := by
          rw [mul_sum,mul_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [mul_sub,sub_eq_add_neg,χ_add]
          ring
        _ = _ := by simp only [χ_delta,sub_eq_zero]; split <;> simp
    _ = _ := Fintype.sum_ite_eq .. 

theorem affine_axis (F : Phase K l) (i : Fin M) (g : ZMod l → K) :
    Affine F (fun k => g (k i)) := by
  refine ⟨fun u => if u.1=i then ∑ z, g z * F.inv * χ F (-(u.2*z)) else 0,?_⟩
  intro k
  rw [pencil,Fintype.sum_prod_type,sum_comm]
  refine Eq.trans ?_ (inverse_digit F g (k i))
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single i]
  · simp [feature]
  · intro j _ hj
    simp [hj]
  · simp

namespace Affine

theorem const (F : Phase K l) (hM : 0 < M) (v : K) :
    Affine F (fun _ : Plane l M => v) :=
  affine_axis F ⟨0,hM⟩ (fun _ => v)

theorem zero (F : Phase K l) (M : ℕ) : Affine F (fun _ : Plane l M => 0) :=
  ⟨fun _ => 0,fun _ => by simp [pencil]⟩

theorem add {F : Phase K l} {g h : Plane l M → K} (hg : Affine F g) (hh : Affine F h) :
    Affine F (fun k => g k + h k) := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hh
  refine ⟨fun u => a u + b u,fun k => ?_⟩
  simp only [← ha,← hb,pencil,add_mul,sum_add_distrib]

theorem scale {F : Phase K l} {g : Plane l M → K} (hg : Affine F g) (c : K) :
    Affine F (fun k => c*g k) := by
  obtain ⟨a,ha⟩ := hg
  refine ⟨fun u => c*a u,fun k => ?_⟩
  simp only [← ha,pencil,mul_sum,mul_assoc]

theorem map {F : Phase K l} {g : Plane l M → K} (hg : Affine F g) (π : K →+* E) :
    Affine (mapPhase π F) (fun k => π (g k)) := by
  obtain ⟨a,ha⟩ := hg
  refine ⟨fun u => π (a u),fun k => ?_⟩
  simp only [← ha,pencil,map_sum,map_mul,feature,χ_map]

theorem sum {J : Type} {F : Phase K l} (S : Finset J) (g : J → Plane l M → K)
    (h : ∀ j ∈ S, Affine F (g j)) : Affine F (fun k => ∑ j ∈ S, g j k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero F M
  | @insert j S hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end Affine

end BSV2.Appendix
