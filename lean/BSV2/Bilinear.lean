import BSV2.Combinators

/-!
Bilinear circuits consist of two linear programs, coordinate products,
and a final linear program. Specializing either input leaves a linear circuit.
-/
namespace BSV2
open Finset
variable {R I J O I' J' O' K : Type} [CommRing R]
variable {a b c d : ℕ}

structure BiNet (R I J O : Type) where
  nodes : Type
  finite : Fintype nodes
  left : Net R I nodes
  right : Net R J nodes
  finish : Net R nodes O

attribute [instance] BiNet.finite

namespace BiNet
def size (P : BiNet R I J O) :=
  P.left.size + P.right.size + Fintype.card P.nodes + P.finish.size

def run (P : BiNet R I J O) (x : I → R) (y : J → R) :=
  P.finish.run (fun z => P.left.run x z * P.right.run y z)

theorem fix_left (P : BiNet R I J O) (x : I → R) :
    Feasible (P.run x) P.size := by
  have h : Feasible P.right.run P.right.size := ⟨P.right,rfl,le_rfl⟩
  have ho : Feasible P.finish.run P.finish.size := ⟨P.finish,rfl,le_rfl⟩
  exact ((h.mul (P.left.run x)).seq ho).mono (by unfold size; omega)

def flip (P : BiNet R I J O) : BiNet R J I O :=
  ⟨P.nodes,P.finite,P.right,P.left,P.finish⟩

theorem flip_run (P : BiNet R I J O) (x : I → R) (y : J → R) : P.flip.run y x = P.run x y := by
  simp only [flip,run,mul_comm]

theorem fix_right (P : BiNet R I J O) (y : J → R) :
    Feasible (fun x => P.run x y) P.size := by
  exact ((P.flip.fix_left y).congr (fun x i => congrFun (P.flip_run x y) i)).mono
    (by unfold size; simp only [flip]; exact le_of_eq (by rw [Nat.add_comm P.right.size P.left.size]; rfl))

def sandwich (P : BiNet R I J O) (A : Net R I' I) (B : Net R J' J) (C : Net R O O') :
    BiNet R I' J' O' :=
  ⟨P.nodes,P.finite,A.seq P.left,B.seq P.right,P.finish.seq C⟩

theorem run_sandwich (P : BiNet R I J O) (A : Net R I' I) (B : Net R J' J) (C : Net R O O')
    (x : I' → R) (y : J' → R) :
    (P.sandwich A B C).run x y = C.run (P.run (A.run x) (B.run y)) := by
  simp only [sandwich,run,Net.run_seq]

omit [CommRing R] in
theorem size_sandwich (P : BiNet R I J O) (A : Net R I' I) (B : Net R J' J) (C : Net R O O') :
    (P.sandwich A B C).size = P.size + A.size + B.size + C.size := by
  change (A.seq P.left).size + (B.seq P.right).size + Fintype.card P.nodes + (P.finish.seq C).size = _
  simp only [size, Net.size_seq]
  omega

end BiNet

def Bilinear (f : (I → R) → (J → R) → O → R) (budget : ℕ) : Prop :=
  ∃ P : BiNet R I J O, P.run = f ∧ P.size ≤ budget

namespace Bilinear

variable {f : (I → R) → (J → R) → O → R}

theorem mono (hf : Bilinear f a) (h : a ≤ b) : Bilinear f b := by
  obtain ⟨P,hP,hk⟩ := hf
  exact ⟨P,hP,hk.trans h⟩

theorem congr (hf : Bilinear f a) {g : (I → R) → (J → R) → O → R}
    (h : ∀ x y o, f x y o = g x y o) : Bilinear g a := by
  rw [← show f=g from funext (fun x => funext fun y => funext (h x y))]
  exact hf

theorem fix_left (hf : Bilinear f a) (x : I → R) : Feasible (f x) a := by
  obtain ⟨P,rfl,hk⟩ := hf
  exact (P.fix_left x).mono hk

theorem fix_right (hf : Bilinear f a) (y : J → R) :
    Feasible (fun x => f x y) a := by
  obtain ⟨P,rfl,hk⟩ := hf
  exact (P.fix_right y).mono hk

theorem sandwich {A : (I' → R) → I → R} {B : (J' → R) → J → R}
    {C : (O → R) → O' → R} (hf : Bilinear f a) (hA : Feasible A b) (hB : Feasible B c)
    (hC : Feasible C d) :
    Bilinear (fun x y => C (f (A x) (B y))) (a+b+c+d) := by
  obtain ⟨P,rfl,hp⟩ := hf
  obtain ⟨A,rfl,ha⟩ := hA
  obtain ⟨B,rfl,hb⟩ := hB
  obtain ⟨C,rfl,hc⟩ := hC
  exact ⟨P.sandwich A B C, funext (fun _ => funext (P.run_sandwich A B C _)),
    by rw [BiNet.size_sandwich]; omega⟩

theorem post {C : (O → R) → O' → R} (hf : Bilinear f a) (hC : Feasible C d) :
    Bilinear (fun x y => C (f x y)) (a+d) := by
  simpa using hf.sandwich (Feasible.permute id) (Feasible.permute id) hC

theorem independent [Fintype K] (hf : Bilinear f a) :
    Bilinear (fun (x : K × I → R) (y : K × J → R) (t : K × O) =>
      f (fun i => x (t.1,i)) (fun j => y (t.1,j)) t.2) (Fintype.card K*a) := by
  obtain ⟨P,rfl,hp⟩ := hf
  have h1 : Feasible P.left.run P.left.size := ⟨_,rfl,le_rfl⟩
  have h2 : Feasible P.right.run P.right.size := ⟨_,rfl,le_rfl⟩
  have h3 : Feasible P.finish.run P.finish.size := ⟨_,rfl,le_rfl⟩
  obtain ⟨A,hA,ha⟩ := h1.replicate (J:=K)
  obtain ⟨B,hB,hb⟩ := h2.replicate (J:=K)
  obtain ⟨C,hC,hc⟩ := h3.replicate (J:=K)
  refine ⟨⟨K × P.nodes,inferInstance,A,B,C⟩,?_,?_⟩
  · funext x y t
    simp only [BiNet.run,hA,hB,hC]
  · apply le_trans _ (Nat.mul_le_mul_left (Fintype.card K) hp)
    simp only [BiNet.size,Fintype.card_prod,Nat.mul_add]
    omega

theorem wires [Fintype K] {u : (K → R) → O → R} (L : K → Option I) (G : K → Option J)
    (hu : Feasible u a) :
    Bilinear (fun x y => u (fun i => read x (L i) * read y (G i))) (Fintype.card K+a) := by
  obtain ⟨P,rfl,hP⟩ := hu
  exact ⟨⟨K,inferInstance,.finish L,.finish G,P⟩, rfl,
    by simp only [BiNet.size,Net.size,zero_add]; omega⟩

end Bilinear

end BSV2

