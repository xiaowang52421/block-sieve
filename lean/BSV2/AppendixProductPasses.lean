import BSV2.AppendixProductSeal

/-! A level uses one canonical vector area and a temporary family
of Fourier sheets. Independent vectors can reuse that family. -/
namespace BSV2.Appendix.Product.Machine
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {A : ℕ}
variable {ξ : ZMod b} {Z : Grid (V b L)}

structure Task (b L B q u n c l w k a h : ℕ) : Prop where
  layers : Layers b L B q n c l k h
  order : 0<u
  width : 0<w
  thin : w≤c
  parent : a+q*(2*u)≤h
  child : a+q*n*(2*c)≤h

def taskRegs (s : Mem) (L q u n c l w k a h y : ℕ) :=
  frame s [L,q,u,n,c,l,w,k,q*n,a,h,y]

def fourierArgs := [reg 0,reg 8,reg 3,reg 4,reg 5,reg 7,reg 10]
def resultPage := op .add (reg 10) (op .mul (reg 7) (op .mul (reg 8) (reg 4)))
def advance (b : ℕ) :=
  Cmd.seq (.call [reg 0,reg 8,reg 3,reg 4,reg 2,reg 6,reg 9,reg 10] extendInput)
    (.seq (.call fourierArgs (fft b)) (.call [reg 9,reg 8,reg 4,resultPage] blit))
def retreat (b : ℕ) :=
  Cmd.seq (.call [reg 0,reg 8,reg 3,reg 4,reg 9,reg 10] (foldInput b))
    (.seq (.call fourierArgs (fft b)) (.call [reg 0,reg 1,reg 3,reg 4,reg 6,
      op .mul (lit 2) (reg 2),reg 11,resultPage,reg 9] (finishRows b)))

structure Arguments (s : Mem) (B L q u n c l w k a h y : ℕ) : Prop where
  lanes : s 0=L ∧ L≤B
  batches : s 1=q ∧ q≤B
  order : s 2=u ∧ 2*u≤B
  radix : s 3=n ∧ n≤B
  rank : s 4=c ∧ c≤B
  base : s 5=l ∧ l≤B
  width : s 6=w ∧ w≤B
  stages : s 7=k ∧ k≤B
  rows : s 8=q*n ∧ q*n≤B
  data : s 9=a ∧ a≤B
  work : s 10=h ∧ h≤B
  scale : s 11=y ∧ y≤B
  endAt : h+k*(q*n*c)≤B

namespace Task
variable (env : Task b L B q u n c l w k a h)
include env

theorem args [NeZero b] (s : Mem) (hy : y≤B) :
    Arguments (taskRegs s L q u n c l w k a h y) B L q u n c l w k a h y := by
  obtain ⟨hp,hl,hk,hn,hq,hM⟩ := env.layers.bound
  have h₀ := env.layers.head_bound
  have h₁ := env.layers.narrow
  have h₂ := env.thin
  have h₃ := env.parent
  have h₄ := Nat.le_mul_of_pos_right q hp
  have h₅ := Nat.le_mul_of_pos_left (2*u) env.layers.rows
  exact ⟨⟨rfl,env.layers.space.lanes⟩,⟨rfl,by omega⟩,⟨rfl,by omega⟩,⟨rfl,by omega⟩,
    ⟨rfl,by omega⟩,⟨rfl,hl⟩,⟨rfl,by omega⟩,⟨rfl,by omega⟩,⟨rfl,by omega⟩,
    ⟨rfl,by omega⟩,⟨rfl,by omega⟩,⟨rfl,hy⟩,
    (sheet_mono h (q*n*c) (Nat.le_succ k)).trans env.layers.output⟩

theorem sealing : Sealing b L B q u n c w (sheet h (q*n*c) k) a := by
  have hx := env.parent
  have hh := env.layers.head_bound
  have hz := env.layers.output
  have hn := env.layers.triple
  rw [sheet_next] at hz
  exact ⟨env.layers.space,env.layers.rows,env.order,env.width,env.thin,
    env.layers.narrow,by omega,hz,by omega,Or.inr (by unfold sheet;omega)⟩

theorem child_le : a+q*n*c ≤ h := by
  have hh := env.child
  rw [show q*n*(2*c)=2*(q*n*c) by ring] at hh
  omega

end Task

namespace Arguments
variable (P : Arguments s B L q u n c l w k a h y)
include P
theorem fftArgs (m : Mem) : Args m s B 14 [L,q*n,n,c,l,k,h] fourierArgs :=
  .cons (slot_ok m 0 P.lanes.1 P.lanes.2) (.cons (slot_ok m 8 P.rows.1 P.rows.2)
    (.cons (slot_ok m 3 P.radix.1 P.radix.2) (.cons (slot_ok m 4 P.rank.1 P.rank.2)
    (.cons (slot_ok m 5 P.base.1 P.base.2) (.cons (slot_ok m 7 P.stages.1 P.stages.2)
    (.cons (slot_ok m 10 P.work.1 P.work.2) .nil))))))

theorem page (m : Mem) (hM : q*n*c≤B) :
    Runs m s B 7 (sheet h (q*n*c) k) resultPage := by
  have hx := P.endAt
  have hp := mul_ok (slot_ok m 8 P.rows.1 P.rows.2) (slot_ok m 4 P.rank.1 P.rank.2) hM
  exact add_ok (slot_ok m 10 P.work.1 P.work.2) (mul_ok (slot_ok m 7 P.stages.1 P.stages.2) hp (by omega)) hx

end Arguments

end BSV2.Appendix.Product.Machine
