import BSV2.AppendixGenerator
import BSV2.RAMArgs
import BSV2.RAMLog

/-!
One bank contains every width from zero through K. Its fixed stride
is independent of the table counts, so the replay program need not
search for the appropriate table. A compiler is fixed with the engine.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n : ℕ} [NeZero b] {A : Engine (ZMod b)}
  {s m w : Mem}

def address (t v K k : ℕ) := t+k*space v K

def size (v K : ℕ) := (K+1)*space v K

theorem space_mono (v : ℕ) (h : k ≤ K) : space v k ≤ space v K := by
  unfold space widths span
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h
  gcongr

theorem interval (t v : ℕ) (hk : k ≤ K) :
    t ≤ address t v K k ∧ address t v K k+space v k ≤ t+size v K := by
  refine ⟨Nat.le_add_right ..,?_⟩
  unfold address size
  rw [add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_left (space_mono v hk) _).trans
    ((Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hk)))) _

theorem earlier (t v : ℕ) (hi : i < k) (hk : k ≤ K) :
    address t v K i+(span v i+1) ≤ address t v K k := by
  have hu := (page_le v i).trans (space_mono v (hi.le.trans hk))
  unfold address
  rw [add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_left hu _).trans
    ((Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ hi))) _

theorem room_size (v K : ℕ) :
    space v K ≤ size v K ∧ 4 ≤ size v K ∧ K+1 ≤ size v K :=
  have h : space v K ≤ size v K := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  ⟨h,(space_ge ..).trans h,Nat.le_mul_of_pos_right _ (space_pos ..)⟩

theorem extra (v k : ℕ) : v ≤ span v k := by
  have h := Nat.le_mul_of_pos_right v (show 0<2*2^k by positivity)
  exact ((h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0<4))).trans (Nat.le_add_right ..)

theorem credit_le (v K : ℕ) : v ≤ size v K :=
  (extra v K).trans ((Nat.le_succ _).trans
    ((page_le ..).trans (room_size ..).1))

def BoundPage (A : Engine (ZMod b)) (j t v K k : ℕ) (m : Mem) :=
  Stored (digitEquiv b).symm (Tape.cubeCode k) (Tape.cubeCode k) (A.selected j k) m
    (address t v K k) (span v k)

structure Book (A : Engine (ZMod b)) (j t v K : ℕ) (m : Mem) : Prop where
  stage : 3 ≤ j
  paid : fee (A.code j) ≤ v
  atWidth : ∀ k ≤ K, BoundPage A j t v K k m

namespace Book

theorem left (h : Book A j t v K m) (hk : Keeps a n m w) (he : t+size v K ≤ a) :
    Book A j t v K w := by
  refine ⟨h.stage,h.paid,fun k h₁ => (h.atWidth k h₁).left hk ?_⟩
  exact (Nat.add_le_add_left (page_le ..) _).trans ((interval t v h₁).2.trans he)

theorem right (h : Book A j t v K m) (hk : Keeps a n m w) (he : a+n ≤ t) :
    Book A j t v K w :=
  ⟨h.stage,h.paid,fun k h₁ => (h.atWidth k h₁).right hk (he.trans (interval t v h₁).1)⟩

theorem good (h : Book A j t v K m) (k : ℕ) :
    (A.selected j k).Good (shearPower k) := (A.selected_correct h.stage h.paid k).1

theorem count (h : Book A j t v K m) (k : ℕ) :
    ((A.selected j k).count:ℝ) ≤ v*(2:ℝ)^k*((k:ℝ)+1)^Cost.stageRate j :=
  (A.selected_correct h.stage h.paid k).2

end Book

structure Compiler (A : Engine (ZMod b)) where
  body : Cmd
  degree : ℕ
  correct : ∀ (J : Job A) (m s : Mem), ∃ w,
    Cmd.Runs m (args s J.t J.v J.k J.code) (J.words^degree)
      (J.scale*J.control^degree) w body ∧
    Keeps J.t (space J.v J.k) m w ∧ FinalPage J (digitEquiv b).symm w

theorem compiler_exists (A : Engine (ZMod b)) : Nonempty (Compiler A) := by
  obtain ⟨c,d,h⟩ := generate_command A (digitEquiv b).symm
  exact ⟨⟨c,d,h⟩⟩

end BSV2.Appendix.Gen.Emit.Bank
