import BSV2.RecoverDeposit

/-! Both residue indices range over 64 elements in the instruction
language. The accumulator begins at zero, even in nonzero memory. -/
namespace BSV2.RAM.Recovery
open Expr Packets Finset
open Prefix (Input)
variable {n b S B i T : ℕ} {m : Mem} {F G A : ℕ → ZMod b} {c : Cmd}

def repeat64 (c : Cmd) := Cmd.repeatN (lit 64) c
def repeatTime (T : ℕ) := 3+64*(T+3)

theorem Space.accumulate [NeZero b] (z : Space n b S B) (h : Stock m n S F G)
    (ha : Input m n (block n 6) A) (s : Mem) (f : ℕ → ℕ → ZMod b)
    (step : ∀ i<64, ∀ u, Stock u n S F G → ∀ Y : ℕ → ZMod b,
      Input u n (block n 6) Y →
      ∃ v, Cmd.Runs u (push s i) B T v c ∧ Area n 6 u v ∧
        Input v n (block n 6) (fun t => Y t + f i t)) :
    ∃ u, Cmd.Runs m s B (repeatTime T) u (repeat64 c) ∧ Area n 6 m u ∧
      Input u n (block n 6) (fun t => A t + ∑ i ∈ range 64, f i t) := by
  let Y (k t : ℕ) := A t + ∑ i ∈ range k, f i t
  let I (k : ℕ) (u : Mem) := Area n 6 m u ∧ Input u n (block n 6) (Y k)
  have h₀ : I 0 m := ⟨Area.refl _ _ _,ha.congr (fun _ _ => by simp [Y])⟩
  have adv (i : ℕ) (hi : i<64) (u : Mem) (hu : I i u) :
      ∃ v, Cmd.Runs u (push s i) B T v c ∧ I (i+1) v := by
    obtain ⟨v,V,hv,he⟩ := step _ hi u (h.left z hu.1 (by decide)) _ hu.2
    refine ⟨v,V,hu.1.trans hv,he.congr (fun t _ => ?_)⟩
    simp only [Y,sum_range_succ,add_assoc]
  have hb := z.toScale.limits
  obtain ⟨u,U,hu,hv⟩ := Cmd.repeat_const (lit_ok m s (by omega : 64≤B)) I h₀ adv
  exact ⟨u,U.mono (by unfold repeatTime; omega),hu,hv⟩

def classRow (L : Labels n S) (F G : ℕ → ZMod b) (i t : ℕ) :=
  ∑ j ∈ range 64, piece L F G i j t

theorem Space.row_ok [NeZero b] (z : Space n b S B) (h : Stock m n S F G)
    (ha : Input m n (block n 6) A) (hi : i<64) (s : Mem) :
    ∃ u, Cmd.Runs m (push (board s n S) i) B (repeatTime (pairTime n S)) u
        (repeat64 (pairCmd b)) ∧ Area n 6 m u ∧
      Input u n (block n 6) (fun t => A t+classRow z.labels F G i t) :=
  z.accumulate h ha _ (piece z.labels F G i) (fun _ hj _ h' _ ha' => z.pair_ok h' ha' hi hj s)

def repairs (b : ℕ) := Cmd.seq (fill 18 1 (lit 0)) (repeat64 (repeat64 (pairCmd b)))
def repairsTime (n S : ℕ) := fillTime n 1+repeatTime (repeatTime (pairTime n S))

theorem Space.repairs_ok [NeZero b] (z : Space n b S B) (h : Stock m n S F G) (s : Mem) :
    ∃ u, Cmd.Runs m (board s n S) B (repairsTime n S) u (repairs b) ∧ Area n 6 m u ∧
      Input u n (block n 6) (shortRepairs z.labels (mass n F) (mass n G)) := by
  let zero : ℕ → ZMod b := fun _ => 0
  obtain ⟨v,V,hk,hv⟩ := fill_ok (s:=board s n S) (m:=m) (i:=18) (j:=1) (n:=n)
    (x:=block n 6) (t:=1) (e:=lit 0) rfl rfl (z.vec (by decide)) zero
    (fun _ _ _ _ _ => by simp only [zero,ZMod.val_zero]; exact lit_ok _ _ (Nat.zero_le _))
  have H := Area.vector le_rfl (by decide : 6<14) hk
  obtain ⟨u,U,hu,he⟩ := z.accumulate (h.left z H (by decide)) hv (board s n S)
    (classRow z.labels F G) (T:=repeatTime (pairTime n S)) (c:=repeat64 (pairCmd b))
    (fun _ hi _ h' _ ha' => z.row_ok h' ha' hi s)
  refine ⟨u,Cmd.seq_ok V U,H.trans hu,he.congr (fun t _ => ?_)⟩
  rw [repairs_by_pairs,show zero t = 0 from rfl,zero_add]
  rfl

end BSV2.RAM.Recovery
