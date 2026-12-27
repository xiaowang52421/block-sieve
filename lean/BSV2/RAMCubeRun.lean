import BSV2.RAMCubeCode

/-! In-place classical shear. The nested loops initialize their own
indices. Upper partners are never overwritten, regardless of ordering. -/
namespace BSV2.RAM.Cube
open Packed.Bits Expr Planes Trace Tensor
variable {b k L B j d : ℕ} {w m : Mem}

theorem skip_ok (w s : Mem) (B : ℕ) : Cmd.Runs w s B 1 w .skip :=
  good_pay _ (Nat.zero_le B) _

theorem active_one (x : Ix k) (j : ℕ) : bit x j = true ↔ (x.val >>> j)%2 = 1 := by
  rw [bit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,Nat.shiftRight_eq_div_pow]

theorem preserve (v : Ix k → V b L) (x y : Ix k) (h : y.val ≠ x.val) :
    passState v j (x.val+1) y = passState v j x.val y := by
  simp only [passState,show y.val < x.val+1 ↔ y.val < x.val by omega]

def passCost (b k : ℕ) := 3+2^k*(opCost b 4 8+13)
def time (b k : ℕ) := 3+k*(passCost b k+3)

variable [NeZero b] (h : Room b L k d B)
include h

theorem update_ok (s : Mem) (v : Ix k → V b L) (x : Ix k) (hj : j < k)
    (hk : Keeps d x.val m w) (hp : Stored w d (passState v j x.val)) :
    ∃ w', Cmd.Runs w (atIndex s L d k j x.val) B (opCost b 4 8+10) w' (update b) ∧
      Keeps d (x.val+1) m w' ∧ Stored w' d (passState v j (x.val+1)) := by
  have ha := active_ok h s w x hj
  cases hx : bit x j with
  | true =>
    rw [(active_one x j).mp hx] at ha
    refine ⟨w,(Cmd.yes_ok ha (by decide) (skip_ok _ _ _) (move b)).mono (by omega),
      fun a he => hk a (by omega),?_⟩
    intro y
    rcases eq_or_ne y.val x.val with he|he
    · obtain rfl := Fin.ext he
      rw [untouched v hj y hx]
      have hr := hp y
      rw [untouched v hj y hx] at hr
      exact hr
    · rw [preserve v x y he]
      exact hp y
  | false =>
    have hn : (x.val >>> j)%2 ≠ 1 := fun e => Bool.false_ne_true (hx.symm.trans ((active_one x j).mpr e))
    rw [show (x.val >>> j)%2 = 0 by omega] at ha
    obtain ⟨z,hz,he⟩ := move_ok h s v x hj hx hp
    refine ⟨_,(Cmd.no_ok ha .skip hz).mono (by omega),hk.write_next z,?_⟩
    intro y
    rcases eq_or_ne y.val x.val with h'|h'
    · have hy : y = x := Fin.ext h'
      subst y
      rw [write,ite_eq_left rfl,passState,ite_eq_left (by omega)]
      exact he
    · rw [write,ite_eq_right (by omega),preserve v x y h']
      exact hp y

theorem pass_ok (s : Mem) (v : Ix k → V b L) (hj : j < k)
    (hp : Stored m d (row v j)) :
    ∃ w, Cmd.Runs m (push (indices s L d k) j) B (passCost b k) w (pass b) ∧
      Keeps d (2^k) m w ∧ Stored w d (row v (j+1)) := by
  let I (r : ℕ) (w : Mem) := Keeps d r m w ∧ Stored w d (passState v j r)
  have hi : I 0 m := ⟨Keeps.refl _ _ _,fun x => by simpa only [passState,Nat.not_lt_zero,ite_false] using hp x⟩
  have hn := slot_ok m 2 (s:=push (indices s L d k) j) (x:=2^k) rfl h.n
  obtain ⟨w,hw,hk,hs⟩ := Cmd.repeat_const hn I hi
    (c:=update b) (u:=opCost b 4 8+10)
    (fun r hr _ hw => update_ok h s v ⟨r,hr⟩ hj hw.1 hw.2)
  refine ⟨w,hw.mono (by unfold passCost; exact le_of_eq (by ring)),hk,?_⟩
  intro x
  have he := hs x
  rwa [passState,ite_eq_left x.isLt] at he

theorem transform_ok (s : Mem) (v : Ix k → V b L) (hp : Stored m d v) :
    ∃ w, Cmd.Runs m (indices s L d k) B (time b k) w (transform b) ∧
      Keeps d (2^k) m w ∧ Stored w d (row v k) := by
  let I (r : ℕ) (w : Mem) := Keeps d (2^k) m w ∧ Stored w d (row v r)
  have hz : row v 0 = v := by funext x i; exact start _ _
  have hi : I 0 m := ⟨Keeps.refl _ _ _,by rw [hz]; exact hp⟩
  have hs (j : ℕ) (hj : j < k) (w : Mem) (hw : I j w) :
      ∃ w', Cmd.Runs w (push (indices s L d k) j) B (passCost b k) w' (pass b) ∧ I (j+1) w' := by
    obtain ⟨w',hw',hk,hp'⟩ := pass_ok h s v hj hw.2
    exact ⟨w',hw',fun a ha => (hk a ha).trans (hw.1 a ha),hp'⟩
  have hn := slot_ok m 0 (s:=indices s L d k) (x:=k) rfl h.height
  obtain ⟨w,hw,hp'⟩ := Cmd.repeat_const hn I hi hs
  exact ⟨w,hw.mono (by unfold time; omega),hp'⟩

theorem classical_shear (s : Mem) (v : BoolGrid k → V b L) (hp : Stored m d (v ∘ coords)) :
    ∃ w, Cmd.Runs m (indices s L d k) B (time b k) w (transform b) ∧
      Keeps d (2^k) m w ∧ Stored w d (fun x i => shearPower k (fun a => v a i) (coords x)) := by
  obtain ⟨w,hw,hk,hs⟩ := transform_ok h s _ hp
  have he : row (v ∘ coords) k = fun x i => shearPower k (fun a => v a i) (coords x) :=
    funext fun x => funext fun i => finish (fun a => v a i) x
  rw [he] at hs
  exact ⟨w,hw,hk,hs⟩

end BSV2.RAM.Cube
