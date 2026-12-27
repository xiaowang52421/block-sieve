import BSV2.DirectClassify

/-! One terminating program for every product in the boundary set.
The branch predicate is measured as part of the execution. -/
namespace BSV2.RAM.Packets
open BSV2.Bundle Expr Finset
open Boundary (tau V regular exceptions)
variable {n b v D B a r w x y W : ℕ} {m : Mem} {F G : ℕ → ZMod b} {mode : Bool}

def classify := branch (op .lt (fixedPower (reg 6) 30) (reg 1)) (lit 0)
  (Expr.call [reg 7,reg 2] powerScan)

def selected (n W : ℕ) := regular n n.sqrt W (H n) (ell n)
def dispatch (mode : Bool) (b : ℕ) := Cmd.branch classify (ordinary mode) (exceptional mode b)
def dispatchTime (n W v : ℕ) := 74+degree v*21+
  if v ∈ selected n W then ordinaryTime n v else exceptionalTime n v

theorem Site.classify_ok (z : Site n b D a r w B)
    (d : Data mode n v D x y a r F G m) (hv : v ∈ V n n.sqrt W) (s : Mem) :
    Runs m (sample s n b v D x y a r w) B (73+degree v*21)
      (if v ∈ selected n W then 1 else 0) classify := by
  let f := sample s n b v D x y a r w
  have hp := z.asPage d hv
  have hn := hp.small
  have hd := hp.room
  have ht : tau v ≤ n := (Nat.card_divisors_le_self v).trans hp.le
  have hl := (height_le (Nat.sqrt_pos.mp z.large.sqrt_pos)).trans (Nat.sqrt_le_self n)
  have he := ell_le_height n
  have hk : H n^30 ≤ n :=
    (Nat.pow_le_pow_right (height_pos n) (by decide : 30≤128)).trans
      ((Boundary.height_128_le rfl z.large.high).trans (Nat.sqrt_le_self n))
  have H' := slot_ok m 6 (s:=f) (x:=H n) rfl (by omega : H n≤B)
  have T := slot_ok m 1 (s:=f) (x:=tau v) rfl (by omega : tau v≤B)
  have E := slot_ok m 7 (s:=f) (x:=ell n) rfl (by omega : ell n≤B)
  have P := slot_ok m 2 (s:=f) (x:=D) rfl (by omega : D≤B)
  have C := lt_ok (fixedPower_ok H' (height_pos n) (by omega : H n^30≤B)) T (by omega)
  have A := Expr.call_ok (.cons E (.cons P .nil))
    (powerScan_ok (s:=frame f [ell n,D]) z.large hp rfl rfl)
  rw [pass_full] at A
  by_cases h : H n^30 < tau v
  · have hx : v ∉ selected n W := fun x => h.not_ge (Boundary.mem_regular.mp x).2.1
    rw [ite_eq_left h] at C
    rw [ite_eq_right hx]
    exact (yes_ok C one_ne_zero (lit_ok _ _ (Nat.zero_le _)) _).mono (by omega)
  · rw [ite_eq_right h] at C
    simp only [selected,Boundary.mem_regular,hv,le_of_not_gt h,true_and]
    exact (no_ok C _ A).mono (by omega)

theorem Site.dispatch_ok [NeZero b] (z : Site n b D a r w B)
    (d : Data mode n v D x y a r F G m) (hv : v ∈ V n n.sqrt W) (s : Mem) :
    ∃ u, Cmd.Runs m (sample s n b v D x y a r w) B (dispatchTime n W v) u (dispatch mode b) ∧
      Done n v a w F G m u := by
  have C := z.classify_ok d hv s
  unfold dispatchTime
  by_cases h : v ∈ selected n W
  · rw [ite_eq_left h] at C ⊢
    obtain ⟨u,U,hu⟩ := (z.zone (of_regular h)).ordinary_ok d s
    exact ⟨u,(Cmd.yes_ok C one_ne_zero U _).mono (by omega),hu⟩
  · rw [ite_eq_right h] at C ⊢
    obtain ⟨u,U,hu⟩ := z.exceptional_ok d hv s
    exact ⟨u,(Cmd.no_ok C _ U).mono (by omega),hu⟩

end BSV2.RAM.Packets
