import BSV2.RadixTrim

/-! Building and using the short-word reduction table with the RAM
evaluator. Each nonzero key uses one already written entry. -/
namespace BSV2.RAM
open Expr Radix
variable {m s : Mem} {R b B W a x y t u v i : ℕ} {e f g : Expr}

def trimCell (b : ℕ) := branch (reg 0)
  (op .add (op .mod (op .mod (reg 0) (reg 3)) (lit b))
    (op .mul (reg 3) (indexE 1 (op .div (reg 0) (reg 3))))) (lit 0)

def trimProgram (b : ℕ) := stream 0 1 (trimCell b)

theorem trim_program (m s : Mem) (hr : 1 < R) (hr' : R ≤ B) (hb : 0 < b)
    (hb' : b ≤ B) (h : a+R^W ≤ B) :
    ∃ w, Cmd.Runs m (frame s [a,R^W,R]) B (3+23*R^W) w (trimProgram b) ∧
      Keeps a (R^W) m w ∧ ArrayAt w a (R^W) (trim R b) := by
  let p := frame s [a,R^W,R]
  rw [Nat.mul_comm 23]
  refine stream_data (m:=m) (s:=p) (i:=0) (j:=1) (t:=16) h rfl rfl _ ?_
  intro x hx w _ f
  have I := slot_ok w 0 (s:=push p x) (x:=x) rfl (by omega : x ≤ B)
  by_cases h0 : x=0
  · subst x
    rw [trim_zero]
    unfold trimCell
    exact (no_ok I _ (lit_ok _ _ (Nat.zero_le _))).mono (by omega)
  have P := slot_ok w 3 (s:=push p x) (x:=R) rfl hr'
  have L := Nat.div_lt_self (Nat.pos_of_ne_zero h0) hr
  have D := div_ok I P (by omega)
  have T := index_ok (i:=1) (a:=a) (N:=x) (by omega) rfl f D L ((trim_le hr b (x/R)).trans (by omega))
  have U := mod_ok (mod_ok I P (by omega)) (lit_ok _ _ hb') hb
  have hh := trim_le hr b x
  rw [trim_eq hr] at hh ⊢
  exact yes_ok I h0 (add_ok U (mul_ok P T (by omega)) (by omega)) _

def trimRead (g e : Expr) := load (op .add g e)
def trimMerge (g e f : Expr) := trimRead g (op .add e f)

theorem trim_read (hr : 1 < R) (h : a+R^W ≤ B) (p : ArrayAt m a (R^W) (trim R b))
    (hg : Runs m s B v a g) (he : Runs m s B t x e) (hx : x < R^W) :
    Runs m s B (v+t+2) (trim R b x) (trimRead g e) := by
  exact (read_ok (add_ok hg he (by omega)) (p _ hx)
    ((trim_le hr _ _).trans (result_le he))).mono (by omega)

theorem trim_merge (hb : 2*b ≤ R) (h : a+R^W ≤ B) (p : ArrayAt m a (R^W) (trim R b))
    (hg : Runs m s B v a g) (he : Runs m s B t x e) (hf : Runs m s B u y f)
    (hx : Clean R b W x) (hy : Clean R b W y) :
    Runs m s B (v+t+u+3) (trim R b (x+y)) (trimMerge g e f) := by
  have hp := hx.2 0
  have hxy := hx.add_lt hy hb
  exact (trim_read (by omega) h p hg (add_ok he hf (by omega)) hxy).mono (by omega)

end BSV2.RAM
