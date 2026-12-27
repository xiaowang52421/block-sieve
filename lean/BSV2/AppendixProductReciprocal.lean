import BSV2.AppendixProductRelation

/-! Generate the first U reciprocal coefficients of a fixed monic
polynomial, starting only with its U low coefficients. All words of
the new raw table are written in increasing order. -/
namespace BSV2.Appendix.Product.Machine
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

def backOffset (i : ℕ) := op .sub (reg i) (op .add (reg 1) (lit 1))
def inverseTerm (b : ℕ) := times b (indexE 4 (backOffset 3)) (indexE 5 (backOffset 2))
def inverseEntry (b : ℕ) := branch (reg 0)
  (minus b (lit 0) (sumMod b (reg 0) (inverseTerm b))) (lit (1:ZMod b).val)
def inverseSeries (b : ℕ) := stream 2 0 (inverseEntry b)
def inverseTime (U : ℕ) := 3+U*(20+28*U)

theorem inverseTerm_ok [NeZero b] (s : Mem) (hb : ModFits b B)
    (hx : Raw m a (forward P U)) (ha : a+U≤h) (hh : h+U≤B)
    (hi : i<U) (hn : ArrayAt m h i (fun j => (invCoeff P j).val))
    (hj : j < i) (v : ZMod b) :
    Runs m (frame s [v.val,j,i,U,a,h]) B 21
      (P.coeff (U-(j+1))*invCoeff P (i-(j+1))).val (inverseTerm b) := by
  let g := frame s [v.val,j,i,U,a,h]
  have h₁ := slot_ok m 1 (s:=g) (x:=j) rfl (show j≤B by omega)
  have h₂ := slot_ok m 2 (s:=g) (x:=i) rfl (show i≤B by omega)
  have h₃ := slot_ok m 3 (s:=g) (x:=U) rfl (show U≤B by omega)
  have h₄ := slot_ok m 4 (s:=g) (x:=a) rfl (show a≤B by omega)
  have h₅ := slot_ok m 5 (s:=g) (x:=h) rfl (show h≤B by omega)
  have he := add_ok h₁ (lit_ok m g (show 1≤B by omega)) (by omega)
  have hf := hx.access hb.base (by omega) h₄ ⟨U-(j+1),by omega⟩ (sub_ok h₃ he)
  have hg := read_ok (add_ok h₅ (sub_ok h₂ he) (by omega))
    (hn (i-(j+1)) (by omega)) (val_fits hb (invCoeff P (i-(j+1))))
  exact times_ok hb hf hg

theorem inverseEntry_ok [NeZero b] (s : Mem) (hb : ModFits b B)
    (hx : Raw m a (forward P U)) (ha : a+U≤h) (hh : h+U≤B)
    (hp : P.natDegree=U) (hi : i<U) (hn : ArrayAt m h i (fun j => (invCoeff P j).val)) :
    Runs m (frame s [i,U,a,h]) B (13+28*U) (invCoeff P i).val (inverseEntry b) := by
  let g := frame s [i,U,a,h]
  have h₀ := slot_ok m 0 (s:=g) (x:=i) rfl (show i≤B by omega)
  rw [recurrence hp hi]
  split
  next he =>
    rw [he] at h₀
    exact (no_ok h₀ _ (lit_ok m g (val_fits hb 1))).mono (by omega)
  next he =>
    have hr := sum_ok hb h₀ (fun j => P.coeff (U-(j+1))*invCoeff P (i-(j+1)))
      (fun _ hj v => inverseTerm_ok s hb hx ha hh hi hn hj v)
    have hd := minus_ok hb (lit_ok m g (val_fits hb 0)) hr
    rw [zero_sub,ZMod.val_zero] at hd
    exact (yes_ok h₀ he hd _).mono (by omega)

theorem inverseSeries_ok [NeZero b] (s : Mem) (hb : ModFits b B)
    (hx : Raw m a (forward P U)) (ha : a+U≤h) (hh : h+U≤B) (hp : P.natDegree=U) :
    ∃ v, Cmd.Runs m (frame s [U,a,h]) B (inverseTime U) v (inverseSeries b) ∧
      Keeps h U m v ∧ Raw v h (reciprocal P U) := by
  let g := frame s [U,a,h]
  have hs (i : ℕ) (hi : i<U) (v : Mem) (hv : Keeps h i m v)
      (hn : ArrayAt v h i (fun j => (invCoeff P j).val)) :
      Runs v (push g i) B (13+28*U) (invCoeff P i).val (inverseEntry b) :=
    inverseEntry_ok s hb (hx.transfer hv (Or.inl ha)) ha hh hp hi hn
  obtain ⟨v,hr,hk,he⟩ := stream_data (s:=g) (i:=2) (j:=0) hh rfl rfl
    (fun j => (invCoeff P j).val) hs
  exact ⟨v,hr.mono (le_of_eq (by unfold inverseTime;ring)),hk,fun i => he _ i.isLt⟩


end BSV2.Appendix.Product.Machine
