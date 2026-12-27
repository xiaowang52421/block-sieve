import BSV2.LunaEdgesPolyPadInverseMath
import BSV2.AppendixProductReciprocal

/-! Build the padded low coefficient table and run the reciprocal generator. -/
namespace BSV2.Appendix.Product.Machine
open RAM RAM.Expr RAM.Planes Monic
variable {b B u d p a : ℕ} {m s v : Mem} {F : Polynomial (ZMod b)}

def padEntry : Expr := branch (op .lt (reg 0) (op .sub (reg 1) (reg 2)))
  (lit 0) (load (op .add (reg 3) (op .sub (reg 0) (op .sub (reg 1) (reg 2)))))

def padCoefficients : Cmd := stream 3 0 padEntry

def padTime (u : ℕ) := 3+u*27

theorem padEntry_ok [NeZero b] (g : Mem) (hb : ModFits b B)
    (hx : Raw m p (forward F d)) (hd : F.natDegree=d) (hdu : d≤u)
    (hp : p+d≤a) (ha : a+u≤B) (hi : i<u) (hv : Keeps a i m v) :
    Runs v (push (frame g [u,d,p,a]) i) B 20
      ((shiftMonic u d F).coeff i).val padEntry := by
  let f := push (frame g [u,d,p,a]) i
  have hi' := slot_ok v 0 (s:=f) (x:=i) rfl (show i≤B by omega)
  have hu' := slot_ok v 1 (s:=f) (x:=u) rfl (show u≤B by omega)
  have hd' := slot_ok v 2 (s:=f) (x:=d) rfl (show d≤B by omega)
  have hp' := slot_ok v 3 (s:=f) (x:=p) rfl (show p≤B by omega)
  have hsub := sub_ok hu' hd'
  have htest := lt_ok hi' hsub (by omega : 1≤B)
  by_cases he : i < u-d
  · simp only [he,ite_true] at htest
    simp only [shiftMonic_coeff,he,ite_true,ZMod.val_zero]
    exact (yes_ok htest (by decide) (lit_ok v f (by omega : 0≤B)) _).mono (by omega)
  · simp only [he,ite_false] at htest
    have hj : i-(u-d)<d := by omega
    have hv' := hv (p+(i-(u-d))) (Or.inl (by omega : p+(i-(u-d))<a))
    have hx' := hx (⟨i-(u-d),hj⟩ : Fin d)
    change m (p+(i-(u-d))) = (F.coeff (i-(u-d))).val at hx'
    have hl := read_ok (add_ok hp' (sub_ok hi' hsub) (by omega))
      (hv'.trans hx') ((ZMod.val_lt _).le.trans hb.base)
    simp only [shiftMonic_coeff,he,ite_false]
    exact (no_ok htest _ hl).mono (by omega)

theorem padCoefficients_ok [NeZero b] (g : Mem) (hb : ModFits b B)
    (hx : Raw m p (forward F d)) (hd : F.natDegree=d) (hdu : d≤u)
    (hp : p+d≤a) (ha : a+u≤B) :
    ∃ v, Cmd.Runs m (frame g [u,d,p,a]) B (padTime u) v padCoefficients ∧
      Keeps a u m v ∧ Raw v a (forward (shiftMonic u d F) u) := by
  have hs (i : ℕ) (hi : i<u) (w : Mem) (hw : Keeps a i m w)
      (_ : ArrayAt w a i (fun j => ((shiftMonic u d F).coeff j).val)) :
      Runs w (push (frame g [u,d,p,a]) i) B 20
        ((shiftMonic u d F).coeff i).val padEntry :=
    padEntry_ok g hb hx hd hdu hp ha hi hw
  obtain ⟨w,hw,hk,he⟩ := stream_data (s:=frame g [u,d,p,a]) (i:=3) (j:=0)
    ha rfl rfl (fun j => ((shiftMonic u d F).coeff j).val) hs
  exact ⟨w,hw.mono (le_of_eq (by unfold padTime; ring)),hk,fun i => he _ i.isLt⟩

end BSV2.Appendix.Product.Machine

