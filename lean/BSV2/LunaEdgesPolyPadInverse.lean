import BSV2.LunaEdgesPolyPadInverseRun

/-! A padded reciprocal table uses the same fixed program for every
polynomial. The source is retained and only the two adjacent scratch
intervals may change. -/
namespace BSV2.Appendix.Product.Machine
open RAM RAM.Expr RAM.Planes Monic
variable {b B u d p a : ℕ} {m g : Mem} {F : Polynomial (ZMod b)}

def padInverse (b : ℕ) : Cmd := .seq padCoefficients
  (.call [reg 0,reg 3,op .add (reg 3) (reg 0)] (inverseSeries b))

def padInverseTime (u : ℕ) := padTime u + 8 + inverseTime u

theorem padInverseTime_bound (u : ℕ) : padInverseTime u ≤ 50*(u+1)^2 := by
  unfold padInverseTime padTime inverseTime
  nlinarith

theorem padInverse_ok [NeZero b] [Nontrivial (ZMod b)] (g : Mem) (hb : ModFits b B)
    (hm : F.Monic) (hd : F.natDegree=d) (hdu : d≤u)
    (hx : Raw m p (forward F d)) (hp : p+d≤a) (ha : a+2*u≤B) :
    ∃ w, Cmd.Runs m (frame g [u,d,p,a]) B (padInverseTime u) w (padInverse b) ∧
      Keeps a (2*u) m w ∧ Raw w (a+u) (Poly.part u (Poly.reciprocal F)) := by
  obtain ⟨v,hv,hkv,hy⟩ := padCoefficients_ok g hb hx hd hdu hp (by omega : a+u≤B)
  let s := frame g [u,d,p,a]
  have hu := slot_ok v 0 (s:=s) (x:=u) rfl (show u≤B by omega)
  have ha' := slot_ok v 3 (s:=s) (x:=a) rfl (show a≤B by omega)
  have haa := add_ok ha' hu (show a+u≤B by omega)
  have args : Args v s B 8 [u,a,a+u] [reg 0,reg 3,op .add (reg 3) (reg 0)] :=
    .cons hu (.cons ha' (.cons haa .nil))
  obtain ⟨w,hw,hkw,hres⟩ := prepare s hb hy (by omega : a+u≤a+u)
    (by omega : a+u+u≤B) (shiftMonic_degree hm hd hdu)
  have hrun := Cmd.call_ok args hw
  have hresult : Raw w (a+u) (Poly.part u (Poly.reciprocal F)) := by
    simpa only [Monic.reciprocal,shiftMonic_reciprocal] using hres.inverse
  refine ⟨w,?_,?_,hresult⟩
  · exact (Cmd.seq_ok hv hrun).mono (by unfold padInverseTime; omega)
  · simpa only [two_mul] using hkv.adjacent hkw

end BSV2.Appendix.Product.Machine
