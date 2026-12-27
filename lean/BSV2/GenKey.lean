import BSV2.GenGeo

/-! The compressed weight vector can be read straight from its key.
There is no need to enumerate r lanes to find a representative. -/
namespace BSV2.Layout
open Finset
variable {S : ℕ}

def code (t : WeightKey) :=
  t.1.val + 5*((t.2 0).val + 7*((t.2 1).val + 7*((t.2 2).val + 7*(t.2 3).val)))

theorem code_lt (t : WeightKey) : code t < 12005 := by
  unfold code
  have := (t.2 0).isLt
  have := (t.2 1).isLt
  have := (t.2 2).isLt
  have := (t.2 3).isLt
  omega

theorem code_inj : Function.Injective code := by
  intro t v h
  unfold code at h
  have := (t.2 0).isLt
  have := (t.2 1).isLt
  have := (t.2 2).isLt
  have := (t.2 3).isLt
  have := (v.2 0).isLt
  have := (v.2 1).isLt
  have := (v.2 2).isLt
  have := (v.2 3).isLt
  apply Prod.ext
  · exact Fin.ext (by omega)
  funext i
  fin_cases i <;> apply Fin.ext <;> norm_num <;> omega

def reachAt (P : Layout S) (t : WeightKey) (a : ℕ) :=
  let T := t.1.val*S
  let q : Fin 4 := ⟨charge (third P.e) T a % 4,Nat.mod_lt _ (by decide)⟩
  if t.1.val=3 then P.N else if t.1.val=4 then 0 else
    runLen P.N (third P.r) (T / third P.e) 0 - (t.2 q).val

theorem reachAt_key (P : Layout S) (n w a : ℕ) (ha : a<P.e) :
    P.reachAt (P.key n w) a = P.reach n w a := by
  by_cases h : w/P.r+3 ≤ 2*H n
  · simp [reachAt,key,typeOfLayer,h,reach]
  by_cases h' : 2*H n<w/P.r
  · simp [reachAt,key,typeOfLayer,h,h',reach]
  have he : (typeOfLayer n (w/P.r)).val = 2*H n-w/P.r := by
    simp only [typeOfLayer,ite_eq_right h,ite_eq_right h']
    exact min_eq_right (by omega)
  have hc := charge_lt (third_pos P.rankPos) (ha.trans_le (third_ge _)) (T:=P.left n w)
  have hh : 2*H n-w/P.r≠3 := by omega
  have hi : 2*H n-w/P.r≠4 := by omega
  simp only [reachAt,key,he,ite_eq_right hh,ite_eq_right hi,lenKey,reach,ite_eq_right h,
    ite_eq_right h',← show P.left n w=(2*H n-w/P.r)*S from rfl,Nat.mod_eq_of_lt hc]
  have H := len_mono (third_pos P.lanesPos) P.N (P.left n w / third P.e)
    (Nat.zero_le (w%P.r+charge (third P.e) (P.left n w) a))
  omega

end BSV2.Layout
