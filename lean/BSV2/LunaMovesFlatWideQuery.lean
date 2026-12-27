import BSV2.LunaMovesFlatQuery

/-! A relocated query needs to preserve only the local output window. -/
namespace BSV2.RAM.Flat
open Trace RAM.Expr

private theorem query_wide_env (s : Mem) (u d t : ℕ) :
    Env 2 (t+3) (frame 0 [u,d]) (frame s [u,d,t+3]) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    interval_cases i <;> rfl
  · intro i hi
    have he : i = (i-2)+2 := by omega
    rw [he]
    rfl

theorem query_wide_ok {t u d i B P k L : ℕ} {m s v : Mem} {q : Cmd}
    (hs : s 0=t) (hu : m t=u) (hd : m (t+1)=d) (hi : m (t+2)=i)
    (hb : t+3+(B+i+u+d+v i+1)≤P)
    (hr : Cmd.Runs (atBase (t+3) m) (frame 0 [u,d]) B k v q)
    (hk : Keeps 0 L (atBase (t+3) m) v) :
    ∃ w, Cmd.Runs m s P (k*3+100) w (query q) ∧ Keeps t (L+4) m w ∧ w t=v i := by
  have ht : t ≤ P := by omega
  have hu' : u ≤ P := by omega
  have hd' : d ≤ P := by omega
  have hbase : t+3 ≤ P := by omega
  have hidx : t+3+i ≤ P := by omega
  have hv : v i ≤ P := by omega
  have hreg := slot_ok m 0 hs ht
  have ha := read_ok hreg hu hu'
  have hb' := read_ok (add_ok hreg (lit_ok m s (show 1≤P by omega))
    (show t+1≤P by omega)) hd hd'
  have hc := add_ok hreg (lit_ok m s (show 3≤P by omega)) hbase
  have hargs : Args m s P 12 [u,d,t+3]
      [.load (.reg 0), .load (.op .add (.reg 0) (.lit 1)),
        .op .add (.reg 0) (.lit 3)] :=
    .cons ha (.cons hb' (.cons hc .nil))
  obtain ⟨w,hw,he,hkeep⟩ := relocate_ok (show (t+3)+B≤P by omega)
    (query_wide_env s u d t) hr
  have hkeep' : Keeps (t+3) L m w := by
    intro a ha
    rcases ha with ha | ha
    · exact hkeep a (Or.inl ha)
    · have hidx' : 0+L ≤ a-(t+3) := by omega
      have he' := congrFun he (a-(t+3))
      have hk' := hk (a-(t+3)) (Or.inr hidx')
      change w (t+3+(a-(t+3))) = v (a-(t+3)) at he'
      change v (a-(t+3)) = m (t+3+(a-(t+3))) at hk'
      have heq : t+3+(a-(t+3)) = a := by omega
      rw [heq] at he' hk'
      exact he'.trans hk'
  have hcall := Cmd.call_ok hargs hw
  have hwi : w (t+2)=i := (hkeep _ (Or.inl (by omega))).trans hi
  have hwv : w (t+3+i)=v i := congrFun he i
  have hreg' := slot_ok w 0 hs ht
  have hindex := read_ok (add_ok hreg' (lit_ok w s (show 2≤P by omega))
    (show t+2≤P by omega)) hwi (show i≤P by omega)
  have haddr := add_ok (add_ok hreg' (lit_ok w s (show 3≤P by omega)) hbase)
    hindex hidx
  have hval := read_ok haddr hwv hv
  have hstore := Cmd.store_ok hreg' hval
  refine ⟨write w t (v i),?_,?_,?_⟩
  · exact (Cmd.seq_ok hcall hstore).mono (by omega)
  · intro a ha
    have hn : a ≠ t := by omega
    have hk' : a < t+3 ∨ (t+3)+L ≤ a := by omega
    simp only [write,hn,ite_false]
    exact hkeep' a hk'
  · simp only [write,ite_true]

end BSV2.RAM.Flat
