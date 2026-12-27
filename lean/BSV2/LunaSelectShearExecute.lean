import BSV2.LunaSelectShearReplay
import BSV2.AppendixBankExecute

/-! Execute a uniformly generated table and preserve its entire bank. -/
namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open RAM Tensor RAM.Tape RAM.Planes
variable {b t K k B d : ℕ} [NeZero b] {α : ℝ} {U : UniformShear b α}
  {s m w : Mem} {L : ℕ} {x : BoolGrid k → V b L}

theorem Pages.direct (h : U.Pages t K m) (s : Mem) (hk : k ≤ K)
    (hs : Planes.Space b L B) (ht : t+size U.factor K ≤ d)
    (hd : d+need k (U.table k).count ≤ B)
    (hx : Loaded (cubeCode k) m d x) :
    let P := U.table k
    let z := address t U.factor K k
    ∃ w, Cmd.Runs m (callRegs s L z (z+4*P.count) d (2^k) (2^k) P.count) B
        (Tape.duration b P.count (2^k)) w (execute b) ∧
      Keeps (d+2^k) (1+P.count+2^k) m w ∧
      Loaded (cubeCode k) w (output d k P.count) (transformed x) := by
  have hp : Stored (digitEquiv b).symm _ _ _ _ _ _ := h k hk
  have hi := (interval t U.factor hk).2.trans ht
  have he := hp.fit
  have hq := page_le U.factor k
  have h4 := (room_size U.factor K).2.1
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  unfold need at hd
  have hr : Room b L B (address t U.factor K k) d (2^k+1) (U.table k).count :=
    ⟨hs,by omega,by omega,by omega⟩
  exact execute_ok s hr (by unfold endAt;omega) (by omega) (by omega)
    hp.recorded hp.refs hx (U.good k)

theorem Pages.execute (h : U.Pages t K m) (s : Mem) (hk : k ≤ K)
    (hs : Planes.Space b L B) (ht : t+size U.factor K ≤ d)
    (hd : d+need k (U.table k).count ≤ B)
    (hx : Loaded (cubeCode k) m d x) :
    let P := U.table k
    ∃ w, Cmd.Runs m (replayRegs s t U.factor K k L d) B (ticks b k P.count) w (replay b) ∧
      Keeps (d+2^k) (1+P.count+2^k) m w ∧ U.Pages t K w ∧
      Loaded (cubeCode k) w (output d k P.count) (transformed x) := by
  let u := replayRegs s t U.factor K k L d
  obtain ⟨w,hc,hkeep,hy⟩ := h.direct u hk hs ht hd hx
  have hb := ht.trans ((Nat.le_add_right _ _).trans hd)
  obtain ⟨ra,rg,rp,rh⟩ := h.addresses s L d hk hb
  have hL : L ≤ B := Nat.lt_two_pow_self.le.trans hs.span
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  unfold need at hd
  have rd := Expr.slot_ok m 0 (s:=u) (x:=d) rfl (show d ≤ B by omega)
  have rl := Expr.slot_ok m 1 (s:=u) (x:=L) rfl hL
  have r := Expr.add_ok rp (Expr.lit_ok _ _ (by omega : 1 ≤ B)) (by omega)
  have he := Cmd.call_ok (.cons rg (.cons r (.cons rd (.cons ra (.cons rl
    (.cons rp (.cons rh .nil))))))) hc
  exact ⟨w,he,hkeep,h.left hkeep (by omega),hy⟩

end BSV2.Appendix.Gen.Emit.Bank.UniformShear
