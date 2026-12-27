import BSV2.AppendixBankReplay

/-! Replay from a precomputed table. Packed input, precomputation
and every disjoint memory region survive the call. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n : ℕ} [NeZero b] {A : Engine (ZMod b)}
  {s m w : Mem}
open RAM.Tape RAM.Planes
variable {L : ℕ} {x : BoolGrid k → V b L}

def transformed (x : BoolGrid k → V b L) : BoolGrid k → V b L :=
  fun o l => shearPower k (fun i => x i l) o

def ticks (b k N : ℕ) := 178 + Tape.duration b N (2^k)

def need (k N : ℕ) := 2^k+1+N+2^k

def output (d k N : ℕ) := endAt d (2^k) N

theorem Book.direct (h : Book A j t v K m) (s : Mem) (hk : k ≤ K)
    (hs : Planes.Space b L B) (ht : t+size v K ≤ d)
    (hd : d+need k (A.selected j k).count ≤ B)
    (hx : Loaded (cubeCode k) m d x) :
    let P := A.selected j k
    let z := address t v K k
    ∃ w, Cmd.Runs m (callRegs s L z (z+4*P.count) d (2^k) (2^k) P.count) B
        (Tape.duration b P.count (2^k)) w (execute b) ∧
      Keeps (d+2^k) (1+P.count+2^k) m w ∧
      Loaded (cubeCode k) w (output d k P.count) (transformed x) := by
  have hp : Stored (digitEquiv b).symm _ _ _ _ _ _ := h.atWidth k hk
  have hi := (interval t v hk).2.trans ht
  have he := hp.fit
  have hq := page_le v k
  have h4 := (room_size v K).2.1
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  unfold need at hd
  have hr : Room b L B (address t v K k) d (2^k+1) (A.selected j k).count :=
    ⟨hs,by omega,by omega,by omega⟩
  exact execute_ok s hr (by unfold endAt;omega) (by omega) (by omega)
    hp.recorded hp.refs hx (h.good k)

theorem Book.execute (h : Book A j t v K m) (s : Mem) (hk : k ≤ K)
    (hs : Planes.Space b L B) (ht : t+size v K ≤ d)
    (hd : d+need k (A.selected j k).count ≤ B)
    (hx : Loaded (cubeCode k) m d x) :
    let P := A.selected j k
    ∃ w, Cmd.Runs m (replayRegs s t v K k L d) B (ticks b k P.count) w (replay b) ∧
      Keeps (d+2^k) (1+P.count+2^k) m w ∧ Book A j t v K w ∧
      Loaded (cubeCode k) w (output d k P.count) (transformed x) := by
  let u := replayRegs s t v K k L d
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

theorem need_le {N : ℕ} (h : 4*N+2^k ≤ span v k) :
    need k N ≤ 3*(span v k+1) := by
  unfold need
  have h2 : 1 ≤ 2^k := Nat.one_le_two_pow
  omega

end BSV2.Appendix.Gen.Emit.Bank
