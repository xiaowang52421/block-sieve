import BSV2.RecoverWings

/-! The correction and both exterior regions. Only the main term
remains to be supplied for the small dual arguments. -/
namespace BSV2.RAM.Recovery
open Expr Packets
open Prefix (Input)
variable {n b S B t : ℕ} {m u : Mem} {F G A : ℕ → ZMod b}

def big (n : ℕ) (F G : ℕ → ZMod b) := pref (dirMul (mass n F) (mass n G))
def small (L : Labels n S) (F G : ℕ → ZMod b) :=
  withWings n F G (shortRepairs L (mass n F) (mass n G))

def largeColumn (b : ℕ) := Cmd.seq (sweep false false b 9 10) (route [3,19,26] (running b))
def columnTime (n S : ℕ) := sweepTime n S+6+fillTime n 13

theorem Space.column_ok [NeZero b] (z : Space n b S B) (h : Whole m n S F G)
    (ha : Input m n (block n 6) A) (s : Mem) :
    ∃ u, Cmd.Runs m (env s n S 0 0) B (columnTime n S) u (largeColumn b) ∧
      Area n 5 m u ∧ Input u n (block n 5) (big n F G) ∧ Input u n (block n 6) A := by
  obtain ⟨v,V,hv,hc,_⟩ := z.pair_pass h.toStock h.firstTable h.secondTable
    (restricted n _) (restricted n _) (by decide : 0<64) (by decide : 0<64) s false
  have ht := low_column (low_interval ..) hc
  have hb := z.env_bound s (by decide : 0<64) (by decide : 0<64)
  obtain ⟨u,U,hu,he⟩ := running_ok z.toScale.tables.modulus (env s n S 0 0)
    (gap_vec n (by decide : 5<12)).le (z.vec (by decide)) ht
  have X := hb.call [3,19,26] (by decide) U
  have H := Area.vector le_rfl (by decide : 5<14) hu
  exact ⟨u,(Cmd.seq_ok V X).mono (by unfold columnTime; simp; omega),
    (hv.widen (by decide : 5≤11) (by decide)).trans H,he,
    (hv.input ha (by decide)).right hu (by have := gap_vec n (by decide : 5<6); omega)⟩

def zeroCall (c : Cmd) := Cmd.call [lit 0,lit 0] c

theorem zeroCall_ok {c : Cmd} {s : Mem}
    (h : Cmd.Runs m (env s n S 0 0) B t u c) :
    Cmd.Runs m (board s n S) B (4+t) u (zeroCall c) :=
  Cmd.call_ok (.cons (lit_ok _ _ (Nat.zero_le _)) (.cons (lit_ok _ _ (Nat.zero_le _)) .nil)) h

def recover (b : ℕ) := Cmd.seq (zeroCall (stock b))
  (.seq (repairs b) (zeroCall (.seq (wings b) (largeColumn b))))

def duration (n S : ℕ) := 8+stockTime n+repairsTime n S+wingsTime n S+columnTime n S

structure Finished (m : Mem) (L : Labels n S) (F G : ℕ → ZMod b) : Prop extends Stock m n S F G where
  bigArgs : Input m n (block n 5) (big n F G)
  correction : Input m n (block n 6) (small L F G)

theorem Space.recover_ok [NeZero b] (z : Space n b S B)
    (h : Inputs n F G m) (hp : Preparation.Ready m (scratch n) n S) (s : Mem) :
    ∃ u, Cmd.Runs m (board s n S) B (duration n S) u (recover b) ∧ Area n 0 m u ∧
      Finished u z.labels F G := by
  obtain ⟨v,V,hv,hv'⟩ := z.stock_ok h hp s
  obtain ⟨p,P,ha,he⟩ := z.repairs_ok hv' s
  obtain ⟨q,Q,hq,hq',hw⟩ := z.wings_ok (hv'.left z ha (by decide)) he s
  obtain ⟨u,U,hu,hd,hc⟩ := z.column_ok hq' hw s
  have H := (ha.trans hq).widen (by decide : 5≤6) (by decide)
  have K := H.trans hu
  exact ⟨u,(Cmd.seq_ok (zeroCall_ok V) (Cmd.seq_ok P
      (zeroCall_ok (Cmd.seq_ok Q U)))).mono (by unfold duration; omega),
    hv.next K (by decide) (by decide),hv'.left z K le_rfl,hd,hc⟩

end BSV2.RAM.Recovery
