import BSV2.LunaSpaceMidProgram

namespace BSV2.RAM.Lookup
open Expr Grid
variable {s : Mem} {i j B d N : ℕ}

def midTables (i j : ℕ) : Cmd :=
  .seq (logarithms i j)
    (.save (op .add (reg i) (op .add (reg j) (lit 1))) (midSums 0 (j+1)))

theorem mid_tables_ok (m : Mem) (ha : d+(N+1)+(N+1) ≤ B) (hb : (N+2)^6 ≤ B)
    (hd : s i = d) (hn : s j = N) :
    ∃ w, Cmd.Runs m s B (30+126*(N+1)) w (midTables i j) ∧
      Keeps d ((N+1)+(N+1)) m w ∧ ArrayAt w d (N+1) (Nat.log 2) ∧
        ArrayAt w (d+(N+1)) (N+1) (fun r => midpointSum N (N+r)) := by
  have htwo : 2 ≤ B := by
    have h : (N+2)^2 ≤ B := (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6)).trans hb
    nlinarith
  obtain ⟨v,hv,hk,hl⟩ := logs_ok m (s:=s) (by omega : d+(N+1) ≤ B) htwo hd hn
  have a := slot_ok v i hd (show d ≤ B by omega)
  have b := slot_ok v j hn (show N ≤ B by omega)
  have c := add_ok b (lit_ok _ _ (show 1 ≤ B by omega)) (show N+1 ≤ B by omega)
  have z := add_ok a c (show d+(N+1) ≤ B by omega)
  obtain ⟨w,hw,hk',hm⟩ := mid_sums_ok v (s:=push s (d+(N+1))) (i:=0) (j:=j+1)
    ha hb rfl hn
  refine ⟨w,?_,hk.adjacent hk',hl.left hk' le_rfl,hm⟩
  exact (Cmd.seq_ok hv (Cmd.save_ok z hw)).mono (by omega)

end BSV2.RAM.Lookup
