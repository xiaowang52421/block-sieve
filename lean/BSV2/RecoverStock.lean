import BSV2.RecoverArea

/-! Initialization of the reduction table and the four common
vectors for all low and high sweeps. -/
namespace BSV2.RAM.Recovery
open Expr Packets
open Prefix (Input)
variable {n b i j c k S B : ℕ} {m u : Mem} {F G : ℕ → ZMod b}

theorem frame_at (s : Mem) (xs : List ℕ) (hk : k<xs.length) : frame s xs k = xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hk)

theorem env_block (s : Mem) (n S i j : ℕ) (hk : k<14) : env s n S i j (k+14) = block n k := by
  change frame s ((List.range 14).map (block n)) k = block n k
  rw [frame_at s _ (by simpa using hk),List.getElem_map,List.getElem_range]

def trim (b : ℕ) := trimCode b (reg 4) (reg 5) (reg 14)
def extract (b k c : ℕ) (tails : Bool) := route [2,3,k+14] (unpack tails b c)

theorem Space.trim_run (z : Space n b S B) (m s : Mem) (i j : ℕ) :
    ∃ u, Cmd.Runs m (env s n S i j) B (43+23*n.sqrt) u (trim b) ∧ Area n 0 m u ∧
      Prefix.reducer n b (block n 0) u := by
  let f := env s n S i j
  have hb := z.toScale.limits
  have h := z.reduce_room (by decide : 0<14)
  have L := slot_ok m 4 (s:=f) (x:=H n) rfl (by omega : H n≤B)
  have E := slot_ok m 5 (s:=f) (x:=ell n) rfl (by omega : ell n≤B)
  have A := slot_ok m 14 (s:=f) (x:=block n 0) rfl (z.addr (by decide))
  obtain ⟨u,U,hu,ht⟩ := z.toScale.trim_ok (h.trans z.room) L E A
  exact ⟨u,U,Area.of_keeps hu le_rfl h,ht⟩

theorem Space.extract_ok [NeZero b] (z : Space n b S B) (h : Holds n c F m)
    (hc : c<3) (hk : k<14) (hi : i<64) (hj : j<64) (s : Mem) (tails : Bool) :
    ∃ u, Cmd.Runs m (env s n S i j) B (6+fillTime n 54) u (extract b k c tails) ∧
      Area n k m u ∧ Input u n (block n k) (source tails n F) := by
  let f := env s n S i j
  have hs := (before_scratch n).trans (block_mono n (Nat.zero_le k))
  obtain ⟨u,U,hu,ht⟩ := unpack_ok z.toScale.tables hc h hs (z.vec hk) f tails
  have he : selectRegs f [2,3,k+14]=standard f n (block n k) := by
    simp only [selectRegs,List.map_cons,List.map_nil,f,env_block s n S i j hk]
    rfl
  rw [← he] at U
  have hl : ∀ p ∈ [2,3,k+14], p<28 := by simp; omega
  exact ⟨u,(z.env_bound s hi hj).call _ hl U,Area.vector le_rfl hk hu,ht⟩

def stock (b : ℕ) := Cmd.seq (trim b)
  (.seq (extract b 1 0 false) (.seq (extract b 2 1 false)
    (.seq (extract b 3 0 true) (extract b 4 1 true))))

def stockTime (n : ℕ) := 43+23*n.sqrt+4*(6+fillTime n 54)

theorem Space.stock_ok [NeZero b] (z : Space n b S B) (h : Inputs n F G m)
    (p : Preparation.Ready m (scratch n) n S) (s : Mem) :
    ∃ u, Cmd.Runs m (env s n S 0 0) B (stockTime n) u (stock b) ∧
      Area n 0 m u ∧ Stock u n S F G := by
  obtain ⟨u,U,hu,ht⟩ := z.trim_run m s 0 0
  have h₀ : 0<(64:ℕ) := by decide
  obtain ⟨v,V,hv,hF⟩ := z.extract_ok (hu.raw h).1 (by decide) (by decide : 1<14) h₀ h₀ s false
  obtain ⟨p',P,hp,hG⟩ := z.extract_ok (hv.raw (hu.raw h)).2 (by decide)
    (by decide : 2<14) h₀ h₀ s false
  obtain ⟨q,Q,hq,hX⟩ := z.extract_ok (hp.raw (hv.raw (hu.raw h))).1 (by decide)
    (by decide : 3<14) h₀ h₀ s true
  obtain ⟨r,R,hr,hY⟩ := z.extract_ok (hq.raw (hp.raw (hv.raw (hu.raw h)))).2 (by decide)
    (by decide : 4<14) h₀ h₀ s true
  have h₃ := hq.next hr (by decide) (by decide)
  have h₂ := hp.next h₃ (by decide) (by decide)
  have h₁ := hv.next h₂ (by decide) (by decide)
  have H := hu.next h₁ (by decide) (by decide)
  exact ⟨r,(Cmd.seq_ok U (Cmd.seq_ok V (Cmd.seq_ok P (Cmd.seq_ok Q R)))).mono
      (by unfold stockTime; omega),H,H.ready z.upper p,
    ArrayAt.left ht h₁ (z.reduce_room (by decide)),h₂.input hF (by decide),
    h₃.input hG (by decide),hr.input hX (by decide),hY⟩

end BSV2.RAM.Recovery
