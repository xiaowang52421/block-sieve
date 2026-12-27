import BSV2.RAMCalls

/-! Data left for the convolution and correction routines. -/
namespace BSV2.RAM.Preparation
open Expr Lookup Factors Sieve
variable {n d S B a N lo hi : ℕ} {m w : Mem}

structure Ready (m : Mem) (d n S : ℕ) : Prop where
  grid : Built m d n S
  low : Complete m (bottom d n) n 0 n.sqrt
  high : Complete m (top d n) n (n-width n S) n

theorem complete_left (hp : Complete m d n lo hi) (hu : hi ≤ n)
    (hk : Keeps a N m w) (hb : d+span n ≤ a) : Complete w d n lo hi := by
  intro v hl hv
  have hz : 0 < v := by omega
  have hs := hv.trans hu
  have he := (page_end d hs).trans hb
  unfold stride at he
  have hf : Fixed m w (address d n v) n := by
    intro z _ hh
    unfold line at hh
    exact hk _ (Or.inl (by omega))
  exact (hp v hl hv).fixed hf ((rank_bound hz v).trans hs) (hk _ (Or.inl (by omega)))

theorem built_left (hp : Built m d n S) (hs : S ≤ n.sqrt)
    (hk : Keeps a N m w) (hb : bottom d n ≤ a) : Built w d n S := by
  have he : endTags d n S ≤ bitmapBase d n := by
    rw [end_eq]; exact Nat.add_le_add_left (reserved_le hs) _
  rw [bottom_eq] at hb
  unfold endTags at he
  exact ⟨tables_left hp.tables hk (by omega),⟨hp.tags.1.left hk (by omega),
    hp.tags.2.left hk (by omega)⟩,ArrayAt.left hp.primes hk hb⟩

theorem ready_left (hp : Ready m d n S) (hs : S ≤ n.sqrt)
    (hk : Keeps a N m w) (hb : limitAddr d n ≤ a) : Ready w d n S := by
  have ht : bottom d n+span n ≤ a := (Nat.le_add_right _ _).trans hb
  exact ⟨built_left hp.grid hs hk (by omega),complete_left hp.low (Nat.sqrt_le_self _) hk ht,
    complete_left hp.high le_rfl hk hb⟩

def dataCost (n S : ℕ) := 102+3086*width n S*ell n

theorem segment_pair (s : Mem) (hg : Built m d n S) (hh : 2048 ≤ H n)
    (hs : 0 < S) (hu : S ≤ n.sqrt) (hw : (n+2)^3 ≤ B) (hd : limitAddr d n ≤ B) :
    ∃ w, Cmd.Runs m (fullRegs s d n S) B (58+3086*width n S*ell n) w segments ∧
      Keeps (bottom d n) (span n+span n) m w ∧ Ready w d n S := by
  have hn := Nat.sqrt_pos.mp (hs.trans_le hu)
  obtain ⟨v,hv,hk,hl⟩ := lower_ok (S:=S) s hg.primes hh hn hw hd
  have hb := built_left hg hu hk le_rfl
  obtain ⟨w,hc,hk',ht⟩ := upper_ok (S:=S) s hb.primes hh hn hw hd
  have hf := hk.adjacent hk'
  have h := duration_le (width_ge hs hu) hh
  exact ⟨w,(Cmd.seq_ok hv hc).mono (by omega),hf,built_left hg hu hf le_rfl,
    complete_left hl (Nat.sqrt_le_self _) hk' le_rfl,ht⟩

theorem arrays_ok (s : Mem) (hg : Built m d n S) (hh : 2048 ≤ H n)
    (hs : 0 < S) (hu : S ≤ n.sqrt) (hw : (n+2)^3 ≤ B) (hd : limitAddr d n ≤ B)
    (c : Cmd) :
    ∃ w, Keeps (bottom d n) (span n+span n) m w ∧ Ready w d n S ∧
      ∀ (u : Mem) (t : ℕ), Cmd.Runs w (fullRegs s d n S) B t u c →
        Cmd.Runs m (params s d n S) B (dataCost n S+t) u (openArrays (.seq segments c)) := by
  obtain ⟨w,hc,hk,hp⟩ := segment_pair s hg hh hs hu hw hd
  refine ⟨w,hk,hp,fun u t hpost => ?_⟩
  exact (open_ok s hs hu hw hd (Cmd.seq_ok hc hpost)).mono (by unfold dataCost; omega)

end BSV2.RAM.Preparation
