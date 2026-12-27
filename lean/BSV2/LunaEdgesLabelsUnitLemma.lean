import BSV2.LunaEdgesLabelsUnitFixed

/-! The label lemma with one physical program, a resident table, and
reachable register inputs for every query. -/
namespace BSV2.RAM.Lookup.UnitLabels
open Grid Cost Machine Machine.UnitStep FiniteWords Filter Asymptotics
variable {n d S x K R : ℕ}

theorem time_little :
    (fun n : ℕ => ((160*(midHeaderTime n+2):ℕ):ℝ)) =o[atTop]
      (fun n : ℕ => (n.sqrt:ℝ)) := by
  have h : (fun n : ℕ => ((160*(midHeaderTime n+2):ℕ):ℝ)) =O[atTop]
      (fun n : ℕ => (midHeaderTime n:ℝ)) := by
    apply IsBigO.of_bound 500
    filter_upwards [] with n
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    exact_mod_cast (show 160*(midHeaderTime n+2) ≤ 500*midHeaderTime n by
      unfold midHeaderTime
      omega)
  exact h.trans_isLittleO midHeaderTime_little

theorem workspace_little :
    (fun n : ℕ => ((labelSpace n+1:ℕ):ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)) := by
  have h : (fun n : ℕ => ((labelSpace n+1:ℕ):ℝ)) =O[atTop]
      (fun n : ℕ => (midHeaderTime n:ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [] with n
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
    exact_mod_cast (show labelSpace n+1 ≤ midHeaderTime n by
      unfold labelSpace midHeaderTime
      omega)
  exact h.trans_isLittleO midHeaderTime_little
theorem label_properties (hs : 32 ≤ S) (hu : S ≤ n.sqrt) :
    let L := concreteMidLabels n S hs hu
    (∀ j, (layers n S L.A j).card ≤ 2^(j+1) ∧ (layers n S L.C j).card ≤ 2^(j+1)) ∧
    ∀ x ∈ initial n.sqrt,
      (S*Real.logb 2 x ≤ L.A x ∧ (L.A x:ℝ) ≤ S*Real.logb 2 x+2) ∧
      ((cutoff n S:ℝ)+S*(Real.logb 2 x-Real.logb 2 n) ≤ L.C x ∧
        (L.C x:ℝ) ≤ (cutoff n S:ℝ)+S*(Real.logb 2 x-Real.logb 2 n)+2) ∧
      L.A x / S ≤ H n+2 ∧ L.C x / S ≤ H n+2 := by
  let L := concreteMidLabels n S hs hu
  refine ⟨concreteMidLayers hs hu,fun x hx => ?_⟩
  exact ⟨L.errA x hx,L.errC x hx,(concreteMidHigh hs hu hx).1,
    (concreteMidHigh hs hu hx).2⟩

def Queries (n d K R : ℕ) (v : Data (wordSize n K) R) : Prop :=
  ∀ (S : ℕ) (hs : 32 ≤ S) (hu : S ≤ n.sqrt) (x : ℕ), 0 < x → x ≤ n.sqrt →
    let L := concreteMidLabels n S hs hu
    (∃ w : Data (wordSize n K) R, w.mem = v.mem ∧
      (∀ i : Fin R, (w.regs i).val = args 1 x S d n i.val) ∧
      ∃ a ≤ 160*293, ∃ z, StopsAfter (Machine.compile program) w z a ∧
        liftMem z.mem = write (liftMem v.mem) (d+labelSpace n) (L.A x)) ∧
    (∃ w : Data (wordSize n K) R, w.mem = v.mem ∧
      (∀ i : Fin R, (w.regs i).val = args 2 x S d n i.val) ∧
      ∃ a ≤ 160*574, ∃ z, StopsAfter (Machine.compile program) w z a ∧
        liftMem z.mem = write (liftMem v.mem) (d+labelSpace n) (L.C x))

theorem queries (hk : 60 ≤ K) (hr : 5 ≤ R)
    (hf : Machine.slots (Machine.compile program) ≤ R)
    (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2) (v : Data (wordSize n K) R)
    (hv : MidReady (liftMem v.mem) d n) : Queries n d K R v := by
  intro S hs hu x hx hx'
  have hs' : S ≤ n := hu.trans (Nat.sqrt_le_self n)
  have hx'' : x ≤ n := hx'.trans (Nat.sqrt_le_self n)
  obtain ⟨u,hu',hur⟩ := input_registers (mode:=1) (x:=x) hk hr (by decide)
    hx'' hs' hd v.mem
  obtain ⟨w,hw,hwr⟩ := input_registers (mode:=2) (x:=x) hk hr (by decide)
    hx'' hs' hd v.mem
  have hu'' : MidReady (liftMem u.mem) d n := by rw [hu']; exact hv
  have hw' : MidReady (liftMem w.mem) d n := by rw [hw]; exact hv
  obtain ⟨a,ha,z,hz,hout⟩ := run_input hk hf hn hd hs hu hx hx' u hur hu''
  obtain ⟨b,hb,y,hy,hy'⟩ := run_output hk hf hn hd hs hu hx hx' w hwr hw'
  rw [hu'] at hout
  rw [hw] at hy'
  exact ⟨⟨u,hu',hur,a,ha,z,hz,hout⟩,⟨w,hw,hwr,b,hb,y,hy,hy'⟩⟩

theorem ready_write {m : Mem} (h : MidReady m d n) (z : ℕ) :
    MidReady (write m (d+labelSpace n) z) d n := by
  have he (i : ℕ) (hi : i < d+labelSpace n) : write m (d+labelSpace n) z i = m i := by
    unfold write
    split <;> omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [he d (by unfold labelSpace; omega),h.height]
  · rw [he (d+1) (by unfold labelSpace; omega),h.bits]
  · rw [he (d+2) (by unfold labelSpace; omega),h.size]
  · intro i hi
    rw [he (d+3+i) (by unfold labelSpace; omega),h.logs i hi]
  · intro i hi
    rw [he (d+3+(midSize n+1)+i) (by unfold labelSpace; omega),h.mids i hi]
theorem preprocess (hk : 60 ≤ K) (hr : 5 ≤ R)
    (hf : Machine.slots (Machine.compile program) ≤ R)
    (hn : 32 ≤ n.sqrt) (hd : d ≤ n+2) (mem : WMem (wordSize n K)) :
    ∃ w : Data (wordSize n K) R, w.mem = mem ∧
      (∀ i : Fin R, (w.regs i).val = args 0 0 0 d n i.val) ∧
      ∃ a ≤ 160*(midHeaderTime n+2), ∃ v,
        StopsAfter (Machine.compile program) w v a ∧
        Keeps d (labelSpace n) (liftMem mem) (liftMem v.mem) ∧
        MidReady (liftMem v.mem) d n ∧ Queries n d K R v := by
  obtain ⟨w,hw,hwr⟩ := input_registers (mode:=0) (x:=0) (S:=0) hk hr
    (by decide) (by omega) (by omega) hd mem
  obtain ⟨a,ha,v,hv,hkeep,hready⟩ := run_header hk hf hn hd w hwr
  refine ⟨w,hw,hwr,a,ha,v,hv,?_,hready,queries hk hr hf hn hd v hready⟩
  rw [hw] at hkeep
  exact hkeep

theorem unit_label_lemma :
    (fun n : ℕ => ((160*(midHeaderTime n+2):ℕ):ℝ)) =o[atTop]
      (fun n : ℕ => (n.sqrt:ℝ)) ∧
    (fun n : ℕ => (labelSpace n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)) ∧
    ∃ K R : ℕ, 60 ≤ K ∧ 5 ≤ R ∧ Fixed K R (Machine.compile program) ∧
      ∀ n d : ℕ, 32 ≤ n.sqrt → d ≤ n+2 → ∀ mem : WMem (wordSize n K),
        ∃ w : Data (wordSize n K) R, w.mem = mem ∧
          (∀ i : Fin R, (w.regs i).val = args 0 0 0 d n i.val) ∧
          ∃ a ≤ 160*(midHeaderTime n+2), ∃ v,
            StopsAfter (Machine.compile program) w v a ∧
            Keeps d (labelSpace n) (liftMem mem) (liftMem v.mem) ∧
            MidReady (liftMem v.mem) d n ∧ Queries n d K R v := by
  obtain ⟨K,R,hK,hR,hf⟩ := fixed_program
  exact ⟨time_little,labelSpace_little,K,R,hK,hR,hf,fun n d hn hd mem =>
    preprocess hK hR hf.1.1.1 hn hd mem⟩

end BSV2.RAM.Lookup.UnitLabels




