import BSV2.LunaSpaceAscendingInit
import BSV2.LunaEdgesPrimitiveChange
import BSV2.LunaMovesTables
import BSV2.MachineIO

/-! A unit transition writes at most one word, and the impulse forces every
    sorted output word to change on one physical input. -/
namespace BSV2.RAM.Ascending
open FiniteWords Finset
variable {b n M R K t : ℕ} {P : List Machine.Instr}

private def slotFor (n q : ℕ) := sortedSlot n (key n q)

private theorem slotFor_mem (hq : q ∈ quotients n) :
    slotFor n q ∈ initial (slots n) := sortedSlot_mem (key_mem hq)

private theorem slotFor_entry (hq : q ∈ quotients n) :
    entry n (sortedSlot n (slotFor n q)) = q := by
  unfold slotFor
  rw [sortedSlot_involutive (key_mem hq),entry_key hq]

private theorem impulse_value (hq : q ∈ quotients n) :
    tableConvolution n (pref (Machine.pulse b)) (pref (Machine.pulse b)) q = 1 := by
  rw [tableConvolution_eq (f:=Machine.pulse b) (g:=Machine.pulse b) (fun _ _ => rfl) (fun _ _ => rfl) hq,
    pref_dir,Machine.pulse_goal b (quotient_pos hq)]

private theorem changed_card [NeZero b] (hb : 2 ≤ b) (w v : Machine.Data M R)
    (haddr : ∀ i ∈ initial (slots n), addr n 2 i < M)
    (hw : ∀ i ∈ initial (slots n), liftMem w.mem (addr n 2 i) = 0)
    (hv : HoldsSorted n 2
      (tableConvolution n (pref (Machine.pulse b)) (pref (Machine.pulse b))) (liftMem v.mem))
    (A : Finset ℕ) (hA : ∀ i : Fin M, w.mem i ≠ v.mem i → i.val ∈ A) :
    (quotients n).card ≤ A.card := by
  refine card_le_card_of_injOn (fun q => addr n 2 (slotFor n q)) ?_ ?_
  · intro q hq
    let a : Fin M := ⟨addr n 2 (slotFor n q),haddr _ (slotFor_mem hq)⟩
    have h0 : (w.mem a).val = 0 :=
      (liftMem_at w.mem a).symm.trans (hw _ (slotFor_mem hq))
    have h1 : (v.mem a).val = 1 := by
      have hh := hv _ (slotFor_mem hq)
      rw [slotFor_entry hq,impulse_value hq,ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt hb] at hh
      exact (liftMem_at v.mem a).symm.trans hh
    apply hA a
    intro he
    have := congrArg Fin.val he
    omega
  · intro q hq r hr he
    have he' := (addr_inj (slotFor_mem hq) (slotFor_mem hr) he).2
    have hk : key n q = key n r := by
      have ht := congrArg (sortedSlot n) he'
      change sortedSlot n (sortedSlot n (key n q)) =
        sortedSlot n (sortedSlot n (key n r)) at ht
      rw [sortedSlot_involutive (key_mem hq),sortedSlot_involutive (key_mem hr)] at ht
      exact ht
    exact (entry_key hq).symm.trans ((congrArg (entry n) hk).trans (entry_key hr))

theorem stopped_impulse_lower [NeZero b] (hb : 2 ≤ b) (hk : 6 ≤ K)
    (w v : Machine.Data (wordSize n K) R)
    (hw : ∀ i ∈ initial (slots n), liftMem w.mem (addr n 2 i) = 0)
    (hs : Machine.UnitStep.StopsAfter P w v t)
    (hv : HoldsSorted n 2
      (tableConvolution n (pref (Machine.pulse b)) (pref (Machine.pulse b))) (liftMem v.mem)) :
    (quotients n).card ≤ t := by
  have haddr (i : ℕ) (hi : i ∈ initial (slots n)) : addr n 2 i < wordSize n K :=
    (addr_lt (by decide) hi).trans_le
      ((Nat.pow_le_pow_right (by omega : 0 < n+2) hk).trans (word_fits n (by omega)).le)
  have hs' : Machine.UnitStep.run t (Machine.UnitStep.enter (Machine.start P w)) =
      some (Machine.UnitStep.enter (Machine.stop P v)) := hs
  obtain ⟨A,hA,hm⟩ := Machine.UnitStep.run_write_bound hs'
  exact (changed_card hb w v haddr hw hv A hm).trans hA

theorem output_lower [NeZero b] (hb : 2 ≤ b) (hk : 6 ≤ K)
    (hword : b < wordSize n K) (hr : 0 < R) (P : List Machine.Instr)
    (h : ∀ (F G : ℕ → ZMod b) (w : Machine.Data (wordSize n K) R),
      Machine.Loaded [n] w → HoldsSorted n 0 F (liftMem w.mem) →
      HoldsSorted n 1 G (liftMem w.mem) →
      ∃ (t : ℕ) (v : Machine.Data (wordSize n K) R), Machine.UnitStep.StopsAfter P w v t ∧
        HoldsSorted n 2 (tableConvolution n F G) (liftMem v.mem)) :
    ∃ (F G : ℕ → ZMod b) (w v : Machine.Data (wordSize n K) R) (t : ℕ),
      Machine.Loaded [n] w ∧ HoldsSorted n 0 F (liftMem w.mem) ∧
      HoldsSorted n 1 G (liftMem w.mem) ∧ Machine.UnitStep.StopsAfter P w v t ∧
      HoldsSorted n 2 (tableConvolution n F G) (liftMem v.mem) ∧ (quotients n).card ≤ t := by
  let f := pref (Machine.pulse b)
  obtain ⟨w,hl,hf,hg,hw⟩ := initial_zero_exists hk hword hr f f
  obtain ⟨t,v,hs,hv⟩ := h f f w hl hf hg
  exact ⟨f,f,w,v,t,hl,hf,hg,hs,hv,stopped_impulse_lower hb hk w v hw hs hv⟩

theorem time_lower [NeZero b] (hb : 2 ≤ b) (hk : 6 ≤ K)
    (hword : b < wordSize n K) (hr : 0 < R) (P : List Machine.Instr) (T : ℕ)
    (h : ∀ (F G : ℕ → ZMod b) (w : Machine.Data (wordSize n K) R),
      Machine.Loaded [n] w → HoldsSorted n 0 F (liftMem w.mem) →
      HoldsSorted n 1 G (liftMem w.mem) →
      ∃ t ≤ T, ∃ v : Machine.Data (wordSize n K) R, Machine.UnitStep.StopsAfter P w v t ∧
        HoldsSorted n 2 (tableConvolution n F G) (liftMem v.mem)) :
    (quotients n).card ≤ T := by
  obtain ⟨w,hl,hf,hg,hw⟩ := initial_zero_exists hk hword hr (pref (Machine.pulse b)) (pref (Machine.pulse b))
  obtain ⟨t,ht,v,hs,hv⟩ := h _ _ w hl hf hg
  exact (stopped_impulse_lower hb hk w v hw hs hv).trans ht

end BSV2.RAM.Ascending
