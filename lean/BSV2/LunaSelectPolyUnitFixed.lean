import BSV2.LunaSelectPolyUnitBase

/-! Fixed-operand multiplication and monic division on the primitive word machine. -/
namespace BSV2.Appendix.Product.Tape.Physical
open BSV2.RAM BSV2.RAM.FiniteWords BSV2.RAM.Machine BSV2.RAM.Machine.UnitStep
open BSV2.Appendix.Product.Machine

theorem prime_linear {p : ℕ} (hp : p.Prime) (d : ℕ) :
    letI : NeZero (p^(d+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ∃ (q : Cmd) (a K R : ℕ), a+p^(d+1)+1 ≤ K ∧ UnitStep.Fixed K R (compile q) ∧
      (∀ n, p^(d+1) ≤ wordSize n K) ∧
      ∀ (u : ℕ) (v : Fin u → ZMod (p^(d+1))) (m : WordMemory u K),
        Raw (liftMem m) 0 v → ∃ w,
          OutputFrom (compile q) K R u [u] m (160*((u+2)^a)) w ∧
          Keeps u (Fixed.room u) (liftMem m) w ∧
          Fixed.linear (p^(d+1)) u w u = linearProduct u v ∧
          Feasible (Fixed.linear (p^(d+1)) u w u) (Fixed.gateLimit u) := by
  let : NeZero (p^(d+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨hlin,_⟩ := Tape.Fixed.prime_power hp d
  obtain ⟨q,a,hq⟩ := hlin
  obtain ⟨K,R,hK,hf,run⟩ := with_buffer q (a+p^(d+1)+1)
  refine ⟨q,a,K,R,hK,hf,fun n => coeff_fits n a _ K hK,fun u v m hv => ?_⟩
  obtain ⟨w,hr,hk,he,hs⟩ := hq u v (liftMem m) hv
  have hb : (u+2)^a ≤ wordSize u (a+p^(d+1)+1)-1 := by
    have h := peak_fits u 0 a (a+p^(d+1)+1) (by omega)
    simp only [Nat.add_zero] at h
    omega
  have hr' : Cmd.Runs (liftMem m) (frame 0 [u]) (wordSize u (a+p^(d+1)+1)-1)
      ((u+2)^a) w q := hr.expand hb
  exact ⟨w,run u [u] m _ w (by simp) (by simp) hr',hk,he,hs⟩

theorem prime_division {p : ℕ} (hp : p.Prime) (d : ℕ) :
    letI : NeZero (p^(d+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    ∃ (q : Cmd) (a K R : ℕ), a+p^(d+1)+1 ≤ K ∧ UnitStep.Fixed K R (compile q) ∧
      (∀ n, p^(d+1) ≤ wordSize n K) ∧
      ∀ (u : ℕ) (F : Polynomial (ZMod (p^(d+1))))
        (m : WordMemory (u+F.natDegree) K), F.Monic →
        (0<F.natDegree → F.natDegree<u → Raw (liftMem m) 0 (Poly.vector u F)) →
        ∃ w, OutputFrom (compile q) K R (u+F.natDegree) [u,F.natDegree] m
          (160*(7+(u+2)^a)) w ∧
          Keeps u (Fixed.scratch u) (liftMem m) w ∧ Fixed.Divides (p^(d+1)) u F w := by
  let : NeZero (p^(d+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨_,hdiv⟩ := Tape.Fixed.prime_power hp d
  obtain ⟨q,a,hq⟩ := hdiv
  obtain ⟨K,R,hK,hf,run⟩ := with_buffer q (a+p^(d+1)+1)
  refine ⟨q,a,K,R,hK,hf,fun n => coeff_fits n a _ K hK,fun u F m hF hv => ?_⟩
  obtain ⟨w,hr,hk,hd⟩ := hq u F (liftMem m) hF hv
  have hb := peak_fits u F.natDegree a (a+p^(d+1)+1) (by omega)
  have hr' : Cmd.Runs (liftMem m) (frame 0 [u,F.natDegree])
      (wordSize (u+F.natDegree) (a+p^(d+1)+1)-1) (7+(u+2)^a) w q := hr.expand hb
  exact ⟨w,run _ [u,F.natDegree] m _ w (by simp) (by simp) hr',hk,hd⟩

end BSV2.Appendix.Product.Tape.Physical
