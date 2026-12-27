import BSV2.AppendixGridMirrorAxis

/-! Both signs use the same interface. Positive rows are copied,
negative rows are inverted. Neither path reads the ragged padding. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Clock.Mirror
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset Expr
variable {G F N B r a t c i j : ℕ} {m v w : Mem}
variable {A : Type} {C : A ≃ Fin N} {M : Sync.Match A} {x y : A}

def duplicate := stream 2 0 source

theorem duplicate_ok (s : Mem) (hx : Read C M m r) (hr : r+N≤t) (ht : t+N≤B) :
    ∃ w, Cmd.Runs m (nameRegs s N r t) B (3+N*11) w duplicate ∧
      Keeps t N m w ∧ Read C M w t := by
  let g := nameRegs s N r t
  let val := fun i => if hi : i<N then encoded C M (C.symm ⟨i,hi⟩) else 0
  have step (i : ℕ) (hi : i<N) (v : Mem) (hv : Keeps t i m v) (_ : ArrayAt v t i val) :
      Runs v (push g i) B 4 (val i) source := by
    have h := encoded_ok s (hx.transfer (w:=v) (fun j hj => hv j (Or.inl (hj.trans_le hr))))
      hr ht (C.symm ⟨i,hi⟩)
    simpa only [val,dite_eq_left hi,Equiv.apply_symm_apply] using h
  obtain ⟨w,hw,hk,ho⟩ := stream_data (s:=g) (i:=2) (j:=0) ht rfl rfl val step
  refine ⟨w,hw,hk,fun x => ?_⟩
  rw [ho _ (C x).isLt]
  simp only [val,Fin.isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

def reverseOrCopy := Cmd.branch (reg 3) invert duplicate

theorem reverseOrCopy_ok (s : Mem) (neg : Bool) (hx : Read C M m r) (hr : r+N≤t)
    (ht : t+N≤B) (hB : 1≤B) :
    ∃ w, Cmd.Runs m (frame s [N,r,t,neg.toNat]) B (8+N*29) w reverseOrCopy ∧
      Keeps t N m w ∧ Read C (if neg then flip M else M) w t := by
  have sign := slot_ok m 3 (s:=frame s [N,r,t,neg.toNat]) (x:=neg.toNat) rfl
    (neg.toNat_le.trans hB)
  cases neg with
  | true =>
    obtain ⟨w,hw,hk,ho⟩ := invert_ok (push s 1) hx hr ht
    exact ⟨w,(Cmd.yes_ok sign (by decide) hw duplicate).mono (by omega),hk,ho⟩
  | false =>
    obtain ⟨w,hw,hk,ho⟩ := duplicate_ok (push s 0) hx hr ht
    exact ⟨w,(Cmd.no_ok sign invert hw).mono (by omega),hk,ho⟩

end BSV2.Appendix.Gen.Emit.Grid.Clock.Mirror
