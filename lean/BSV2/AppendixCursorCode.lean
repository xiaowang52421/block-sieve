import BSV2.AppendixStreamingStep

/-! Fixed arithmetic for the moving script pointer. A positive number
of remaining instructions splits the body into its head and suffix.
At zero the body is exactly the array of output selectors. -/
namespace BSV2.Appendix.Gen.Driver.Cursor
variable {K D O : Type} [CommRing K] [Fintype D] {l q o : ℕ}
  {M : Driver K D l O}

def split (S : Cursor M q o) (h : 0 < S.left) :
    Fin (instrCount q (Fintype.card D) l S.dim) ×
      Fin (tapeWidth q (Fintype.card D) l (S.dim+1) o (S.left-1)) :=
  finProdFinEquiv.symm ⟨S.body.val,by
    have he := S.body.isLt
    conv at he => rhs; rw [← Nat.sub_add_cancel h]
    exact he⟩

theorem split_num (S : Cursor M q o) (h : 0 < S.left) :
    (S.split h).1.val = S.body.val / tapeWidth q (Fintype.card D) l (S.dim+1) o (S.left-1) ∧
    (S.split h).2.val = S.body.val % tapeWidth q (Fintype.card D) l (S.dim+1) o (S.left-1) :=
  ⟨rfl,rfl⟩

def wires (S : Cursor M q o) (w : O ≃ Fin o) (h : S.left=0) : O → Option S.I :=
  (funCode w (optCode S.order)).symm ⟨S.body.val,by
    have he := S.body.isLt
    conv at he => rhs;rw [h]
    exact he⟩

theorem wires_num (S : Cursor M q o) (w : O ≃ Fin o) (h : S.left=0) :
    (funCode w (optCode S.order) (S.wires w h)).val = S.body.val := by
  rw [wires,Equiv.apply_symm_apply]

variable [NeZero l] [DecidableEq K] [DecidableEq D]
  (r : K ≃ Fin q) (a : D ≃ Fin (Fintype.card D)) (w : O ≃ Fin o)

theorem packed_proceed (S : Cursor M q o) (h : 0 < S.left) :
    (S.proceed r a).packed =
      Nat.pair (S.left-1) (Nat.pair (S.dim+1) (Nat.pair (S.split h).2.val
        (tagged ((S.state.bind fun y =>
          (parseGate l r a S.order (S.split h).1).map (fun g => M.step g y)).map
          (M.encode (optCode S.order)))))) := by
  rcases S with ⟨I,i,e,(_|n),k,x⟩
  · exact (Nat.lt_irrefl _ h).elim
  · rfl

theorem final_answer (S : Cursor M q o) (h : S.left=0) :
    S.answer r a w = tagged (S.state.map (fun u => M.finish (S.wires w h) u)) := by
  rcases S with ⟨I,i,e,(_|n),k,x⟩
  · cases x <;> rfl
  · exact (Nat.succ_ne_zero n h).elim

end BSV2.Appendix.Gen.Driver.Cursor
