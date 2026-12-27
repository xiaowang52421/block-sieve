import BSV2.AppendixTrail

/-! Advancing to any requested suffix uses a forward remainder loop.
The changing row dimension is read as the initial dimension plus the
step index. -/
namespace BSV2.Appendix.Gen.Emit
variable {K D O : Type} [CommRing K] [DecidableEq K] [Fintype D] [DecidableEq D]
  {l q o : ℕ} [NeZero l] {r : K ≃ Fin q} {a : D ≃ Fin (Fintype.card D)} {w : O ≃ Fin o}

namespace Trail

def advance (S : Trail l r a w) : ℕ → Trail l r a w
  | 0 => S
  | i+1 =>
    let T := S.advance i
    if h : 0 < T.len then T.next h else T

theorem advance_len (S : Trail l r a w) (i : ℕ) : (S.advance i).len = S.len-i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [advance]
    split
    · rw [next_len];omega
    · omega

theorem advance_next (S : Trail l r a w) {i : ℕ} (hi : i < S.len) :
    S.advance (i+1) = (S.advance i).next (by rw [advance_len];omega) := by
  rw [advance]
  exact dite_eq_left (by rw [advance_len];omega)

theorem advance_dim (S : Trail l r a w) (i : ℕ) (hi : i ≤ S.len) :
    (S.advance i).dim = S.dim+i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [advance_next S hi]
    exact congrArg Nat.succ (ih (Nat.le_of_lt hi))

theorem advance_body (S : Trail l r a w) (i : ℕ) (hi : i ≤ S.len) :
    (S.advance i).body.val ≤ S.body.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [advance_next S hi,next_body]
    exact (Nat.mod_le _ _).trans (ih (Nat.le_of_lt hi))

theorem backward (S : Trail l r a w) {i : ℕ} (hi : i < S.len) :
    (S.advance (S.len-(i+1))).next (by rw [advance_len];omega) = S.advance (S.len-i) := by
  have hh : S.len-i=S.len-(i+1)+1 := by omega
  conv => rhs;rw [hh]
  exact (S.advance_next (by omega)).symm

end Trail

variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {A B : X → Type} [∀ x, Fintype (A x)] [∀ x, DecidableEq (A x)]
  {n : X → ℕ} {a : ∀ x, A x ≃ Fin (Fintype.card (A x))} {w : ∀ x, B x ≃ Fin (n x)}
  {S : ∀ x, Trail l r (a x) (w x)}

structure OnTrail (Γ : Frame X) (S : ∀ x, Trail l r (a x) (w x)) : Prop where
  alphabet : Brief Γ (fun x => Fintype.card (A x))
  outputs : Brief Γ n
  len : Brief Γ (fun x => (S x).len)
  dim : Brief Γ (fun x => (S x).dim)
  body : Quick Γ (fun x => (S x).body.val)

namespace OnTrail

theorem scope (h : OnTrail Γ S) (t : View Γ Δ f) : OnTrail Δ (fun y => S (f y)) :=
  ⟨h.alphabet.scope t,h.outputs.scope t,h.len.scope t,h.dim.scope t,h.body.scope t⟩

theorem width (h : OnTrail Γ S) :
    Clipped Γ (fun x => (S x).body.val+1) (fun x => (S x).den) :=
  h.alphabet.tape q l (h.dim.num.add (.const 1)) h.outputs (h.len.sub (.const 1))
    (h.body.add (.const 1))

theorem next (h : OnTrail Γ S) (hp : ∀ x, 0 < (S x).len) :
    OnTrail Γ (fun x => (S x).next (hp x)) :=
  ⟨h.alphabet,h.outputs,(h.len.sub (.const 1)).congr (fun _ => (Trail.next_len ..).symm),
    h.dim.add (.const 1),h.width.mod h.body (fun _ => Nat.lt_succ_self _)⟩

theorem head (h : OnTrail Γ S) (hp : ∀ x, 0 < (S x).len) :
    Operand Γ r a (fun x => (S x).order) (fun x => (S x).head (hp x)) :=
  operand_of_gate (k:=fun x => ((S x).cut (hp x)).1) h.dim.num
    (h.width.div h.body (fun _ => Nat.lt_succ_self _)) _
    (fun x => ((S x).pieces (hp x)).2.2.1)

theorem advance {i : X → ℕ} (h : OnTrail Γ S) (hi : Brief Γ i)
    (he : ∀ x, i x ≤ (S x).len) :
    OnTrail Γ (fun x => (S x).advance (i x)) := by
  refine ⟨h.alphabet,h.outputs,(h.len.sub hi.num).congr (fun _ => (Trail.advance_len ..).symm),
    (h.dim.add hi).congr (fun x => ((S x).advance_dim _ (he x)).symm),?_⟩
  refine hi.num.fold hi.short (fun x j => ((S x).advance j).body.val)
    ⟨_,h.body.wide,fun x j hj => (S x).advance_body j (hj.trans (he x))⟩ h.body ?_
  intro Y Δ f t j hj hlt hv
  have hh : Brief Δ j := ⟨hj,(t.short hi.short).mono (fun y => (hlt y).le)⟩
  have hn (y) := (hlt y).trans_le (he (f y))
  have hs : OnTrail Δ (fun y => (S (f y)).advance (j y)) :=
    ⟨h.alphabet.scope t,h.outputs.scope t,
      ((h.len.scope t).sub hj).congr (fun _ => (Trail.advance_len ..).symm),
      ((h.dim.scope t).add hh).congr
        (fun y => ((S (f y)).advance_dim _ (hn y).le).symm),hv⟩
  have hp (y) : 0 < ((S (f y)).advance (j y)).len := by
    rw [Trail.advance_len];exact Nat.sub_pos_of_lt (hn y)
  exact (hs.next hp).body.congr (fun y => by rw [Trail.advance_next _ (hn y)])

end OnTrail
end BSV2.Appendix.Gen.Emit
