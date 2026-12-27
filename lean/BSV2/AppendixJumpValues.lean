import BSV2.AppendixSuffixWords

/-!
A backwards pass over a product fibre. The state is a single option
code for the suffix, never a tuple of all earlier answers.
-/
namespace BSV2.Appendix.Gen.Emit
variable {I J : Type} {v k n : ℕ} {s : I ≃ Fin v} {g : I → J}

def linkPair (stride a b : ℕ) : ℕ :=
  if a=0 then 0 else if b=0 then 0 else b+stride*(a-1)

def linkPrev (stride a b c d : ℕ) : ℕ :=
  if b=0 then linkPair stride c d else b+stride*a

theorem linkPair_value (s : I ≃ Fin v) (k : ℕ) (a : Option I)
    (b : Option (Columns k I)) :
    linkPair (v^k) (optCode s a).val (optCode (wordCode s k) b).val =
      (optCode (wordCode s (k+1)) ((pairOpt a b).map
        (Fin.consEquiv (fun _ : Fin (k+1) => I)))).val := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none =>
      change linkPair _ ((s a).val+1) 0 = 0
      simp [linkPair]
    | some b =>
      let e := Fin.consEquiv (fun _ : Fin (k+1) => I)
      change linkPair _ ((s a).val+1) ((wordCode s k b).val+1) =
        (prodCode s (wordCode s k) (e.symm (e (a,b)))).val+1
      simp only [Equiv.symm_apply_apply,prod_val,linkPair,Nat.add_one_ne_zero,
        ite_false,Nat.add_sub_cancel]
      omega

def lastNum (j : Jump s g) (y : Columns k J) :=
  (optCode (wordCode s k) ((j.columns k).last y)).val

def prevNum (j : Jump s g) (x : Columns k I) :=
  (optCode (wordCode s k) ((j.columns k).prev x)).val

theorem lastNum_succ (j : Jump s g) (y : Columns (k+1) J) :
    linkPair (v^k) (optCode s (j.last (y 0))).val (lastNum j (Fin.tail y)) =
      lastNum j y :=
  linkPair_value ..

theorem prevNum_succ (j : Jump s g) (x : Columns (k+1) I) :
    linkPrev (v^k) (s (x 0)).val (prevNum j (Fin.tail x)) (optCode s (j.prev (x 0))).val
      (lastNum j (pointwise g k (Fin.tail x))) = prevNum j x := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => I)
  let z := Fin.tail x
  change linkPrev _ _ (optCode (wordCode s k) ((j.columns k).prev z)).val _ _ =
    (optCode (wordCode s (k+1)) ((stepPrev j (j.columns k) (x 0) z).map e)).val
  unfold stepPrev
  cases h : (j.columns k).prev z with
  | none =>
    exact linkPair_value ..
  | some y =>
    change linkPrev _ _ ((wordCode s k y).val+1) _ _ =
      (prodCode s (wordCode s k) (e.symm (e (x 0,y)))).val+1
    simp only [Equiv.symm_apply_apply,prod_val,linkPrev,Nat.add_one_ne_zero,ite_false]
    omega

variable {X : Type} {Γ : Frame X} {m a b c d : X → ℕ}

theorem Quick.linkPair (hm : Quick Γ m) (ha : Quick Γ a) (hb : Quick Γ b) :
    Quick Γ (fun x => Emit.linkPair (m x) (a x) (b x)) :=
  (ha.equal (.const 0)).choose (.const 0)
    ((hb.equal (.const 0)).choose (.const 0) (hb.add (hm.mul (ha.sub (.const 1)))))

theorem Quick.linkPrev (hm : Quick Γ m) (ha : Quick Γ a) (hb : Quick Γ b)
    (hc : Quick Γ c) (hd : Quick Γ d) :
    Quick Γ (fun x => Emit.linkPrev (m x) (a x) (b x) (c x) (d x)) :=
  (hb.equal (.const 0)).choose (hm.linkPair hc hd) (hb.add (hm.mul ha))

end BSV2.Appendix.Gen.Emit
