import BSV2.AppendixTrailCount

/-! Storing the four fields of a single queried gate in a fold
accumulator costs a fixed number of multiplications. All component
bounds follow from causal safety of the queried table. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {K I : Type} {q p n : ℕ} {r : K ≃ Fin q} {e : I ≃ Fin p}

def stride (p n : ℕ) := p+1+n

def gateNumber (r : K ≃ Fin q) (e : I ≃ Fin p) (n : ℕ) (g : Gate K (I ⊕ ℕ)) :=
  (((r g.a).val*q+(r g.b).val)*stride p n+Tape.offset e g.left)*stride p n+
    Tape.offset e g.right

theorem pair_lt {a b u v : ℕ} (ha : a < u) (hb : b < v) :
    a*v+b < u*v := by
  have := Nat.mul_le_mul_right v ha
  rw [Nat.succ_mul] at this
  omega

theorem number_lt {g : Gate K (I ⊕ ℕ)} (h : Within n g) :
    gateNumber r e n g < q*q*stride p n*stride p n :=
  pair_lt (pair_lt (pair_lt (Fin.isLt _) (Fin.isLt _))
    (Tape.offset_lt e h.1)) (Tape.offset_lt e h.2)

variable {X : Type} {Γ : Frame X} {A : X → Type} {m k : X → ℕ}
  {c : ∀ x, A x ≃ Fin (m x)} {g : ∀ x, Gate K (A x ⊕ ℕ)}

theorem Quick.stride (hm : Quick Γ m) (hk : Quick Γ k) :
    Quick Γ (fun x => Emit.stride (m x) (k x)) :=
  (hm.add (.const 1)).add hk

theorem Quick.pieces {a b d : X → ℕ} (h : Quick Γ (fun x => a x*d x+b x))
    (hd : Quick Γ d) (hb : ∀ x, b x < d x) : Quick Γ a ∧ Quick Γ b := by
  constructor
  · refine (h.div hd).congr (fun x => ?_)
    have : 0 < d x := Nat.zero_lt_of_lt (hb x)
    rw [add_comm,Nat.add_mul_div_right _ _ this,Nat.div_eq_of_lt (hb x),zero_add]
  · refine (h.mod hd).congr (fun x => ?_)
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hb x)]

theorem Fields.pack (h : Fields Γ r c g) (hm : Quick Γ m) (hk : Quick Γ k) :
    Quick Γ (fun x => gateNumber r (c x) (k x) (g x)) :=
  (((((h.a.num.mul (.const q)).add h.b.num).mul (hm.stride hk)).add
    h.left.num).mul (hm.stride hk)).add h.right.num

theorem Fields.unpack (hm : Quick Γ m) (hk : Quick Γ k) (h : ∀ x, Within (k x) (g x))
    (hn : Quick Γ (fun x => gateNumber r (c x) (k x) (g x))) :
    Fields Γ r c g := by
  have hb := hm.stride hk
  unfold gateNumber at hn
  have hr := hn.pieces hb (fun x => Tape.offset_lt (c x) (h x).2)
  have hl := hr.1.pieces hb (fun x => Tape.offset_lt (c x) (h x).1)
  have ha := hl.1.pieces (.const q) (fun _ => Fin.isLt _)
  exact ⟨ha.1,ha.2,hl.2,hr.2⟩

end BSV2.Appendix.Gen.Emit
