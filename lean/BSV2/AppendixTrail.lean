import BSV2.AppendixIndexedInstruction

/-!
Validated script suffixes. Their heterogeneous live row types are
retained as proof indices. The only changing runtime datum for an
advance is the remaining mixed-radix code.
-/
namespace BSV2.Appendix.Gen.Emit
variable {K D O : Type} [CommRing K] [DecidableEq K] [Fintype D] [DecidableEq D]
  {l q o : ℕ} [NeZero l]
  {r : K ≃ Fin q} {a : D ≃ Fin (Fintype.card D)} {w : O ≃ Fin o}

structure Trail (l : ℕ) [NeZero l] (r : K ≃ Fin q) (a : D ≃ Fin (Fintype.card D))
    (w : O ≃ Fin o) where
  I : Type
  dim : ℕ
  order : I ≃ Fin dim
  script : Script K D l I O
  body : Fin (tapeWidth q (Fintype.card D) l dim o script.size)
  valid : parseScript l r a w script.size order body = some script

namespace Trail

abbrev len (S : Trail l r a w) := S.script.size

abbrev den (S : Trail l r a w) :=
  tapeWidth q (Fintype.card D) l (S.dim+1) o (S.len-1)

def cut (S : Trail l r a w) (h : 0 < S.len) :
    Fin (instrCount q (Fintype.card D) l S.dim) × Fin S.den :=
  finProdFinEquiv.symm ⟨S.body.val,by
    have he := S.body.isLt
    unfold len at h
    conv at he => rhs;rw [← Nat.sub_add_cancel h]
    exact he⟩

def head (S : Trail l r a w) (h : 0 < S.len) : Instr K D l S.I :=
  (match S.script with
  | .done _ => fun hn => False.elim (Nat.lt_irrefl _ hn)
  | .put g _ => fun _ => g : 0 < S.script.size → Instr K D l S.I) h

def tail (S : Trail l r a w) (h : 0 < S.len) : Script K D l (Option S.I) O :=
  (match S.script with
  | .done _ => fun hn => False.elim (Nat.lt_irrefl _ hn)
  | .put _ Q => fun _ => Q : 0 < S.script.size → Script K D l (Option S.I) O) h

theorem pieces (S : Trail l r a w) (h : 0 < S.len) :
    S.script = .put (S.head h) (S.tail h) ∧
      (S.tail h).size=S.len-1 ∧
      parseGate l r a S.order (S.cut h).1 = some (S.head h) ∧
      parseScript l r a w (S.len-1) (optCode S.order) (S.cut h).2 = some (S.tail h) := by
  rcases S with ⟨I,i,e,(_|⟨g,Q⟩),k,hk⟩
  · exact (Nat.lt_irrefl _ h).elim
  · refine ⟨rfl,rfl,?_⟩
    change parseScript l r a w (Q.size+1) e k = some (.put g Q) at hk
    rw [parseScript] at hk
    dsimp only at hk
    split at hk
    · contradiction
    · next g' hg =>
      obtain ⟨Q',hQ',he⟩ := Option.map_eq_some_iff.mp hk
      cases he
      exact ⟨hg,hQ'⟩

def next (S : Trail l r a w) (h : 0 < S.len) : Trail l r a w where
  I := Option S.I
  dim := S.dim+1
  order := optCode S.order
  script := S.tail h
  body := ⟨(S.cut h).2.val,by rw [(S.pieces h).2.1];exact (S.cut h).2.isLt⟩
  valid := by
    have haux (i) (hi : i = S.len-1) :
        parseScript l r a w i (optCode S.order)
          ⟨(S.cut h).2.val,by rw [hi];exact (S.cut h).2.isLt⟩ = some (S.tail h) := by
      subst i;exact (S.pieces h).2.2.2
    exact haux _ (S.pieces h).2.1

theorem next_len (S : Trail l r a w) (h : 0 < S.len) :
    (S.next h).len = S.len - 1 := (S.pieces h).2.1

theorem head_num (S : Trail l r a w) (h : 0 < S.len) :
    (S.cut h).1.val = S.body.val / S.den := rfl

theorem next_body (S : Trail l r a w) (h : 0 < S.len) :
    (S.next h).body.val = S.body.val % S.den := rfl

def output (S : Trail l r a w) (h : S.len = 0) : O → Option S.I :=
  (match S.script with
  | .done s => fun _ => s
  | .put _ _ => fun hn => False.elim (Nat.succ_ne_zero _ hn) :
      S.script.size = 0 → O → Option S.I) h

theorem end_code (S : Trail l r a w) (h : S.len = 0) :
    S.script = .done (S.output h) ∧
    (funCode w (optCode S.order) (S.output h)).val = S.body.val := by
  rcases S with ⟨I,i,e,(_|⟨g,Q⟩),k,hk⟩
  · rename_i s
    refine ⟨rfl,?_⟩
    change parseScript l r a w 0 e k = some (.done s) at hk
    rw [parseScript] at hk
    have hs := Script.done.inj (Option.some.inj hk)
    change (funCode w (optCode e) s).val = k.val
    rw [← hs]
    exact congrArg Fin.val ((funCode w (optCode e)).apply_symm_apply k)
  · exact (Nat.succ_ne_zero _ h).elim

end Trail
end BSV2.Appendix.Gen.Emit
