import BSV2.LunaEdgesFlatLoop
import BSV2.LunaReachFlatStore
import BSV2.RAMInvariant

/-! Relocate commands by induction over the actual source execution.
The expression translator is supplied with its simulation law. -/
namespace BSV2.RAM.Flat
open Trace Directory.TraceParts
open RAM.Expr

theorem relocate_sim_from
    (ht : ∀ {d t B P k x : ℕ} {m s r : Mem} {a : Expr}, t+B≤P → Env d t s r →
      Expr.Runs (atBase t m) s B k x a → Expr.Runs m r P (k*3) x (translate d a))
    (q : Cmd) :
    ∀ {d t B P : ℕ} {m v s r : Mem}, t+B≤P → Env d t s r → atBase t m = v →
      Good B (Cmd.eval v s q).ticks (Cmd.eval v s q).out (Cmd.eval v s q) →
      Sim B t P m (Cmd.eval v s q) (Cmd.eval m r (relocate d q)) := by
  induction q with
  | skip =>
    intro d t B P m v s r hB H he hq
    exact ⟨m,(good_pay m (Nat.zero_le P) 1).mono (by change 1≤1*3; omega),he,
      Keeps.refl _ _ _⟩
  | store a b =>
    intro d t B P m v s r hB H he hq
    exact store_sim_with ht hB H he hq
  | seq a b ia ib =>
    intro d t B P m v s r hB H he hq
    change Good B _ _ ((Cmd.eval v s a).bind fun v' => Cmd.eval v' s b) at hq
    have ha := left hq
    have hb := right hq
    obtain ⟨w₁,hw₁,he₁,hk₁⟩ := ia hB H he (ha.mono le_rfl)
    obtain ⟨w₂,hw₂,he₂,hk₂⟩ := ib hB H he₁ hb
    refine ⟨w₂,?_,?_,hk₁.trans hk₂⟩
    · change Good P (((Cmd.eval v s a).ticks +
        (Cmd.eval (Cmd.eval v s a).out s b).ticks)*3) w₂
        ((Cmd.eval m r (relocate d a)).bind fun m' => Cmd.eval m' r (relocate d b))
      rw [Nat.add_mul]
      exact hw₁.bind hw₂
    · simpa only [Cmd.eval,Trace.bind] using he₂
  | branch a b c ib ic =>
    intro d t B P m v s r hB H he hq
    change Good B _ _ ((Expr.eval v s a).bind fun x =>
      (pay () 1 0).bind fun _ => if x=0 then Cmd.eval v s c else Cmd.eval v s b) at hq
    have ha := left hq
    have hrest := right hq
    have hb := right hrest
    have ht' : Expr.Runs m r P ((Expr.eval v s a).ticks*3)
        (Expr.eval v s a).out (translate d a) := by
      have ha' := ha
      rw [← he] at ha'
      simpa only [he] using ht hB H ha'
    by_cases hx : (Expr.eval v s a).out=0
    · have hc : Good B (Cmd.eval v s c).ticks (Cmd.eval v s c).out (Cmd.eval v s c) := by
        simpa only [Cmd.eval,Trace.bind,Trace.pay,hx,ite_true,Nat.zero_add] using hb
      obtain ⟨w,hw,he',hk⟩ := ic hB H he hc
      refine ⟨w,?_,?_,hk⟩
      · change Good P _ w (Cmd.eval m r
          (.branch (translate d a) (relocate d b) (relocate d c)))
        have ht0 : Expr.Runs m r P ((Expr.eval v s a).ticks*3) 0 (translate d a) := by
          simpa only [hx] using ht'
        apply Good.mono (Cmd.no_ok ht0 _ hw)
        change (Expr.eval v s a).ticks*3 + (1 + (Cmd.eval v s c).ticks*3) ≤
          ((Expr.eval v s a).ticks +
            (1 + (if (Expr.eval v s a).out=0 then Cmd.eval v s c else Cmd.eval v s b).ticks))*3
        simp only [hx,ite_true]
        omega
      · simpa only [Cmd.eval,Trace.bind,Trace.pay,hx,ite_true,Nat.zero_add] using he'
    · have hc : Good B (Cmd.eval v s b).ticks (Cmd.eval v s b).out (Cmd.eval v s b) := by
        simpa only [Cmd.eval,Trace.bind,Trace.pay,hx,ite_false,Nat.zero_add] using hb
      obtain ⟨w,hw,he',hk⟩ := ib hB H he hc
      refine ⟨w,?_,?_,hk⟩
      · change Good P _ w (Cmd.eval m r
          (.branch (translate d a) (relocate d b) (relocate d c)))
        apply Good.mono (Cmd.yes_ok ht' hx hw _)
        change (Expr.eval v s a).ticks*3 + (1 + (Cmd.eval v s b).ticks*3) ≤
          ((Expr.eval v s a).ticks +
            (1 + (if (Expr.eval v s a).out=0 then Cmd.eval v s c else Cmd.eval v s b).ticks))*3
        simp only [hx,ite_false]
        omega
      · simpa only [Cmd.eval,Trace.bind,Trace.pay,hx,ite_false,Nat.zero_add] using he'
  | save a b ib =>
    intro d t B P m v s r hB H he hq
    change Good B _ _ ((Expr.eval v s a).bind fun x =>
      (pay () 1 0).bind fun _ => Cmd.eval v (push s x) b) at hq
    have ha := left hq
    have hrest := right hq
    have hb := right hrest
    have ht' : Expr.Runs m r P ((Expr.eval v s a).ticks*3)
        (Expr.eval v s a).out (translate d a) := by
      have ha' := ha
      rw [← he] at ha'
      simpa only [he] using ht hB H ha'
    obtain ⟨w,hw,he',hk⟩ := ib hB (H.push _) he hb
    refine ⟨w,?_,?_,hk⟩
    · change Good P _ w (Cmd.eval m r (.save (translate d a) (relocate (d+1) b)))
      apply Good.mono (Cmd.save_ok ht' hw)
      change (Expr.eval v s a).ticks*3 +
          (1 + (Cmd.eval v (push s (Expr.eval v s a).out) b).ticks*3) ≤
        ((Expr.eval v s a).ticks +
          (1 + (Cmd.eval v (push s (Expr.eval v s a).out) b).ticks))*3
      omega
    · simpa only [Cmd.eval,Trace.bind,Trace.pay] using he'
  | repeatN a b ib =>
    intro d t B P m v s r hB H he hq
    let f := fun i v' => Cmd.eval v' (push s i) b
    let g := fun i m' => Cmd.eval m' (push r i) (relocate (d+1) b)
    change Good B _ _ ((Expr.eval v s a).bind fun k => loop f v k) at hq
    have ha := left hq
    have hb := right hq
    have ht' : Expr.Runs m r P ((Expr.eval v s a).ticks*3)
        (Expr.eval v s a).out (translate d a) := by
      have ha' := ha
      rw [← he] at ha'
      simpa only [he] using ht hB H ha'
    have hs : ∀ i v' m', atBase t m'=v' →
        Good B (f i v').ticks (f i v').out (f i v') → Sim B t P m' (f i v') (g i m') := by
      intro i v' m' he' hf
      exact ib hB (H.push i) he' hf
    obtain ⟨w,hw,he',hk⟩ := loop_sim f g hs _ ((Expr.result_le ha).trans (by omega : B≤P)) he hb
    refine ⟨w,?_,?_,hk⟩
    · change Good P _ w ((Expr.eval m r (translate d a)).bind fun k => loop g m k)
      apply Good.mono (ht'.bind hw)
      change (Expr.eval v s a).ticks*3 +
          (loop f v (Expr.eval v s a).out).ticks*3 ≤
        ((Expr.eval v s a).ticks + (loop f v (Expr.eval v s a).out).ticks)*3
      omega
    · simpa only [Cmd.eval,Trace.bind] using he'

theorem relocate_sim_with
    (ht : ∀ {d t B P k x : ℕ} {m s r : Mem} {a : Expr}, t+B≤P → Env d t s r →
      Expr.Runs (atBase t m) s B k x a → Expr.Runs m r P (k*3) x (translate d a))
    {d t B P : ℕ} {m s r : Mem} {q : Cmd} (hB : t+B≤P) (h : Env d t s r)
    (hq : Good B (Cmd.eval (atBase t m) s q).ticks (Cmd.eval (atBase t m) s q).out
      (Cmd.eval (atBase t m) s q)) :
    Sim B t P m (Cmd.eval (atBase t m) s q) (Cmd.eval m r (relocate d q)) :=
  relocate_sim_from ht q hB h rfl hq

end BSV2.RAM.Flat

