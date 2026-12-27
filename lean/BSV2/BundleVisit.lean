import BSV2.BundleSplitRun

/-! A visitor supplies the action at a full packet. The invariant may
refer to the entire pending forest; no assumption is made on unused
stack memory. -/
namespace BSV2.RAM.Packets
open Expr BSV2.Bundle
variable {n b v D p B q t : ℕ} {m s w : Mem} {f : Forest} {u : Node} {rev : Bool}
  {c : Cmd} {I : ℕ → Forest → Mem → Prop}

def visit (rev : Bool) (c : Cmd) : Cmd := unpack
  (.branch miss pop (.branch crosses (splitCmd rev) (.seq c pop)))

def visitTime (n t : ℕ) := 132+expandTime n+t

structure Visitor (n v D p B t : ℕ) (s : Mem) (rev : Bool) (c : Cmd)
    (I : ℕ → Forest → Mem → Prop) : Prop where
  page : ∀ {q f m}, I q f m → Factors.Book m D v v
  free : ∀ {q f m w}, I q f m → Keeps p (room n) m w → I q f w
  omitLeaf : ∀ {q f m}, I (q+1) f m → Valid n v (q+1) f → n.sqrt < (f q).tail → I q f m
  divide : ∀ {q f m}, I (q+1) f m → Valid n v (q+1) f → Node.Cross n v (f q) →
    I (q+Node.arity v (f q)) (spawn rev n v q f) m
  hit : ∀ {q f m}, I (q+1) f m → Valid n v (q+1) f → (f q).tail*part v (f q).level ≤ n.sqrt →
    ∃ w, Cmd.Runs m (inside s n D p q (f q)) B t w c ∧ I q f w ∧ ∀ j, p ≤ j → w j = m j

def Current (n v p : ℕ) (I : ℕ → Forest → Mem → Prop) (k : ℕ) (m : Mem) :=
  ∃ q f, Stack n p q f m ∧ Valid n v q f ∧ I q f m ∧ tasks n v q f = k

theorem visit_ok (h : Fit n b v D p B) (g : Visitor n v D p B t s rev c I)
    (ht : Stack n p (q+1) f m) (hv : Valid n v (q+1) f) (hi : I (q+1) f m)
    (hq : tasks n v (q+1) f ≤ 2*n) :
    ∃ w, Cmd.Runs m (args s n D p) B (visitTime n t) w (visit rev c) ∧
      Current n v p I (tasks n v (q+1) f - 1) w := by
  have hh : q+1 ≤ 2*n := (size_tasks ..).trans hq
  obtain ⟨M,C⟩ := test_ok s q h (g.page hi) hv.top
  unfold visit visitTime
  by_cases hm : n.sqrt < (f q).tail
  · rw [ite_eq_left hm] at M
    obtain ⟨P,hk,hw⟩ := pop_ok s h ht hh
    have H := Cmd.yes_ok M one_ne_zero P (.branch crosses (splitCmd rev) (.seq c pop))
    exact ⟨_,(unpack_ok h ht hv.top hh H).mono (by omega),q,f,hw,hv.pop,
      g.free (g.omitLeaf hi hv hm) hk,by rw [tasks_stop (fun h => hm.not_ge h.1),Nat.add_sub_cancel]⟩
  rw [ite_eq_right hm] at M
  by_cases he : n.sqrt < (f q).tail*part v (f q).level
  · rw [ite_eq_left he] at C
    have hx : Node.Cross n v (f q) := ⟨le_of_not_gt hm,he⟩
    obtain ⟨w,W,hk,hw⟩ := split_ok rev s h (g.page hi) ht hv hx hq
    have H := Cmd.no_ok M pop (Cmd.yes_ok C one_ne_zero W (.seq c pop))
    exact ⟨_,(unpack_ok h ht hv.top hh H).mono (by omega),_,_,hw,spawn_valid hv hx rev,
      g.free (g.divide hi hv hx) hk,by rw [tasks_spawn rev hx,Nat.add_sub_cancel]⟩
  rw [ite_eq_right he] at C
  obtain ⟨w,W,hw,hr⟩ := g.hit hi hv (le_of_not_gt he)
  have hs : Stack n p (q+1) f w :=
    ⟨(hr p le_rfl).trans ht.1,fun i h => (hr _ (by omega)).trans (ht.2 i h)⟩
  obtain ⟨P,hk,hp⟩ := pop_ok s h hs hh
  have H := Cmd.no_ok M pop (Cmd.no_ok C (splitCmd rev) (Cmd.seq_ok W P))
  exact ⟨_,(unpack_ok h ht hv.top hh H).mono (by omega),q,f,hp,hv.pop,g.free hw hk,
    by rw [tasks_stop (fun h => he h.2),Nat.add_sub_cancel]⟩

end BSV2.RAM.Packets
