import BSV2.RAMPrimePass

/-! Completing a factor page takes one division, a test, and at most
one append. No residual factor is supplied as advice. -/
namespace BSV2.RAM.Factors
open Expr Boundary Sieve
variable {n v k B A i j : ℕ} {s m : Mem}

def rest (v k : ℕ) := v / prefixProd v k

theorem clean_or_final (hv : 0 < v) (hu : v ≤ n) :
    (rest v n.sqrt = 1 ∧ ∀ p ∈ v.primeFactors, p ≤ n.sqrt) ∨
    (Next v n.sqrt (rest v n.sqrt) ∧ v.factorization (rest v n.sqrt) = 1 ∧
      ∀ p ∈ v.primeFactors, p ≤ rest v n.sqrt) := by
  have h (p : ℕ) (hp : p ∈ v.primeFactors) (h' : n.sqrt < p) :
      rest v n.sqrt = p ∧ v.factorization p = 1 := by
    rw [rest,tail_div hv]
    exact tail_unique (hu.trans_lt (Nat.lt_succ_sqrt _)) hp h'
  by_cases he : ∃ p ∈ v.primeFactors, n.sqrt < p
  · obtain ⟨p,hp,hl⟩ := he
    obtain ⟨he,ha⟩ := h p hp hl
    right
    rw [he]
    refine ⟨⟨hp,hl,fun q hq h' => ?_⟩,ha,fun q hq => ?_⟩
    · exact le_of_eq (he.symm.trans (h q hq h').1)
    · rcases le_or_gt q n.sqrt with h'|h'
      · exact h'.trans hl.le
      exact le_of_eq ((h q hq h').1.symm.trans he)
  · have hle : ∀ p ∈ v.primeFactors, p ≤ n.sqrt :=
      fun p hp => le_of_not_gt (fun h' => he ⟨p,hp,h'⟩)
    left
    exact ⟨by rw [rest,prefix_eq_self hv hle,Nat.div_self hv],hle⟩

theorem Book.finished (h : Book m A v k) (hv : 0 < v)
    (he : ∀ p ∈ v.primeFactors, p ≤ k) : Book m A v v := by
  rcases le_or_gt k v with hk|hk
  · exact h.skip hk (fun p hp _ => he p hp)
  · have eq : before v k = before v v := no_change
      (fun p hp _ => Nat.le_of_dvd hv (Nat.mem_primeFactors.mp hp).2.1) hk.le
    have hr : rank v k = rank v v := congrArg Finset.card eq
    have hx : prefixProd v k = prefixProd v v := by
      unfold before at eq
      rw [prefixProd,prefixProd,eq]
    exact ⟨⟨h.first,fun p hp _ => h.item p hp (he p hp),
      by rw [← hr,← hx,h.lastProd],by rw [← hr,← hx,h.lastTau]⟩,by rw [← hr,h.count]⟩

def finishYes (i : ℕ) : Cmd := .save (lit 1) (advance (i+4) 1 0 1)
def finish (i j : ℕ) : Cmd :=
  .save (load (reg i)) (.save (lineE (i+1) 0)
    (.save (op .div (reg (j+2)) (load (reg 0)))
      (.branch (op .lt (lit 1) (reg 0)) (finishYes i) .skip)))

theorem end_ok (hc : Book m A v n.sqrt) (hi : s i = A) (hj : s j = v)
    (hv : 0 < v) (hu : v ≤ n) (hw : line A v+4 ≤ B) :
    ∃ w, Cmd.Runs m s B 87 w (finish i j) ∧ Book w A v v ∧ Keeps A (4*v+5) m w := by
  let k := n.sqrt
  let u := push s (rank v k)
  let z := push u (line A (rank v k))
  let p := rest v k
  let f := push z p
  have h := rank_bound hv k
  have hb : line A (rank v k)+4 ≤ B := by unfold line at hw ⊢; omega
  have ha : A+v ≤ B := by unfold line at hw; omega
  have c := read_ok (slot_ok m i hi (by omega : A ≤ B)) hc.count (h.trans (by omega))
  have e := line_ok m (s:=u) (i:=i+1) (j:=0) (a:=rank v k) hi rfl hb
  have x := slot_ok m (j+2) (s:=z) hj (by omega : v ≤ B)
  have y := read_ok (slot_ok m 0 (s:=z) (x:=line A (rank v k)) rfl (by omega : line A (rank v k) ≤ B))
    hc.lastProd ((prefix_le hv k).trans (by omega))
  have l := div_ok x y (prefix_pos ..)
  have t := lt_ok (lit_ok m f (by omega : 1 ≤ B))
    (slot_ok m 0 (s:=f) (x:=p) rfl (show p ≤ B from result_le l)) (by omega)
  rcases clean_or_final hv hu with ⟨he,hq⟩|⟨hn,hg,hq⟩
  · have h0 : ¬1 < p := by change p = 1 at he; omega
    rw [ite_eq_right h0] at t
    have e' : Cmd.Runs m f B 1 m .skip := Trace.good_pay _ (Nat.zero_le _) _
    exact ⟨m,(Cmd.save_ok c (Cmd.save_ok e (Cmd.save_ok l
      (Cmd.no_ok t (finishYes i) e')))).mono (by decide),hc.finished hv hq,Keeps.refl _ _ _⟩
  · have h1 : 1 < p := (Nat.prime_of_mem_primeFactors hn.1).one_lt
    rw [ite_eq_left h1] at t
    have one := lit_ok m f (by omega : 1 ≤ B)
    obtain ⟨w,hw',hc',hk⟩ := advance_ok (s:=push f 1) (i:=i+4) (j:=1) (k:=0) (l:=1)
      (hc.start p) hi rfl rfl (pow_one p).symm hv hn hg.ge hw
    have h' : Current w A v n.sqrt p (v.factorization p) := by
      change v.factorization p = 1 at hg
      rw [hg]
      exact hc'
    exact ⟨w,Cmd.save_ok c (Cmd.save_ok e (Cmd.save_ok l (Cmd.yes_ok t (by decide)
      (Cmd.save_ok one hw') .skip))),(h'.complete hn).finished hv hq,hk⟩

end BSV2.RAM.Factors
