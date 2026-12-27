import BSV2.AppendixGridBook
import BSV2.LunaEdgesVDenseLedgerBase

/-! Generate a full-grid ledger from a single matching row table.
The input frame is [G,r,a,F,h,N]. Only the construction interval changes. -/
namespace BSV2.Appendix.Gen.Emit.Grid.DenseLedger
open RAM RAM.Expr
variable {G B h F N r a c : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {C : Radix.Letters I} {T : ∀ i, Sync.Match (I i)} {m : Mem}

def program : Cmd := .seq
  (.call [reg 0,reg 1,reg 2,reg 3,reg 4] Clock.book)
  (.seq (.call [gateE,op .add (reg 0) (reg 5)] ones)
    (.call [reg 4,gateE,reg 0,maskE,ledgerE,reg 5] prepare))

def time (G F N : ℕ) := Clock.bookTime G F + (3+8*(G+N)) + prepareTime N G + 200

theorem generate_ok (s : Mem) (hx : Clock.Rows C T m r a F c) (hc : c≤h)
    (hN : 0<total I) (hh : h+capacity G F (total I)≤B) :
    ∃ w, Cmd.Runs m (regs s G r a F h (total I)) B (time G F (total I)) w program ∧
      Keeps h (capacity G F (total I)) m w ∧
      Ledger (Layout.full C (Clock.pairs T)) w (ledgerAt h G F (total I)) := by
  let n := total I
  let u := regs s G r a F h n
  let g := gateAt h G F
  let v := maskAt h G F
  let o := ledgerAt h G F n
  have he : o+reserved n = h+capacity G F n := capacity_end h G F n
  have hh' : h+capacity G F n≤B := hh
  have hc' := hx.arities.room
  have ha' := hx.room
  have hg : h+Clock.extent G F≤g := by unfold g gateAt;omega
  have hv : v=g+G := rfl
  have ho : o=v+n := rfl
  have h₁ : h+Clock.extent G F≤B := by unfold capacity at hh';omega
  have hF : F≤B := by unfold capacity at hh';omega
  have hG : G≤B := by unfold capacity Clock.extent at hh';omega
  have hn : n≤B := by unfold capacity reserved at hh';omega
  have hB : 1≤B := by unfold capacity reserved at hh';omega
  have hr : r≤B := by omega
  have ha : a≤B := by omega
  have hoB : o+reserved n≤B := he.trans_le hh'
  have hvB : v+n≤B := by omega
  have hgB : g+(G+n)≤B := by omega
  obtain ⟨m₁,hr₁,hk₁,hal⟩ := Clock.book_ok u hx hc h₁ hF hN hn
  obtain ⟨m₂,hr₂,hk₂,hon⟩ := ones_ok u m₁ hgB hB
  have hal' := hal.transfer (w:=m₂) (fun i hi => hk₂ i (Or.inl (hi.trans_le hg)))
  have hal'' := hal'.extend (show h+Clock.extent G F≤o by omega)
  have hax : Axes (Layout.full C (Clock.pairs T)) m₂ h g o :=
    hal''.forFull (by omega) (fun i => hon i.val (by have := i.isLt;omega))
  have hm : Mask (Layout.full C (Clock.pairs T)) m₂ v o := by
    refine ⟨by omega,?_⟩
    intro x
    have hi : (Radix.code C x).val<n := (Radix.code C x).isLt
    have he' : v+(Radix.code C x).val = g+(G+(Radix.code C x).val) := by omega
    change m₂ (v+(Radix.code C x).val) = _
    rw [he',hon _ (by omega)]
    simp [Layout.full]
  obtain ⟨w,hr₃,hk₃,hl⟩ := prepare_ok u hax hm le_rfl hoB
  have h₀ (w : Mem) := slot_ok w 0 (s:=u) (x:=G) rfl hG
  have h₁' := slot_ok m 1 (s:=u) (x:=r) rfl hr
  have h₂ := slot_ok m 2 (s:=u) (x:=a) rfl ha
  have h₃ := slot_ok m 3 (s:=u) (x:=F) rfl hF
  have h₄ (w : Mem) := slot_ok w 4 (s:=u) (x:=h) rfl (show h≤B by omega)
  have h₅ (w : Mem) := slot_ok w 5 (s:=u) (x:=n) rfl hn
  have hgE (w : Mem) := gate_ok (m:=w) (r:=r) (a:=a) s hh'
  have hvE (w : Mem) := mask_ok (m:=w) (r:=r) (a:=a) s hh'
  have hoE (w : Mem) := ledger_ok (m:=w) (r:=r) (a:=a) s hh'
  have hsum := add_ok (h₀ m₁) (h₅ m₁) (by omega : G+n≤B)
  have run₁ := Cmd.call_ok (.cons (h₀ m) (.cons h₁' (.cons h₂ (.cons h₃ (.cons (h₄ m) .nil))))) hr₁
  have run₂ := Cmd.call_ok (.cons (hgE m₁) (.cons hsum .nil)) hr₂
  have run₃ := Cmd.call_ok (.cons (h₄ m₂) (.cons (hgE m₂) (.cons (h₀ m₂)
    (.cons (hvE m₂) (.cons (hoE m₂) (.cons (h₅ m₂) .nil)))))) hr₃
  refine ⟨w,?_,?_,hl⟩
  · exact (Cmd.seq_ok run₁ (Cmd.seq_ok run₂ run₃)).mono (by unfold time; omega)
  · intro i hi
    change (i < h ∨ h + capacity G F n ≤ i) at hi
    have hkeep₃ : i < o ∨ o + reserved n ≤ i := by omega
    have hkeep₂ : i < g ∨ g + (G+n) ≤ i := by omega
    have hkeep₁ : i < h ∨ h + Clock.extent G F ≤ i := by omega
    rw [hk₃ _ hkeep₃,hk₂ _ hkeep₂,hk₁ _ hkeep₁]

theorem ledgerAt_eq (h G F N : ℕ) : ledgerAt h G F N = h+4*G+3*(G*F)+F+N := by
  unfold ledgerAt maskAt gateAt Clock.extent
  omega
theorem time_bound (G F N : ℕ) (hN : 0<N) : time G F N ≤ 1000*N*(G+1)*(F+1) := by
  have h₁ := Nat.mul_le_mul_right G (show 1≤N by omega)
  have h₂ := Nat.mul_le_mul_right (G*F) (show 1≤N by omega)
  unfold time Clock.bookTime prepareTime
  nlinarith only [hN,h₁,h₂]

theorem capacity_bound (G F N : ℕ) (hN : 0<N) :
    capacity G F N ≤ 20*N*(G+1)*(F+1) := by
  have h₁ := Nat.mul_le_mul_right G (show 1≤N by omega)
  have h₂ := Nat.mul_le_mul_right (G*F) (show 1≤N by omega)
  have h₃ := Nat.mul_le_mul_right F (show 1≤N by omega)
  unfold capacity Clock.extent reserved
  nlinarith only [hN,h₁,h₂,h₃]
end BSV2.Appendix.Gen.Emit.Grid.DenseLedger









