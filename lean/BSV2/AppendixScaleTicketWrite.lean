import BSV2.AppendixScaleChainBudget
import BSV2.RAMMark

/-! Read-write preparation of the descriptors consumed by the fixed chain walker. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain
open Finset RAM RAM.Expr RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)
variable {b B L U l G e : ℕ} {m : Mem}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {J : Finset (Fin G)} {S : Finset (Address I)} {C : Radix.Letters I}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U}

def ticketRegs (s : Mem) (e tag first second : ℕ) := frame s [e,tag,first,second]

def writeTicket := Cmd.seq (.store (reg 0) (reg 1))
  (.seq (.store (op .add (reg 0) (lit 1)) (reg 2))
    (.store (op .add (reg 0) (lit 2)) (reg 3)))

omit [CommRing E] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem writeTicket_ok (s : Mem) (x : Ticket I E) (he : e+3≤B)
    (h₁ : x.first≤B) (h₂ : x.second≤B) :
    ∃ w, Cmd.Runs m (ticketRegs s e x.tag x.first x.second) B 13 w writeTicket ∧
      Keeps e 3 m w ∧ x.Words w e := by
  let g := ticketRegs s e x.tag x.first x.second
  let m₁ := write m e x.tag
  let m₂ := write m₁ (e+1) x.first
  let m₃ := write m₂ (e+2) x.second
  have ht : x.tag≤B := by cases x <;> simp only [Ticket.tag] <;> omega
  have a₀ (v : Mem) := slot_ok v 0 (s:=g) (x:=e) rfl (show e≤B by omega)
  have a₁ := add_ok (a₀ m₁) (lit_ok m₁ g (show 1≤B by omega)) (show e+1≤B by omega)
  have a₂ := add_ok (a₀ m₂) (lit_ok m₂ g (show 2≤B by omega)) (show e+2≤B by omega)
  have w₀ := Cmd.store_ok (a₀ m) (slot_ok m 1 (s:=g) (x:=x.tag) rfl ht)
  have w₁ := Cmd.store_ok a₁ (slot_ok m₁ 2 (s:=g) (x:=x.first) rfl h₁)
  have w₂ := Cmd.store_ok a₂ (slot_ok m₂ 3 (s:=g) (x:=x.second) rfl h₂)
  have k₀ : Keeps e 3 m m₁ := Keeps.write_at (by omega) (by omega) _
  have k₁ : Keeps e 3 m₁ m₂ := Keeps.write_at (by omega) (by omega) _
  have k₂ : Keeps e 3 m₂ m₃ := Keeps.write_at (by omega) (by omega) _
  refine ⟨m₃,Cmd.seq_ok w₀ (Cmd.seq_ok w₁ w₂),k₀.trans (k₁.trans k₂),⟨?_,?_,?_⟩⟩
  · simp [m₃,m₂,m₁,write]
  · simp [m₃,m₂,write]
  · simp [m₃,write]

def InstallFrame (e lo hi : ℕ) (m v : Mem) : Prop :=
  ∀ i : ℕ, (i < e ∨ e + 3 ≤ i) → (i < lo ∨ hi ≤ i) → v i = m i

omit [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem deck_right_of_ticket {X : Type} {N a p : ℕ} {F : X ≃ Fin N} {T : Mono X E}
    {v : Mem} (hx : Deck W F T m a p) (hk : Keeps e 3 m v)
    (ha : e+3≤a) (hp : e+3≤p) : Deck W F T v a p := by
  constructor
  · intro i
    rw [hk _ (Or.inr (by omega))]
    exact hx.source i
  · intro i
    exact (hx.coeff i).transfer hk (Or.inr (by omega))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain
