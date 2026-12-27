import BSV2.AppendixTapeWidth

/-!
A typed streaming pass through any encoded script. The result is tagged:
zero is an explicit parse failure and one plus a number is success. The
proof uses dependent row types, but the moving state is encoded by a
single natural number.
-/
namespace BSV2.Appendix.Gen
variable {K D I O : Type} [CommRing K] [Fintype D] {l q o i n : ℕ}

def tagged : Option ℕ → ℕ
  | none => 0
  | some z => z+1

theorem tagged_ne (v : Option ℕ) : tagged v ≠ 0 ↔ v.isSome := by
  cases v <;> simp [tagged]

structure Driver (K D : Type) [CommRing K] [Fintype D] (l : ℕ) (O : Type) where
  Data : Type → Type
  encode : ∀ {I : Type} {i : ℕ}, (I ≃ Fin i) → Data I → ℕ
  step : ∀ {I : Type}, Instr K D l I → Data I → Data (Option I)
  finish : ∀ {I : Type}, (O → Option I) → Data I → ℕ

namespace Driver
variable {M : Driver K D l O}

def run (M : Driver K D l O) {I : Type} : Script K D l I O → M.Data I → ℕ
  | .done t,x => M.finish t x
  | .put g P,x => M.run P (M.step g x)

structure Cursor (M : Driver K D l O) (q o : ℕ) where
  I : Type
  dim : ℕ
  order : I ≃ Fin dim
  left : ℕ
  body : Fin (tapeWidth q (Fintype.card D) l dim o left)
  state : Option (M.Data I)

namespace Cursor
variable [NeZero l] [DecidableEq K] [DecidableEq D]
  (r : K ≃ Fin q) (a : D ≃ Fin (Fintype.card D)) (w : O ≃ Fin o)

def packed (S : Cursor M q o) : ℕ :=
  Nat.pair S.left (Nat.pair S.dim (Nat.pair S.body.val
    (tagged (S.state.map (M.encode S.order)))))

def answer (S : Cursor M q o) :=
  tagged (S.state.bind fun x =>
    (parseScript l r a w S.left S.order S.body).map fun P => M.run P x)

def proceed : Cursor M q o → Cursor M q o
  | ⟨I,i,e,0,k,x⟩ => ⟨I,i,e,0,k,x⟩
  | ⟨I,i,e,n+1,k,x⟩ =>
    let p := finProdFinEquiv.symm k
    ⟨Option I,i+1,optCode e,n,p.2,
      x.bind fun z => (parseGate l r a e p.1).map (fun g => M.step g z)⟩

theorem proceed_left (S : Cursor M q o) :
    (S.proceed r a).left = S.left-1 := by
  rcases S with ⟨I,i,e,(_|n),k,x⟩ <;> rfl

theorem proceed_answer (S : Cursor M q o) :
    (S.proceed r a).answer r a w = S.answer r a w := by
  rcases S with ⟨I,i,e,(_|n),k,x⟩
  · rfl
  · cases x with
    | none => rfl
    | some x =>
      simp only [answer,proceed,Option.bind_some,parseScript]
      split
      · next he => rw [he];rfl
      · next g he => rw [he];simp only [Option.map_some,Option.bind_some,Option.map_map];rfl

def advance (S : Cursor M q o) : ℕ → Cursor M q o
  | 0 => S
  | i+1 => (advance S i).proceed r a

theorem advance_left (S : Cursor M q o) (i : ℕ) :
    (S.advance r a i).left = S.left-i := by
  induction i with
  | zero => rfl
  | succ i h => rw [advance,proceed_left,h];omega

theorem advance_answer (S : Cursor M q o) (i : ℕ) :
    (S.advance r a i).answer r a w = S.answer r a w := by
  induction i with
  | zero => rfl
  | succ i h => rw [advance,proceed_answer,h]

end Cursor
end Driver
end BSV2.Appendix.Gen
