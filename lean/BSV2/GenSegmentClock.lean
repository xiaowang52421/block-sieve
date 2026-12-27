import BSV2.GenSegment

/-! Each trimmed half-tick is the action of exactly the selected
monomial or shear. The endpoints need not fall between ticks. -/
namespace BSV2.RAM.Gen
open Sync Tensor
variable {G : ℕ} {T : Type} [CommRing T] {J : Fin G → Type}
  [∀ i,Fintype (J i)] [∀ i,DecidableEq (J i)]

theorem keep_first (a c d : ℕ) (L : ∀ i, Tick T (J i)) (i : Fin G) :
    (if a≤d ∧ d<c then
      (chain [.mono (fun i => (L i).asMono)] i).mulVec else id) =
      (keepTick a c d (L i)).first := by
  simp only [chain,one_mul,keepTick]
  split
  · exact Tick.asMono_correct _
  funext x j
  exact (one_mul (x j)).symm

theorem keep_second (a c d : ℕ) (L : ∀ i, Tick T (J i)) (i : Fin G) :
    (if a≤d ∧ d<c then
      (chain (E:=T) [.shear (fun i => (L i).combine.paired)] i).mulVec else id) =
      (keepTick a c d (L i)).combine.act := by
  simp only [chain,one_mul,keepTick]
  split
  · exact funext fun x => Match.matrix_eq (L i).combine x
  exact funext fun x => (Match.idle_act x).symm

theorem cut_action (a c : ℕ) (L : ∀ i, ℕ → Tick T (J i)) (d : ℕ) (i : Fin G) :
    Sync.run (fun j => cutTick a c j (L i j)) d =
      (chain (sectionOf a c (synchronize L d)) i).mulVec := by
  induction d with
  | zero => funext x; simp [synchronize,sectionOf,chain,Sync.run]
  | succ d ih =>
    rw [Sync.run,ih,synchronize]
    let b := Piece.mono (I:=J) (fun i => (L i d).asMono)
    let g := Piece.shear (E:=T) (I:=J) (fun i => (L i d).combine.paired)
    rw [show synchronize L d ++ [b,g] = (synchronize L d ++ [b]) ++ [g] from
      (List.append_assoc (synchronize L d) [b] [g]).symm,section_action,section_action]
    simp only [List.length_append,List.length_singleton,synchronize_len]
    rw [keep_second a c (2*d+1) (fun i => L i d),keep_first a c (2*d) (fun i => L i d)]
    rfl

end BSV2.RAM.Gen
