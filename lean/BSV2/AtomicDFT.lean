import BSV2.Scaled

/-! The two small Fourier matrices are factored by explicit updates. -/
namespace BSV2.Sync
open Finset
variable {E : Type} [CommRing E] {l k : ℕ}

def diagAt {I : Type} [DecidableEq I] (i : I) (a : E) (x : I → E) (j : I) :=
  (if j=i then a else 1) * x j

theorem diag_depth {I : Type} [DecidableEq I] (i : I) (a : E) : Depth 1 (diagAt i a) :=
  Depth.scale _

theorem dft_two (hE : Local E) (z : E) : Depth 13 (dft 2 z) := by
  have h := ((elementary_depth hE (by decide : (0:Fin 2) ≠ 1) 1).seq
    (diag_depth 1 (z-1))).seq (elementary_depth hE (by decide : (1:Fin 2) ≠ 0) 1)
  apply h.congr
  intro x i
  fin_cases i <;> norm_num [elementary,diagAt,dft,Fin.sum_univ_two]
  ring

theorem dft_three (hE : Local E) (z : E) : Depth 38 (dft 3 z) := by
  have h1 := (elementary_depth hE (by decide : (0:Fin 3) ≠ 1) 1).seq
    (elementary_depth hE (by decide : (0:Fin 3) ≠ 2) 1)
  have h2 := ((elementary_depth hE (by decide : (1:Fin 3) ≠ 2) (z+1)).seq
    (diag_depth 1 (z-1))).seq (diag_depth 2 (z^4-1-(z+1)^2*(z-1)))
  have h3 := ((elementary_depth hE (by decide : (2:Fin 3) ≠ 1) (z+1)).seq
    (elementary_depth hE (by decide : (1:Fin 3) ≠ 0) 1)).seq
    (elementary_depth hE (by decide : (2:Fin 3) ≠ 0) 1)
  apply ((h1.seq h2).seq h3).congr
  intro x i
  fin_cases i <;> norm_num [elementary,diagAt,dft,Fin.sum_univ_three] <;> ring

theorem atomic (hE : Local E) (hl : l=2 ∨ l=3) (z : E) : Depth 38 (dft l z) := by
  rcases hl with rfl|rfl
  · exact (dft_two hE z).mono (by decide)
  · exact dft_three hE z

def copies {X Y : Type} (f : Endo E Y) (x : X × Y → E) (i : X × Y) :=
  f (fun j => x (i.1,j)) i.2

def together {X Y : Type} (f : X → Endo E Y) (x : X × Y → E) (i : X × Y) :=
  f i.1 (fun j => x (i.1,j)) i.2

def productOrder (X Y : Type) : (Σ _ : X, Y) ≃ X × Y where
  toFun p := (p.1,p.2)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Depth.together {X Y : Type} {d : ℕ} {f : X → Endo E Y}
    (h : ∀ i, Depth d (f i)) : Depth d (Sync.together f) :=
  (Depth.parallel (I:=fun _ : X => Y) h).transport (productOrder X Y)

theorem Depth.copies {X Y : Type} {d : ℕ} {f : Endo E Y}
    (h : Depth d f) : Depth d (Sync.copies (X:=X) f) :=
  Depth.together (f:=fun _ => f) fun _ => h

end BSV2.Sync

