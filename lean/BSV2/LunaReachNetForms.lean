import BSV2.PolyFixedRegular

/-! Explicit networks for the quotient and remainder wiring. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2 BSV2.Poly
variable {R : Type} [CommRing R] {u : ℕ}

/-- One subtraction gate per coordinate. -/
def subNet : (n : ℕ) → Net R (Fin n ⊕ Fin n) (Fin n)
  | 0 => .finish Fin.elim0
  | n+1 =>
    let head : Net R (Fin (n+1) ⊕ Fin (n+1)) Unit :=
      .gate ⟨1,some (.inl 0),-1,some (.inr 0)⟩ (.finish (fun _ => some none))
    let tail := (subNet n).pre (Sum.elim
      (fun i => some (Sum.inl i.succ)) (fun i => some (Sum.inr i.succ)))
    (head.fork tail).post (Fin.cases (.inl ()) (fun i => .inr i))

theorem subNet_run (n : ℕ) (x : Fin n ⊕ Fin n → R) :
    (subNet n).run x = fun i => x (.inl i) - x (.inr i) := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [subNet,Net.run_post,Function.comp_apply,Fin.cases_zero,Net.run_fork,
        Sum.elim_inl,Net.run,Gate.next_gate,Gate.run,wires,read_some,one_mul]
      ring
    · simp only [subNet,Net.run_post,Function.comp_apply,Fin.cases_succ,Net.run_fork,
        Sum.elim_inr,Net.run_pre,ih]
      rfl

@[simp] theorem subNet_size (n : ℕ) : (subNet (R:=R) n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [subNet,Net.size_post,Net.size_fork,Net.size_pre,Net.size,ih]
    omega

def divNet (d : ℕ) (A : Net R (Fin u) (Fin (2*u))) : Net R (Fin u) (Fin u) :=
  (A.pre (fun i => some ⟨u-1-i.val,by omega⟩)).seq (.finish (address u d))

theorem divNet_run (d : ℕ) (A : Net R (Fin u) (Fin (2*u))) (x : Fin u → R) :
    (divNet d A).run x = divForm d A.run x := by
  rw [divNet,Net.run_seq,Net.run_pre]
  rfl

omit [CommRing R] in
@[simp] theorem divNet_size (d : ℕ) (A : Net R (Fin u) (Fin (2*u))) :
    (divNet d A).size = A.size := by simp [divNet,Net.size]

def modNet (d : ℕ) (A B : Net R (Fin u) (Fin (2*u))) : Net R (Fin u) (Fin u) :=
  let p : Net R (Fin u) (Fin u) := .finish some
  let q := (((divNet d A).seq B).post (fun i : Fin u => (⟨i.val,by omega⟩ : Fin (2*u))))
  ((p.fork q).seq (subNet u))

theorem modNet_run (d : ℕ) (A B : Net R (Fin u) (Fin (2*u))) (x : Fin u → R) :
    (modNet d A B).run x = modForm d A.run B.run x := by
  rw [modNet,Net.run_seq,subNet_run,Net.run_fork,Net.run_post,Net.run_seq,divNet_run]
  rfl

@[simp] theorem modNet_size (d : ℕ) (A B : Net R (Fin u) (Fin (2*u))) :
    (modNet d A B).size = A.size+B.size+u := by
  simp only [modNet,Net.size_seq,Net.size_fork,Net.size_post,divNet_size,subNet_size,Net.size]
  omega

def jointNet (d : ℕ) (A B : Net R (Fin u) (Fin (2*u))) :
    Net R (Fin u) (Fin u ⊕ Fin u) :=
  (divNet d A).fork (modNet d A B)

theorem jointNet_run (d : ℕ) (A B : Net R (Fin u) (Fin (2*u))) (x : Fin u → R) :
    (jointNet d A B).run x = jointForm d A.run B.run x := by
  rw [jointNet,Net.run_fork,divNet_run,modNet_run]
  rfl

@[simp] theorem jointNet_size (d : ℕ) (A B : Net R (Fin u) (Fin (2*u))) :
    (jointNet d A B).size = 2*A.size+B.size+u := by
  simp only [jointNet,Net.size_fork,divNet_size,modNet_size]
  omega

end BSV2.Appendix.Product.Tape.Fixed


