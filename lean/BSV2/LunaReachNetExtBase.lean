import BSV2.LunaReachNetForms
import BSV2.LunaSelectVDenseExt

/-! Compose explicit product and remainder networks in the order of the physical tables. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2 BSV2.RAM
variable {R : Type} [CommRing R] {e : ℕ}

def extFromNet (A B C : Net R (Fin (2*e)) (Fin (2*(2*e)))) : Net R (Fin e) (Fin e) :=
  let p := (A.pre (BSV2.Poly.Fixed.pad e (2*e))).post
    (fun j : Fin (2*e) => (⟨j.val,by omega⟩ : Fin (2*(2*e))))
  ((p.seq (modNet e B C)).post (fun i : Fin e => (⟨i.val,by omega⟩ : Fin (2*e))))

theorem extFromNet_run (A B C : Net R (Fin (2*e)) (Fin (2*(2*e)))) (x : Fin e → R) :
    (extFromNet A B C).run x = BSV2.Poly.Dense.compose
      (fun y => A.run (wires (BSV2.Poly.Fixed.pad e (2*e)) y)) (modForm e B.run C.run) x := by
  rw [extFromNet,Net.run_post,Net.run_seq,Net.run_post,Net.run_pre,modNet_run]
  rfl

@[simp] theorem extFromNet_size (A B C : Net R (Fin (2*e)) (Fin (2*(2*e)))) :
    (extFromNet A B C).size = A.size+B.size+C.size+2*e := by
  simp only [extFromNet,Net.size_post,Net.size_seq,Net.size_pre,modNet_size]
  omega

end BSV2.Appendix.Product.Tape.Fixed
