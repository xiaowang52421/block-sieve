import BSV2.RAMBatchMove

/-! Transfer theorems for numbering and basis rank. The live word at each
coordinate is unchanged even if the two rank expressions are not definitionally equal. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes
open Appendix.Product.Machine.Scale (Groups)
variable {I : Type} {b L k M N U T a : ℕ}
  {C : I ≃ Fin N} {e : Fin M ≃ I} {w : Mem}
  {S : Finset (Fin M)} {D : Rows b L k M U} {skip : Bool}

namespace Rows

def clamp (D : Rows b L k M U) (skip : Bool) (S : Finset (Fin M)) : Rows b L k M U :=
  fun i j => if allows skip S j.1 then D i j else 0

def relabel (D : Rows b L k M U) (e : Fin M ≃ I) (h : U=T) (i : Fin k) (j : I × Fin T) :=
  D i (e.symm j.1, Fin.cast h.symm j.2)

def physical (D : Rows b L k M U) (e : Fin M ≃ I) (C : I ≃ Fin N) : Rows b L k N U :=
  fun i j => D i ((e.trans C).symm j.1,j.2)

theorem inbound (h : U=T) (p : PackedRows w a
    (D.route (e.trans C).symm (fun j => allows skip S ((e.trans C).symm j)))) :
    Groups C w a ((D.clamp skip S).relabel e h) := by
  subst T
  intro i j l
  have q := p i (C j) l
  simp only [route,Equiv.symm_trans_apply,Equiv.symm_apply_apply] at q
  exact q

theorem outbound (h : U=T) (p : Groups C w a (D.relabel e h)) :
    PackedRows w a (D.physical e C) := by
  subst T
  intro i j l
  obtain ⟨y,rfl⟩ := C.surjective j
  simp only [physical,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
  exact p i y l

theorem back (D : Rows b L k M U) (e : Fin M ≃ I) (C : I ≃ Fin N)
    (skip : Bool) (S : Finset (Fin M)) :
    (D.physical e C).route (e.trans C) (allows skip S) = D.clamp skip S := by
  funext i j
  simp only [physical,route,Equiv.symm_apply_apply,clamp]

end Rows

end BSV2.RAM
