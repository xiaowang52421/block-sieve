import BSV2.AppendixScalarBlock

/-! Constant-stride substitution for an entire indexed gate table. -/
namespace BSV2.Appendix.Gen.ScalarBlock
open DAG
variable {R E I O : Type} {c d n : ℕ} (H : ScalarBlock R E c d)

def port (r : Ref I) (i : Fin c) : Ref (I × Fin c) :=
  r.map (Sum.elim (fun a => .inl (a,i)) (fun j => .inr (d*j+(H.final i).val)))

def sources (g : Gate E (I ⊕ ℕ)) : Legs c → Ref (I × Fin c) :=
  Sum.elim (H.port g.left) (H.port g.right)

theorem port_safe {r : Ref I} (h : Before n r) (i : Fin c) : Before (d*n) (H.port r i) := by
  rcases r with _|(_|j)
  · intro a; simp [port]
  · intro a; simp [port]
  · intro a ha
    have he : d*j+(H.final i).val = a := Sum.inr.inj (Option.some.inj ha)
    rw [← he]
    refine (Nat.add_lt_add_left (H.final i).isLt _).trans_le ?_
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (h _ rfl)

theorem sources_safe {g : Gate E (I ⊕ ℕ)} (h : Within n g) (i : Legs c) :
    Before (d*n) (H.sources g i) := by
  cases i with
  | inl i => exact H.port_safe h.1 i
  | inr i => exact H.port_safe h.2 i

def expand (P : DAG E I O) : DAG R (I × Fin c) (O × Fin c) where
  count := P.count*d
  gate z :=
    let ij := finProdFinEquiv (m:=P.count) (n:=d) |>.symm
    let g := P.gate (ij z).1
    (H.gate g.a g.b (ij z).2).route (offset (H.sources g) (d*(ij z).1.val))
  output p := H.port (P.output p.1) p.2

theorem expand_gate (P : DAG E I O) (i : Fin P.count) (k : Fin d) :
    (H.expand P).gate (finProdFinEquiv (i,k)) =
      (H.gate (P.gate i).a (P.gate i).b k).route
        (offset (H.sources (P.gate i)) (d*i.val)) := by
  simp only [expand,Equiv.symm_apply_apply]

variable [CommRing R] [CommRing E] [Algebra R E] {B : PowerVec R E c}
  {H : ScalarBlock R E c d} {P : DAG E I O}

theorem Good.safe (h : H.Good B) (hp : P.Safe) : (H.expand P).Safe := by
  refine ⟨fun z => ?_,fun p => ?_⟩
  · obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv (m:=P.count) (n:=d)).surjective z
    rw [expand_gate]
    have hs := (h (P.gate i).a (P.gate i).b).1.1 k
    change Within (k.val+d*i.val) _
    rw [add_comm]
    exact ⟨offset_safe (H.sources_safe (hp.1 i)) hs.1,offset_safe (H.sources_safe (hp.1 i)) hs.2⟩
  · change Before (P.count*d) _
    rw [mul_comm]
    exact H.port_safe (hp.2 p.1) p.2

end BSV2.Appendix.Gen.ScalarBlock
