import BSV2.GenTickSpanBatch

/-! Schedule a variable number of fibres in exactly 31 batches,
including the final short batch and the empty ones. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

theorem Room.fibres_fin [Fact (1<b)] (h : Room D E n (fun x => 16*D.size x) F)
    (cn : Calc Γ n) (hn : ∀ x, 0<n x)
    (cm : Calc Γ m) (sm : Short Γ.toFrame m) (hm : ∀ x, 16≤m x) :
    Tape ((Book.fin cm sm).prod D) E (fun x => 31*n x)
      (fun x => Sync.copies (X:=Fin (m x)) (F x)) := by
  let T x j := firstRows (m x) (reach (m x) j) (F x)
  let L : A → ℕ := fun _ => 31
  let a (u : Request L) := reach (m u.1) u.2.val
  let k (u : Request L) := reach (m u.1) (u.2.val+1)-a u
  have eq (u : Request L) : a u+k u=reach (m u.1) (u.2.val+1) :=
    Nat.add_sub_of_le (reach_bound _ _).1
  have le (u : Request L) := (eq u).trans_le (reach_bound _ _).2.1
  let t := Request.into Γ L
  have cj : Calc (Request.env Γ L) Request.slot := Request.index (.const 31)
  have ca := (cm.scope t).reach cj
  have ck := ((cm.scope t).reach (cj.add (.const 1))).sub ca
  have w := (h.atLink t).span (cm.scope t) (t.short sm) (a:=a) (k:=k) ca ck le
    (fun _ => (reach_bound _ _).2.2)
  have r := Tape.cycles (D:=(Book.fin cm sm).prod D) (E:=E) (n:=L) (T:=T) cn hn w
    (fun x => by funext y i; simp [T,reach,firstRows])
    (fun x j => by
      unfold T
      rw [← span_next]
      exact congrArg (fun d => firstRows (m x) d (F x)) (eq ⟨x,j⟩).symm)
  apply r.congr
  intro x y i
  simp [T,L,reach_all _ (hm x),firstRows,Sync.copies]

end BSV2.RAM.Gen
