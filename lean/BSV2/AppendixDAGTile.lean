import BSV2.AppendixDAGChain

/-! Disjoint copies occupy consecutive intervals. A block address and
a local gate index are obtained by one division and one remainder. -/
namespace BSV2.Appendix.Gen.DAG
variable {K I O A : Type} [CommRing K] {n m b : ℕ}

def localize (a : A) (b : ℕ) : I ⊕ ℕ → Ref (A × I) :=
  Sum.elim (fun i => some (.inl (a,i))) (fun j => some (.inr (b+j)))

theorem localize_safe (a : A) (b : ℕ) {r : Ref I} (hr : Before n r) :
    Before (b+n) (r.bind (localize a b)) := by
  rcases r with _|(i|j)
  · intro z; simp
  · intro z; simp [localize]
  · intro z hz
    have he : b+j=z := Sum.inr.inj (Option.some.inj hz)
    exact he ▸ Nat.add_lt_add_left (hr j rfl) _

theorem localize_eq (a : A) (x : A × I → K) {u v : ℕ → K}
    {r : Ref I} (hr : Before n r) (h : ∀ j < n, u (b+j) = v j) :
    read (Sum.elim x u) (r.bind (localize a b)) =
      read (Sum.elim (fun i => x (a,i)) v) r := by
  rcases r with _|(_|j)
  · rfl
  · rfl
  · exact h j (hr j rfl)

theorem localize_gate (a : A) (x : A × I → K) {u v : ℕ → K}
    {g : Gate K (I ⊕ ℕ)} (hg : Within n g) (h : ∀ j < n, u (b+j) = v j) :
    (g.route (localize a b)).run (Sum.elim x u) =
      g.run (Sum.elim (fun i => x (a,i)) v) := by
  simp only [Gate.run,Gate.route,localize_eq a x hg.1 h,localize_eq a x hg.2 h]

def tile (P : DAG K I O) (e : A ≃ Fin m) : DAG K (A × I) (A × O) where
  count := m * P.count
  gate z :=
    let t := finProdFinEquiv.symm z
    (P.gate t.2).route (localize (e.symm t.1) (P.count*t.1.val))
  output z := (P.output z.2).bind (localize z.1 (P.count*(e z.1).val))

theorem start_le (n : ℕ) (i : Fin m) : n*i.val+n ≤ m*n := by
  rw [← Nat.mul_succ,mul_comm m]
  exact Nat.mul_le_mul_left _ i.isLt

omit [CommRing K] in
theorem tile_safe {P : DAG K I O} (h : P.Safe) (e : A ≃ Fin m) :
    (P.tile e).Safe := by
  refine ⟨fun z => ?_,fun z => before_mono (localize_safe z.1 _ (h.2 z.2))
    (start_le P.count (e z.1))⟩
  change Fin (m*P.count) at z
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective z
  simp only [tile,Equiv.symm_apply_apply]
  change Within (j.val+P.count*i.val) _
  rw [add_comm]
  exact ⟨localize_safe _ _ (h.1 j).1,localize_safe _ _ (h.1 j).2⟩

theorem Good.tile {P : DAG K I O} {f : (I → K) → O → K} (h : P.Good f)
    (e : A ≃ Fin m) :
    (P.tile e).Good (fun x z => f (fun i => x (z.1,i)) z.2) := by
  refine ⟨tile_safe h.1 e,fun x => ?_⟩
  choose w hw ho using fun a => h.2 (fun i => x (a,i))
  let u : ℕ → K := fun j => if t : j/P.count < m then
    w (e.symm ⟨_,t⟩) (j%P.count) else 0
  have lookup (i : Fin m) (j : ℕ) (hj : j < P.count) :
      u (P.count*i.val+j) = w (e.symm i) j := by
    have hd : (P.count*i.val+j)/P.count = i.val := by
      rw [add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj,zero_add]
    have hm : (P.count*i.val+j)%P.count = j := by
      rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
    unfold u
    rw [dite_eq_left (by rw [hd];exact i.isLt),hm]
    exact congrArg (fun k => w (e.symm k) j) (Fin.ext hd)
  refine ⟨u,fun z => ?_,fun z => ?_⟩
  · change Fin (m*P.count) at z
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective z
    simp only [DAG.tile,Equiv.symm_apply_apply]
    rw [localize_gate _ _ (h.1.1 j) (fun k hk => lookup i k (hk.trans j.isLt)),hw]
    change w (e.symm i) j.val = u (j.val+P.count*i.val)
    rw [add_comm,lookup i _ j.isLt]
  · have he := localize_eq z.1 x (h.1.2 z.2) (lookup (e z.1))
    rw [Equiv.symm_apply_apply] at he
    exact he.trans (ho z.1 z.2)

end BSV2.Appendix.Gen.DAG
