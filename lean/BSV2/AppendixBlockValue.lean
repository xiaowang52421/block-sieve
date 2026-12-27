import BSV2.AppendixBlockRouting

/-!
A local gate reads the coordinates of its two source extension elements
and its own earlier partial sums. Their values are proved by replaying the
local assignment, with addresses translated into the global stride.
-/
namespace BSV2.Appendix.Gen
open DAG
variable {R E I O J : Type} [CommRing R] [CommRing E] [Algebra R E] {c d n b : ℕ}

theorem offset_read {s : J → Ref I} {x : I → R} {y : J → R} {u v : ℕ → R}
    (hs : ∀ i, read (Sum.elim x u) (s i)=y i) (h : ∀ j < n, u (b+j)=v j)
    {r : Ref J} (hr : Before n r) :
    read (Sum.elim x u) (r.bind (offset s b)) = read (Sum.elim y v) r := by
  rcases r with _|(i|j)
  · rfl
  · exact hs i
  · exact h _ (hr j rfl)

theorem offset_gate {s : J → Ref I} {x : I → R} {y : J → R} {u v : ℕ → R}
    (hs : ∀ i, read (Sum.elim x u) (s i)=y i) (h : ∀ j < n, u (b+j)=v j)
    {g : Gate R (J ⊕ ℕ)} (hg : Within n g) :
    (g.route (offset s b)).run (Sum.elim x u) = g.run (Sum.elim y v) := by
  simp only [Gate.run,Gate.route,offset_read hs h hg.1,offset_read hs h hg.2]

namespace ScalarBlock

variable {B : PowerVec R E c} {H : ScalarBlock R E c d}
  {P : DAG E I O} {x : I × Fin c → R} {u : ℕ → R} {w : ℕ → E}

def preload (B : PowerVec R E c) (y : I ⊕ ℕ → E) (g : Gate E (I ⊕ ℕ)) : Legs c → R :=
  Sum.elim (B.encode (read y g.left)) (B.encode (read y g.right))

theorem preload_good (B : PowerVec R E c) (y : I ⊕ ℕ → E) (g : Gate E (I ⊕ ℕ)) :
    g.a*B.decode (preload B y g ∘ Sum.inl) + g.b*B.decode (preload B y g ∘ Sum.inr) =
      g.run y := by
  change g.a*B.decode (B.encode (read y g.left)) + g.b*B.decode (B.encode (read y g.right)) = _
  rw [PowerVec.decode_encode,PowerVec.decode_encode]
  rfl

theorem port_eq (h : ∀ i < n, ∀ k, u (d*i+(H.final k).val) = B.encode (w i) k)
    (x : I × Fin c → R) {r : Ref I} (hr : Before n r) (k : Fin c) :
    read (Sum.elim x u) (H.port r k) = B.encode (read (Sum.elim (B.unpack x) w) r) k := by
  rcases r with _|(i|j)
  · simp [port,PowerVec.encode]
  · exact (congrFun (B.pack_unpack x) (i,k)).symm
  · exact h j (hr j rfl) k

theorem sources_eq (h : ∀ i < n, ∀ k, u (d*i+(H.final k).val) = B.encode (w i) k)
    (x : I × Fin c → R) {g : Gate E (I ⊕ ℕ)} (hg : Within n g) (k : Legs c) :
    read (Sum.elim x u) (H.sources g k) = preload B (Sum.elim (B.unpack x) w) g k := by
  cases k with
  | inl k => exact port_eq h x hg.1 k
  | inr k => exact port_eq h x hg.2 k

theorem Good.expand (h : H.Good B) {f : (I → E) → O → E}
    (hp : P.Good f) : (H.expand P).Good (B.lift f) := by
  refine ⟨h.safe hp.1,fun x => ?_⟩
  obtain ⟨w,hw,ho⟩ := hp.2 (B.unpack x)
  let y := Sum.elim (B.unpack x) w
  let g := P.gate
  choose v hv hv' using (fun i => (h (g i).a (g i).b).2 (preload B y (g i)))
  let u := fun j => if hj : j/d<P.count then v ⟨j/d,hj⟩ (j%d) else 0
  have lookup (i : Fin P.count) (j : ℕ) (hj : j<d) : u (d*i.val+j) = v i j := by
    have hd : (d*i.val+j)/d = i.val := by
      rw [add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj,zero_add]
    have hm : (d*i.val+j)%d = j := by
      rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
    unfold u
    rw [dite_eq_left (by rw [hd];exact i.isLt),hm]
    exact congrArg (fun k => v k j) (Fin.ext hd)
  have final_eq (i : ℕ) (hi : i<P.count) (k : Fin c) :
      u (d*i+(H.final k).val) = B.encode (w i) k := by
    have hl := hv' ⟨i,hi⟩ k
    dsimp only at hl
    rw [preload_good,show (g ⟨i,hi⟩).run y=w i from hw ⟨i,hi⟩] at hl
    exact (lookup ⟨i,hi⟩ _ (H.final k).isLt).trans hl
  refine ⟨u,fun z => ?_,fun o => ?_⟩
  · obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv (m:=P.count) (n:=d)).surjective z
    rw [expand_gate]
    have hg := (h (g i).a (g i).b).1.1 k
    have hs := sources_eq (n:=P.count) final_eq x (g:=g i)
      ⟨before_mono (hp.1.1 i).1 i.isLt.le,before_mono (hp.1.1 i).2 i.isLt.le⟩
    refine (offset_gate hs (fun j hj => lookup i j (hj.trans k.isLt)) hg).trans ?_
    exact (hv i k).trans (by
      change _ = u (k.val+d*i.val)
      rw [add_comm,lookup i _ k.isLt])
  · exact (port_eq final_eq x (hp.1.2 o.1) o.2).trans
      (congrArg (fun t => B.encode t o.2) (ho o.1))

end ScalarBlock
end BSV2.Appendix.Gen
