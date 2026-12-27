import BSV2.SweepMeaning

/-! One-based vectors shared with the prefix-table constructor.
The streaming rule permits in-place accumulation: entry i is still
an original when its replacement is evaluated. -/
namespace BSV2.RAM
open Expr Finset
variable {n b B x y a i j k r t c : ℕ} {s m u : Mem} {e : Expr} {F G : ℕ → ZMod b}

theorem Prefix.Input.left (h : Prefix.Input m n x F) (hk : Keeps a k m u)
    (hx : x+n.sqrt < a) : Prefix.Input u n x F := by
  intro i hi
  rw [hk _ (Or.inl (by have := (mem_initial.mp hi).2; omega)),h _ hi]

theorem Prefix.Input.right (h : Prefix.Input m n x F) (hk : Keeps a k m u)
    (hx : a+k ≤ x+1) : Prefix.Input u n x F := by
  intro i hi
  rw [hk _ (Or.inr (by have := (mem_initial.mp hi).1; omega)),h _ hi]

theorem Prefix.Input.congr (h : Prefix.Input m n x F)
    (hg : ∀ j ∈ initial n.sqrt, F j = G j) : Prefix.Input m n x G :=
  fun j hj => by rw [h _ hj,hg _ hj]

theorem Holds.left (h : Holds n c F m) (hc : c<3) (hk : Keeps a k m u)
    (ha : scratch n ≤ a) : Holds n c F u := by
  intro q hq
  have hm := (mem_initial.mp (key_mem hq)).2.trans (slots_le n)
  have hl := Nat.sqrt_le_self n
  unfold scratch at ha
  rw [hk _ (Or.inl (by unfold cell; omega)),h _ hq]

theorem Inputs.left (h : Inputs n F G m) (hk : Keeps a k m u) (ha : scratch n ≤ a) :
    Inputs n F G u :=
  ⟨h.1.left (by decide) hk ha,h.2.left (by decide) hk ha⟩

namespace Recovery
open Prefix (Input)

def fill (i j : ℕ) (e : Expr) : Cmd :=
  .save (nextE i) (stream 0 (j+1) (.save (nextE 0) e))

def atIndex (s : Mem) (x r : ℕ) := push (push (push s (x+1)) r) (r+1)
def fillTime (n t : ℕ) := 7+n.sqrt*(t+11)

theorem fill_ok (hx : s i = x) (hn : s j=n.sqrt) (hr : x+n.sqrt+1 ≤ B)
    (F : ℕ → ZMod b)
    (step : ∀ r<n.sqrt, ∀ u, Keeps (x+1) r m u →
      ArrayAt u (x+1) r (fun k => (F (k+1)).val) →
      Runs u (atIndex s x r) B t (F (r+1)).val e) :
    ∃ u, Cmd.Runs m s B (fillTime n t) u (fill i j e) ∧ Keeps (x+1) n.sqrt m u ∧
      Input u n x F := by
  have H := add_ok (slot_ok m i hx (by omega : x≤B))
    (lit_ok _ _ (by omega : 1≤B)) (by omega)
  let f := push s (x+1)
  have E (r : ℕ) (hi : r<n.sqrt) (u : Mem) (hu : Keeps (x+1) r m u)
      (he : ArrayAt u (x+1) r (fun k => (F (k+1)).val)) :
      Runs u (push f r) B (4+t) (F (r+1)).val (save (nextE 0) e) := by
    have I := slot_ok u 0 (s:=push f r) (x:=r) rfl (by omega : r≤B)
    have N := add_ok I (lit_ok _ _ (by omega : 1≤B)) (by omega)
    exact (save_ok N (step _ hi _ hu he)).mono (by omega)
  obtain ⟨u,U,hu,ht⟩ := stream_data (s:=f) (i:=0) (j:=j+1) (N:=n.sqrt)
    (a:=x+1) (by omega) rfl hn (fun k => (F (k+1)).val) E
  refine ⟨u,(Cmd.save_ok H U).mono (by unfold fillTime; exact le_of_eq (by ring)),hu,?_⟩
  intro v hv
  obtain ⟨h₁,h₂⟩ := mem_initial.mp hv
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁.ne'
  rw [show x+k.succ=x+1+k by omega]
  exact ht k h₂

theorem keep_current (hk : Keeps (x+1) r m u) : u (x+(r+1)) = m (x+(r+1)) :=
  hk _ (Or.inr (by omega))

end Recovery
end BSV2.RAM
