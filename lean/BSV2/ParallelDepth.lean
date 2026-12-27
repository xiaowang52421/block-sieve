import BSV2.Clocked

namespace BSV2.Sync
variable {E X Y Z J : Type} [CommRing E] {d a b : ℕ} {I : J → Type}

theorem mapped_some {f : X → Y} {v : Option X} {y : Y} :
    v.map f = some y ↔ ∃ x, v=some x ∧ f x=y := by cases v <;> simp

def Match.along (M : Match X) (e : X ≃ Y) : Match Y where
  get y := (M.get (e.symm y)).map e
  free i j h := by
    obtain ⟨x,hx,rfl⟩ := mapped_some.mp h
    rw [Equiv.symm_apply_apply, M.free _ _ hx];rfl
  once i j k h g := by
    obtain ⟨x,hx,rfl⟩ := mapped_some.mp h
    obtain ⟨y,hy,he⟩ := mapped_some.mp g
    rw [e.injective he] at hy
    exact e.symm.injective (M.once _ _ _ hx hy)

def Match.many (M : ∀ j, Match (I j)) : Match (Sigma I) where
  get y := ((M y.1).get y.2).map (Sigma.mk y.1)
  free := by
    rintro ⟨i,x⟩ j h
    obtain ⟨v,hv,rfl⟩ := mapped_some.mp h
    dsimp only
    rw [(M i).free _ _ hv];rfl
  once := by
    rintro ⟨i,x⟩ ⟨j,y⟩ k h g
    obtain ⟨v,hv,rfl⟩ := mapped_some.mp h
    obtain ⟨w,hw,he⟩ := mapped_some.mp g
    obtain ⟨rfl,he⟩ := Sigma.mk.inj he
    cases he
    exact congrArg (Sigma.mk _) ((M _).once _ _ _ hv hw)

def Match.either (M : Match X) (N : Match Y) : Match (X ⊕ Y) where
  get := Sum.elim (fun x => (M.get x).map Sum.inl) (fun y => (N.get y).map Sum.inr)
  free := by
    rintro (i|i) j h
    · obtain ⟨x,hx,rfl⟩ := mapped_some.mp h
      simp [M.free _ _ hx]
    · obtain ⟨y,hy,rfl⟩ := mapped_some.mp h
      simp [N.free _ _ hy]
  once := by
    rintro (i|i) (j|j) k h g <;>
      simp only [Sum.elim_inl,Sum.elim_inr,mapped_some] at h g <;>
      obtain ⟨v,hv,rfl⟩ := h <;> obtain ⟨w,hw,he⟩ := g
    · cases he
      exact congrArg Sum.inl (M.once _ _ _ hv hw)
    · contradiction
    · contradiction
    · cases he
      exact congrArg Sum.inr (N.once _ _ _ hv hw)

def along (e : X ≃ Y) (f : Endo E X) : Endo E Y := fun x y => f (x ∘ e) (e.symm y)
def many (f : ∀ j, Endo E (I j)) : Endo E (Sigma I) := fun x y =>
  f y.1 (fun z => x ⟨y.1,z⟩) y.2
def either (f : Endo E X) (g : Endo E Y) : Endo E (X ⊕ Y) :=
  fun x => Sum.elim (f (x ∘ Sum.inl)) (g (x ∘ Sum.inr))

namespace Tick

def along (A : Tick E X) (e : X ≃ Y) : Tick E Y :=
  ⟨e.symm.trans (A.src.trans e), A.scale ∘ e.symm, A.combine.along e⟩

def many (P : ∀ i, Tick E (I i)) : Tick E (Sigma I) :=
  ⟨Equiv.sigmaCongrRight (fun i => (P i).src), fun j => (P j.1).scale j.2,
    Match.many (fun i => (P i).combine)⟩

def either (A : Tick E X) (B : Tick E Y) : Tick E (X ⊕ Y) :=
  ⟨Equiv.sumCongr A.src B.src, Sum.elim A.scale B.scale, A.combine.either B.combine⟩

theorem act_along (A : Tick E X) (e : X ≃ Y) (x : Y → E) (y : X) :
    (A.along e).act x (e y) = A.act (x ∘ e) y := by
  simp only [act,Match.act,along,Match.along,first,Function.comp_apply,
    Equiv.trans_apply,Equiv.symm_apply_apply]
  cases A.combine.get y <;> simp [first]

theorem act_many (P : ∀ i, Tick E (I i)) (x : Sigma I → E) (j : J) (y : I j) :
    (many P).act x ⟨j,y⟩ = (P j).act (fun i => x ⟨j,i⟩) y := by
  simp only [act, Match.act, many, Match.many]
  cases (P j).combine.get y <;> rfl

theorem act_inl (A : Tick E X) (B : Tick E Y) (x : X ⊕ Y → E) (i : X) :
    (A.either B).act x (.inl i) = A.act (x ∘ Sum.inl) i := by
  simp only [act,Match.act,either,Match.either,Sum.elim_inl]
  cases A.combine.get i <;> rfl

theorem act_inr (A : Tick E X) (B : Tick E Y) (x : X ⊕ Y → E) (i : Y) :
    (A.either B).act x (.inr i) = B.act (x ∘ Sum.inr) i := by
  simp only [act,Match.act,either,Match.either,Sum.elim_inr]
  cases B.combine.get i <;> rfl

end Tick

namespace Depth
theorem transport {f : Endo E X} (hf : Depth d f) (e : X ≃ Y) : Depth d (along e f) := by
  obtain ⟨P,rfl⟩ := hf
  refine ⟨fun a => (P a).along e,?_⟩
  induction d with
  | zero =>
    funext x y
    simp [run,along]
  | succ d ih =>
    rw [run,ih,run]
    funext x y
    obtain ⟨i,rfl⟩ := e.surjective y
    simp [along,Tick.act_along,Function.comp_def]

theorem parallel {f : ∀ j, Endo E (I j)} (h : ∀ j, Depth d (f j)) :
    Depth d (many f) := by
  choose P hP using h
  refine ⟨fun i => Tick.many (fun j => P j i),?_⟩
  rw [show f = fun j => run (P j) d from funext fun j => (hP j).symm]
  clear hP
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [run,ih]
    funext x y
    obtain ⟨i,a⟩ := y
    rw [Function.comp_apply, Tick.act_many]
    rfl

theorem join {f : Endo E X} {g : Endo E Y} (hf : Depth d f) (hg : Depth d g) :
    Depth d (either f g) := by
  obtain ⟨P,rfl⟩ := hf
  obtain ⟨Q,rfl⟩ := hg
  refine ⟨fun i => (P i).either (Q i),?_⟩
  induction d with
  | zero =>
    funext x y
    cases y <;> rfl
  | succ d ih =>
    rw [run,ih]
    funext x y
    cases y with
    | inl i => rw [Function.comp_apply,Tick.act_inl]; rfl
    | inr i => rw [Function.comp_apply,Tick.act_inr]; rfl

theorem tandem {f : Endo E X} {g : Endo E Y} (hf : Depth a f) (hg : Depth b g) :
    Depth (max a b) (either f g) := join (hf.mono (le_max_left ..)) (hg.mono (le_max_right ..))

end Depth
end BSV2.Sync

