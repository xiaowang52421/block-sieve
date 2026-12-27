import BSV2.LunaMovesSectionEntry

/-! Recover the instances already fixed in a concrete step. -/
namespace BSV2.RAM.Main.Job.WideJob
variable {R : Type} [CommRing R] {G e : ℕ} {I : Fin G → Type}
  {f : ∀ i, Fintype (I i)} {d : ∀ i, DecidableEq (I i)}

@[instance_reducible] def lunaStepFintype (_ : @BSV2.Row.Step G I e R _ f d) :
    ∀ i, Fintype (I i) := f

@[instance_reducible] def lunaStepDecidableEq (_ : @BSV2.Row.Step G I e R _ f d) :
    ∀ i, DecidableEq (I i) := d

end BSV2.RAM.Main.Job.WideJob
