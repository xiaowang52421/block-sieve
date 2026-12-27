import BSV2.ResolutionContracts

/-! Assemble a supplied-resolution main program with the verified prefix and output pass. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {b d : ℕ} {T : ℕ → ℕ → ℕ} {p : Cmd}

def assemble (b : ℕ) (p : Cmd) := enter b (.seq p (Recovery.output b))

def total (T : ℕ → ℕ → ℕ) (n S : ℕ) := Recovery.elapsed n S + (T n S + Recovery.outputTime n)

def Steady (b d : ℕ) (T : ℕ → ℕ → ℕ) (p : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, Resolution n S →
    ∀ (f g : ℕ → ZMod b) (m s : Mem), Inputs n (pref f) (pref g) m →
    ∃ w, Cmd.Runs m (frame s [n,S]) ((n+2)^d) (T n S) w p ∧
      Holds n 2 (pref (dirMul f g)) w

theorem assemble_ok [NeZero b] (hb : 2 ≤ b) (hp : Implements b d T p) :
    Steady b (50+d) (total T) (assemble b p) := by
  filter_upwards [executes hb, hp] with n h hn
  intro S hr f g m s hi
  let B := (n+2)^(50+d)
  have hw : (n+2)^50 ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨z,hz⟩ := (h S hr).2 B hw
  obtain ⟨v,_,hv,hf,V⟩ := hz _ _ m s hi (.seq p (Recovery.output b))
  obtain ⟨u,U,hu⟩ := hn S (h S hr).1 hr B le_rfl z _ _ v (push s S) hv hf
  obtain ⟨w,W,hw'⟩ := z.output_ok (done (push s S) 0 n S)
    (f:=f) (g:=g) (fun _ _ => rfl) (fun _ _ => rfl) hu
  exact ⟨w,V _ _ (Cmd.seq_ok U W),hw'⟩

end BSV2.RAM.AtResolution
