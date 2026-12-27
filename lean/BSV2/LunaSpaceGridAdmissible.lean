import BSV2.LunaSpaceGridPlacement
import BSV2.GridRunSpans

/-! Cold-space certificates for admissible requests. -/
namespace BSV2.RAM.GridRun.Job.WideJob
variable {p d : ℕ} {b : Family p d} {z : WideJob p d b} {v : Request}
  [NeZero (p^(d+1))]
noncomputable section

theorem admissible_space_word (K : Kernel (p^(d+1))) {c h : ℕ}
    (hc : Capacity K c h z) (hv : Admissible c z v) :
    ColdSpace K c v.origin v.groups (2^RAM.wordBits z.val.n (K.degree c+2)-1) z :=
  cold_space_word K hc hv.room hv.length

theorem admissible_space (K : Kernel (p^(d+1))) {c h B : ℕ}
    (hc : Capacity K c h z) (hv : Admissible c z v)
    (hB : (z.val.n+2)^(K.degree c)≤B) : ColdSpace K c v.origin v.groups B z :=
  cold_space K hc hv.room hv.length hB

end
end BSV2.RAM.GridRun.Job.WideJob
