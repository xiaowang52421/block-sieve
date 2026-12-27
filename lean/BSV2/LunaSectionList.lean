import BSV2.GenSegment

/-! Split a half-open part of a list in execution order. -/
namespace BSV2.RAM.Main.Job.WideJob
open BSV2.RAM.Gen BSV2.Tensor

theorem section_split_list {T : Type} (s : List T) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    sectionOf a c s = sectionOf a b s ++ sectionOf b c s := by
  unfold sectionOf
  by_cases hb : b ≤ s.length
  · have hs : s.take b ++ (s.take c).drop b = s.take c := by
      simpa only [List.take_take, Nat.min_eq_left hbc] using
        List.take_append_drop b (s.take c)
    calc
      (s.take c).drop a = ((s.take b) ++ (s.take c).drop b).drop a :=
        congrArg (List.drop a) hs.symm
      _ = _ := by rw [List.drop_append_of_le_length (by
          simpa only [List.length_take, Nat.min_eq_left hb] using hab)]
  · have hb' : s.length ≤ b := by omega
    have hc' : s.length ≤ c := hb'.trans hbc
    rw [List.take_of_length_le hc', List.take_of_length_le hb',
      List.drop_eq_nil_of_le hb', List.append_nil]

end BSV2.RAM.Main.Job.WideJob
