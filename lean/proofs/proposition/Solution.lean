import Target
import Extremal

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨B, P, _, _, large, _, pair⟩
  exact (Nat.not_lt_of_ge (PackingFive.extremal_bound P pair)) large
