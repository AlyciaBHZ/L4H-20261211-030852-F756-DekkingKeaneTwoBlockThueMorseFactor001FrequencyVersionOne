import Target
import Frequency

theorem wishpool_solution : wishpool_target_prop := by
  intro x _ _ h
  have u := Averages.limitThree h false false true
  rw [show Averages.rate false false true = 1/8 by norm_num [Averages.rate,Averages.sign]] at u
  exact u
