import Target
import Approximation

theorem wishpool_solution : wishpool_target_prop := by
  intro μ uniform copula hprob hfst hsnd hmax
  exact EVC0A97.evc_spearman_lower_bound ⟨hprob, hfst, hsnd⟩ hmax
