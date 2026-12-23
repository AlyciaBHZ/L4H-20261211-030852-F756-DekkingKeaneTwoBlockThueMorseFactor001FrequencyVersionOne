import Triplet
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace Averages
open Finset Filter
open scoped Topology

theorem limitCut {f : V} {l : ℝ} (a : Exact f l) (u : ∀ i, |f i-l| ≤ 2)
    (m : ℕ) : Tendsto (fun n : ℕ => total f (n-m) / (n:ℝ)) atTop (𝓝 l) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨B,hB⟩ := whole (a (ε/2) (by positivity)) (by positivity) u
  obtain ⟨N,hN⟩ := exists_nat_gt ((B+|(m:ℝ)*l|)/(ε/2))
  refine ⟨N+m+1,?_⟩
  intro n hn
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have h₁ := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp hN
  specialize hB (n-m)
  rw [Nat.cast_sub (by omega : m ≤ n)] at hB
  rw [Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  apply abs_lt.mpr
  constructor <;> linarith [abs_le.mp hB,le_abs_self ((m:ℝ)*l),neg_le_abs ((m:ℝ)*l),
    mul_le_mul_of_nonneg_right he hε.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hε.le]

theorem limitThree {x : ℕ → Bool} (h : Rule x) (a b c : Bool) :
    Tendsto (fun n : ℕ =>
      (((range (n-2)).filter (fun i => x i=a ∧ x (i+1)=b ∧ x (i+2)=c)).card : ℝ) / n)
      atTop (𝓝 (rate a b c)) := by
  have hb (i : ℕ) : |occurs x a b c i - rate a b c| ≤ 2 := by
    unfold occurs
    have hr : 0 ≤ rate a b c ∧ rate a b c ≤ 1 := by
      cases a <;> cases b <;> cases c <;> norm_num [rate,sign]
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  have eq (n : ℕ) : total (occurs x a b c) n =
      (((range n).filter (fun i => x i=a ∧ x (i+1)=b ∧ x (i+2)=c)).card : ℝ) := by
    simp [total,occurs]
  simpa only [eq] using limitCut (triplet h a b c) hb 2
end Averages
