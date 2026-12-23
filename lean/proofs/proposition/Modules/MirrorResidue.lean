import MirrorEnergy
namespace Mirror
open Finset

def pick (p r i : ℕ) : ℤ := if i%p=r then 1 else 0
theorem oneBlock {p r : ℕ} (hr : r < p) :
    ∑ i ∈ range p, pick p r i = 1 := by
  rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
  · simp [pick,Nat.mod_eq_of_lt hr]
  · intro i hi ne
    simp [pick,Nat.mod_eq_of_lt (mem_range.mp hi),ne]

theorem blocks {p r : ℕ} (hr : r < p) (m : ℕ) :
    ∑ i ∈ range (m*p), pick p r i = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    have e (i : ℕ) : pick p r (m*p+i) = pick p r i := by
      simp [pick,Nat.add_comm (m*p)]
    simp only [e,oneBlock hr,Nat.cast_succ]

theorem growth (k : ℕ) : ((k:ℤ)+1)*6^k ≤ 2*9^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ (6:ℤ),pow_succ (9:ℤ)]
    have u : (6:ℤ)^k ≤ 9^k := by
      exact pow_le_pow_left₀ (by decide) (by decide) _
    linarith

end Mirror
