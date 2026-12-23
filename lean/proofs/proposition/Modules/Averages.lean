import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Averages
open Finset Filter
open scoped Topology
abbrev V := ℕ → ℝ
def total (f : V) (n : ℕ) := ∑ i ∈ range n, f i
def Near (f : V) (l d : ℝ) := ∃ B : ℝ, ∀ n, |total f n - n*l| ≤ n*d+B
def AP (f : V) (l d : ℝ) :=
  ∀ p : ℕ, 1 < p → p.Coprime 3 → ∀ r : ℕ, Near (fun i => f (p*i+r)) l d

variable {f g : V} {l v d e : ℝ}

theorem Near.mono (h : Near f l d) (he : d ≤ e) : Near f l e := by
  obtain ⟨B,b⟩ := h
  exact ⟨B,fun n => (b n).trans (by gcongr)⟩

theorem Near.neg (h : Near f l d) : Near (fun i => -f i) (-l) d := by
  obtain ⟨B,b⟩ := h
  refine ⟨B,fun n => ?_⟩
  unfold total
  rw [sum_neg_distrib,mul_neg,neg_sub_neg,abs_sub_comm]
  exact b n

theorem Near.shift (h : Near f l d) (r : ℕ) : Near (fun i => f (i+r)) l d := by
  obtain ⟨B,b⟩ := h
  refine ⟨B+r*d+|total f r-r*l|,fun n => ?_⟩
  have eq : total f (r+n) = total f r + total (fun i => f (i+r)) n := by
    unfold total; rw [sum_range_add]; simp only [Nat.add_comm r]
  have u := abs_le.mp (b (r+n))
  rw [eq,Nat.cast_add] at u
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (total f r-r*l),neg_le_abs (total f r-r*l)]

theorem simple (h : ∀ i, |f i-l| ≤ d) : Near f l d := by
  refine ⟨0,fun n => ?_⟩
  have a := (abs_sum_le_sum_abs (fun i => f i-l) (range n)).trans
    (sum_le_sum (s:=range n) fun i _ => h i)
  simpa [total,sum_sub_distrib] using a

theorem blocks (h : ∀ i, |f i-l| ≤ 2) {M : ℕ} (hm : 0 < M)
    (hd : 0 ≤ d) (b : ∀ j, |(∑ i ∈ range M, f (M*j+i)) - M*l| ≤ M*d) :
    Near f l d := by
  refine ⟨2*M,?_⟩
  have q (j : ℕ) : |total f (M*j) - (M*j:ℕ)*l| ≤ (M*j:ℕ)*d := by
    induction j with
    | zero => simp [total]
    | succ j ih =>
      rw [Nat.mul_succ,Nat.cast_add]
      unfold total
      rw [sum_range_add]
      unfold total at ih
      obtain ⟨a,c⟩ := abs_le.mp ih
      obtain ⟨u,v⟩ := abs_le.mp (b j)
      apply abs_le.mpr
      constructor <;> linarith
  intro n
  generalize hj : n/M = j
  generalize hr : n%M = r
  have m := Nat.div_add_mod n M
  rw [hj,hr] at m
  have rm := Nat.mod_lt n hm
  rw [hr] at rm
  have w := (abs_sum_le_sum_abs (fun i => f (M*j+i)-l) (range r)).trans
    (sum_le_sum (s:=range r) fun i _ => h (M*j+i))
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at w
  rw [← m,Nat.cast_add]
  unfold total
  rw [sum_range_add]
  obtain ⟨a,c⟩ := abs_le.mp (q j)
  unfold total at a c
  have le : (r:ℝ) ≤ M := by exact_mod_cast rm.le
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp w,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hd]
end Averages

namespace Averages
open Finset
variable {f : V} {l d : ℝ}
theorem extend {M : ℕ} (hm : 0 < M) (hd : 0 ≤ d) (h : ∀ i, |f i-l| ≤ 2)
    (B : ℝ) (b : ∀ j, |total f (M*j) - (M*j:ℕ)*l| ≤ (M*j:ℕ)*d+B) :
    Near f l d := by
  refine ⟨B+2*M,?_⟩
  intro n
  let j := n/M
  let r := n%M
  have m : M*j+r=n := Nat.div_add_mod n M
  have w := (abs_sum_le_sum_abs (fun i => f (M*j+i)-l) (range r)).trans
    (sum_le_sum (s:=range r) fun i _ => h (M*j+i))
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at w
  rw [← m,Nat.cast_add]
  unfold total
  rw [sum_range_add]
  obtain ⟨a,c⟩ := abs_le.mp (b j)
  unfold total at a c
  have le : (r:ℝ) ≤ M := by exact_mod_cast (Nat.mod_lt n hm).le
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp w,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hd]

theorem triple (f : V) (n : ℕ) :
    total f (3*n) = total (fun i => f (3*i)) n + total (fun i => f (3*i+1)) n +
      total (fun i => f (3*i+2)) n := by
  unfold total
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih]
    simp only [sum_range_succ]
    ring

theorem tripleNear {a b c u v w : ℝ}
    (hd : 0 ≤ d) (h : ∀ i, |f i-l| ≤ 2) (hl : a+b+c=3*l) (he : u+v+w≤3*d)
    (h0 : Near (fun i => f (3*i)) a u) (h1 : Near (fun i => f (3*i+1)) b v)
    (h2 : Near (fun i => f (3*i+2)) c w) : Near f l d := by
  obtain ⟨A,hA⟩ := h0
  obtain ⟨B,hB⟩ := h1
  obtain ⟨C,hC⟩ := h2
  apply extend (by decide : 0 < 3) hd h (A+B+C)
  intro j
  rw [triple,Nat.cast_mul,Nat.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (hA j),abs_le.mp (hB j),abs_le.mp (hC j),
    congrArg (fun z : ℝ => j*z) hl,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg j)]
end Averages
