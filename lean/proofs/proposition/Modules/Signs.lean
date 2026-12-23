import MirrorResidue
import Branches
namespace Mirror
open Averages Finset

theorem collect (x : Vec) {p r : ℕ} (hr : r < p) (n : ℕ) :
    S x (pick p r) (n*p) = ∑ i ∈ range n, x (p*i+r) := by
  unfold S
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    congr 1
    rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
    · simp [pick,Nat.mod_eq_of_lt hr,Nat.mul_comm n p,Nat.add_comm (p*n)]
    · intro i hi ne
      have u : (n*p+i)%p=i := by simp [Nat.add_comm (n*p),Nat.mod_eq_of_lt (mem_range.mp hi)]
      simp [pick,u,ne]

theorem small {d : ℝ} (hd : 0 < d) (p : ℕ) :
    ∃ k : ℕ, (6:ℝ)^k*p ≤ ((3:ℝ)^k*d)^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*p/d^2)
  have h := (div_lt_iff₀ (by positivity : 0 < d^2)).mp hk
  have g : ((k:ℝ)+1)*6^k ≤ 2*9^k := by exact_mod_cast growth k
  refine ⟨k,?_⟩
  rw [mul_pow,← pow_mul,Nat.mul_comm k,pow_mul,show (3:ℝ)^2=9 by norm_num]
  linarith [mul_le_mul_of_nonneg_right g (sq_nonneg d),
    mul_le_mul_of_nonneg_right h.le (show (0:ℝ) ≤ 6^k by positivity),
    show (0:ℝ) ≤ 6^k*d^2 by positivity]

theorem signs {x : Vec} (hx : Fixed x) (hs : ∀ i, x i ^ 2 = 1)
    {d : ℝ} (hd : 0 < d) : AP (fun i => (x i : ℝ)) 0 d := by
  intro p hp hc s
  let r := s%p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have hv : Per p (pick p r) := by intro i; simp [pick]
  have h : C p (pick p r) 1 = 0 := by
    apply sum_eq_zero
    intro i hi
    by_cases e : i%p=r
    · have u : (i+1)%p ≠ r := by
        intro eq
        have h1 : i+1 ≡ i+0 [MOD p] := eq.trans e.symm
        have h2 : 1%p = 0%p := h1.add_left_cancel' i
        rw [Nat.mod_eq_of_lt hp,Nat.zero_mod] at h2
        contradiction
      simp [pick,u]
    · simp [pick,e]
  have energyOne : C p (pick p r) 0 = 1 := by
    unfold C
    simpa [pick] using (show ∑ i ∈ range p, pick p r i * pick p r (i+0) = 1 by
      rw [← oneBlock hr]
      apply sum_congr rfl
      intro i _
      simp only [pick,Nat.add_zero]
      split <;> simp)
  obtain ⟨k,hk⟩ := small hd p
  have all : Near (fun i => (x (p*i+r) : ℝ)) 0 d := by
    apply Averages.blocks _ (show 0 < 3^k by positivity) hd.le
    · intro j
      have u := estimate hx hs k (p*j) (by omega : 0 < p) hc hv h
      rw [energyOne,mul_one,collect _ hr] at u
      have eq (i : ℕ) : offset x (3^k*(p*j)) (p*i+r) = x (p*(3^k*j+i)+r) := by
        unfold offset
        congr 1
        ring
      simp only [eq] at u
      have b : (∑ i ∈ range (3^k), (x (p*(3^k*j+i)+r) : ℝ))^2 ≤ 6^k*p := by
        exact_mod_cast u
      rw [mul_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
      exact le_of_sq_le_sq (by rw [sq_abs];exact b.trans hk) (by positivity)
    · intro i
      have u : ((x (p*i+r) : ℝ))^2 = 1 := by exact_mod_cast hs _
      rw [sub_zero]; apply abs_le.mpr; constructor <;> nlinarith
  have eq (i : ℕ) : p*(i+s/p)+r = p*i+s := by
    unfold r
    rw [Nat.mul_add,Nat.add_assoc,Nat.div_add_mod]
  simpa only [eq] using all.shift (s/p)
end Mirror
