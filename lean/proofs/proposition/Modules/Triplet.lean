import Correlations

namespace Averages
open Finset
variable {f g : V} {l v : ℝ}

theorem Exact.add (a : Exact f l) (b : Exact g v) :
    Exact (fun i => f i + g i) (l+v) := by
  intro d hd p hp hc r
  obtain ⟨A,hA⟩ := a (d/2) (by positivity) p hp hc r
  obtain ⟨B,hB⟩ := b (d/2) (by positivity) p hp hc r
  refine ⟨A+B,fun i => ?_⟩
  specialize hA i
  specialize hB i
  unfold total at *
  rw [sum_add_distrib]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hA,abs_le.mp hB]

theorem Exact.mul (a : Exact f l) (c : ℝ) : Exact (fun i => c*f i) (c*l) := by
  intro d hd p hp hc r
  obtain ⟨A,hA⟩ := a (d/(|c|+1)) (by positivity) p hp hc r
  refine ⟨|c| * A,fun i => ?_⟩
  specialize hA i
  unfold total at *
  rw [← mul_sum,mul_left_comm (i:ℝ) c,← mul_sub,abs_mul]
  apply (mul_le_mul_of_nonneg_left hA (abs_nonneg c)).trans
  rw [mul_add,mul_left_comm]
  gcongr
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem Exact.translated (a : Exact f l) (r : ℕ) :
    Exact (fun i => f (i+r)) l := fun _ hd => (a _ hd).translate _

theorem fixed (c : ℝ) : Exact (fun _ => c) c :=
  fun _ hd _ _ _ _ => simple fun _ => by simp [hd.le]

def sign (a : Bool) : ℝ := if a then -1 else 1
def occurs (x : ℕ → Bool) (a b c : Bool) (i : ℕ) : ℝ :=
  if x i=a ∧ x (i+1)=b ∧ x (i+2)=c then 1 else 0
noncomputable def rate (a b c : Bool) : ℝ := (1 - sign a*sign b/3 - sign b*sign c/3)/8

def Rule (x : ℕ → Bool) := ∀ n, x (3*n)=x (2*n) ∧ x (3*n+1)=x (2*n+1) ∧
  x (3*n+2) = !(x (2*n+1))

theorem model {x : ℕ → Bool} (h : Rule x) : Model (fun i => sign (x i)) := by
  refine ⟨fun i => congrArg sign (h i).1,fun i => congrArg sign (h i).2.1,?_,?_,?_⟩
  · intro i; rw [(h i).2.2]; cases x (2*i+1) <;> simp [sign]
  · intro i; cases x i <;> norm_num [sign]
  · let y : Mirror.Vec := fun i => if x i then -1 else 1
    have fy : Mirror.Fixed y := by
      intro i
      obtain ⟨a,b,c⟩ := h i
      simp only [y,a,b,c]
      cases x (2*i+1) <;> simp
    have eq : (fun i => sign (x i)) = (fun i => (y i : ℝ)) := by
      funext i
      simp [y,sign]
    rw [eq]
    exact fun _ hd => Mirror.signs fy (by intro i; unfold y;split <;> norm_num) hd

theorem splitIndicator (u v w a b c : Bool) :
    (if u=a ∧ v=b ∧ w=c then (1:ℝ) else 0) =
    1/8 * ((1+sign a*sign u)*(1+sign b*sign v)*(1+sign c*sign w)) := by
  have e (s t : Bool) : 1+sign s*sign t = if t=s then 2 else 0 := by
    cases s <;> cases t <;> norm_num [sign]
  rw [e,e,e]
  split_ifs <;> simp_all; norm_num

theorem triplet {x : ℕ → Bool} (h : Rule x) (a b c : Bool) :
    Exact (occurs x a b c) (rate a b c) := by
  have s := model h
  have z := (fixed 1).add (s.mean.mul (sign a))
  have z := z.add ((s.mean.translated 1).mul (sign b))
  have z := z.add ((s.mean.translated 2).mul (sign c))
  have z := z.add ((adj s).mul (sign a*sign b))
  have z := z.add (((adj s).translated 1).mul (sign b*sign c))
  have z := z.add ((lag s).mul (sign a*sign c))
  have z := z.add ((thirdMean s).mul (sign a*sign b*sign c))
  refine Eq.mp ?_ (z.mul (1/8))
  congr 1
  · funext i
    unfold Q Y T occurs
    rw [splitIndicator]
    ring
  · unfold rate;ring
end Averages
