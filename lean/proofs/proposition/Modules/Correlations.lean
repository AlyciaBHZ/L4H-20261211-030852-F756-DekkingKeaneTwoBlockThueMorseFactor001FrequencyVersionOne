import Signs
namespace Averages
open Finset

def Exact (f : V) (a : ℝ) := ∀ d : ℝ, 0 < d → AP f a d
theorem contract {f : V} {a : ℝ} (hb : ∀ i, |f i-a| ≤ 2)
    (step : ∀ d : ℝ, 0 < d → AP f a d → AP f a (2*d/3)) : Exact f a := by
  have improve (n : ℕ) : AP f a (4/((n:ℝ)+2)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_add,show (4:ℝ)/2=2 by norm_num]
      exact fun _ _ _ _ => simple fun _ => hb _
    | succ n ih =>
      intro p hp hc r
      apply (step _ (by positivity) ih p hp hc r).mono
      push_cast
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) n]
  intro d hd p hp hc r
  obtain ⟨n,hn⟩ := exists_nat_gt (4/d)
  apply (improve n p hp hc r).mono
  rw [div_le_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ hd).mp hn]

def Q (s : V) (i : ℕ) := s i * s (i+1)
def Y (s : V) (i : ℕ) := s i * s (i+2)
def T (s : V) (i : ℕ) := s i * s (i+1) * s (i+2)

variable {s : V}
structure Model (s : V) : Prop where
  first : ∀ i, s (3*i) = s (2*i)
  second : ∀ i, s (3*i+1) = s (2*i+1)
  third : ∀ i, s (3*i+2) = -s (2*i+1)
  sqr : ∀ i, s i ^ 2 = 1
  mean : Exact s 0

theorem unitAbs (h : Model s) (i : ℕ) : |s i| = 1 := by
  have u := h.sqr i
  nlinarith [sq_abs (s i),abs_nonneg (s i)]

theorem adj (h : Model s) : Exact (Q s) (-1/3) := by
  have hb (i : ℕ) : |Q s i-(-1/3)| ≤ 2 := by
    have u : |Q s i| = 1 := by rw [Q,abs_mul,unitAbs h,unitAbs h,one_mul]
    linarith [abs_sub (Q s i) (-1/3),show |(-1:ℝ)/3|=1/3 by norm_num]
  apply contract hb
  intro d hd ih
  apply assemble (a:=-1/3) (b:=-1) (c:=-(-1/3)) (u:=d) (v:=0) (w:=d)
    (by positivity) hb (by norm_num) (by linarith)
  · simpa only [Q,h.first,h.second,Nat.add_zero] using ih.stride 0
  · have e (i : ℕ) : Q s (3*i+1) = -1 := by
      unfold Q
      rw [h.second,h.third,mul_neg,← sq,h.sqr]
    simp only [e]
    exact constantMean _
  · have e (i : ℕ) : Q s (3*i+2) = -Q s (2*i+1) := by
      unfold Q
      rw [h.third,show 3*i+2+1=3*(i+1) by omega,h.first,
          show 2*(i+1)=2*i+1+1 by omega,neg_mul]
    simp only [e]
    exact (ih.stride 1).neg

theorem lag (h : Model s) : Exact (Y s) 0 := by
  have hb (i : ℕ) : |Y s i-0| ≤ 2 := by
    rw [sub_zero,Y,abs_mul,unitAbs h,unitAbs h];norm_num
  apply contract hb
  intro d hd ih
  have q := adj h (d/2) (by positivity)
  apply assemble (a:=-(-1/3)) (b:=-1/3) (c:=-0) (u:=d/2) (v:=d/2) (w:=d)
    (by positivity) hb (by norm_num) (by linarith)
  · simpa only [Y,Q,h.first,h.third,mul_neg,Nat.add_zero] using (q.stride 0).neg
  · have e (i : ℕ) : Y s (3*i+1) = Q s (2*i+1) := by
      unfold Y Q
      rw [h.second,show 3*i+1+2=3*(i+1) by omega,h.first,show 2*(i+1)=2*i+1+1 by omega]
    simp only [e]
    exact q.stride 1
  · have e (i : ℕ) : Y s (3*i+2) = -Y s (2*i+1) := by
      unfold Y
      rw [h.third,show 3*i+2+2=3*(i+1)+1 by omega,h.second,
        show 2*(i+1)+1=2*i+1+2 by omega,neg_mul]
    simp only [e]
    exact (ih.stride 1).neg

theorem thirdMean (h : Model s) : Exact (T s) 0 := by
  have hb (i : ℕ) : |T s i-0| ≤ 2 := by
    rw [sub_zero,T,abs_mul,abs_mul,unitAbs h,unitAbs h,unitAbs h];norm_num
  apply contract hb
  intro d hd ih
  have q := h.mean (d/2) (by positivity)
  apply assemble (a:=-0) (b:=-0) (c:=-0) (u:=d/2) (v:=d/2) (w:=d)
    (by positivity) hb (by norm_num) (by linarith)
  · have e (i : ℕ) : T s (3*i) = -s (2*i+0) := by
      rw [T,h.first,h.second,h.third,mul_assoc,mul_neg,← sq,h.sqr]
      ring
    simp only [e]; exact (q.stride 0).neg
  · have e (i : ℕ) : T s (3*i+1) = -s (2*i+2) := by
      rw [T,h.second,h.third,show 3*i+1+2=3*(i+1) by omega,h.first,
        show 2*(i+1)=2*i+2 by omega,mul_neg,← sq,h.sqr]
      ring
    simp only [e]; exact (q.stride 2).neg
  · have e (i : ℕ) : T s (3*i+2) = -T s (2*i+1) := by
      unfold T
      rw [h.third,show 3*i+2+1=3*(i+1) by omega,show 3*i+2+2=3*(i+1)+1 by omega,
        h.first,h.second,show 2*(i+1)=2*i+1+1 by omega,neg_mul,neg_mul]
    simp only [e]; exact (ih.stride 1).neg
end Averages
