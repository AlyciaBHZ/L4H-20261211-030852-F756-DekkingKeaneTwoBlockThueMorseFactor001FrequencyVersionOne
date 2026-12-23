import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Dekking and Keane, arXiv:2202.13548v1, factor frequencies.
The coefficient energy idea comes from trureturing's
D5.S1.Words.TwoBlockSubstitution.ThueMorseFrequency (Conjecture 4).
Here the initial weights can isolate any dyadic residue. -/
namespace Mirror
open Finset
abbrev Vec := ℕ → ℤ
def Per (p : ℕ) (v : Vec) := ∀ i, v (i+p) = v i

theorem reduce {p : ℕ} {v : Vec} (hv : Per p v) (i : ℕ) : v (i%p) = v i := by
  have h (k j : ℕ) : v (j+p*k) = v j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,hv,ih]
  exact (h (i/p) (i%p)).symm.trans (congrArg v (Nat.mod_add_div i p))

def aff {p : ℕ} (hp : 0 < p) (a b : ℕ) (i : Fin p) : Fin p :=
  ⟨(a*i.val+b)%p,Nat.mod_lt _ hp⟩

theorem onto {p a : ℕ} (hp : 0 < p) (ha : p.Coprime a) (b : ℕ) :
    Function.Bijective (aff hp a b) := by
  apply Finite.injective_iff_bijective.mp
  intro i j e
  have u : a*i.val+b ≡ a*j.val+b [MOD p] := congrArg Fin.val e
  have h : i.val%p=j.val%p :=
    Nat.ModEq.cancel_left_of_coprime ha (u.add_right_cancel' b)
  rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at h
  exact Fin.ext h

theorem cycle {p : ℕ} (hp : 0 < p) (hc : p.Coprime 3)
    (v : Vec) (hv : Per p v) (b : ℕ) :
    ∑ i ∈ range p, v (3*i+b) = ∑ i ∈ range p, v i := by
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  let e := Equiv.ofBijective _ (onto hp hc b)
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i => v i.val))
  apply sum_congr rfl
  intro i _
  exact (reduce hv (3*i.val+b)).symm

theorem pairs (v : Vec) (n : ℕ) :
    ∑ i ∈ range (2*n), v i = ∑ i ∈ range n, (v (2*i)+v (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]

theorem triples (v : Vec) (n : ℕ) :
    ∑ i ∈ range (3*n), v i = ∑ i ∈ range n, (v (3*i)+v (3*i+1)+v (3*i+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

def pull (v : Vec) (i : ℕ) : ℤ :=
  if i%2=0 then v (3*(i/2)) else v (3*(i/2)+1)-v (3*(i/2)+2)

theorem even (v : Vec) (j : ℕ) : pull v (2*j) = v (3*j) := by simp [pull]
theorem odd (v : Vec) (j : ℕ) : pull v (2*j+1) = v (3*j+1)-v (3*j+2) := by
  unfold pull
  rw [ite_eq_right (by omega),show (2*j+1)/2=j by omega]

theorem perPull {p : ℕ} {v : Vec} (hv : Per p v) : Per (2*p) (pull v) := by
  have h (i : ℕ) : v (i+3*p) = v i := by
    rw [show i+3*p=i+p+p+p by omega,hv,hv,hv]
  intro i
  unfold pull
  rw [show (i+2*p)%2=i%2 by omega,show (i+2*p)/2=i/2+p by omega,Nat.mul_add,h,
    show 3*(i/2)+3*p+1=3*(i/2)+1+3*p by omega,h,
    show 3*(i/2)+3*p+2=3*(i/2)+2+3*p by omega,h]
end Mirror
