import MirrorBase
namespace Mirror
open Finset
def C (p : ℕ) (v : Vec) (k : ℕ) := ∑ i ∈ range p, v i*v (i+k)
variable {p : ℕ} {v : Vec}
theorem shift (hp : 0 < p) (hc : p.Coprime 3) (hv : Per p v) (k b : ℕ) :
    ∑ i ∈ range p, v (3*i+b)*v (3*i+b+k) = C p v k := by
  apply cycle hp hc (fun i => v i*v (i+k)) _ b
  intro i
  dsimp only
  rw [hv,show i+p+k=i+k+p by omega,hv]

theorem decorrelate (hp : 0 < p) (hc : p.Coprime 3) (hv : Per p v) :
    C (2*p) (pull v) 1 = 0 := by
  unfold C
  rw [pairs]
  have e (i : ℕ) :
      pull v (2*i)*pull v (2*i+1)+pull v (2*i+1)*pull v (2*i+1+1) =
      v (3*i+0)*v (3*i+0+1) - v (3*i+0)*v (3*i+0+2) +
      v (3*i+1)*v (3*i+1+2) - v (3*i+2)*v (3*i+2+1) := by
    rw [even,odd,show 2*i+1+1=2*(i+1) by omega,even,Nat.mul_succ]
    simp only [Nat.add_zero]
    ring
  simp only [e,sum_sub_distrib,sum_add_distrib]
  rw [shift hp hc hv 1 0,shift hp hc hv 2 0,shift hp hc hv 2 1,shift hp hc hv 1 2]
  ring

theorem energy (hp : 0 < p) (hc : p.Coprime 3) (hv : Per p v)
    (h : C p v 1 = 0) : C (2*p) (pull v) 0 = 3*C p v 0 := by
  unfold C
  rw [pairs]
  have e (i : ℕ) :
      pull v (2*i)*pull v (2*i+0)+pull v (2*i+1)*pull v (2*i+1+0) =
      v (3*i+0)*v (3*i+0+0) + v (3*i+1)*v (3*i+1+0) +
      v (3*i+2)*v (3*i+2+0) - 2*(v (3*i+1)*v (3*i+1+1)) := by
    simp only [Nat.add_zero,even,odd]
    ring
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [shift hp hc hv 0 0,shift hp hc hv 0 1,shift hp hc hv 0 2,shift hp hc hv 1 1,h]
  unfold C
  ring

def Fixed (x : Vec) := ∀ i, x (3*i)=x (2*i) ∧ x (3*i+1)=x (2*i+1) ∧
  x (3*i+2) = -x (2*i+1)
def S (x v : Vec) (n : ℕ) := ∑ i ∈ range n, x i * v i
def offset (x : Vec) (j : ℕ) : Vec := fun i => x (j+i)
theorem transfer {x : Vec} (hx : Fixed x) (v : Vec) (n j : ℕ) :
    S (offset x (3*j)) v (3*n) = S (offset x (2*j)) (pull v) (2*n) := by
  unfold S
  rw [triples,pairs]
  apply sum_congr rfl
  intro i _
  unfold offset
  rw [← Nat.mul_add,← Nat.mul_add,← Nat.add_assoc (3*j) (3*i) 1,
    ← Nat.add_assoc (3*j) (3*i) 2,← Nat.add_assoc (2*j) (2*i) 1,← Nat.mul_add,← Nat.mul_add]
  obtain ⟨a,b,c⟩ := hx (j+i)
  rw [a,b,c,even,odd]
  ring

theorem estimate {x : Vec} (hx : Fixed x) (hs : ∀ i, x i ^ 2 = 1) (k j : ℕ)
    (hp : 0 < p) (hc : p.Coprime 3) (hv : Per p v) (h : C p v 1 = 0) :
    S (offset x (3^k*j)) v (3^k*p) ^ 2 ≤ 6^k*p*C p v 0 := by
  induction k generalizing p v j with
  | zero =>
    have u := sum_mul_sq_le_sq_mul_sq (range p) (offset x j) v
    simpa [S,C,offset,hs,sq (v _)] using u
  | succ k ih =>
    have u := ih (2*j) (show 0 < 2*p by omega)
      (Nat.Coprime.mul_left (by decide) hc) (perPull hv) (decorrelate hp hc hv)
    rw [energy hp hc hv h] at u
    rw [show 3^(k+1)*p=3*(3^k*p) by ring,show 3^(k+1)*j=3*(3^k*j) by ring,transfer hx,
      show 2*(3^k*j)=3^k*(2*j) by ring,
      show 2*(3^k*p)=3^k*(2*p) by ring,pow_succ (6:ℤ) k]
    push_cast at u
    linarith
end Mirror
