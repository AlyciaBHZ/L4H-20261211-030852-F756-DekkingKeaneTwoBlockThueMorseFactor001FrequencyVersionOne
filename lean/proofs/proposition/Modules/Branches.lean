import Averages
import MirrorBase
import Mathlib.Tactic.FinCases

namespace Averages
open Finset
variable {f : V} {l d : ℝ}
theorem AP.neg (h : AP f l d) : AP (fun i => -f i) (-l) d :=
  fun p hp hc r => (h p hp hc r).neg

theorem AP.stride (h : AP f l d) (s : ℕ) : AP (fun i => f (2*i+s)) l d := by
  intro p hp hc r
  simpa only [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc] using
    h (2*p) (by omega) (Nat.Coprime.mul_left (by decide) hc) (2*r+s)

theorem AP.translate (h : AP f l d) (s : ℕ) : AP (fun i => f (i+s)) l d := by
  intro p hp hc r
  simpa only [Nat.add_assoc] using h p hp hc (r+s)

theorem constantMean (l : ℝ) : AP (fun _ => l) l 0 :=
  fun _ _ _ _ => simple fun _ => by simp

theorem assemble {a b c u v w : ℝ}
    (hd : 0 ≤ d) (h : ∀ i, |f i-l| ≤ 2) (hl : a+b+c=3*l) (he : u+v+w≤3*d)
    (h0 : AP (fun i => f (3*i)) a u) (h1 : AP (fun i => f (3*i+1)) b v)
    (h2 : AP (fun i => f (3*i+2)) c w) : AP f l d := by
  intro p hp hc r
  let L : Fin 3 → ℝ := ![a,b,c]
  let D : Fin 3 → ℝ := ![u,v,w]
  let e := Equiv.ofBijective _ (Mirror.onto (by decide : 0 < 3) hc.symm r)
  have br (j : Fin 3) : AP (fun i => f (3*i+j.val)) (L j) (D j) := by
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have res (j : Fin 3) :
      Near (fun i => f (p*(3*i+j.val)+r)) (L (e j)) (D (e j)) := by
    have eq (i : ℕ) : p*(3*i+j.val)+r=3*(p*i+(p*j.val+r)/3)+(e j).val := by
      change _ = 3*(p*i+(p*j.val+r)/3)+(p*j.val+r)%3
      rw [Nat.mul_add 3, Nat.add_assoc, Nat.div_add_mod]
      ring
    simp only [eq]
    exact br (e j) p hp hc _
  have perm (z : Fin 3 → ℝ) : z (e 0)+z (e 1)+z (e 2)=z 0+z 1+z 2 := by
    simpa [Fin.sum_univ_three] using Equiv.sum_comp e z
  apply tripleNear hd (fun i => h _) _ _ (res 0) (res 1) (res 2)
  · rw [perm];exact hl
  · rw [perm];exact he

theorem whole (h : AP f l d) (hd : 0 ≤ d) (hb : ∀ i, |f i-l| ≤ 2) :
    Near f l d := by
  obtain ⟨A,hA⟩ := h 2 (by decide) (by decide) 0
  obtain ⟨B,hB⟩ := h 2 (by decide) (by decide) 1
  apply extend (by decide : 0 < 2) hd hb (A+B)
  intro n
  have pair (n : ℕ) : total f (2*n) =
      total (fun i => f (2*i+0)) n + total (fun i => f (2*i+1)) n := by
    unfold total
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih]
      simp only [sum_range_succ,Nat.add_zero]
      ring
  rw [pair,Nat.cast_mul,Nat.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (hA n),abs_le.mp (hB n)]
end Averages
