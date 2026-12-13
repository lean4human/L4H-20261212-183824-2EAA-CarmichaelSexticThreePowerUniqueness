import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

def dependent729 (n : ℕ) : ℕ :=
  if n % 3 = 0 then 9 * 2^(n/3) + 1 else 1

private theorem difference_of_parity_excludes_common_divisor {q x j m : ℕ}
    (hq2 : (2 : ZMod q) ≠ 0) (hpar : (j%2) ≠ (m%2))
    (hj : q ∣ x^j+1) (hm : q ∣ x^m+1) : False := by
  have hj' : (x : ZMod q)^j = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).2 hj
    push_cast at h
    rwa [eq_neg_iff_add_eq_zero]
  have hm' : (x : ZMod q)^m = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).2 hm
    push_cast at h
    rwa [eq_neg_iff_add_eq_zero]
  have hx : (-1 : ZMod q)^m = (-1)^j := by
    calc
      (-1 : ZMod q)^m = ((x : ZMod q)^j)^m := by rw [hj']
      _ = ((x : ZMod q)^m)^j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = (-1)^j := by rw [hm']
  have hn : (-1 : ZMod q) ≠ 1 := by
    intro H
    apply hq2
    linear_combination -H
  have hpow (k : ℕ) : (-1 : ZMod q)^k = (-1)^(k%2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2]
    simp [pow_add, pow_mul]
  rw [hpow m, hpow j] at hx
  have j2 : j % 2 < 2 := Nat.mod_lt _ (by decide)
  have m2 : m % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcases : j%2=0 ∧ m%2=1 ∨ j%2=1 ∧ m%2=0 := by omega
  rcases hcases with h | h
  · rw [h.1,h.2,pow_zero,pow_one] at hx
    exact hn hx
  · rw [h.1,h.2,pow_zero,pow_one] at hx
    exact hn hx.symm

theorem carmichael_dependent_factor {n a b q : ℕ}
    (hN : (729*2^n+1).IsCarmichael) (hd : q ∣ 729*2^n+1)
    (hq : q.Prime) (hb1 : 1 ≤ b) (hb6 : b ≤ 6)
    (h2 : (2 : ZMod q) ≠ 0) (hqEq : q = 2^a*3^b+1)
    (hdep : 6*a = n*b) : q ∣ dependent729 n := by
  interval_cases b
  · have hn : n = 6*a := by omega
    have hj : q ∣ (2^a*3 : ℕ)^1+1 := by rw [pow_one, ← pow_one 3, ← hqEq]
    have hm : q ∣ (2^a*3 : ℕ)^6+1 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm a 6, ← hn, mul_comm (2^n)]
      exact hd
    exact (difference_of_parity_excludes_common_divisor h2 (by decide) hj hm).elim
  · have hn : n = 3*a := by omega
    have hmod : n%3=0 := by omega
    have hdiv : n/3=a := by omega
    rw [dependent729, ite_eq_left hmod, hdiv, mul_comm 9,
      ← show (3 : ℕ)^2=9 by decide, ← hqEq]
  · have hn : n = 2*a := by omega
    have hj : q ∣ (2^a*27 : ℕ)^1+1 := by rw [pow_one, ← show (3 : ℕ)^3=27 by decide, ← hqEq]
    have hm : q ∣ (2^a*27 : ℕ)^2+1 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm a 2, ← hn, mul_comm (2^n)]
      exact hd
    exact (difference_of_parity_excludes_common_divisor h2 (by decide) hj hm).elim
  · let t := n/3
    have hn : n=3*t := by dsimp [t]; omega
    have ha : a=2*t := by dsimp [t]; omega
    have hj : q ∣ (2^t*9 : ℕ)^2+1 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm t 2, ← ha,
        show (9 : ℕ)^2=3^4 by decide, ← hqEq]
    have hm : q ∣ (2^t*9 : ℕ)^3+1 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm t 3, ← hn, mul_comm (2^n)]
      exact hd
    exact (difference_of_parity_excludes_common_divisor h2 (by decide) hj hm).elim
  · let t := n/6
    have hn : n=6*t := by dsimp [t]; omega
    have ha : a=5*t := by dsimp [t]; omega
    have hj : q ∣ (2^t*3 : ℕ)^5+1 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm t 5, ← ha, ← hqEq]
    have hm : q ∣ (2^t*3 : ℕ)^6+1 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm t 6, ← hn, mul_comm (2^n)]
      exact hd
    exact (difference_of_parity_excludes_common_divisor h2 (by decide) hj hm).elim
  · have ha : a=n := by omega
    apply (hN.not_prime ?_).elim
    rw [hqEq, ha, mul_comm (2^n)] at hq
    exact hq
