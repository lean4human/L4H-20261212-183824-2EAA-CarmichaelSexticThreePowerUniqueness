import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum

theorem carmichael_exponent_lt_of_cover_size {n : ℕ}
    (hsize : 729 * 2^n + 1 ≤ 2^(n/3 + 140 * n.sqrt + 96)) : n < 45000 := by
  have hsmall : 2^(n+9) ≤ 729 * 2^n + 1 := by
    rw [pow_add, show (2 : ℕ)^9 = 512 by decide, mul_comm (2^n) 512]
    exact (Nat.mul_le_mul_right (2^n) (show 512 ≤ 729 by decide)).trans (Nat.le_succ _)
  have hexp : n+9 ≤ n/3 + 140*n.sqrt + 96 := by
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hsmall.trans hsize)
  by_contra hlarge
  have hs : 212 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hsq := Nat.sqrt_le n
  have hmul := Nat.mul_le_mul_right n.sqrt hs
  omega
