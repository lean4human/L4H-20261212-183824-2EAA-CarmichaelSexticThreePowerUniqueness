import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime

open scoped BigOperators

theorem carmichael_dvd_of_prime_cover {n cover : ℕ} (hn : n.IsCarmichael)
    (hc : ∀ q, q.Prime → q ∣ n → q ∣ cover) : n ∣ cover := by
  by_cases hzero : cover = 0
  · simp [hzero]
  have hsubset : n.primeFactors ⊆ cover.primeFactors := by
    intro q hq
    obtain ⟨hqPrime, hqDvd, _⟩ := Nat.mem_primeFactors.mp hq
    exact hqPrime.mem_primeFactors (hc q hqPrime hqDvd) hzero
  rw [← Nat.prod_primeFactors_of_squarefree hn.squarefree]
  exact (Nat.prod_primeFactors_dvd_iff hzero).mpr hsubset

theorem carmichael_sextic_gcd_cover (n fermat dependent : ℕ) (orders : Finset ℕ)
    (hn : (729 * 2^n + 1).IsCarmichael)
    (hc : ∀ q, q.Prime → q ∣ 729 * 2^n + 1 →
      q ∣ fermat ∨ q ∣ dependent ∨ ∃ u ∈ orders, q ∣ 2^u - 1) :
    729 * 2^n + 1 ∣ fermat * dependent *
      ∏ u ∈ orders, Nat.gcd (729 * 2^n + 1) (2^u - 1) := by
  apply carmichael_dvd_of_prime_cover hn
  intro q hq hqDvd
  rcases hc q hq hqDvd with h | h | ⟨u, hu, h⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  · exact dvd_mul_of_dvd_right
      ((Nat.dvd_gcd hqDvd h).trans (Finset.dvd_prod_of_mem (fun v : ℕ => Nat.gcd (729 * 2^n + 1) (2^v - 1)) hu)) _

theorem carmichael_sextic_prime_form {n q : ℕ}
    (hn : (729 * 2^n + 1).IsCarmichael) (hq : q.Prime) (hd : q ∣ 729 * 2^n + 1) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ b ≤ 6 ∧ q = 2^a * 3^b + 1 := by
  have hdiv := hn.prime_sub_one_dvd hq hd
  simp only [Nat.add_sub_cancel] at hdiv
  rw [show (729 : ℕ) = 3^6 by decide, mul_comm] at hdiv
  obtain ⟨u, v, hu, hv, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 3 by norm_num)).mp hv
  have hqEq : q = 2^a * 3^b + 1 := by
    rw [← heq, Nat.sub_add_cancel hq.one_le]
  have hqOdd : Odd q := Odd.of_dvd_nat hn.odd hd
  have haPos : 1 ≤ a := by
    by_contra h
    have ha0 : a = 0 := by omega
    have hpow : Odd (3^b : ℕ) := (show Odd (3 : ℕ) by decide).pow
    obtain ⟨k, hk⟩ := hpow
    obtain ⟨l, hl⟩ := hqOdd
    rw [ha0, pow_zero, one_mul] at hqEq
    omega
  exact ⟨a, b, haPos, ha, hb, hqEq⟩
