import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

private theorem pow_sub_eq_one_of_pow_eq {K : Type*} [CommGroupWithZero K]
    {x : K} (hx : x ≠ 0) {l r : ℕ} (hle : r ≤ l) (h : x^l = x^r) :
    x^(l-r) = 1 := by
  have heq : x^(l-r) * x^r = 1 * x^r := by
    rw [← pow_add, Nat.sub_add_cancel hle, one_mul, h]
  exact mul_right_cancel₀ (pow_ne_zero _ hx) heq

private theorem short_order_from_relations {K : Type*} [Field K]
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (n a b : ℕ)
    (ha : a ≤ n) (hb1 : 1 ≤ b) (hb6 : b ≤ 6) (hi : 6*a ≠ n*b)
    (hN : x^n * y^6 = -1) (hq : x^a * y^b = -1) :
    ∃ u : ℕ, 0 < u ∧ u ≤ 10*n ∧ x^u = 1 := by
  by_cases hb : b = 6
  · subst b
    have ha' : a < n := by omega
    refine ⟨n-a, by omega, by omega, pow_sub_eq_one_of_pow_eq hx ha ?_⟩
    exact mul_right_cancel₀ (pow_ne_zero 6 hy) (hN.trans hq.symm)
  have hN' : x^(2*b*n) * y^(12*b) = 1 := by
    have hp := congrArg (fun z : K => z^(2*b)) hN
    simpa only [mul_pow, ← pow_mul, show 2*b*n = n*(2*b) by ring,
      show 12*b = 6*(2*b) by ring, pow_mul (-1 : K) 2 b, neg_one_sq, one_pow] using hp
  have hq' : x^(12*a) * y^(12*b) = 1 := by
    have hp := congrArg (fun z : K => z^12) hq
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm a 12, Nat.mul_comm b 12,
      show (-1 : K)^12 = 1 by norm_num] using hp
  have hpow : x^(12*a) = x^(2*b*n) :=
    mul_right_cancel₀ (pow_ne_zero _ hy) (hq'.trans hN'.symm)
  have hb5 : b ≤ 5 := by omega
  have hbLow : n ≤ b*n := by
    simpa using Nat.mul_le_mul_right n hb1
  have hbHigh : b*n ≤ 5*n := Nat.mul_le_mul_right n hb5
  have ht : 2*b*n = 2*(b*n) := by ring
  have hi' : 12*a ≠ 2*b*n := by
    have h : 2*b*n = 2*(n*b) := by ring
    rw [h]
    omega
  by_cases hle : 2*b*n ≤ 12*a
  · exact ⟨12*a - 2*b*n, by omega, by omega, pow_sub_eq_one_of_pow_eq hx hle hpow⟩
  · have hle' : 12*a ≤ 2*b*n := by omega
    exact ⟨2*b*n - 12*a, by omega, by omega, pow_sub_eq_one_of_pow_eq hx hle' hpow.symm⟩

theorem carmichael_short_order_mod_prime {q n a b : ℕ} [Fact q.Prime]
    (h2 : (2 : ZMod q) ≠ 0) (h3 : (3 : ZMod q) ≠ 0)
    (ha : a ≤ n) (hb1 : 1 ≤ b) (hb6 : b ≤ 6) (hi : 6*a ≠ n*b)
    (hN : q ∣ 729 * 2^n + 1) (hq : q = 2^a * 3^b + 1) :
    0 < orderOf (2 : ZMod q) ∧ orderOf (2 : ZMod q) ≤ 10*n ∧
      orderOf (2 : ZMod q) ∣ q-1 := by
  have hN' : (2 : ZMod q)^n * 3^6 = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hN
    push_cast at hz
    rw [eq_neg_iff_add_eq_zero]
    simpa only [show (729 : ZMod q) = 3^6 by norm_num, mul_comm (3^6 : ZMod q)] using hz
  have hq' : (2 : ZMod q)^a * 3^b = -1 := by
    have hz : ((2^a * 3^b + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hq ▸ dvd_rfl)
    push_cast at hz
    rwa [eq_neg_iff_add_eq_zero]
  obtain ⟨u, hu, hub, hpow⟩ := short_order_from_relations h2 h3 n a b ha hb1 hb6 hi hN' hq'
  exact ⟨orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨u, hu, hpow⟩),
    (orderOf_le_of_pow_eq_one hu hpow).trans hub,
    ZMod.orderOf_dvd_card_sub_one h2⟩
