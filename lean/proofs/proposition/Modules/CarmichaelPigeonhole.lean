import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

private def signedProduct (a b : ℕ) : ℤ := 2^a * (-729)^b

private theorem signedProduct_natAbs (a b : ℕ) :
    (signedProduct a b).natAbs = 2^a * 729^b := by
  simp [signedProduct, Int.natAbs_mul, Int.natAbs_pow]

private theorem signedProduct_injective : Function.Injective
    (fun p : ℕ × ℕ => signedProduct p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hh : (2 : ℕ)^a * 729^b = 2^c * 729^d := by
    simpa only [signedProduct_natAbs] using congrArg Int.natAbs h
  have h₃ : Nat.Prime 3 := by norm_num
  rw [show (729 : ℕ) = 3^6 by decide, ← pow_mul, ← pow_mul] at hh
  have hf := congrArg Nat.factorization hh
  simp only [Nat.factorization_mul (by positivity : (2 : ℕ)^a ≠ 0)
      (by positivity : (3 : ℕ)^(6*b) ≠ 0),
    Nat.factorization_mul (by positivity : (2 : ℕ)^c ≠ 0)
      (by positivity : (3 : ℕ)^(6*d) ≠ 0),
    Nat.prime_two.factorization_pow, h₃.factorization_pow] at hf
  have h₂ := congrArg (fun f : ℕ →₀ ℕ => f 2) hf
  have h₃' := congrArg (fun f : ℕ →₀ ℕ => f 3) hf
  simp at h₂ h₃'
  exact Prod.ext h₂ h₃'

private theorem pow_eq_of_modEq {R : Type*} [Monoid R] {x : R} {u s t : ℕ}
    (hx : x^u = 1) (h : s ≡ t [MOD u]) : x^s = x^t := by
  have hp (k : ℕ) : x^k = x^(k%u) := by
    conv_lhs => rw [← Nat.mod_add_div k u]
    rw [pow_add, pow_mul, hx, one_pow, mul_one]
  rw [hp s, hp t, show s%u=t%u from h]

private theorem congruent_products (M u n : ℕ) {a b c d : ℕ}
    (hpow : (2 : ZMod M)^u = 1)
    (hN : (2 : ZMod M)^n * (-729) = 1)
    (hres : (a : ZMod u) - n * b = (c : ZMod u) - n * d) :
    (signedProduct a b : ZMod M) = (signedProduct c d : ZMod M) := by
  have hcross : (a + n*d : ℕ) ≡ (c + n*b : ℕ) [MOD u] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact sub_eq_sub_iff_add_eq_add.mp hres
  have heq := pow_eq_of_modEq hpow hcross
  have hp (k : ℕ) :
      ((2 : ZMod M)^n)^k * (-729)^k = 1 := by rw [← mul_pow, hN, one_pow]
  have hbridge (e f g : ℕ) :
      (2 : ZMod M)^e * (-729)^f = 2^(e+n*g) * (-729)^(f+g) := by
    calc
      _ = (2 : ZMod M)^e * (-729)^f * ((2^n)^g * (-729)^g) := by rw [hp, mul_one]
      _ = _ := by simp only [pow_add, pow_mul]; ring
  simp only [signedProduct, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_neg]
  exact (hbridge a b d).trans ((congrArg (fun z => z * (-729)^(b+d)) heq).trans
    (by simpa only [Nat.add_comm b d] using (hbridge c d b).symm))

theorem carmichael_gcd_box_size (n M u : ℕ) (huPos : 0 < u) (hu : u ≤ 10*n)
    (hN : M ∣ 729*2^n+1) (hu' : M ∣ 2^u-1) :
    M ≤ 2^(20*n.sqrt+11) := by
  let B := n.sqrt
  let A := 10*(B+1)
  let C := (2 : ℕ)^A * 729^B
  have hcount : u < (A+1)*(B+1) := by
    have hs := Nat.lt_succ_sqrt' n
    dsimp [A, B]
    nlinarith
  have hbound {a b : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
      (signedProduct a b).natAbs ≤ C := by
    rw [signedProduct_natAbs]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
      (Nat.pow_le_pow_right (by decide) hb)
  have hC : 2*C ≤ 2^(20*B+11) := by
    have hbase : 729^B ≤ (2^10 : ℕ)^B := Nat.pow_le_pow_left (by decide) B
    have he : A + 10*B + 1 = 20*B+11 := by dsimp [A]; omega
    calc
      2*C ≤ 2 * (2^A * (2^10 : ℕ)^B) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbase)
      _ = 2^(20*B+11) := by rw [← pow_mul, ← pow_add, ← pow_succ', he]
  have hp : (2 : ZMod M)^u = 1 := by
    have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hu'
    rw [Nat.cast_sub (Nat.one_le_pow u 2 (by decide) : 1 ≤ 2^u), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  have hprod : (2 : ZMod M)^n * (-729) = 1 := by
    have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hN
    push_cast at hcast
    linear_combination - hcast
  by_contra hm
  have hMC : 2*C < M := lt_of_le_of_lt hC (Nat.lt_of_not_ge hm)
  let f (p : Fin (A+1) × Fin (B+1)) : ZMod u := (p.1.val : ZMod u) - n * p.2.val
  let : NeZero u := ⟨Nat.ne_of_gt huPos⟩
  have hf : ¬ Function.Injective f := Fintype.not_injective_of_card_lt f (by simpa using hcount)
  apply hf
  intro p q heq
  have hmod := congruent_products M u n hp hprod heq
  have hdvd := ((ZMod.intCast_eq_intCast_iff _ _ _).mp hmod).dvd
  change (M : ℤ) ∣ signedProduct q.1 q.2 - signedProduct p.1 p.2 at hdvd
  have hdiff : (signedProduct q.1 q.2 - signedProduct p.1 p.2).natAbs < M :=
    lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans
      (Nat.add_le_add (hbound (by omega) (by omega)) (hbound (by omega) (by omega)))) (by omega)
  have hdvdNat := Int.natAbs_dvd_natAbs.mpr hdvd
  have hz : signedProduct q.1 q.2 - signedProduct p.1 p.2 = 0 := by
    by_contra hne
    have hpos : 0 < (signedProduct q.1 q.2 - signedProduct p.1 p.2).natAbs := by omega
    exact (not_le_of_gt hdiff) (Nat.le_of_dvd hpos (by simpa using hdvdNat))
  have he := signedProduct_injective (a₁ := (q.1.val,q.2.val)) (a₂ := (p.1.val,p.2.val))
    (sub_eq_zero.mp hz)
  exact Prod.ext (Fin.ext (congrArg Prod.fst he).symm) (Fin.ext (congrArg Prod.snd he).symm)
