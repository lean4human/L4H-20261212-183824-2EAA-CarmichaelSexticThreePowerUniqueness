import Carmichael46657
import CarmichaelPrimeCover
import CarmichaelShortOrder
import CarmichaelDependentFactor
import CarmichaelExponentBound
import CarmichaelPigeonhole
import CarmichaelCoverCertificate
import Mathlib.Algebra.Order.BigOperators.Group.List

open scoped BigOperators

private theorem order_gcd_cover {n q : ℕ} [Fact q.Prime]
    (hd : q ∣ sexticValue n)
    (hshort : orderOf (2 : ZMod q) ≤ 10*n)
    (hfactor : orderOf (2 : ZMod q) ∣ 2^n * 3^6) :
    ∃ s ∈ Finset.range 7, q ∣ sexticOrderGcd n s := by
  obtain ⟨v,w,hv,hw,hord⟩ := exists_dvd_and_dvd_of_dvd_mul hfactor
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv
  obtain ⟨s,hs,rfl⟩ := (Nat.dvd_prime_pow (show Nat.Prime 3 by norm_num)).mp hw
  rw [hord] at hshort
  have hvpos : 0 < (3 : ℕ)^s := by positivity
  have hpowle : 2^k ≤ 10*n / 3^s := (Nat.le_div_iff_mul_le hvpos).2 hshort
  have hnonzero : 10*n / 3^s ≠ 0 := by
    have hh : 0 < (2 : ℕ)^k := by positivity
    omega
  have hlog := (Nat.le_log2 hnonzero).2 hpowle
  have hvs : 3^s ≤ 10*n :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2 : ℕ)^k)).trans hshort
  refine ⟨s, Finset.mem_range.mpr (by omega), ?_⟩
  simp only [sexticOrderGcd, hvs, ite_true]
  apply Nat.dvd_gcd hd
  let u := 3^s * 2^(Nat.log2 (10*n / 3^s))
  have hdu : orderOf (2 : ZMod q) ∣ u := by
    rw [hord, show u = 2^(Nat.log2 (10*n / 3^s)) * 3^s by simp [u,mul_comm]]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ hlog) dvd_rfl
  have hmod : (2 : ZMod q)^u = 1 := orderOf_dvd_iff_pow_eq_one.mp hdu
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, hmod, sub_self]

private theorem sextic_prime_cover {n q : ℕ} (hn : (sexticValue n).IsCarmichael)
    (hq : q.Prime) (hd : q ∣ sexticValue n) :
    q ∣ sexticDependentCandidate n ∨ ∃ s ∈ Finset.range 7, q ∣ sexticOrderGcd n s := by
  let : Fact q.Prime := ⟨hq⟩
  change (729*2^n+1).IsCarmichael at hn
  change q ∣ 729*2^n+1 at hd
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2
    rw [he] at hd
    obtain ⟨a,ha⟩ := hn.odd
    omega
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have hd3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)
    have he := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num)).mp hd3
    rw [he] at hd
    omega
  have hdiv := hn.prime_sub_one_dvd hq hd
  simp only [Nat.add_sub_cancel] at hdiv
  have hfactor : orderOf (2 : ZMod q) ∣ 2^n*3^6 :=
    (ZMod.orderOf_dvd_card_sub_one h2).trans (by simpa [mul_comm (2^n), show (3 : ℕ)^6=729 by decide] using hdiv)
  obtain ⟨a,b,hapos,ha,hb,heq⟩ := carmichael_sextic_prime_form hn hq hd
  by_cases hb0 : b=0
  · right
    have he : q=2^a+1 := by simpa [hb0] using heq
    have hc : ((2^a+1 : ℕ) : ZMod q)=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (he ▸ dvd_rfl)
    push_cast at hc
    have hp : (2 : ZMod q)^a = -1 := (eq_neg_iff_add_eq_zero).mpr hc
    have hp2 : (2 : ZMod q)^(a*2)=1 := by rw [pow_mul, hp, neg_one_sq]
    have hu : 0 < a*2 := by omega
    exact order_gcd_cover hd ((orderOf_le_of_pow_eq_one hu hp2).trans (by omega)) hfactor
  by_cases hdep : 6*a=n*b
  · exact Or.inl (carmichael_dependent_factor hn hd hq (by omega) hb h2 heq hdep)
  · right
    obtain ⟨_,hshort,_⟩ := carmichael_short_order_mod_prime h2 h3 ha (by omega) hb hdep hd heq
    exact order_gcd_cover hd hshort hfactor

private theorem prod_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ s ∈ Finset.range n, f s := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.map_append, Finset.prod_range_succ, ih]

theorem sextic_dvd_cover {n : ℕ} (hn : (sexticValue n).IsCarmichael) :
    sexticValue n ∣ sexticCover n := by
  apply carmichael_dvd_of_prime_cover hn
  intro q hq hd
  rw [sexticCover, prod_map_range]
  rcases sextic_prime_cover hn hq hd with h | ⟨s,hs,h⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  · exact dvd_mul_of_dvd_right (h.trans (Finset.dvd_prod_of_mem (sexticOrderGcd n) hs)) _

private theorem sextic_order_gcd_positive (n s : ℕ) :
    0 < sexticOrderGcd n s := by
  dsimp only [sexticOrderGcd]
  split
  · exact Nat.gcd_pos_of_pos_left _ (by simp [sexticValue])
  · norm_num

private theorem sextic_order_gcd_size (n s : ℕ) :
    sexticOrderGcd n s ≤ 2^(20*n.sqrt+11) := by
  dsimp only [sexticOrderGcd]
  split
  next h =>
    have hs : 0 < (3 : ℕ)^s := by positivity
    have hdiv0 : 10*n / 3^s ≠ 0 := by
      have h1 : 1 ≤ 10*n / 3^s :=
        (Nat.le_div_iff_mul_le hs).2 (by simpa using h)
      omega
    apply carmichael_gcd_box_size n _ (3^s * 2^(10*n / 3^s).log2)
    · positivity
    · exact (Nat.mul_le_mul_left _ (Nat.log2_self_le hdiv0)).trans (Nat.mul_div_le _ _)
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
  next _ => exact Nat.one_le_pow _ _ (by decide)

theorem sextic_cover_size (n : ℕ) : sexticCover n ≤ 2^(n/3+140*n.sqrt+96) := by
  have hdep : sexticDependentCandidate n ≤ 2^(n/3+4) := by
    unfold sexticDependentCandidate
    split
    · rw [pow_add, show (2 : ℕ)^4=16 by decide, mul_comm (2^(n/3)) 16]
      have hpos : 0 < (2 : ℕ)^(n/3) := by positivity
      omega
    · exact Nat.one_le_pow _ _ (by decide)
  have hprod : ((List.range 7).map (sexticOrderGcd n)).prod ≤ (2^(20*n.sqrt+11))^7 := by
    have h := List.prod_le_pow_length ((List.range 7).map (sexticOrderGcd n)) (2^(20*n.sqrt+11))
    rw [List.length_map, List.length_range] at h
    apply h
    intro x hx
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    exact sextic_order_gcd_size n s
  unfold sexticCover
  refine (Nat.mul_le_mul (Nat.mul_le_mul (show 5*17*257 ≤ 2^15 by decide) hdep) hprod).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  have he : 15+(n/3+4)+(20*n.sqrt+11)*7=n/3+140*n.sqrt+96 := by omega
  rw [he]

private theorem sextic_cover_positive (n : ℕ) : 0 < sexticCover n := by
  unfold sexticCover
  have hdep : 0 < sexticDependentCandidate n := by
    unfold sexticDependentCandidate
    split <;> omega
  have hprod : 0 < ((List.range 7).map (sexticOrderGcd n)).prod := by
    induction (List.range 7) with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (sextic_order_gcd_positive _ _) ih
  positivity

theorem carmichael_sextic_classification :
    ∀ n : ℕ, 1 ≤ n → (Nat.IsCarmichael (2^n * 3^6 + 1) ↔ n = 6) := by
  intro n hn
  constructor
  · intro h
    have hc : (sexticValue n).IsCarmichael := by
      simpa [sexticValue, mul_comm 729, show (3 : ℕ)^6=729 by decide] using h
    have hdiv := sextic_dvd_cover hc
    have hsize := (Nat.le_of_dvd (sextic_cover_positive n) hdiv).trans (sextic_cover_size n)
    exact sextic_exponent_of_cover hn (carmichael_exponent_lt_of_cover_size hsize) hdiv
  · intro h
    subst n
    exact carmichael_at_six
