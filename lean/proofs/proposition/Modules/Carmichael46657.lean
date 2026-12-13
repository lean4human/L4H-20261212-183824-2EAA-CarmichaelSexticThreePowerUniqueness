import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.Tactic.NormNum.Prime

theorem carmichael46657 : Nat.IsCarmichael 46657 := by
  have h13 : Nat.Prime 13 := by norm_num
  have h37 : Nat.Prime 37 := by norm_num
  have h97 : Nat.Prime 97 := by norm_num
  have hprod : (46657 : ℕ) = 13 * 37 * 97 := by decide
  apply Nat.isCarmichael_iff_korselt.mpr
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro h
    have hclass := (Nat.dvd_prime h).mp (show 13 ∣ 46657 by decide)
    omega
  · rw [hprod, Nat.squarefree_mul (show (13 * 37 : ℕ).Coprime 97 by decide),
      Nat.squarefree_mul (show (13 : ℕ).Coprime 37 by decide)]
    exact ⟨⟨h13.squarefree, h37.squarefree⟩, h97.squarefree⟩
  · intro q hq hdiv
    rw [hprod] at hdiv
    rcases hq.dvd_or_dvd hdiv with hdiv | hdiv
    · rcases hq.dvd_or_dvd hdiv with hdiv | hdiv
      · rw [(Nat.prime_dvd_prime_iff_eq hq h13).mp hdiv]
        decide
      · rw [(Nat.prime_dvd_prime_iff_eq hq h37).mp hdiv]
        decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq h97).mp hdiv]
      decide

theorem carmichael_at_six : Nat.IsCarmichael (2^6 * 3^6 + 1) := carmichael46657
