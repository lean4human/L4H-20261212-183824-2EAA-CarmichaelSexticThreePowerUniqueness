import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.CarmichaelNumber

def sexticValue (n : ℕ) : ℕ := 729 * 2^n + 1

def sexticDependentCandidate (n : ℕ) : ℕ :=
  if n % 3 = 0 then 9 * 2^(n / 3) + 1 else 1

def sexticOrderGcd (n s : ℕ) : ℕ :=
  let v := 3^s
  if v ≤ 10*n then
    let u := v * 2^(Nat.log2 (10*n / v))
    Nat.gcd (sexticValue n) (2^u - 1)
  else 1

def sexticCover (n : ℕ) : ℕ :=
  (5 * 17 * 257) * sexticDependentCandidate n *
    ((List.range 7).map (sexticOrderGcd n)).prod

theorem sextic_cover_at_six : sexticValue 6 ∣ sexticCover 6 := by decide +kernel
