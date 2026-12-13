import CarmichaelCoverDefinitions

private theorem check_12289 :
    ∀ i : Fin 128, (12289 + i.val = 6) ∨
      ¬ sexticValue (12289 + i.val) ∣ sexticCover (12289 + i.val) := by
  decide +kernel

private theorem check_12417 :
    ∀ i : Fin 128, (12417 + i.val = 6) ∨
      ¬ sexticValue (12417 + i.val) ∣ sexticCover (12417 + i.val) := by
  decide +kernel

private theorem check_12545 :
    ∀ i : Fin 128, (12545 + i.val = 6) ∨
      ¬ sexticValue (12545 + i.val) ∣ sexticCover (12545 + i.val) := by
  decide +kernel

private theorem check_12673 :
    ∀ i : Fin 128, (12673 + i.val = 6) ∨
      ¬ sexticValue (12673 + i.val) ∣ sexticCover (12673 + i.val) := by
  decide +kernel

private theorem check_12801 :
    ∀ i : Fin 128, (12801 + i.val = 6) ∨
      ¬ sexticValue (12801 + i.val) ∣ sexticCover (12801 + i.val) := by
  decide +kernel

private theorem check_12929 :
    ∀ i : Fin 128, (12929 + i.val = 6) ∨
      ¬ sexticValue (12929 + i.val) ∣ sexticCover (12929 + i.val) := by
  decide +kernel

private theorem check_13057 :
    ∀ i : Fin 128, (13057 + i.val = 6) ∨
      ¬ sexticValue (13057 + i.val) ∣ sexticCover (13057 + i.val) := by
  decide +kernel

private theorem check_13185 :
    ∀ i : Fin 128, (13185 + i.val = 6) ∨
      ¬ sexticValue (13185 + i.val) ∣ sexticCover (13185 + i.val) := by
  decide +kernel

private theorem check_13313 :
    ∀ i : Fin 128, (13313 + i.val = 6) ∨
      ¬ sexticValue (13313 + i.val) ∣ sexticCover (13313 + i.val) := by
  decide +kernel

private theorem check_13441 :
    ∀ i : Fin 128, (13441 + i.val = 6) ∨
      ¬ sexticValue (13441 + i.val) ∣ sexticCover (13441 + i.val) := by
  decide +kernel

private theorem check_13569 :
    ∀ i : Fin 128, (13569 + i.val = 6) ∨
      ¬ sexticValue (13569 + i.val) ∣ sexticCover (13569 + i.val) := by
  decide +kernel

private theorem check_13697 :
    ∀ i : Fin 128, (13697 + i.val = 6) ∨
      ¬ sexticValue (13697 + i.val) ∣ sexticCover (13697 + i.val) := by
  decide +kernel

private theorem check_13825 :
    ∀ i : Fin 128, (13825 + i.val = 6) ∨
      ¬ sexticValue (13825 + i.val) ∣ sexticCover (13825 + i.val) := by
  decide +kernel

private theorem check_13953 :
    ∀ i : Fin 128, (13953 + i.val = 6) ∨
      ¬ sexticValue (13953 + i.val) ∣ sexticCover (13953 + i.val) := by
  decide +kernel

private theorem check_14081 :
    ∀ i : Fin 128, (14081 + i.val = 6) ∨
      ¬ sexticValue (14081 + i.val) ∣ sexticCover (14081 + i.val) := by
  decide +kernel

private theorem check_14209 :
    ∀ i : Fin 128, (14209 + i.val = 6) ∨
      ¬ sexticValue (14209 + i.val) ∣ sexticCover (14209 + i.val) := by
  decide +kernel

theorem sextic_cover_part_12289 {n : ℕ} (lo : 12289 ≤ n) (hi : n < 14337)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 13313
  · by_cases hcut : n < 12801
    · by_cases hcut : n < 12545
      · by_cases hcut : n < 12417
        · have h := check_12289 ⟨n - 12289, by omega⟩
          have heq : 12289 + (n - 12289) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_12417 ⟨n - 12417, by omega⟩
          have heq : 12417 + (n - 12417) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 12673
        · have h := check_12545 ⟨n - 12545, by omega⟩
          have heq : 12545 + (n - 12545) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_12673 ⟨n - 12673, by omega⟩
          have heq : 12673 + (n - 12673) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 13057
      · by_cases hcut : n < 12929
        · have h := check_12801 ⟨n - 12801, by omega⟩
          have heq : 12801 + (n - 12801) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_12929 ⟨n - 12929, by omega⟩
          have heq : 12929 + (n - 12929) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 13185
        · have h := check_13057 ⟨n - 13057, by omega⟩
          have heq : 13057 + (n - 13057) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_13185 ⟨n - 13185, by omega⟩
          have heq : 13185 + (n - 13185) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 13825
    · by_cases hcut : n < 13569
      · by_cases hcut : n < 13441
        · have h := check_13313 ⟨n - 13313, by omega⟩
          have heq : 13313 + (n - 13313) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_13441 ⟨n - 13441, by omega⟩
          have heq : 13441 + (n - 13441) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 13697
        · have h := check_13569 ⟨n - 13569, by omega⟩
          have heq : 13569 + (n - 13569) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_13697 ⟨n - 13697, by omega⟩
          have heq : 13697 + (n - 13697) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 14081
      · by_cases hcut : n < 13953
        · have h := check_13825 ⟨n - 13825, by omega⟩
          have heq : 13825 + (n - 13825) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_13953 ⟨n - 13953, by omega⟩
          have heq : 13953 + (n - 13953) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 14209
        · have h := check_14081 ⟨n - 14081, by omega⟩
          have heq : 14081 + (n - 14081) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_14209 ⟨n - 14209, by omega⟩
          have heq : 14209 + (n - 14209) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
