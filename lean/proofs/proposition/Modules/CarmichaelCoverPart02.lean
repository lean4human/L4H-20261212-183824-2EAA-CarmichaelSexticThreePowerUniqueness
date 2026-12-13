import CarmichaelCoverDefinitions

private theorem check_2049 :
    ∀ i : Fin 128, (2049 + i.val = 6) ∨
      ¬ sexticValue (2049 + i.val) ∣ sexticCover (2049 + i.val) := by
  decide +kernel

private theorem check_2177 :
    ∀ i : Fin 128, (2177 + i.val = 6) ∨
      ¬ sexticValue (2177 + i.val) ∣ sexticCover (2177 + i.val) := by
  decide +kernel

private theorem check_2305 :
    ∀ i : Fin 128, (2305 + i.val = 6) ∨
      ¬ sexticValue (2305 + i.val) ∣ sexticCover (2305 + i.val) := by
  decide +kernel

private theorem check_2433 :
    ∀ i : Fin 128, (2433 + i.val = 6) ∨
      ¬ sexticValue (2433 + i.val) ∣ sexticCover (2433 + i.val) := by
  decide +kernel

private theorem check_2561 :
    ∀ i : Fin 128, (2561 + i.val = 6) ∨
      ¬ sexticValue (2561 + i.val) ∣ sexticCover (2561 + i.val) := by
  decide +kernel

private theorem check_2689 :
    ∀ i : Fin 128, (2689 + i.val = 6) ∨
      ¬ sexticValue (2689 + i.val) ∣ sexticCover (2689 + i.val) := by
  decide +kernel

private theorem check_2817 :
    ∀ i : Fin 128, (2817 + i.val = 6) ∨
      ¬ sexticValue (2817 + i.val) ∣ sexticCover (2817 + i.val) := by
  decide +kernel

private theorem check_2945 :
    ∀ i : Fin 128, (2945 + i.val = 6) ∨
      ¬ sexticValue (2945 + i.val) ∣ sexticCover (2945 + i.val) := by
  decide +kernel

private theorem check_3073 :
    ∀ i : Fin 128, (3073 + i.val = 6) ∨
      ¬ sexticValue (3073 + i.val) ∣ sexticCover (3073 + i.val) := by
  decide +kernel

private theorem check_3201 :
    ∀ i : Fin 128, (3201 + i.val = 6) ∨
      ¬ sexticValue (3201 + i.val) ∣ sexticCover (3201 + i.val) := by
  decide +kernel

private theorem check_3329 :
    ∀ i : Fin 128, (3329 + i.val = 6) ∨
      ¬ sexticValue (3329 + i.val) ∣ sexticCover (3329 + i.val) := by
  decide +kernel

private theorem check_3457 :
    ∀ i : Fin 128, (3457 + i.val = 6) ∨
      ¬ sexticValue (3457 + i.val) ∣ sexticCover (3457 + i.val) := by
  decide +kernel

private theorem check_3585 :
    ∀ i : Fin 128, (3585 + i.val = 6) ∨
      ¬ sexticValue (3585 + i.val) ∣ sexticCover (3585 + i.val) := by
  decide +kernel

private theorem check_3713 :
    ∀ i : Fin 128, (3713 + i.val = 6) ∨
      ¬ sexticValue (3713 + i.val) ∣ sexticCover (3713 + i.val) := by
  decide +kernel

private theorem check_3841 :
    ∀ i : Fin 128, (3841 + i.val = 6) ∨
      ¬ sexticValue (3841 + i.val) ∣ sexticCover (3841 + i.val) := by
  decide +kernel

private theorem check_3969 :
    ∀ i : Fin 128, (3969 + i.val = 6) ∨
      ¬ sexticValue (3969 + i.val) ∣ sexticCover (3969 + i.val) := by
  decide +kernel

theorem sextic_cover_part_2049 {n : ℕ} (lo : 2049 ≤ n) (hi : n < 4097)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 3073
  · by_cases hcut : n < 2561
    · by_cases hcut : n < 2305
      · by_cases hcut : n < 2177
        · have h := check_2049 ⟨n - 2049, by omega⟩
          have heq : 2049 + (n - 2049) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_2177 ⟨n - 2177, by omega⟩
          have heq : 2177 + (n - 2177) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 2433
        · have h := check_2305 ⟨n - 2305, by omega⟩
          have heq : 2305 + (n - 2305) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_2433 ⟨n - 2433, by omega⟩
          have heq : 2433 + (n - 2433) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 2817
      · by_cases hcut : n < 2689
        · have h := check_2561 ⟨n - 2561, by omega⟩
          have heq : 2561 + (n - 2561) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_2689 ⟨n - 2689, by omega⟩
          have heq : 2689 + (n - 2689) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 2945
        · have h := check_2817 ⟨n - 2817, by omega⟩
          have heq : 2817 + (n - 2817) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_2945 ⟨n - 2945, by omega⟩
          have heq : 2945 + (n - 2945) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 3585
    · by_cases hcut : n < 3329
      · by_cases hcut : n < 3201
        · have h := check_3073 ⟨n - 3073, by omega⟩
          have heq : 3073 + (n - 3073) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_3201 ⟨n - 3201, by omega⟩
          have heq : 3201 + (n - 3201) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 3457
        · have h := check_3329 ⟨n - 3329, by omega⟩
          have heq : 3329 + (n - 3329) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_3457 ⟨n - 3457, by omega⟩
          have heq : 3457 + (n - 3457) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 3841
      · by_cases hcut : n < 3713
        · have h := check_3585 ⟨n - 3585, by omega⟩
          have heq : 3585 + (n - 3585) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_3713 ⟨n - 3713, by omega⟩
          have heq : 3713 + (n - 3713) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 3969
        · have h := check_3841 ⟨n - 3841, by omega⟩
          have heq : 3841 + (n - 3841) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_3969 ⟨n - 3969, by omega⟩
          have heq : 3969 + (n - 3969) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
