import CarmichaelCoverDefinitions

private theorem check_6145 :
    ∀ i : Fin 128, (6145 + i.val = 6) ∨
      ¬ sexticValue (6145 + i.val) ∣ sexticCover (6145 + i.val) := by
  decide +kernel

private theorem check_6273 :
    ∀ i : Fin 128, (6273 + i.val = 6) ∨
      ¬ sexticValue (6273 + i.val) ∣ sexticCover (6273 + i.val) := by
  decide +kernel

private theorem check_6401 :
    ∀ i : Fin 128, (6401 + i.val = 6) ∨
      ¬ sexticValue (6401 + i.val) ∣ sexticCover (6401 + i.val) := by
  decide +kernel

private theorem check_6529 :
    ∀ i : Fin 128, (6529 + i.val = 6) ∨
      ¬ sexticValue (6529 + i.val) ∣ sexticCover (6529 + i.val) := by
  decide +kernel

private theorem check_6657 :
    ∀ i : Fin 128, (6657 + i.val = 6) ∨
      ¬ sexticValue (6657 + i.val) ∣ sexticCover (6657 + i.val) := by
  decide +kernel

private theorem check_6785 :
    ∀ i : Fin 128, (6785 + i.val = 6) ∨
      ¬ sexticValue (6785 + i.val) ∣ sexticCover (6785 + i.val) := by
  decide +kernel

private theorem check_6913 :
    ∀ i : Fin 128, (6913 + i.val = 6) ∨
      ¬ sexticValue (6913 + i.val) ∣ sexticCover (6913 + i.val) := by
  decide +kernel

private theorem check_7041 :
    ∀ i : Fin 128, (7041 + i.val = 6) ∨
      ¬ sexticValue (7041 + i.val) ∣ sexticCover (7041 + i.val) := by
  decide +kernel

private theorem check_7169 :
    ∀ i : Fin 128, (7169 + i.val = 6) ∨
      ¬ sexticValue (7169 + i.val) ∣ sexticCover (7169 + i.val) := by
  decide +kernel

private theorem check_7297 :
    ∀ i : Fin 128, (7297 + i.val = 6) ∨
      ¬ sexticValue (7297 + i.val) ∣ sexticCover (7297 + i.val) := by
  decide +kernel

private theorem check_7425 :
    ∀ i : Fin 128, (7425 + i.val = 6) ∨
      ¬ sexticValue (7425 + i.val) ∣ sexticCover (7425 + i.val) := by
  decide +kernel

private theorem check_7553 :
    ∀ i : Fin 128, (7553 + i.val = 6) ∨
      ¬ sexticValue (7553 + i.val) ∣ sexticCover (7553 + i.val) := by
  decide +kernel

private theorem check_7681 :
    ∀ i : Fin 128, (7681 + i.val = 6) ∨
      ¬ sexticValue (7681 + i.val) ∣ sexticCover (7681 + i.val) := by
  decide +kernel

private theorem check_7809 :
    ∀ i : Fin 128, (7809 + i.val = 6) ∨
      ¬ sexticValue (7809 + i.val) ∣ sexticCover (7809 + i.val) := by
  decide +kernel

private theorem check_7937 :
    ∀ i : Fin 128, (7937 + i.val = 6) ∨
      ¬ sexticValue (7937 + i.val) ∣ sexticCover (7937 + i.val) := by
  decide +kernel

private theorem check_8065 :
    ∀ i : Fin 128, (8065 + i.val = 6) ∨
      ¬ sexticValue (8065 + i.val) ∣ sexticCover (8065 + i.val) := by
  decide +kernel

theorem sextic_cover_part_6145 {n : ℕ} (lo : 6145 ≤ n) (hi : n < 8193)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 7169
  · by_cases hcut : n < 6657
    · by_cases hcut : n < 6401
      · by_cases hcut : n < 6273
        · have h := check_6145 ⟨n - 6145, by omega⟩
          have heq : 6145 + (n - 6145) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_6273 ⟨n - 6273, by omega⟩
          have heq : 6273 + (n - 6273) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 6529
        · have h := check_6401 ⟨n - 6401, by omega⟩
          have heq : 6401 + (n - 6401) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_6529 ⟨n - 6529, by omega⟩
          have heq : 6529 + (n - 6529) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 6913
      · by_cases hcut : n < 6785
        · have h := check_6657 ⟨n - 6657, by omega⟩
          have heq : 6657 + (n - 6657) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_6785 ⟨n - 6785, by omega⟩
          have heq : 6785 + (n - 6785) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 7041
        · have h := check_6913 ⟨n - 6913, by omega⟩
          have heq : 6913 + (n - 6913) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_7041 ⟨n - 7041, by omega⟩
          have heq : 7041 + (n - 7041) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 7681
    · by_cases hcut : n < 7425
      · by_cases hcut : n < 7297
        · have h := check_7169 ⟨n - 7169, by omega⟩
          have heq : 7169 + (n - 7169) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_7297 ⟨n - 7297, by omega⟩
          have heq : 7297 + (n - 7297) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 7553
        · have h := check_7425 ⟨n - 7425, by omega⟩
          have heq : 7425 + (n - 7425) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_7553 ⟨n - 7553, by omega⟩
          have heq : 7553 + (n - 7553) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 7937
      · by_cases hcut : n < 7809
        · have h := check_7681 ⟨n - 7681, by omega⟩
          have heq : 7681 + (n - 7681) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_7809 ⟨n - 7809, by omega⟩
          have heq : 7809 + (n - 7809) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 8065
        · have h := check_7937 ⟨n - 7937, by omega⟩
          have heq : 7937 + (n - 7937) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_8065 ⟨n - 8065, by omega⟩
          have heq : 8065 + (n - 8065) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
