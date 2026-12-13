import CarmichaelCoverDefinitions

private theorem check_22529 :
    ∀ i : Fin 128, (22529 + i.val = 6) ∨
      ¬ sexticValue (22529 + i.val) ∣ sexticCover (22529 + i.val) := by
  decide +kernel

private theorem check_22657 :
    ∀ i : Fin 128, (22657 + i.val = 6) ∨
      ¬ sexticValue (22657 + i.val) ∣ sexticCover (22657 + i.val) := by
  decide +kernel

private theorem check_22785 :
    ∀ i : Fin 128, (22785 + i.val = 6) ∨
      ¬ sexticValue (22785 + i.val) ∣ sexticCover (22785 + i.val) := by
  decide +kernel

private theorem check_22913 :
    ∀ i : Fin 128, (22913 + i.val = 6) ∨
      ¬ sexticValue (22913 + i.val) ∣ sexticCover (22913 + i.val) := by
  decide +kernel

private theorem check_23041 :
    ∀ i : Fin 128, (23041 + i.val = 6) ∨
      ¬ sexticValue (23041 + i.val) ∣ sexticCover (23041 + i.val) := by
  decide +kernel

private theorem check_23169 :
    ∀ i : Fin 128, (23169 + i.val = 6) ∨
      ¬ sexticValue (23169 + i.val) ∣ sexticCover (23169 + i.val) := by
  decide +kernel

private theorem check_23297 :
    ∀ i : Fin 128, (23297 + i.val = 6) ∨
      ¬ sexticValue (23297 + i.val) ∣ sexticCover (23297 + i.val) := by
  decide +kernel

private theorem check_23425 :
    ∀ i : Fin 128, (23425 + i.val = 6) ∨
      ¬ sexticValue (23425 + i.val) ∣ sexticCover (23425 + i.val) := by
  decide +kernel

private theorem check_23553 :
    ∀ i : Fin 128, (23553 + i.val = 6) ∨
      ¬ sexticValue (23553 + i.val) ∣ sexticCover (23553 + i.val) := by
  decide +kernel

private theorem check_23681 :
    ∀ i : Fin 128, (23681 + i.val = 6) ∨
      ¬ sexticValue (23681 + i.val) ∣ sexticCover (23681 + i.val) := by
  decide +kernel

private theorem check_23809 :
    ∀ i : Fin 128, (23809 + i.val = 6) ∨
      ¬ sexticValue (23809 + i.val) ∣ sexticCover (23809 + i.val) := by
  decide +kernel

private theorem check_23937 :
    ∀ i : Fin 128, (23937 + i.val = 6) ∨
      ¬ sexticValue (23937 + i.val) ∣ sexticCover (23937 + i.val) := by
  decide +kernel

private theorem check_24065 :
    ∀ i : Fin 128, (24065 + i.val = 6) ∨
      ¬ sexticValue (24065 + i.val) ∣ sexticCover (24065 + i.val) := by
  decide +kernel

private theorem check_24193 :
    ∀ i : Fin 128, (24193 + i.val = 6) ∨
      ¬ sexticValue (24193 + i.val) ∣ sexticCover (24193 + i.val) := by
  decide +kernel

private theorem check_24321 :
    ∀ i : Fin 128, (24321 + i.val = 6) ∨
      ¬ sexticValue (24321 + i.val) ∣ sexticCover (24321 + i.val) := by
  decide +kernel

private theorem check_24449 :
    ∀ i : Fin 128, (24449 + i.val = 6) ∨
      ¬ sexticValue (24449 + i.val) ∣ sexticCover (24449 + i.val) := by
  decide +kernel

theorem sextic_cover_part_22529 {n : ℕ} (lo : 22529 ≤ n) (hi : n < 24577)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 23553
  · by_cases hcut : n < 23041
    · by_cases hcut : n < 22785
      · by_cases hcut : n < 22657
        · have h := check_22529 ⟨n - 22529, by omega⟩
          have heq : 22529 + (n - 22529) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_22657 ⟨n - 22657, by omega⟩
          have heq : 22657 + (n - 22657) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 22913
        · have h := check_22785 ⟨n - 22785, by omega⟩
          have heq : 22785 + (n - 22785) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_22913 ⟨n - 22913, by omega⟩
          have heq : 22913 + (n - 22913) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 23297
      · by_cases hcut : n < 23169
        · have h := check_23041 ⟨n - 23041, by omega⟩
          have heq : 23041 + (n - 23041) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_23169 ⟨n - 23169, by omega⟩
          have heq : 23169 + (n - 23169) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 23425
        · have h := check_23297 ⟨n - 23297, by omega⟩
          have heq : 23297 + (n - 23297) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_23425 ⟨n - 23425, by omega⟩
          have heq : 23425 + (n - 23425) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 24065
    · by_cases hcut : n < 23809
      · by_cases hcut : n < 23681
        · have h := check_23553 ⟨n - 23553, by omega⟩
          have heq : 23553 + (n - 23553) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_23681 ⟨n - 23681, by omega⟩
          have heq : 23681 + (n - 23681) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 23937
        · have h := check_23809 ⟨n - 23809, by omega⟩
          have heq : 23809 + (n - 23809) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_23937 ⟨n - 23937, by omega⟩
          have heq : 23937 + (n - 23937) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 24321
      · by_cases hcut : n < 24193
        · have h := check_24065 ⟨n - 24065, by omega⟩
          have heq : 24065 + (n - 24065) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_24193 ⟨n - 24193, by omega⟩
          have heq : 24193 + (n - 24193) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 24449
        · have h := check_24321 ⟨n - 24321, by omega⟩
          have heq : 24321 + (n - 24321) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_24449 ⟨n - 24449, by omega⟩
          have heq : 24449 + (n - 24449) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
