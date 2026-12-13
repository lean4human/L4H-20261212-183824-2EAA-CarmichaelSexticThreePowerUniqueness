import CarmichaelCoverDefinitions

private theorem check_38913 :
    ∀ i : Fin 128, (38913 + i.val = 6) ∨
      ¬ sexticValue (38913 + i.val) ∣ sexticCover (38913 + i.val) := by
  decide +kernel

private theorem check_39041 :
    ∀ i : Fin 128, (39041 + i.val = 6) ∨
      ¬ sexticValue (39041 + i.val) ∣ sexticCover (39041 + i.val) := by
  decide +kernel

private theorem check_39169 :
    ∀ i : Fin 128, (39169 + i.val = 6) ∨
      ¬ sexticValue (39169 + i.val) ∣ sexticCover (39169 + i.val) := by
  decide +kernel

private theorem check_39297 :
    ∀ i : Fin 128, (39297 + i.val = 6) ∨
      ¬ sexticValue (39297 + i.val) ∣ sexticCover (39297 + i.val) := by
  decide +kernel

private theorem check_39425 :
    ∀ i : Fin 128, (39425 + i.val = 6) ∨
      ¬ sexticValue (39425 + i.val) ∣ sexticCover (39425 + i.val) := by
  decide +kernel

private theorem check_39553 :
    ∀ i : Fin 128, (39553 + i.val = 6) ∨
      ¬ sexticValue (39553 + i.val) ∣ sexticCover (39553 + i.val) := by
  decide +kernel

private theorem check_39681 :
    ∀ i : Fin 128, (39681 + i.val = 6) ∨
      ¬ sexticValue (39681 + i.val) ∣ sexticCover (39681 + i.val) := by
  decide +kernel

private theorem check_39809 :
    ∀ i : Fin 128, (39809 + i.val = 6) ∨
      ¬ sexticValue (39809 + i.val) ∣ sexticCover (39809 + i.val) := by
  decide +kernel

private theorem check_39937 :
    ∀ i : Fin 128, (39937 + i.val = 6) ∨
      ¬ sexticValue (39937 + i.val) ∣ sexticCover (39937 + i.val) := by
  decide +kernel

private theorem check_40065 :
    ∀ i : Fin 128, (40065 + i.val = 6) ∨
      ¬ sexticValue (40065 + i.val) ∣ sexticCover (40065 + i.val) := by
  decide +kernel

private theorem check_40193 :
    ∀ i : Fin 128, (40193 + i.val = 6) ∨
      ¬ sexticValue (40193 + i.val) ∣ sexticCover (40193 + i.val) := by
  decide +kernel

private theorem check_40321 :
    ∀ i : Fin 128, (40321 + i.val = 6) ∨
      ¬ sexticValue (40321 + i.val) ∣ sexticCover (40321 + i.val) := by
  decide +kernel

private theorem check_40449 :
    ∀ i : Fin 128, (40449 + i.val = 6) ∨
      ¬ sexticValue (40449 + i.val) ∣ sexticCover (40449 + i.val) := by
  decide +kernel

private theorem check_40577 :
    ∀ i : Fin 128, (40577 + i.val = 6) ∨
      ¬ sexticValue (40577 + i.val) ∣ sexticCover (40577 + i.val) := by
  decide +kernel

private theorem check_40705 :
    ∀ i : Fin 128, (40705 + i.val = 6) ∨
      ¬ sexticValue (40705 + i.val) ∣ sexticCover (40705 + i.val) := by
  decide +kernel

private theorem check_40833 :
    ∀ i : Fin 128, (40833 + i.val = 6) ∨
      ¬ sexticValue (40833 + i.val) ∣ sexticCover (40833 + i.val) := by
  decide +kernel

theorem sextic_cover_part_38913 {n : ℕ} (lo : 38913 ≤ n) (hi : n < 40961)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 39937
  · by_cases hcut : n < 39425
    · by_cases hcut : n < 39169
      · by_cases hcut : n < 39041
        · have h := check_38913 ⟨n - 38913, by omega⟩
          have heq : 38913 + (n - 38913) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_39041 ⟨n - 39041, by omega⟩
          have heq : 39041 + (n - 39041) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 39297
        · have h := check_39169 ⟨n - 39169, by omega⟩
          have heq : 39169 + (n - 39169) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_39297 ⟨n - 39297, by omega⟩
          have heq : 39297 + (n - 39297) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 39681
      · by_cases hcut : n < 39553
        · have h := check_39425 ⟨n - 39425, by omega⟩
          have heq : 39425 + (n - 39425) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_39553 ⟨n - 39553, by omega⟩
          have heq : 39553 + (n - 39553) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 39809
        · have h := check_39681 ⟨n - 39681, by omega⟩
          have heq : 39681 + (n - 39681) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_39809 ⟨n - 39809, by omega⟩
          have heq : 39809 + (n - 39809) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 40449
    · by_cases hcut : n < 40193
      · by_cases hcut : n < 40065
        · have h := check_39937 ⟨n - 39937, by omega⟩
          have heq : 39937 + (n - 39937) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_40065 ⟨n - 40065, by omega⟩
          have heq : 40065 + (n - 40065) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 40321
        · have h := check_40193 ⟨n - 40193, by omega⟩
          have heq : 40193 + (n - 40193) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_40321 ⟨n - 40321, by omega⟩
          have heq : 40321 + (n - 40321) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 40705
      · by_cases hcut : n < 40577
        · have h := check_40449 ⟨n - 40449, by omega⟩
          have heq : 40449 + (n - 40449) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_40577 ⟨n - 40577, by omega⟩
          have heq : 40577 + (n - 40577) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 40833
        · have h := check_40705 ⟨n - 40705, by omega⟩
          have heq : 40705 + (n - 40705) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_40833 ⟨n - 40833, by omega⟩
          have heq : 40833 + (n - 40833) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
