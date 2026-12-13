import CarmichaelCoverDefinitions

private theorem check_4097 :
    ∀ i : Fin 128, (4097 + i.val = 6) ∨
      ¬ sexticValue (4097 + i.val) ∣ sexticCover (4097 + i.val) := by
  decide +kernel

private theorem check_4225 :
    ∀ i : Fin 128, (4225 + i.val = 6) ∨
      ¬ sexticValue (4225 + i.val) ∣ sexticCover (4225 + i.val) := by
  decide +kernel

private theorem check_4353 :
    ∀ i : Fin 128, (4353 + i.val = 6) ∨
      ¬ sexticValue (4353 + i.val) ∣ sexticCover (4353 + i.val) := by
  decide +kernel

private theorem check_4481 :
    ∀ i : Fin 128, (4481 + i.val = 6) ∨
      ¬ sexticValue (4481 + i.val) ∣ sexticCover (4481 + i.val) := by
  decide +kernel

private theorem check_4609 :
    ∀ i : Fin 128, (4609 + i.val = 6) ∨
      ¬ sexticValue (4609 + i.val) ∣ sexticCover (4609 + i.val) := by
  decide +kernel

private theorem check_4737 :
    ∀ i : Fin 128, (4737 + i.val = 6) ∨
      ¬ sexticValue (4737 + i.val) ∣ sexticCover (4737 + i.val) := by
  decide +kernel

private theorem check_4865 :
    ∀ i : Fin 128, (4865 + i.val = 6) ∨
      ¬ sexticValue (4865 + i.val) ∣ sexticCover (4865 + i.val) := by
  decide +kernel

private theorem check_4993 :
    ∀ i : Fin 128, (4993 + i.val = 6) ∨
      ¬ sexticValue (4993 + i.val) ∣ sexticCover (4993 + i.val) := by
  decide +kernel

private theorem check_5121 :
    ∀ i : Fin 128, (5121 + i.val = 6) ∨
      ¬ sexticValue (5121 + i.val) ∣ sexticCover (5121 + i.val) := by
  decide +kernel

private theorem check_5249 :
    ∀ i : Fin 128, (5249 + i.val = 6) ∨
      ¬ sexticValue (5249 + i.val) ∣ sexticCover (5249 + i.val) := by
  decide +kernel

private theorem check_5377 :
    ∀ i : Fin 128, (5377 + i.val = 6) ∨
      ¬ sexticValue (5377 + i.val) ∣ sexticCover (5377 + i.val) := by
  decide +kernel

private theorem check_5505 :
    ∀ i : Fin 128, (5505 + i.val = 6) ∨
      ¬ sexticValue (5505 + i.val) ∣ sexticCover (5505 + i.val) := by
  decide +kernel

private theorem check_5633 :
    ∀ i : Fin 128, (5633 + i.val = 6) ∨
      ¬ sexticValue (5633 + i.val) ∣ sexticCover (5633 + i.val) := by
  decide +kernel

private theorem check_5761 :
    ∀ i : Fin 128, (5761 + i.val = 6) ∨
      ¬ sexticValue (5761 + i.val) ∣ sexticCover (5761 + i.val) := by
  decide +kernel

private theorem check_5889 :
    ∀ i : Fin 128, (5889 + i.val = 6) ∨
      ¬ sexticValue (5889 + i.val) ∣ sexticCover (5889 + i.val) := by
  decide +kernel

private theorem check_6017 :
    ∀ i : Fin 128, (6017 + i.val = 6) ∨
      ¬ sexticValue (6017 + i.val) ∣ sexticCover (6017 + i.val) := by
  decide +kernel

theorem sextic_cover_part_4097 {n : ℕ} (lo : 4097 ≤ n) (hi : n < 6145)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 5121
  · by_cases hcut : n < 4609
    · by_cases hcut : n < 4353
      · by_cases hcut : n < 4225
        · have h := check_4097 ⟨n - 4097, by omega⟩
          have heq : 4097 + (n - 4097) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_4225 ⟨n - 4225, by omega⟩
          have heq : 4225 + (n - 4225) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 4481
        · have h := check_4353 ⟨n - 4353, by omega⟩
          have heq : 4353 + (n - 4353) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_4481 ⟨n - 4481, by omega⟩
          have heq : 4481 + (n - 4481) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 4865
      · by_cases hcut : n < 4737
        · have h := check_4609 ⟨n - 4609, by omega⟩
          have heq : 4609 + (n - 4609) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_4737 ⟨n - 4737, by omega⟩
          have heq : 4737 + (n - 4737) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 4993
        · have h := check_4865 ⟨n - 4865, by omega⟩
          have heq : 4865 + (n - 4865) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_4993 ⟨n - 4993, by omega⟩
          have heq : 4993 + (n - 4993) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 5633
    · by_cases hcut : n < 5377
      · by_cases hcut : n < 5249
        · have h := check_5121 ⟨n - 5121, by omega⟩
          have heq : 5121 + (n - 5121) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_5249 ⟨n - 5249, by omega⟩
          have heq : 5249 + (n - 5249) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 5505
        · have h := check_5377 ⟨n - 5377, by omega⟩
          have heq : 5377 + (n - 5377) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_5505 ⟨n - 5505, by omega⟩
          have heq : 5505 + (n - 5505) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 5889
      · by_cases hcut : n < 5761
        · have h := check_5633 ⟨n - 5633, by omega⟩
          have heq : 5633 + (n - 5633) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_5761 ⟨n - 5761, by omega⟩
          have heq : 5761 + (n - 5761) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 6017
        · have h := check_5889 ⟨n - 5889, by omega⟩
          have heq : 5889 + (n - 5889) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_6017 ⟨n - 6017, by omega⟩
          have heq : 6017 + (n - 6017) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
