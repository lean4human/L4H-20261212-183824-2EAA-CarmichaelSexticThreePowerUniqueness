import CarmichaelCoverDefinitions

private theorem check_8193 :
    ∀ i : Fin 128, (8193 + i.val = 6) ∨
      ¬ sexticValue (8193 + i.val) ∣ sexticCover (8193 + i.val) := by
  decide +kernel

private theorem check_8321 :
    ∀ i : Fin 128, (8321 + i.val = 6) ∨
      ¬ sexticValue (8321 + i.val) ∣ sexticCover (8321 + i.val) := by
  decide +kernel

private theorem check_8449 :
    ∀ i : Fin 128, (8449 + i.val = 6) ∨
      ¬ sexticValue (8449 + i.val) ∣ sexticCover (8449 + i.val) := by
  decide +kernel

private theorem check_8577 :
    ∀ i : Fin 128, (8577 + i.val = 6) ∨
      ¬ sexticValue (8577 + i.val) ∣ sexticCover (8577 + i.val) := by
  decide +kernel

private theorem check_8705 :
    ∀ i : Fin 128, (8705 + i.val = 6) ∨
      ¬ sexticValue (8705 + i.val) ∣ sexticCover (8705 + i.val) := by
  decide +kernel

private theorem check_8833 :
    ∀ i : Fin 128, (8833 + i.val = 6) ∨
      ¬ sexticValue (8833 + i.val) ∣ sexticCover (8833 + i.val) := by
  decide +kernel

private theorem check_8961 :
    ∀ i : Fin 128, (8961 + i.val = 6) ∨
      ¬ sexticValue (8961 + i.val) ∣ sexticCover (8961 + i.val) := by
  decide +kernel

private theorem check_9089 :
    ∀ i : Fin 128, (9089 + i.val = 6) ∨
      ¬ sexticValue (9089 + i.val) ∣ sexticCover (9089 + i.val) := by
  decide +kernel

private theorem check_9217 :
    ∀ i : Fin 128, (9217 + i.val = 6) ∨
      ¬ sexticValue (9217 + i.val) ∣ sexticCover (9217 + i.val) := by
  decide +kernel

private theorem check_9345 :
    ∀ i : Fin 128, (9345 + i.val = 6) ∨
      ¬ sexticValue (9345 + i.val) ∣ sexticCover (9345 + i.val) := by
  decide +kernel

private theorem check_9473 :
    ∀ i : Fin 128, (9473 + i.val = 6) ∨
      ¬ sexticValue (9473 + i.val) ∣ sexticCover (9473 + i.val) := by
  decide +kernel

private theorem check_9601 :
    ∀ i : Fin 128, (9601 + i.val = 6) ∨
      ¬ sexticValue (9601 + i.val) ∣ sexticCover (9601 + i.val) := by
  decide +kernel

private theorem check_9729 :
    ∀ i : Fin 128, (9729 + i.val = 6) ∨
      ¬ sexticValue (9729 + i.val) ∣ sexticCover (9729 + i.val) := by
  decide +kernel

private theorem check_9857 :
    ∀ i : Fin 128, (9857 + i.val = 6) ∨
      ¬ sexticValue (9857 + i.val) ∣ sexticCover (9857 + i.val) := by
  decide +kernel

private theorem check_9985 :
    ∀ i : Fin 128, (9985 + i.val = 6) ∨
      ¬ sexticValue (9985 + i.val) ∣ sexticCover (9985 + i.val) := by
  decide +kernel

private theorem check_10113 :
    ∀ i : Fin 128, (10113 + i.val = 6) ∨
      ¬ sexticValue (10113 + i.val) ∣ sexticCover (10113 + i.val) := by
  decide +kernel

theorem sextic_cover_part_8193 {n : ℕ} (lo : 8193 ≤ n) (hi : n < 10241)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 9217
  · by_cases hcut : n < 8705
    · by_cases hcut : n < 8449
      · by_cases hcut : n < 8321
        · have h := check_8193 ⟨n - 8193, by omega⟩
          have heq : 8193 + (n - 8193) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_8321 ⟨n - 8321, by omega⟩
          have heq : 8321 + (n - 8321) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 8577
        · have h := check_8449 ⟨n - 8449, by omega⟩
          have heq : 8449 + (n - 8449) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_8577 ⟨n - 8577, by omega⟩
          have heq : 8577 + (n - 8577) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 8961
      · by_cases hcut : n < 8833
        · have h := check_8705 ⟨n - 8705, by omega⟩
          have heq : 8705 + (n - 8705) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_8833 ⟨n - 8833, by omega⟩
          have heq : 8833 + (n - 8833) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 9089
        · have h := check_8961 ⟨n - 8961, by omega⟩
          have heq : 8961 + (n - 8961) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_9089 ⟨n - 9089, by omega⟩
          have heq : 9089 + (n - 9089) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 9729
    · by_cases hcut : n < 9473
      · by_cases hcut : n < 9345
        · have h := check_9217 ⟨n - 9217, by omega⟩
          have heq : 9217 + (n - 9217) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_9345 ⟨n - 9345, by omega⟩
          have heq : 9345 + (n - 9345) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 9601
        · have h := check_9473 ⟨n - 9473, by omega⟩
          have heq : 9473 + (n - 9473) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_9601 ⟨n - 9601, by omega⟩
          have heq : 9601 + (n - 9601) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 9985
      · by_cases hcut : n < 9857
        · have h := check_9729 ⟨n - 9729, by omega⟩
          have heq : 9729 + (n - 9729) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_9857 ⟨n - 9857, by omega⟩
          have heq : 9857 + (n - 9857) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 10113
        · have h := check_9985 ⟨n - 9985, by omega⟩
          have heq : 9985 + (n - 9985) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_10113 ⟨n - 10113, by omega⟩
          have heq : 10113 + (n - 10113) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
