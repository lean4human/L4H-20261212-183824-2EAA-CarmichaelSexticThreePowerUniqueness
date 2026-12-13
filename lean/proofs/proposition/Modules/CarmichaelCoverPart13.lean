import CarmichaelCoverDefinitions

private theorem check_24577 :
    ∀ i : Fin 128, (24577 + i.val = 6) ∨
      ¬ sexticValue (24577 + i.val) ∣ sexticCover (24577 + i.val) := by
  decide +kernel

private theorem check_24705 :
    ∀ i : Fin 128, (24705 + i.val = 6) ∨
      ¬ sexticValue (24705 + i.val) ∣ sexticCover (24705 + i.val) := by
  decide +kernel

private theorem check_24833 :
    ∀ i : Fin 128, (24833 + i.val = 6) ∨
      ¬ sexticValue (24833 + i.val) ∣ sexticCover (24833 + i.val) := by
  decide +kernel

private theorem check_24961 :
    ∀ i : Fin 128, (24961 + i.val = 6) ∨
      ¬ sexticValue (24961 + i.val) ∣ sexticCover (24961 + i.val) := by
  decide +kernel

private theorem check_25089 :
    ∀ i : Fin 128, (25089 + i.val = 6) ∨
      ¬ sexticValue (25089 + i.val) ∣ sexticCover (25089 + i.val) := by
  decide +kernel

private theorem check_25217 :
    ∀ i : Fin 128, (25217 + i.val = 6) ∨
      ¬ sexticValue (25217 + i.val) ∣ sexticCover (25217 + i.val) := by
  decide +kernel

private theorem check_25345 :
    ∀ i : Fin 128, (25345 + i.val = 6) ∨
      ¬ sexticValue (25345 + i.val) ∣ sexticCover (25345 + i.val) := by
  decide +kernel

private theorem check_25473 :
    ∀ i : Fin 128, (25473 + i.val = 6) ∨
      ¬ sexticValue (25473 + i.val) ∣ sexticCover (25473 + i.val) := by
  decide +kernel

private theorem check_25601 :
    ∀ i : Fin 128, (25601 + i.val = 6) ∨
      ¬ sexticValue (25601 + i.val) ∣ sexticCover (25601 + i.val) := by
  decide +kernel

private theorem check_25729 :
    ∀ i : Fin 128, (25729 + i.val = 6) ∨
      ¬ sexticValue (25729 + i.val) ∣ sexticCover (25729 + i.val) := by
  decide +kernel

private theorem check_25857 :
    ∀ i : Fin 128, (25857 + i.val = 6) ∨
      ¬ sexticValue (25857 + i.val) ∣ sexticCover (25857 + i.val) := by
  decide +kernel

private theorem check_25985 :
    ∀ i : Fin 128, (25985 + i.val = 6) ∨
      ¬ sexticValue (25985 + i.val) ∣ sexticCover (25985 + i.val) := by
  decide +kernel

private theorem check_26113 :
    ∀ i : Fin 128, (26113 + i.val = 6) ∨
      ¬ sexticValue (26113 + i.val) ∣ sexticCover (26113 + i.val) := by
  decide +kernel

private theorem check_26241 :
    ∀ i : Fin 128, (26241 + i.val = 6) ∨
      ¬ sexticValue (26241 + i.val) ∣ sexticCover (26241 + i.val) := by
  decide +kernel

private theorem check_26369 :
    ∀ i : Fin 128, (26369 + i.val = 6) ∨
      ¬ sexticValue (26369 + i.val) ∣ sexticCover (26369 + i.val) := by
  decide +kernel

private theorem check_26497 :
    ∀ i : Fin 128, (26497 + i.val = 6) ∨
      ¬ sexticValue (26497 + i.val) ∣ sexticCover (26497 + i.val) := by
  decide +kernel

theorem sextic_cover_part_24577 {n : ℕ} (lo : 24577 ≤ n) (hi : n < 26625)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 25601
  · by_cases hcut : n < 25089
    · by_cases hcut : n < 24833
      · by_cases hcut : n < 24705
        · have h := check_24577 ⟨n - 24577, by omega⟩
          have heq : 24577 + (n - 24577) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_24705 ⟨n - 24705, by omega⟩
          have heq : 24705 + (n - 24705) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 24961
        · have h := check_24833 ⟨n - 24833, by omega⟩
          have heq : 24833 + (n - 24833) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_24961 ⟨n - 24961, by omega⟩
          have heq : 24961 + (n - 24961) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 25345
      · by_cases hcut : n < 25217
        · have h := check_25089 ⟨n - 25089, by omega⟩
          have heq : 25089 + (n - 25089) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_25217 ⟨n - 25217, by omega⟩
          have heq : 25217 + (n - 25217) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 25473
        · have h := check_25345 ⟨n - 25345, by omega⟩
          have heq : 25345 + (n - 25345) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_25473 ⟨n - 25473, by omega⟩
          have heq : 25473 + (n - 25473) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 26113
    · by_cases hcut : n < 25857
      · by_cases hcut : n < 25729
        · have h := check_25601 ⟨n - 25601, by omega⟩
          have heq : 25601 + (n - 25601) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_25729 ⟨n - 25729, by omega⟩
          have heq : 25729 + (n - 25729) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 25985
        · have h := check_25857 ⟨n - 25857, by omega⟩
          have heq : 25857 + (n - 25857) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_25985 ⟨n - 25985, by omega⟩
          have heq : 25985 + (n - 25985) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 26369
      · by_cases hcut : n < 26241
        · have h := check_26113 ⟨n - 26113, by omega⟩
          have heq : 26113 + (n - 26113) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_26241 ⟨n - 26241, by omega⟩
          have heq : 26241 + (n - 26241) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 26497
        · have h := check_26369 ⟨n - 26369, by omega⟩
          have heq : 26369 + (n - 26369) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_26497 ⟨n - 26497, by omega⟩
          have heq : 26497 + (n - 26497) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
