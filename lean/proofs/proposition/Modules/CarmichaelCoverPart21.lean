import CarmichaelCoverDefinitions

private theorem check_40961 :
    ∀ i : Fin 128, (40961 + i.val = 6) ∨
      ¬ sexticValue (40961 + i.val) ∣ sexticCover (40961 + i.val) := by
  decide +kernel

private theorem check_41089 :
    ∀ i : Fin 128, (41089 + i.val = 6) ∨
      ¬ sexticValue (41089 + i.val) ∣ sexticCover (41089 + i.val) := by
  decide +kernel

private theorem check_41217 :
    ∀ i : Fin 128, (41217 + i.val = 6) ∨
      ¬ sexticValue (41217 + i.val) ∣ sexticCover (41217 + i.val) := by
  decide +kernel

private theorem check_41345 :
    ∀ i : Fin 128, (41345 + i.val = 6) ∨
      ¬ sexticValue (41345 + i.val) ∣ sexticCover (41345 + i.val) := by
  decide +kernel

private theorem check_41473 :
    ∀ i : Fin 128, (41473 + i.val = 6) ∨
      ¬ sexticValue (41473 + i.val) ∣ sexticCover (41473 + i.val) := by
  decide +kernel

private theorem check_41601 :
    ∀ i : Fin 128, (41601 + i.val = 6) ∨
      ¬ sexticValue (41601 + i.val) ∣ sexticCover (41601 + i.val) := by
  decide +kernel

private theorem check_41729 :
    ∀ i : Fin 128, (41729 + i.val = 6) ∨
      ¬ sexticValue (41729 + i.val) ∣ sexticCover (41729 + i.val) := by
  decide +kernel

private theorem check_41857 :
    ∀ i : Fin 128, (41857 + i.val = 6) ∨
      ¬ sexticValue (41857 + i.val) ∣ sexticCover (41857 + i.val) := by
  decide +kernel

private theorem check_41985 :
    ∀ i : Fin 128, (41985 + i.val = 6) ∨
      ¬ sexticValue (41985 + i.val) ∣ sexticCover (41985 + i.val) := by
  decide +kernel

private theorem check_42113 :
    ∀ i : Fin 128, (42113 + i.val = 6) ∨
      ¬ sexticValue (42113 + i.val) ∣ sexticCover (42113 + i.val) := by
  decide +kernel

private theorem check_42241 :
    ∀ i : Fin 128, (42241 + i.val = 6) ∨
      ¬ sexticValue (42241 + i.val) ∣ sexticCover (42241 + i.val) := by
  decide +kernel

private theorem check_42369 :
    ∀ i : Fin 128, (42369 + i.val = 6) ∨
      ¬ sexticValue (42369 + i.val) ∣ sexticCover (42369 + i.val) := by
  decide +kernel

private theorem check_42497 :
    ∀ i : Fin 128, (42497 + i.val = 6) ∨
      ¬ sexticValue (42497 + i.val) ∣ sexticCover (42497 + i.val) := by
  decide +kernel

private theorem check_42625 :
    ∀ i : Fin 128, (42625 + i.val = 6) ∨
      ¬ sexticValue (42625 + i.val) ∣ sexticCover (42625 + i.val) := by
  decide +kernel

private theorem check_42753 :
    ∀ i : Fin 128, (42753 + i.val = 6) ∨
      ¬ sexticValue (42753 + i.val) ∣ sexticCover (42753 + i.val) := by
  decide +kernel

private theorem check_42881 :
    ∀ i : Fin 128, (42881 + i.val = 6) ∨
      ¬ sexticValue (42881 + i.val) ∣ sexticCover (42881 + i.val) := by
  decide +kernel

theorem sextic_cover_part_40961 {n : ℕ} (lo : 40961 ≤ n) (hi : n < 43009)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 41985
  · by_cases hcut : n < 41473
    · by_cases hcut : n < 41217
      · by_cases hcut : n < 41089
        · have h := check_40961 ⟨n - 40961, by omega⟩
          have heq : 40961 + (n - 40961) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_41089 ⟨n - 41089, by omega⟩
          have heq : 41089 + (n - 41089) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 41345
        · have h := check_41217 ⟨n - 41217, by omega⟩
          have heq : 41217 + (n - 41217) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_41345 ⟨n - 41345, by omega⟩
          have heq : 41345 + (n - 41345) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 41729
      · by_cases hcut : n < 41601
        · have h := check_41473 ⟨n - 41473, by omega⟩
          have heq : 41473 + (n - 41473) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_41601 ⟨n - 41601, by omega⟩
          have heq : 41601 + (n - 41601) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 41857
        · have h := check_41729 ⟨n - 41729, by omega⟩
          have heq : 41729 + (n - 41729) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_41857 ⟨n - 41857, by omega⟩
          have heq : 41857 + (n - 41857) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 42497
    · by_cases hcut : n < 42241
      · by_cases hcut : n < 42113
        · have h := check_41985 ⟨n - 41985, by omega⟩
          have heq : 41985 + (n - 41985) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_42113 ⟨n - 42113, by omega⟩
          have heq : 42113 + (n - 42113) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 42369
        · have h := check_42241 ⟨n - 42241, by omega⟩
          have heq : 42241 + (n - 42241) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_42369 ⟨n - 42369, by omega⟩
          have heq : 42369 + (n - 42369) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 42753
      · by_cases hcut : n < 42625
        · have h := check_42497 ⟨n - 42497, by omega⟩
          have heq : 42497 + (n - 42497) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_42625 ⟨n - 42625, by omega⟩
          have heq : 42625 + (n - 42625) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 42881
        · have h := check_42753 ⟨n - 42753, by omega⟩
          have heq : 42753 + (n - 42753) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_42881 ⟨n - 42881, by omega⟩
          have heq : 42881 + (n - 42881) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
