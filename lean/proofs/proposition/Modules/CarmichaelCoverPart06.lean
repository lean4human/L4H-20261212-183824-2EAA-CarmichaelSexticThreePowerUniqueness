import CarmichaelCoverDefinitions

private theorem check_10241 :
    ∀ i : Fin 128, (10241 + i.val = 6) ∨
      ¬ sexticValue (10241 + i.val) ∣ sexticCover (10241 + i.val) := by
  decide +kernel

private theorem check_10369 :
    ∀ i : Fin 128, (10369 + i.val = 6) ∨
      ¬ sexticValue (10369 + i.val) ∣ sexticCover (10369 + i.val) := by
  decide +kernel

private theorem check_10497 :
    ∀ i : Fin 128, (10497 + i.val = 6) ∨
      ¬ sexticValue (10497 + i.val) ∣ sexticCover (10497 + i.val) := by
  decide +kernel

private theorem check_10625 :
    ∀ i : Fin 128, (10625 + i.val = 6) ∨
      ¬ sexticValue (10625 + i.val) ∣ sexticCover (10625 + i.val) := by
  decide +kernel

private theorem check_10753 :
    ∀ i : Fin 128, (10753 + i.val = 6) ∨
      ¬ sexticValue (10753 + i.val) ∣ sexticCover (10753 + i.val) := by
  decide +kernel

private theorem check_10881 :
    ∀ i : Fin 128, (10881 + i.val = 6) ∨
      ¬ sexticValue (10881 + i.val) ∣ sexticCover (10881 + i.val) := by
  decide +kernel

private theorem check_11009 :
    ∀ i : Fin 128, (11009 + i.val = 6) ∨
      ¬ sexticValue (11009 + i.val) ∣ sexticCover (11009 + i.val) := by
  decide +kernel

private theorem check_11137 :
    ∀ i : Fin 128, (11137 + i.val = 6) ∨
      ¬ sexticValue (11137 + i.val) ∣ sexticCover (11137 + i.val) := by
  decide +kernel

private theorem check_11265 :
    ∀ i : Fin 128, (11265 + i.val = 6) ∨
      ¬ sexticValue (11265 + i.val) ∣ sexticCover (11265 + i.val) := by
  decide +kernel

private theorem check_11393 :
    ∀ i : Fin 128, (11393 + i.val = 6) ∨
      ¬ sexticValue (11393 + i.val) ∣ sexticCover (11393 + i.val) := by
  decide +kernel

private theorem check_11521 :
    ∀ i : Fin 128, (11521 + i.val = 6) ∨
      ¬ sexticValue (11521 + i.val) ∣ sexticCover (11521 + i.val) := by
  decide +kernel

private theorem check_11649 :
    ∀ i : Fin 128, (11649 + i.val = 6) ∨
      ¬ sexticValue (11649 + i.val) ∣ sexticCover (11649 + i.val) := by
  decide +kernel

private theorem check_11777 :
    ∀ i : Fin 128, (11777 + i.val = 6) ∨
      ¬ sexticValue (11777 + i.val) ∣ sexticCover (11777 + i.val) := by
  decide +kernel

private theorem check_11905 :
    ∀ i : Fin 128, (11905 + i.val = 6) ∨
      ¬ sexticValue (11905 + i.val) ∣ sexticCover (11905 + i.val) := by
  decide +kernel

private theorem check_12033 :
    ∀ i : Fin 128, (12033 + i.val = 6) ∨
      ¬ sexticValue (12033 + i.val) ∣ sexticCover (12033 + i.val) := by
  decide +kernel

private theorem check_12161 :
    ∀ i : Fin 128, (12161 + i.val = 6) ∨
      ¬ sexticValue (12161 + i.val) ∣ sexticCover (12161 + i.val) := by
  decide +kernel

theorem sextic_cover_part_10241 {n : ℕ} (lo : 10241 ≤ n) (hi : n < 12289)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 11265
  · by_cases hcut : n < 10753
    · by_cases hcut : n < 10497
      · by_cases hcut : n < 10369
        · have h := check_10241 ⟨n - 10241, by omega⟩
          have heq : 10241 + (n - 10241) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_10369 ⟨n - 10369, by omega⟩
          have heq : 10369 + (n - 10369) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 10625
        · have h := check_10497 ⟨n - 10497, by omega⟩
          have heq : 10497 + (n - 10497) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_10625 ⟨n - 10625, by omega⟩
          have heq : 10625 + (n - 10625) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 11009
      · by_cases hcut : n < 10881
        · have h := check_10753 ⟨n - 10753, by omega⟩
          have heq : 10753 + (n - 10753) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_10881 ⟨n - 10881, by omega⟩
          have heq : 10881 + (n - 10881) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 11137
        · have h := check_11009 ⟨n - 11009, by omega⟩
          have heq : 11009 + (n - 11009) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_11137 ⟨n - 11137, by omega⟩
          have heq : 11137 + (n - 11137) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 11777
    · by_cases hcut : n < 11521
      · by_cases hcut : n < 11393
        · have h := check_11265 ⟨n - 11265, by omega⟩
          have heq : 11265 + (n - 11265) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_11393 ⟨n - 11393, by omega⟩
          have heq : 11393 + (n - 11393) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 11649
        · have h := check_11521 ⟨n - 11521, by omega⟩
          have heq : 11521 + (n - 11521) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_11649 ⟨n - 11649, by omega⟩
          have heq : 11649 + (n - 11649) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 12033
      · by_cases hcut : n < 11905
        · have h := check_11777 ⟨n - 11777, by omega⟩
          have heq : 11777 + (n - 11777) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_11905 ⟨n - 11905, by omega⟩
          have heq : 11905 + (n - 11905) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 12161
        · have h := check_12033 ⟨n - 12033, by omega⟩
          have heq : 12033 + (n - 12033) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_12161 ⟨n - 12161, by omega⟩
          have heq : 12161 + (n - 12161) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
