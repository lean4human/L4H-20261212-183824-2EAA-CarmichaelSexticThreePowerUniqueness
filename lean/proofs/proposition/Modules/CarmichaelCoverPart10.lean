import CarmichaelCoverDefinitions

private theorem check_18433 :
    ∀ i : Fin 128, (18433 + i.val = 6) ∨
      ¬ sexticValue (18433 + i.val) ∣ sexticCover (18433 + i.val) := by
  decide +kernel

private theorem check_18561 :
    ∀ i : Fin 128, (18561 + i.val = 6) ∨
      ¬ sexticValue (18561 + i.val) ∣ sexticCover (18561 + i.val) := by
  decide +kernel

private theorem check_18689 :
    ∀ i : Fin 128, (18689 + i.val = 6) ∨
      ¬ sexticValue (18689 + i.val) ∣ sexticCover (18689 + i.val) := by
  decide +kernel

private theorem check_18817 :
    ∀ i : Fin 128, (18817 + i.val = 6) ∨
      ¬ sexticValue (18817 + i.val) ∣ sexticCover (18817 + i.val) := by
  decide +kernel

private theorem check_18945 :
    ∀ i : Fin 128, (18945 + i.val = 6) ∨
      ¬ sexticValue (18945 + i.val) ∣ sexticCover (18945 + i.val) := by
  decide +kernel

private theorem check_19073 :
    ∀ i : Fin 128, (19073 + i.val = 6) ∨
      ¬ sexticValue (19073 + i.val) ∣ sexticCover (19073 + i.val) := by
  decide +kernel

private theorem check_19201 :
    ∀ i : Fin 128, (19201 + i.val = 6) ∨
      ¬ sexticValue (19201 + i.val) ∣ sexticCover (19201 + i.val) := by
  decide +kernel

private theorem check_19329 :
    ∀ i : Fin 128, (19329 + i.val = 6) ∨
      ¬ sexticValue (19329 + i.val) ∣ sexticCover (19329 + i.val) := by
  decide +kernel

private theorem check_19457 :
    ∀ i : Fin 128, (19457 + i.val = 6) ∨
      ¬ sexticValue (19457 + i.val) ∣ sexticCover (19457 + i.val) := by
  decide +kernel

private theorem check_19585 :
    ∀ i : Fin 128, (19585 + i.val = 6) ∨
      ¬ sexticValue (19585 + i.val) ∣ sexticCover (19585 + i.val) := by
  decide +kernel

private theorem check_19713 :
    ∀ i : Fin 128, (19713 + i.val = 6) ∨
      ¬ sexticValue (19713 + i.val) ∣ sexticCover (19713 + i.val) := by
  decide +kernel

private theorem check_19841 :
    ∀ i : Fin 128, (19841 + i.val = 6) ∨
      ¬ sexticValue (19841 + i.val) ∣ sexticCover (19841 + i.val) := by
  decide +kernel

private theorem check_19969 :
    ∀ i : Fin 128, (19969 + i.val = 6) ∨
      ¬ sexticValue (19969 + i.val) ∣ sexticCover (19969 + i.val) := by
  decide +kernel

private theorem check_20097 :
    ∀ i : Fin 128, (20097 + i.val = 6) ∨
      ¬ sexticValue (20097 + i.val) ∣ sexticCover (20097 + i.val) := by
  decide +kernel

private theorem check_20225 :
    ∀ i : Fin 128, (20225 + i.val = 6) ∨
      ¬ sexticValue (20225 + i.val) ∣ sexticCover (20225 + i.val) := by
  decide +kernel

private theorem check_20353 :
    ∀ i : Fin 128, (20353 + i.val = 6) ∨
      ¬ sexticValue (20353 + i.val) ∣ sexticCover (20353 + i.val) := by
  decide +kernel

theorem sextic_cover_part_18433 {n : ℕ} (lo : 18433 ≤ n) (hi : n < 20481)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 19457
  · by_cases hcut : n < 18945
    · by_cases hcut : n < 18689
      · by_cases hcut : n < 18561
        · have h := check_18433 ⟨n - 18433, by omega⟩
          have heq : 18433 + (n - 18433) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_18561 ⟨n - 18561, by omega⟩
          have heq : 18561 + (n - 18561) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 18817
        · have h := check_18689 ⟨n - 18689, by omega⟩
          have heq : 18689 + (n - 18689) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_18817 ⟨n - 18817, by omega⟩
          have heq : 18817 + (n - 18817) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 19201
      · by_cases hcut : n < 19073
        · have h := check_18945 ⟨n - 18945, by omega⟩
          have heq : 18945 + (n - 18945) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_19073 ⟨n - 19073, by omega⟩
          have heq : 19073 + (n - 19073) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 19329
        · have h := check_19201 ⟨n - 19201, by omega⟩
          have heq : 19201 + (n - 19201) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_19329 ⟨n - 19329, by omega⟩
          have heq : 19329 + (n - 19329) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 19969
    · by_cases hcut : n < 19713
      · by_cases hcut : n < 19585
        · have h := check_19457 ⟨n - 19457, by omega⟩
          have heq : 19457 + (n - 19457) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_19585 ⟨n - 19585, by omega⟩
          have heq : 19585 + (n - 19585) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 19841
        · have h := check_19713 ⟨n - 19713, by omega⟩
          have heq : 19713 + (n - 19713) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_19841 ⟨n - 19841, by omega⟩
          have heq : 19841 + (n - 19841) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 20225
      · by_cases hcut : n < 20097
        · have h := check_19969 ⟨n - 19969, by omega⟩
          have heq : 19969 + (n - 19969) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_20097 ⟨n - 20097, by omega⟩
          have heq : 20097 + (n - 20097) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 20353
        · have h := check_20225 ⟨n - 20225, by omega⟩
          have heq : 20225 + (n - 20225) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_20353 ⟨n - 20353, by omega⟩
          have heq : 20353 + (n - 20353) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
