import CarmichaelCoverDefinitions

private theorem check_34817 :
    ∀ i : Fin 128, (34817 + i.val = 6) ∨
      ¬ sexticValue (34817 + i.val) ∣ sexticCover (34817 + i.val) := by
  decide +kernel

private theorem check_34945 :
    ∀ i : Fin 128, (34945 + i.val = 6) ∨
      ¬ sexticValue (34945 + i.val) ∣ sexticCover (34945 + i.val) := by
  decide +kernel

private theorem check_35073 :
    ∀ i : Fin 128, (35073 + i.val = 6) ∨
      ¬ sexticValue (35073 + i.val) ∣ sexticCover (35073 + i.val) := by
  decide +kernel

private theorem check_35201 :
    ∀ i : Fin 128, (35201 + i.val = 6) ∨
      ¬ sexticValue (35201 + i.val) ∣ sexticCover (35201 + i.val) := by
  decide +kernel

private theorem check_35329 :
    ∀ i : Fin 128, (35329 + i.val = 6) ∨
      ¬ sexticValue (35329 + i.val) ∣ sexticCover (35329 + i.val) := by
  decide +kernel

private theorem check_35457 :
    ∀ i : Fin 128, (35457 + i.val = 6) ∨
      ¬ sexticValue (35457 + i.val) ∣ sexticCover (35457 + i.val) := by
  decide +kernel

private theorem check_35585 :
    ∀ i : Fin 128, (35585 + i.val = 6) ∨
      ¬ sexticValue (35585 + i.val) ∣ sexticCover (35585 + i.val) := by
  decide +kernel

private theorem check_35713 :
    ∀ i : Fin 128, (35713 + i.val = 6) ∨
      ¬ sexticValue (35713 + i.val) ∣ sexticCover (35713 + i.val) := by
  decide +kernel

private theorem check_35841 :
    ∀ i : Fin 128, (35841 + i.val = 6) ∨
      ¬ sexticValue (35841 + i.val) ∣ sexticCover (35841 + i.val) := by
  decide +kernel

private theorem check_35969 :
    ∀ i : Fin 128, (35969 + i.val = 6) ∨
      ¬ sexticValue (35969 + i.val) ∣ sexticCover (35969 + i.val) := by
  decide +kernel

private theorem check_36097 :
    ∀ i : Fin 128, (36097 + i.val = 6) ∨
      ¬ sexticValue (36097 + i.val) ∣ sexticCover (36097 + i.val) := by
  decide +kernel

private theorem check_36225 :
    ∀ i : Fin 128, (36225 + i.val = 6) ∨
      ¬ sexticValue (36225 + i.val) ∣ sexticCover (36225 + i.val) := by
  decide +kernel

private theorem check_36353 :
    ∀ i : Fin 128, (36353 + i.val = 6) ∨
      ¬ sexticValue (36353 + i.val) ∣ sexticCover (36353 + i.val) := by
  decide +kernel

private theorem check_36481 :
    ∀ i : Fin 128, (36481 + i.val = 6) ∨
      ¬ sexticValue (36481 + i.val) ∣ sexticCover (36481 + i.val) := by
  decide +kernel

private theorem check_36609 :
    ∀ i : Fin 128, (36609 + i.val = 6) ∨
      ¬ sexticValue (36609 + i.val) ∣ sexticCover (36609 + i.val) := by
  decide +kernel

private theorem check_36737 :
    ∀ i : Fin 128, (36737 + i.val = 6) ∨
      ¬ sexticValue (36737 + i.val) ∣ sexticCover (36737 + i.val) := by
  decide +kernel

theorem sextic_cover_part_34817 {n : ℕ} (lo : 34817 ≤ n) (hi : n < 36865)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 35841
  · by_cases hcut : n < 35329
    · by_cases hcut : n < 35073
      · by_cases hcut : n < 34945
        · have h := check_34817 ⟨n - 34817, by omega⟩
          have heq : 34817 + (n - 34817) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_34945 ⟨n - 34945, by omega⟩
          have heq : 34945 + (n - 34945) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 35201
        · have h := check_35073 ⟨n - 35073, by omega⟩
          have heq : 35073 + (n - 35073) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_35201 ⟨n - 35201, by omega⟩
          have heq : 35201 + (n - 35201) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 35585
      · by_cases hcut : n < 35457
        · have h := check_35329 ⟨n - 35329, by omega⟩
          have heq : 35329 + (n - 35329) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_35457 ⟨n - 35457, by omega⟩
          have heq : 35457 + (n - 35457) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 35713
        · have h := check_35585 ⟨n - 35585, by omega⟩
          have heq : 35585 + (n - 35585) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_35713 ⟨n - 35713, by omega⟩
          have heq : 35713 + (n - 35713) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 36353
    · by_cases hcut : n < 36097
      · by_cases hcut : n < 35969
        · have h := check_35841 ⟨n - 35841, by omega⟩
          have heq : 35841 + (n - 35841) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_35969 ⟨n - 35969, by omega⟩
          have heq : 35969 + (n - 35969) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 36225
        · have h := check_36097 ⟨n - 36097, by omega⟩
          have heq : 36097 + (n - 36097) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_36225 ⟨n - 36225, by omega⟩
          have heq : 36225 + (n - 36225) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 36609
      · by_cases hcut : n < 36481
        · have h := check_36353 ⟨n - 36353, by omega⟩
          have heq : 36353 + (n - 36353) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_36481 ⟨n - 36481, by omega⟩
          have heq : 36481 + (n - 36481) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 36737
        · have h := check_36609 ⟨n - 36609, by omega⟩
          have heq : 36609 + (n - 36609) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_36737 ⟨n - 36737, by omega⟩
          have heq : 36737 + (n - 36737) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
