import CarmichaelCoverDefinitions

private theorem check_26625 :
    ∀ i : Fin 128, (26625 + i.val = 6) ∨
      ¬ sexticValue (26625 + i.val) ∣ sexticCover (26625 + i.val) := by
  decide +kernel

private theorem check_26753 :
    ∀ i : Fin 128, (26753 + i.val = 6) ∨
      ¬ sexticValue (26753 + i.val) ∣ sexticCover (26753 + i.val) := by
  decide +kernel

private theorem check_26881 :
    ∀ i : Fin 128, (26881 + i.val = 6) ∨
      ¬ sexticValue (26881 + i.val) ∣ sexticCover (26881 + i.val) := by
  decide +kernel

private theorem check_27009 :
    ∀ i : Fin 128, (27009 + i.val = 6) ∨
      ¬ sexticValue (27009 + i.val) ∣ sexticCover (27009 + i.val) := by
  decide +kernel

private theorem check_27137 :
    ∀ i : Fin 128, (27137 + i.val = 6) ∨
      ¬ sexticValue (27137 + i.val) ∣ sexticCover (27137 + i.val) := by
  decide +kernel

private theorem check_27265 :
    ∀ i : Fin 128, (27265 + i.val = 6) ∨
      ¬ sexticValue (27265 + i.val) ∣ sexticCover (27265 + i.val) := by
  decide +kernel

private theorem check_27393 :
    ∀ i : Fin 128, (27393 + i.val = 6) ∨
      ¬ sexticValue (27393 + i.val) ∣ sexticCover (27393 + i.val) := by
  decide +kernel

private theorem check_27521 :
    ∀ i : Fin 128, (27521 + i.val = 6) ∨
      ¬ sexticValue (27521 + i.val) ∣ sexticCover (27521 + i.val) := by
  decide +kernel

private theorem check_27649 :
    ∀ i : Fin 128, (27649 + i.val = 6) ∨
      ¬ sexticValue (27649 + i.val) ∣ sexticCover (27649 + i.val) := by
  decide +kernel

private theorem check_27777 :
    ∀ i : Fin 128, (27777 + i.val = 6) ∨
      ¬ sexticValue (27777 + i.val) ∣ sexticCover (27777 + i.val) := by
  decide +kernel

private theorem check_27905 :
    ∀ i : Fin 128, (27905 + i.val = 6) ∨
      ¬ sexticValue (27905 + i.val) ∣ sexticCover (27905 + i.val) := by
  decide +kernel

private theorem check_28033 :
    ∀ i : Fin 128, (28033 + i.val = 6) ∨
      ¬ sexticValue (28033 + i.val) ∣ sexticCover (28033 + i.val) := by
  decide +kernel

private theorem check_28161 :
    ∀ i : Fin 128, (28161 + i.val = 6) ∨
      ¬ sexticValue (28161 + i.val) ∣ sexticCover (28161 + i.val) := by
  decide +kernel

private theorem check_28289 :
    ∀ i : Fin 128, (28289 + i.val = 6) ∨
      ¬ sexticValue (28289 + i.val) ∣ sexticCover (28289 + i.val) := by
  decide +kernel

private theorem check_28417 :
    ∀ i : Fin 128, (28417 + i.val = 6) ∨
      ¬ sexticValue (28417 + i.val) ∣ sexticCover (28417 + i.val) := by
  decide +kernel

private theorem check_28545 :
    ∀ i : Fin 128, (28545 + i.val = 6) ∨
      ¬ sexticValue (28545 + i.val) ∣ sexticCover (28545 + i.val) := by
  decide +kernel

theorem sextic_cover_part_26625 {n : ℕ} (lo : 26625 ≤ n) (hi : n < 28673)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 27649
  · by_cases hcut : n < 27137
    · by_cases hcut : n < 26881
      · by_cases hcut : n < 26753
        · have h := check_26625 ⟨n - 26625, by omega⟩
          have heq : 26625 + (n - 26625) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_26753 ⟨n - 26753, by omega⟩
          have heq : 26753 + (n - 26753) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 27009
        · have h := check_26881 ⟨n - 26881, by omega⟩
          have heq : 26881 + (n - 26881) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_27009 ⟨n - 27009, by omega⟩
          have heq : 27009 + (n - 27009) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 27393
      · by_cases hcut : n < 27265
        · have h := check_27137 ⟨n - 27137, by omega⟩
          have heq : 27137 + (n - 27137) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_27265 ⟨n - 27265, by omega⟩
          have heq : 27265 + (n - 27265) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 27521
        · have h := check_27393 ⟨n - 27393, by omega⟩
          have heq : 27393 + (n - 27393) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_27521 ⟨n - 27521, by omega⟩
          have heq : 27521 + (n - 27521) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 28161
    · by_cases hcut : n < 27905
      · by_cases hcut : n < 27777
        · have h := check_27649 ⟨n - 27649, by omega⟩
          have heq : 27649 + (n - 27649) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_27777 ⟨n - 27777, by omega⟩
          have heq : 27777 + (n - 27777) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 28033
        · have h := check_27905 ⟨n - 27905, by omega⟩
          have heq : 27905 + (n - 27905) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_28033 ⟨n - 28033, by omega⟩
          have heq : 28033 + (n - 28033) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 28417
      · by_cases hcut : n < 28289
        · have h := check_28161 ⟨n - 28161, by omega⟩
          have heq : 28161 + (n - 28161) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_28289 ⟨n - 28289, by omega⟩
          have heq : 28289 + (n - 28289) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 28545
        · have h := check_28417 ⟨n - 28417, by omega⟩
          have heq : 28417 + (n - 28417) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_28545 ⟨n - 28545, by omega⟩
          have heq : 28545 + (n - 28545) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
