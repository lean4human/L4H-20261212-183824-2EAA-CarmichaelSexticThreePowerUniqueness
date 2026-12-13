import CarmichaelCoverDefinitions

private theorem check_32769 :
    ∀ i : Fin 128, (32769 + i.val = 6) ∨
      ¬ sexticValue (32769 + i.val) ∣ sexticCover (32769 + i.val) := by
  decide +kernel

private theorem check_32897 :
    ∀ i : Fin 128, (32897 + i.val = 6) ∨
      ¬ sexticValue (32897 + i.val) ∣ sexticCover (32897 + i.val) := by
  decide +kernel

private theorem check_33025 :
    ∀ i : Fin 128, (33025 + i.val = 6) ∨
      ¬ sexticValue (33025 + i.val) ∣ sexticCover (33025 + i.val) := by
  decide +kernel

private theorem check_33153 :
    ∀ i : Fin 128, (33153 + i.val = 6) ∨
      ¬ sexticValue (33153 + i.val) ∣ sexticCover (33153 + i.val) := by
  decide +kernel

private theorem check_33281 :
    ∀ i : Fin 128, (33281 + i.val = 6) ∨
      ¬ sexticValue (33281 + i.val) ∣ sexticCover (33281 + i.val) := by
  decide +kernel

private theorem check_33409 :
    ∀ i : Fin 128, (33409 + i.val = 6) ∨
      ¬ sexticValue (33409 + i.val) ∣ sexticCover (33409 + i.val) := by
  decide +kernel

private theorem check_33537 :
    ∀ i : Fin 128, (33537 + i.val = 6) ∨
      ¬ sexticValue (33537 + i.val) ∣ sexticCover (33537 + i.val) := by
  decide +kernel

private theorem check_33665 :
    ∀ i : Fin 128, (33665 + i.val = 6) ∨
      ¬ sexticValue (33665 + i.val) ∣ sexticCover (33665 + i.val) := by
  decide +kernel

private theorem check_33793 :
    ∀ i : Fin 128, (33793 + i.val = 6) ∨
      ¬ sexticValue (33793 + i.val) ∣ sexticCover (33793 + i.val) := by
  decide +kernel

private theorem check_33921 :
    ∀ i : Fin 128, (33921 + i.val = 6) ∨
      ¬ sexticValue (33921 + i.val) ∣ sexticCover (33921 + i.val) := by
  decide +kernel

private theorem check_34049 :
    ∀ i : Fin 128, (34049 + i.val = 6) ∨
      ¬ sexticValue (34049 + i.val) ∣ sexticCover (34049 + i.val) := by
  decide +kernel

private theorem check_34177 :
    ∀ i : Fin 128, (34177 + i.val = 6) ∨
      ¬ sexticValue (34177 + i.val) ∣ sexticCover (34177 + i.val) := by
  decide +kernel

private theorem check_34305 :
    ∀ i : Fin 128, (34305 + i.val = 6) ∨
      ¬ sexticValue (34305 + i.val) ∣ sexticCover (34305 + i.val) := by
  decide +kernel

private theorem check_34433 :
    ∀ i : Fin 128, (34433 + i.val = 6) ∨
      ¬ sexticValue (34433 + i.val) ∣ sexticCover (34433 + i.val) := by
  decide +kernel

private theorem check_34561 :
    ∀ i : Fin 128, (34561 + i.val = 6) ∨
      ¬ sexticValue (34561 + i.val) ∣ sexticCover (34561 + i.val) := by
  decide +kernel

private theorem check_34689 :
    ∀ i : Fin 128, (34689 + i.val = 6) ∨
      ¬ sexticValue (34689 + i.val) ∣ sexticCover (34689 + i.val) := by
  decide +kernel

theorem sextic_cover_part_32769 {n : ℕ} (lo : 32769 ≤ n) (hi : n < 34817)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 33793
  · by_cases hcut : n < 33281
    · by_cases hcut : n < 33025
      · by_cases hcut : n < 32897
        · have h := check_32769 ⟨n - 32769, by omega⟩
          have heq : 32769 + (n - 32769) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_32897 ⟨n - 32897, by omega⟩
          have heq : 32897 + (n - 32897) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 33153
        · have h := check_33025 ⟨n - 33025, by omega⟩
          have heq : 33025 + (n - 33025) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_33153 ⟨n - 33153, by omega⟩
          have heq : 33153 + (n - 33153) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 33537
      · by_cases hcut : n < 33409
        · have h := check_33281 ⟨n - 33281, by omega⟩
          have heq : 33281 + (n - 33281) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_33409 ⟨n - 33409, by omega⟩
          have heq : 33409 + (n - 33409) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 33665
        · have h := check_33537 ⟨n - 33537, by omega⟩
          have heq : 33537 + (n - 33537) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_33665 ⟨n - 33665, by omega⟩
          have heq : 33665 + (n - 33665) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 34305
    · by_cases hcut : n < 34049
      · by_cases hcut : n < 33921
        · have h := check_33793 ⟨n - 33793, by omega⟩
          have heq : 33793 + (n - 33793) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_33921 ⟨n - 33921, by omega⟩
          have heq : 33921 + (n - 33921) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 34177
        · have h := check_34049 ⟨n - 34049, by omega⟩
          have heq : 34049 + (n - 34049) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_34177 ⟨n - 34177, by omega⟩
          have heq : 34177 + (n - 34177) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 34561
      · by_cases hcut : n < 34433
        · have h := check_34305 ⟨n - 34305, by omega⟩
          have heq : 34305 + (n - 34305) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_34433 ⟨n - 34433, by omega⟩
          have heq : 34433 + (n - 34433) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 34689
        · have h := check_34561 ⟨n - 34561, by omega⟩
          have heq : 34561 + (n - 34561) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_34689 ⟨n - 34689, by omega⟩
          have heq : 34689 + (n - 34689) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
