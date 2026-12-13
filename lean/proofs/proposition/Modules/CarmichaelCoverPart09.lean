import CarmichaelCoverDefinitions

private theorem check_16385 :
    ∀ i : Fin 128, (16385 + i.val = 6) ∨
      ¬ sexticValue (16385 + i.val) ∣ sexticCover (16385 + i.val) := by
  decide +kernel

private theorem check_16513 :
    ∀ i : Fin 128, (16513 + i.val = 6) ∨
      ¬ sexticValue (16513 + i.val) ∣ sexticCover (16513 + i.val) := by
  decide +kernel

private theorem check_16641 :
    ∀ i : Fin 128, (16641 + i.val = 6) ∨
      ¬ sexticValue (16641 + i.val) ∣ sexticCover (16641 + i.val) := by
  decide +kernel

private theorem check_16769 :
    ∀ i : Fin 128, (16769 + i.val = 6) ∨
      ¬ sexticValue (16769 + i.val) ∣ sexticCover (16769 + i.val) := by
  decide +kernel

private theorem check_16897 :
    ∀ i : Fin 128, (16897 + i.val = 6) ∨
      ¬ sexticValue (16897 + i.val) ∣ sexticCover (16897 + i.val) := by
  decide +kernel

private theorem check_17025 :
    ∀ i : Fin 128, (17025 + i.val = 6) ∨
      ¬ sexticValue (17025 + i.val) ∣ sexticCover (17025 + i.val) := by
  decide +kernel

private theorem check_17153 :
    ∀ i : Fin 128, (17153 + i.val = 6) ∨
      ¬ sexticValue (17153 + i.val) ∣ sexticCover (17153 + i.val) := by
  decide +kernel

private theorem check_17281 :
    ∀ i : Fin 128, (17281 + i.val = 6) ∨
      ¬ sexticValue (17281 + i.val) ∣ sexticCover (17281 + i.val) := by
  decide +kernel

private theorem check_17409 :
    ∀ i : Fin 128, (17409 + i.val = 6) ∨
      ¬ sexticValue (17409 + i.val) ∣ sexticCover (17409 + i.val) := by
  decide +kernel

private theorem check_17537 :
    ∀ i : Fin 128, (17537 + i.val = 6) ∨
      ¬ sexticValue (17537 + i.val) ∣ sexticCover (17537 + i.val) := by
  decide +kernel

private theorem check_17665 :
    ∀ i : Fin 128, (17665 + i.val = 6) ∨
      ¬ sexticValue (17665 + i.val) ∣ sexticCover (17665 + i.val) := by
  decide +kernel

private theorem check_17793 :
    ∀ i : Fin 128, (17793 + i.val = 6) ∨
      ¬ sexticValue (17793 + i.val) ∣ sexticCover (17793 + i.val) := by
  decide +kernel

private theorem check_17921 :
    ∀ i : Fin 128, (17921 + i.val = 6) ∨
      ¬ sexticValue (17921 + i.val) ∣ sexticCover (17921 + i.val) := by
  decide +kernel

private theorem check_18049 :
    ∀ i : Fin 128, (18049 + i.val = 6) ∨
      ¬ sexticValue (18049 + i.val) ∣ sexticCover (18049 + i.val) := by
  decide +kernel

private theorem check_18177 :
    ∀ i : Fin 128, (18177 + i.val = 6) ∨
      ¬ sexticValue (18177 + i.val) ∣ sexticCover (18177 + i.val) := by
  decide +kernel

private theorem check_18305 :
    ∀ i : Fin 128, (18305 + i.val = 6) ∨
      ¬ sexticValue (18305 + i.val) ∣ sexticCover (18305 + i.val) := by
  decide +kernel

theorem sextic_cover_part_16385 {n : ℕ} (lo : 16385 ≤ n) (hi : n < 18433)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 17409
  · by_cases hcut : n < 16897
    · by_cases hcut : n < 16641
      · by_cases hcut : n < 16513
        · have h := check_16385 ⟨n - 16385, by omega⟩
          have heq : 16385 + (n - 16385) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_16513 ⟨n - 16513, by omega⟩
          have heq : 16513 + (n - 16513) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 16769
        · have h := check_16641 ⟨n - 16641, by omega⟩
          have heq : 16641 + (n - 16641) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_16769 ⟨n - 16769, by omega⟩
          have heq : 16769 + (n - 16769) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 17153
      · by_cases hcut : n < 17025
        · have h := check_16897 ⟨n - 16897, by omega⟩
          have heq : 16897 + (n - 16897) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_17025 ⟨n - 17025, by omega⟩
          have heq : 17025 + (n - 17025) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 17281
        · have h := check_17153 ⟨n - 17153, by omega⟩
          have heq : 17153 + (n - 17153) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_17281 ⟨n - 17281, by omega⟩
          have heq : 17281 + (n - 17281) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 17921
    · by_cases hcut : n < 17665
      · by_cases hcut : n < 17537
        · have h := check_17409 ⟨n - 17409, by omega⟩
          have heq : 17409 + (n - 17409) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_17537 ⟨n - 17537, by omega⟩
          have heq : 17537 + (n - 17537) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 17793
        · have h := check_17665 ⟨n - 17665, by omega⟩
          have heq : 17665 + (n - 17665) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_17793 ⟨n - 17793, by omega⟩
          have heq : 17793 + (n - 17793) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 18177
      · by_cases hcut : n < 18049
        · have h := check_17921 ⟨n - 17921, by omega⟩
          have heq : 17921 + (n - 17921) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_18049 ⟨n - 18049, by omega⟩
          have heq : 18049 + (n - 18049) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 18305
        · have h := check_18177 ⟨n - 18177, by omega⟩
          have heq : 18177 + (n - 18177) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_18305 ⟨n - 18305, by omega⟩
          have heq : 18305 + (n - 18305) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
