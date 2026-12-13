import CarmichaelCoverDefinitions

private theorem check_1 :
    ∀ i : Fin 128, (1 + i.val = 6) ∨
      ¬ sexticValue (1 + i.val) ∣ sexticCover (1 + i.val) := by
  decide +kernel

private theorem check_129 :
    ∀ i : Fin 128, (129 + i.val = 6) ∨
      ¬ sexticValue (129 + i.val) ∣ sexticCover (129 + i.val) := by
  decide +kernel

private theorem check_257 :
    ∀ i : Fin 128, (257 + i.val = 6) ∨
      ¬ sexticValue (257 + i.val) ∣ sexticCover (257 + i.val) := by
  decide +kernel

private theorem check_385 :
    ∀ i : Fin 128, (385 + i.val = 6) ∨
      ¬ sexticValue (385 + i.val) ∣ sexticCover (385 + i.val) := by
  decide +kernel

private theorem check_513 :
    ∀ i : Fin 128, (513 + i.val = 6) ∨
      ¬ sexticValue (513 + i.val) ∣ sexticCover (513 + i.val) := by
  decide +kernel

private theorem check_641 :
    ∀ i : Fin 128, (641 + i.val = 6) ∨
      ¬ sexticValue (641 + i.val) ∣ sexticCover (641 + i.val) := by
  decide +kernel

private theorem check_769 :
    ∀ i : Fin 128, (769 + i.val = 6) ∨
      ¬ sexticValue (769 + i.val) ∣ sexticCover (769 + i.val) := by
  decide +kernel

private theorem check_897 :
    ∀ i : Fin 128, (897 + i.val = 6) ∨
      ¬ sexticValue (897 + i.val) ∣ sexticCover (897 + i.val) := by
  decide +kernel

private theorem check_1025 :
    ∀ i : Fin 128, (1025 + i.val = 6) ∨
      ¬ sexticValue (1025 + i.val) ∣ sexticCover (1025 + i.val) := by
  decide +kernel

private theorem check_1153 :
    ∀ i : Fin 128, (1153 + i.val = 6) ∨
      ¬ sexticValue (1153 + i.val) ∣ sexticCover (1153 + i.val) := by
  decide +kernel

private theorem check_1281 :
    ∀ i : Fin 128, (1281 + i.val = 6) ∨
      ¬ sexticValue (1281 + i.val) ∣ sexticCover (1281 + i.val) := by
  decide +kernel

private theorem check_1409 :
    ∀ i : Fin 128, (1409 + i.val = 6) ∨
      ¬ sexticValue (1409 + i.val) ∣ sexticCover (1409 + i.val) := by
  decide +kernel

private theorem check_1537 :
    ∀ i : Fin 128, (1537 + i.val = 6) ∨
      ¬ sexticValue (1537 + i.val) ∣ sexticCover (1537 + i.val) := by
  decide +kernel

private theorem check_1665 :
    ∀ i : Fin 128, (1665 + i.val = 6) ∨
      ¬ sexticValue (1665 + i.val) ∣ sexticCover (1665 + i.val) := by
  decide +kernel

private theorem check_1793 :
    ∀ i : Fin 128, (1793 + i.val = 6) ∨
      ¬ sexticValue (1793 + i.val) ∣ sexticCover (1793 + i.val) := by
  decide +kernel

private theorem check_1921 :
    ∀ i : Fin 128, (1921 + i.val = 6) ∨
      ¬ sexticValue (1921 + i.val) ∣ sexticCover (1921 + i.val) := by
  decide +kernel

theorem sextic_cover_part_1 {n : ℕ} (lo : 1 ≤ n) (hi : n < 2049)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 1025
  · by_cases hcut : n < 513
    · by_cases hcut : n < 257
      · by_cases hcut : n < 129
        · have h := check_1 ⟨n - 1, by omega⟩
          have heq : 1 + (n - 1) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_129 ⟨n - 129, by omega⟩
          have heq : 129 + (n - 129) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 385
        · have h := check_257 ⟨n - 257, by omega⟩
          have heq : 257 + (n - 257) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_385 ⟨n - 385, by omega⟩
          have heq : 385 + (n - 385) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 769
      · by_cases hcut : n < 641
        · have h := check_513 ⟨n - 513, by omega⟩
          have heq : 513 + (n - 513) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_641 ⟨n - 641, by omega⟩
          have heq : 641 + (n - 641) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 897
        · have h := check_769 ⟨n - 769, by omega⟩
          have heq : 769 + (n - 769) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_897 ⟨n - 897, by omega⟩
          have heq : 897 + (n - 897) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 1537
    · by_cases hcut : n < 1281
      · by_cases hcut : n < 1153
        · have h := check_1025 ⟨n - 1025, by omega⟩
          have heq : 1025 + (n - 1025) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_1153 ⟨n - 1153, by omega⟩
          have heq : 1153 + (n - 1153) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 1409
        · have h := check_1281 ⟨n - 1281, by omega⟩
          have heq : 1281 + (n - 1281) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_1409 ⟨n - 1409, by omega⟩
          have heq : 1409 + (n - 1409) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 1793
      · by_cases hcut : n < 1665
        · have h := check_1537 ⟨n - 1537, by omega⟩
          have heq : 1537 + (n - 1537) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_1665 ⟨n - 1665, by omega⟩
          have heq : 1665 + (n - 1665) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 1921
        · have h := check_1793 ⟨n - 1793, by omega⟩
          have heq : 1793 + (n - 1793) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_1921 ⟨n - 1921, by omega⟩
          have heq : 1921 + (n - 1921) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
