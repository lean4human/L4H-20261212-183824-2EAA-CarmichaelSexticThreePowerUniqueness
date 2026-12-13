import CarmichaelCoverDefinitions

private theorem check_14337 :
    ∀ i : Fin 128, (14337 + i.val = 6) ∨
      ¬ sexticValue (14337 + i.val) ∣ sexticCover (14337 + i.val) := by
  decide +kernel

private theorem check_14465 :
    ∀ i : Fin 128, (14465 + i.val = 6) ∨
      ¬ sexticValue (14465 + i.val) ∣ sexticCover (14465 + i.val) := by
  decide +kernel

private theorem check_14593 :
    ∀ i : Fin 128, (14593 + i.val = 6) ∨
      ¬ sexticValue (14593 + i.val) ∣ sexticCover (14593 + i.val) := by
  decide +kernel

private theorem check_14721 :
    ∀ i : Fin 128, (14721 + i.val = 6) ∨
      ¬ sexticValue (14721 + i.val) ∣ sexticCover (14721 + i.val) := by
  decide +kernel

private theorem check_14849 :
    ∀ i : Fin 128, (14849 + i.val = 6) ∨
      ¬ sexticValue (14849 + i.val) ∣ sexticCover (14849 + i.val) := by
  decide +kernel

private theorem check_14977 :
    ∀ i : Fin 128, (14977 + i.val = 6) ∨
      ¬ sexticValue (14977 + i.val) ∣ sexticCover (14977 + i.val) := by
  decide +kernel

private theorem check_15105 :
    ∀ i : Fin 128, (15105 + i.val = 6) ∨
      ¬ sexticValue (15105 + i.val) ∣ sexticCover (15105 + i.val) := by
  decide +kernel

private theorem check_15233 :
    ∀ i : Fin 128, (15233 + i.val = 6) ∨
      ¬ sexticValue (15233 + i.val) ∣ sexticCover (15233 + i.val) := by
  decide +kernel

private theorem check_15361 :
    ∀ i : Fin 128, (15361 + i.val = 6) ∨
      ¬ sexticValue (15361 + i.val) ∣ sexticCover (15361 + i.val) := by
  decide +kernel

private theorem check_15489 :
    ∀ i : Fin 128, (15489 + i.val = 6) ∨
      ¬ sexticValue (15489 + i.val) ∣ sexticCover (15489 + i.val) := by
  decide +kernel

private theorem check_15617 :
    ∀ i : Fin 128, (15617 + i.val = 6) ∨
      ¬ sexticValue (15617 + i.val) ∣ sexticCover (15617 + i.val) := by
  decide +kernel

private theorem check_15745 :
    ∀ i : Fin 128, (15745 + i.val = 6) ∨
      ¬ sexticValue (15745 + i.val) ∣ sexticCover (15745 + i.val) := by
  decide +kernel

private theorem check_15873 :
    ∀ i : Fin 128, (15873 + i.val = 6) ∨
      ¬ sexticValue (15873 + i.val) ∣ sexticCover (15873 + i.val) := by
  decide +kernel

private theorem check_16001 :
    ∀ i : Fin 128, (16001 + i.val = 6) ∨
      ¬ sexticValue (16001 + i.val) ∣ sexticCover (16001 + i.val) := by
  decide +kernel

private theorem check_16129 :
    ∀ i : Fin 128, (16129 + i.val = 6) ∨
      ¬ sexticValue (16129 + i.val) ∣ sexticCover (16129 + i.val) := by
  decide +kernel

private theorem check_16257 :
    ∀ i : Fin 128, (16257 + i.val = 6) ∨
      ¬ sexticValue (16257 + i.val) ∣ sexticCover (16257 + i.val) := by
  decide +kernel

theorem sextic_cover_part_14337 {n : ℕ} (lo : 14337 ≤ n) (hi : n < 16385)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 15361
  · by_cases hcut : n < 14849
    · by_cases hcut : n < 14593
      · by_cases hcut : n < 14465
        · have h := check_14337 ⟨n - 14337, by omega⟩
          have heq : 14337 + (n - 14337) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_14465 ⟨n - 14465, by omega⟩
          have heq : 14465 + (n - 14465) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 14721
        · have h := check_14593 ⟨n - 14593, by omega⟩
          have heq : 14593 + (n - 14593) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_14721 ⟨n - 14721, by omega⟩
          have heq : 14721 + (n - 14721) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 15105
      · by_cases hcut : n < 14977
        · have h := check_14849 ⟨n - 14849, by omega⟩
          have heq : 14849 + (n - 14849) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_14977 ⟨n - 14977, by omega⟩
          have heq : 14977 + (n - 14977) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 15233
        · have h := check_15105 ⟨n - 15105, by omega⟩
          have heq : 15105 + (n - 15105) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_15233 ⟨n - 15233, by omega⟩
          have heq : 15233 + (n - 15233) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 15873
    · by_cases hcut : n < 15617
      · by_cases hcut : n < 15489
        · have h := check_15361 ⟨n - 15361, by omega⟩
          have heq : 15361 + (n - 15361) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_15489 ⟨n - 15489, by omega⟩
          have heq : 15489 + (n - 15489) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 15745
        · have h := check_15617 ⟨n - 15617, by omega⟩
          have heq : 15617 + (n - 15617) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_15745 ⟨n - 15745, by omega⟩
          have heq : 15745 + (n - 15745) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 16129
      · by_cases hcut : n < 16001
        · have h := check_15873 ⟨n - 15873, by omega⟩
          have heq : 15873 + (n - 15873) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_16001 ⟨n - 16001, by omega⟩
          have heq : 16001 + (n - 16001) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 16257
        · have h := check_16129 ⟨n - 16129, by omega⟩
          have heq : 16129 + (n - 16129) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_16257 ⟨n - 16257, by omega⟩
          have heq : 16257 + (n - 16257) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
