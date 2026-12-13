import CarmichaelCoverDefinitions

private theorem check_30721 :
    ∀ i : Fin 128, (30721 + i.val = 6) ∨
      ¬ sexticValue (30721 + i.val) ∣ sexticCover (30721 + i.val) := by
  decide +kernel

private theorem check_30849 :
    ∀ i : Fin 128, (30849 + i.val = 6) ∨
      ¬ sexticValue (30849 + i.val) ∣ sexticCover (30849 + i.val) := by
  decide +kernel

private theorem check_30977 :
    ∀ i : Fin 128, (30977 + i.val = 6) ∨
      ¬ sexticValue (30977 + i.val) ∣ sexticCover (30977 + i.val) := by
  decide +kernel

private theorem check_31105 :
    ∀ i : Fin 128, (31105 + i.val = 6) ∨
      ¬ sexticValue (31105 + i.val) ∣ sexticCover (31105 + i.val) := by
  decide +kernel

private theorem check_31233 :
    ∀ i : Fin 128, (31233 + i.val = 6) ∨
      ¬ sexticValue (31233 + i.val) ∣ sexticCover (31233 + i.val) := by
  decide +kernel

private theorem check_31361 :
    ∀ i : Fin 128, (31361 + i.val = 6) ∨
      ¬ sexticValue (31361 + i.val) ∣ sexticCover (31361 + i.val) := by
  decide +kernel

private theorem check_31489 :
    ∀ i : Fin 128, (31489 + i.val = 6) ∨
      ¬ sexticValue (31489 + i.val) ∣ sexticCover (31489 + i.val) := by
  decide +kernel

private theorem check_31617 :
    ∀ i : Fin 128, (31617 + i.val = 6) ∨
      ¬ sexticValue (31617 + i.val) ∣ sexticCover (31617 + i.val) := by
  decide +kernel

private theorem check_31745 :
    ∀ i : Fin 128, (31745 + i.val = 6) ∨
      ¬ sexticValue (31745 + i.val) ∣ sexticCover (31745 + i.val) := by
  decide +kernel

private theorem check_31873 :
    ∀ i : Fin 128, (31873 + i.val = 6) ∨
      ¬ sexticValue (31873 + i.val) ∣ sexticCover (31873 + i.val) := by
  decide +kernel

private theorem check_32001 :
    ∀ i : Fin 128, (32001 + i.val = 6) ∨
      ¬ sexticValue (32001 + i.val) ∣ sexticCover (32001 + i.val) := by
  decide +kernel

private theorem check_32129 :
    ∀ i : Fin 128, (32129 + i.val = 6) ∨
      ¬ sexticValue (32129 + i.val) ∣ sexticCover (32129 + i.val) := by
  decide +kernel

private theorem check_32257 :
    ∀ i : Fin 128, (32257 + i.val = 6) ∨
      ¬ sexticValue (32257 + i.val) ∣ sexticCover (32257 + i.val) := by
  decide +kernel

private theorem check_32385 :
    ∀ i : Fin 128, (32385 + i.val = 6) ∨
      ¬ sexticValue (32385 + i.val) ∣ sexticCover (32385 + i.val) := by
  decide +kernel

private theorem check_32513 :
    ∀ i : Fin 128, (32513 + i.val = 6) ∨
      ¬ sexticValue (32513 + i.val) ∣ sexticCover (32513 + i.val) := by
  decide +kernel

private theorem check_32641 :
    ∀ i : Fin 128, (32641 + i.val = 6) ∨
      ¬ sexticValue (32641 + i.val) ∣ sexticCover (32641 + i.val) := by
  decide +kernel

theorem sextic_cover_part_30721 {n : ℕ} (lo : 30721 ≤ n) (hi : n < 32769)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 31745
  · by_cases hcut : n < 31233
    · by_cases hcut : n < 30977
      · by_cases hcut : n < 30849
        · have h := check_30721 ⟨n - 30721, by omega⟩
          have heq : 30721 + (n - 30721) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_30849 ⟨n - 30849, by omega⟩
          have heq : 30849 + (n - 30849) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 31105
        · have h := check_30977 ⟨n - 30977, by omega⟩
          have heq : 30977 + (n - 30977) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_31105 ⟨n - 31105, by omega⟩
          have heq : 31105 + (n - 31105) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 31489
      · by_cases hcut : n < 31361
        · have h := check_31233 ⟨n - 31233, by omega⟩
          have heq : 31233 + (n - 31233) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_31361 ⟨n - 31361, by omega⟩
          have heq : 31361 + (n - 31361) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 31617
        · have h := check_31489 ⟨n - 31489, by omega⟩
          have heq : 31489 + (n - 31489) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_31617 ⟨n - 31617, by omega⟩
          have heq : 31617 + (n - 31617) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 32257
    · by_cases hcut : n < 32001
      · by_cases hcut : n < 31873
        · have h := check_31745 ⟨n - 31745, by omega⟩
          have heq : 31745 + (n - 31745) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_31873 ⟨n - 31873, by omega⟩
          have heq : 31873 + (n - 31873) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 32129
        · have h := check_32001 ⟨n - 32001, by omega⟩
          have heq : 32001 + (n - 32001) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_32129 ⟨n - 32129, by omega⟩
          have heq : 32129 + (n - 32129) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 32513
      · by_cases hcut : n < 32385
        · have h := check_32257 ⟨n - 32257, by omega⟩
          have heq : 32257 + (n - 32257) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_32385 ⟨n - 32385, by omega⟩
          have heq : 32385 + (n - 32385) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 32641
        · have h := check_32513 ⟨n - 32513, by omega⟩
          have heq : 32513 + (n - 32513) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_32641 ⟨n - 32641, by omega⟩
          have heq : 32641 + (n - 32641) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
