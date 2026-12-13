import CarmichaelCoverDefinitions

private theorem check_36865 :
    ∀ i : Fin 128, (36865 + i.val = 6) ∨
      ¬ sexticValue (36865 + i.val) ∣ sexticCover (36865 + i.val) := by
  decide +kernel

private theorem check_36993 :
    ∀ i : Fin 128, (36993 + i.val = 6) ∨
      ¬ sexticValue (36993 + i.val) ∣ sexticCover (36993 + i.val) := by
  decide +kernel

private theorem check_37121 :
    ∀ i : Fin 128, (37121 + i.val = 6) ∨
      ¬ sexticValue (37121 + i.val) ∣ sexticCover (37121 + i.val) := by
  decide +kernel

private theorem check_37249 :
    ∀ i : Fin 128, (37249 + i.val = 6) ∨
      ¬ sexticValue (37249 + i.val) ∣ sexticCover (37249 + i.val) := by
  decide +kernel

private theorem check_37377 :
    ∀ i : Fin 128, (37377 + i.val = 6) ∨
      ¬ sexticValue (37377 + i.val) ∣ sexticCover (37377 + i.val) := by
  decide +kernel

private theorem check_37505 :
    ∀ i : Fin 128, (37505 + i.val = 6) ∨
      ¬ sexticValue (37505 + i.val) ∣ sexticCover (37505 + i.val) := by
  decide +kernel

private theorem check_37633 :
    ∀ i : Fin 128, (37633 + i.val = 6) ∨
      ¬ sexticValue (37633 + i.val) ∣ sexticCover (37633 + i.val) := by
  decide +kernel

private theorem check_37761 :
    ∀ i : Fin 128, (37761 + i.val = 6) ∨
      ¬ sexticValue (37761 + i.val) ∣ sexticCover (37761 + i.val) := by
  decide +kernel

private theorem check_37889 :
    ∀ i : Fin 128, (37889 + i.val = 6) ∨
      ¬ sexticValue (37889 + i.val) ∣ sexticCover (37889 + i.val) := by
  decide +kernel

private theorem check_38017 :
    ∀ i : Fin 128, (38017 + i.val = 6) ∨
      ¬ sexticValue (38017 + i.val) ∣ sexticCover (38017 + i.val) := by
  decide +kernel

private theorem check_38145 :
    ∀ i : Fin 128, (38145 + i.val = 6) ∨
      ¬ sexticValue (38145 + i.val) ∣ sexticCover (38145 + i.val) := by
  decide +kernel

private theorem check_38273 :
    ∀ i : Fin 128, (38273 + i.val = 6) ∨
      ¬ sexticValue (38273 + i.val) ∣ sexticCover (38273 + i.val) := by
  decide +kernel

private theorem check_38401 :
    ∀ i : Fin 128, (38401 + i.val = 6) ∨
      ¬ sexticValue (38401 + i.val) ∣ sexticCover (38401 + i.val) := by
  decide +kernel

private theorem check_38529 :
    ∀ i : Fin 128, (38529 + i.val = 6) ∨
      ¬ sexticValue (38529 + i.val) ∣ sexticCover (38529 + i.val) := by
  decide +kernel

private theorem check_38657 :
    ∀ i : Fin 128, (38657 + i.val = 6) ∨
      ¬ sexticValue (38657 + i.val) ∣ sexticCover (38657 + i.val) := by
  decide +kernel

private theorem check_38785 :
    ∀ i : Fin 128, (38785 + i.val = 6) ∨
      ¬ sexticValue (38785 + i.val) ∣ sexticCover (38785 + i.val) := by
  decide +kernel

theorem sextic_cover_part_36865 {n : ℕ} (lo : 36865 ≤ n) (hi : n < 38913)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 37889
  · by_cases hcut : n < 37377
    · by_cases hcut : n < 37121
      · by_cases hcut : n < 36993
        · have h := check_36865 ⟨n - 36865, by omega⟩
          have heq : 36865 + (n - 36865) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_36993 ⟨n - 36993, by omega⟩
          have heq : 36993 + (n - 36993) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 37249
        · have h := check_37121 ⟨n - 37121, by omega⟩
          have heq : 37121 + (n - 37121) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_37249 ⟨n - 37249, by omega⟩
          have heq : 37249 + (n - 37249) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 37633
      · by_cases hcut : n < 37505
        · have h := check_37377 ⟨n - 37377, by omega⟩
          have heq : 37377 + (n - 37377) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_37505 ⟨n - 37505, by omega⟩
          have heq : 37505 + (n - 37505) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 37761
        · have h := check_37633 ⟨n - 37633, by omega⟩
          have heq : 37633 + (n - 37633) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_37761 ⟨n - 37761, by omega⟩
          have heq : 37761 + (n - 37761) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 38401
    · by_cases hcut : n < 38145
      · by_cases hcut : n < 38017
        · have h := check_37889 ⟨n - 37889, by omega⟩
          have heq : 37889 + (n - 37889) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_38017 ⟨n - 38017, by omega⟩
          have heq : 38017 + (n - 38017) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 38273
        · have h := check_38145 ⟨n - 38145, by omega⟩
          have heq : 38145 + (n - 38145) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_38273 ⟨n - 38273, by omega⟩
          have heq : 38273 + (n - 38273) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 38657
      · by_cases hcut : n < 38529
        · have h := check_38401 ⟨n - 38401, by omega⟩
          have heq : 38401 + (n - 38401) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_38529 ⟨n - 38529, by omega⟩
          have heq : 38529 + (n - 38529) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 38785
        · have h := check_38657 ⟨n - 38657, by omega⟩
          have heq : 38657 + (n - 38657) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_38785 ⟨n - 38785, by omega⟩
          have heq : 38785 + (n - 38785) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
