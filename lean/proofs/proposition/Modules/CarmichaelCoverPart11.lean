import CarmichaelCoverDefinitions

private theorem check_20481 :
    ∀ i : Fin 128, (20481 + i.val = 6) ∨
      ¬ sexticValue (20481 + i.val) ∣ sexticCover (20481 + i.val) := by
  decide +kernel

private theorem check_20609 :
    ∀ i : Fin 128, (20609 + i.val = 6) ∨
      ¬ sexticValue (20609 + i.val) ∣ sexticCover (20609 + i.val) := by
  decide +kernel

private theorem check_20737 :
    ∀ i : Fin 128, (20737 + i.val = 6) ∨
      ¬ sexticValue (20737 + i.val) ∣ sexticCover (20737 + i.val) := by
  decide +kernel

private theorem check_20865 :
    ∀ i : Fin 128, (20865 + i.val = 6) ∨
      ¬ sexticValue (20865 + i.val) ∣ sexticCover (20865 + i.val) := by
  decide +kernel

private theorem check_20993 :
    ∀ i : Fin 128, (20993 + i.val = 6) ∨
      ¬ sexticValue (20993 + i.val) ∣ sexticCover (20993 + i.val) := by
  decide +kernel

private theorem check_21121 :
    ∀ i : Fin 128, (21121 + i.val = 6) ∨
      ¬ sexticValue (21121 + i.val) ∣ sexticCover (21121 + i.val) := by
  decide +kernel

private theorem check_21249 :
    ∀ i : Fin 128, (21249 + i.val = 6) ∨
      ¬ sexticValue (21249 + i.val) ∣ sexticCover (21249 + i.val) := by
  decide +kernel

private theorem check_21377 :
    ∀ i : Fin 128, (21377 + i.val = 6) ∨
      ¬ sexticValue (21377 + i.val) ∣ sexticCover (21377 + i.val) := by
  decide +kernel

private theorem check_21505 :
    ∀ i : Fin 128, (21505 + i.val = 6) ∨
      ¬ sexticValue (21505 + i.val) ∣ sexticCover (21505 + i.val) := by
  decide +kernel

private theorem check_21633 :
    ∀ i : Fin 128, (21633 + i.val = 6) ∨
      ¬ sexticValue (21633 + i.val) ∣ sexticCover (21633 + i.val) := by
  decide +kernel

private theorem check_21761 :
    ∀ i : Fin 128, (21761 + i.val = 6) ∨
      ¬ sexticValue (21761 + i.val) ∣ sexticCover (21761 + i.val) := by
  decide +kernel

private theorem check_21889 :
    ∀ i : Fin 128, (21889 + i.val = 6) ∨
      ¬ sexticValue (21889 + i.val) ∣ sexticCover (21889 + i.val) := by
  decide +kernel

private theorem check_22017 :
    ∀ i : Fin 128, (22017 + i.val = 6) ∨
      ¬ sexticValue (22017 + i.val) ∣ sexticCover (22017 + i.val) := by
  decide +kernel

private theorem check_22145 :
    ∀ i : Fin 128, (22145 + i.val = 6) ∨
      ¬ sexticValue (22145 + i.val) ∣ sexticCover (22145 + i.val) := by
  decide +kernel

private theorem check_22273 :
    ∀ i : Fin 128, (22273 + i.val = 6) ∨
      ¬ sexticValue (22273 + i.val) ∣ sexticCover (22273 + i.val) := by
  decide +kernel

private theorem check_22401 :
    ∀ i : Fin 128, (22401 + i.val = 6) ∨
      ¬ sexticValue (22401 + i.val) ∣ sexticCover (22401 + i.val) := by
  decide +kernel

theorem sextic_cover_part_20481 {n : ℕ} (lo : 20481 ≤ n) (hi : n < 22529)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 21505
  · by_cases hcut : n < 20993
    · by_cases hcut : n < 20737
      · by_cases hcut : n < 20609
        · have h := check_20481 ⟨n - 20481, by omega⟩
          have heq : 20481 + (n - 20481) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_20609 ⟨n - 20609, by omega⟩
          have heq : 20609 + (n - 20609) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 20865
        · have h := check_20737 ⟨n - 20737, by omega⟩
          have heq : 20737 + (n - 20737) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_20865 ⟨n - 20865, by omega⟩
          have heq : 20865 + (n - 20865) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 21249
      · by_cases hcut : n < 21121
        · have h := check_20993 ⟨n - 20993, by omega⟩
          have heq : 20993 + (n - 20993) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_21121 ⟨n - 21121, by omega⟩
          have heq : 21121 + (n - 21121) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 21377
        · have h := check_21249 ⟨n - 21249, by omega⟩
          have heq : 21249 + (n - 21249) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_21377 ⟨n - 21377, by omega⟩
          have heq : 21377 + (n - 21377) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 22017
    · by_cases hcut : n < 21761
      · by_cases hcut : n < 21633
        · have h := check_21505 ⟨n - 21505, by omega⟩
          have heq : 21505 + (n - 21505) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_21633 ⟨n - 21633, by omega⟩
          have heq : 21633 + (n - 21633) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 21889
        · have h := check_21761 ⟨n - 21761, by omega⟩
          have heq : 21761 + (n - 21761) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_21889 ⟨n - 21889, by omega⟩
          have heq : 21889 + (n - 21889) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 22273
      · by_cases hcut : n < 22145
        · have h := check_22017 ⟨n - 22017, by omega⟩
          have heq : 22017 + (n - 22017) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_22145 ⟨n - 22145, by omega⟩
          have heq : 22145 + (n - 22145) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 22401
        · have h := check_22273 ⟨n - 22273, by omega⟩
          have heq : 22273 + (n - 22273) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_22401 ⟨n - 22401, by omega⟩
          have heq : 22401 + (n - 22401) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
