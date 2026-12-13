import CarmichaelCoverDefinitions

private theorem check_28673 :
    ∀ i : Fin 128, (28673 + i.val = 6) ∨
      ¬ sexticValue (28673 + i.val) ∣ sexticCover (28673 + i.val) := by
  decide +kernel

private theorem check_28801 :
    ∀ i : Fin 128, (28801 + i.val = 6) ∨
      ¬ sexticValue (28801 + i.val) ∣ sexticCover (28801 + i.val) := by
  decide +kernel

private theorem check_28929 :
    ∀ i : Fin 128, (28929 + i.val = 6) ∨
      ¬ sexticValue (28929 + i.val) ∣ sexticCover (28929 + i.val) := by
  decide +kernel

private theorem check_29057 :
    ∀ i : Fin 128, (29057 + i.val = 6) ∨
      ¬ sexticValue (29057 + i.val) ∣ sexticCover (29057 + i.val) := by
  decide +kernel

private theorem check_29185 :
    ∀ i : Fin 128, (29185 + i.val = 6) ∨
      ¬ sexticValue (29185 + i.val) ∣ sexticCover (29185 + i.val) := by
  decide +kernel

private theorem check_29313 :
    ∀ i : Fin 128, (29313 + i.val = 6) ∨
      ¬ sexticValue (29313 + i.val) ∣ sexticCover (29313 + i.val) := by
  decide +kernel

private theorem check_29441 :
    ∀ i : Fin 128, (29441 + i.val = 6) ∨
      ¬ sexticValue (29441 + i.val) ∣ sexticCover (29441 + i.val) := by
  decide +kernel

private theorem check_29569 :
    ∀ i : Fin 128, (29569 + i.val = 6) ∨
      ¬ sexticValue (29569 + i.val) ∣ sexticCover (29569 + i.val) := by
  decide +kernel

private theorem check_29697 :
    ∀ i : Fin 128, (29697 + i.val = 6) ∨
      ¬ sexticValue (29697 + i.val) ∣ sexticCover (29697 + i.val) := by
  decide +kernel

private theorem check_29825 :
    ∀ i : Fin 128, (29825 + i.val = 6) ∨
      ¬ sexticValue (29825 + i.val) ∣ sexticCover (29825 + i.val) := by
  decide +kernel

private theorem check_29953 :
    ∀ i : Fin 128, (29953 + i.val = 6) ∨
      ¬ sexticValue (29953 + i.val) ∣ sexticCover (29953 + i.val) := by
  decide +kernel

private theorem check_30081 :
    ∀ i : Fin 128, (30081 + i.val = 6) ∨
      ¬ sexticValue (30081 + i.val) ∣ sexticCover (30081 + i.val) := by
  decide +kernel

private theorem check_30209 :
    ∀ i : Fin 128, (30209 + i.val = 6) ∨
      ¬ sexticValue (30209 + i.val) ∣ sexticCover (30209 + i.val) := by
  decide +kernel

private theorem check_30337 :
    ∀ i : Fin 128, (30337 + i.val = 6) ∨
      ¬ sexticValue (30337 + i.val) ∣ sexticCover (30337 + i.val) := by
  decide +kernel

private theorem check_30465 :
    ∀ i : Fin 128, (30465 + i.val = 6) ∨
      ¬ sexticValue (30465 + i.val) ∣ sexticCover (30465 + i.val) := by
  decide +kernel

private theorem check_30593 :
    ∀ i : Fin 128, (30593 + i.val = 6) ∨
      ¬ sexticValue (30593 + i.val) ∣ sexticCover (30593 + i.val) := by
  decide +kernel

theorem sextic_cover_part_28673 {n : ℕ} (lo : 28673 ≤ n) (hi : n < 30721)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 29697
  · by_cases hcut : n < 29185
    · by_cases hcut : n < 28929
      · by_cases hcut : n < 28801
        · have h := check_28673 ⟨n - 28673, by omega⟩
          have heq : 28673 + (n - 28673) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_28801 ⟨n - 28801, by omega⟩
          have heq : 28801 + (n - 28801) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 29057
        · have h := check_28929 ⟨n - 28929, by omega⟩
          have heq : 28929 + (n - 28929) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_29057 ⟨n - 29057, by omega⟩
          have heq : 29057 + (n - 29057) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 29441
      · by_cases hcut : n < 29313
        · have h := check_29185 ⟨n - 29185, by omega⟩
          have heq : 29185 + (n - 29185) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_29313 ⟨n - 29313, by omega⟩
          have heq : 29313 + (n - 29313) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 29569
        · have h := check_29441 ⟨n - 29441, by omega⟩
          have heq : 29441 + (n - 29441) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_29569 ⟨n - 29569, by omega⟩
          have heq : 29569 + (n - 29569) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 30209
    · by_cases hcut : n < 29953
      · by_cases hcut : n < 29825
        · have h := check_29697 ⟨n - 29697, by omega⟩
          have heq : 29697 + (n - 29697) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_29825 ⟨n - 29825, by omega⟩
          have heq : 29825 + (n - 29825) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 30081
        · have h := check_29953 ⟨n - 29953, by omega⟩
          have heq : 29953 + (n - 29953) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_30081 ⟨n - 30081, by omega⟩
          have heq : 30081 + (n - 30081) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 30465
      · by_cases hcut : n < 30337
        · have h := check_30209 ⟨n - 30209, by omega⟩
          have heq : 30209 + (n - 30209) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_30337 ⟨n - 30337, by omega⟩
          have heq : 30337 + (n - 30337) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 30593
        · have h := check_30465 ⟨n - 30465, by omega⟩
          have heq : 30465 + (n - 30465) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_30593 ⟨n - 30593, by omega⟩
          have heq : 30593 + (n - 30593) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
