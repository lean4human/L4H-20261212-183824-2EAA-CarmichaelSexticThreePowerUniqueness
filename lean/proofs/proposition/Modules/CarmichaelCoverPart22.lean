import CarmichaelCoverDefinitions

private theorem check_43009 :
    ∀ i : Fin 128, (43009 + i.val = 6) ∨
      ¬ sexticValue (43009 + i.val) ∣ sexticCover (43009 + i.val) := by
  decide +kernel

private theorem check_43137 :
    ∀ i : Fin 128, (43137 + i.val = 6) ∨
      ¬ sexticValue (43137 + i.val) ∣ sexticCover (43137 + i.val) := by
  decide +kernel

private theorem check_43265 :
    ∀ i : Fin 128, (43265 + i.val = 6) ∨
      ¬ sexticValue (43265 + i.val) ∣ sexticCover (43265 + i.val) := by
  decide +kernel

private theorem check_43393 :
    ∀ i : Fin 128, (43393 + i.val = 6) ∨
      ¬ sexticValue (43393 + i.val) ∣ sexticCover (43393 + i.val) := by
  decide +kernel

private theorem check_43521 :
    ∀ i : Fin 128, (43521 + i.val = 6) ∨
      ¬ sexticValue (43521 + i.val) ∣ sexticCover (43521 + i.val) := by
  decide +kernel

private theorem check_43649 :
    ∀ i : Fin 128, (43649 + i.val = 6) ∨
      ¬ sexticValue (43649 + i.val) ∣ sexticCover (43649 + i.val) := by
  decide +kernel

private theorem check_43777 :
    ∀ i : Fin 128, (43777 + i.val = 6) ∨
      ¬ sexticValue (43777 + i.val) ∣ sexticCover (43777 + i.val) := by
  decide +kernel

private theorem check_43905 :
    ∀ i : Fin 128, (43905 + i.val = 6) ∨
      ¬ sexticValue (43905 + i.val) ∣ sexticCover (43905 + i.val) := by
  decide +kernel

private theorem check_44033 :
    ∀ i : Fin 128, (44033 + i.val = 6) ∨
      ¬ sexticValue (44033 + i.val) ∣ sexticCover (44033 + i.val) := by
  decide +kernel

private theorem check_44161 :
    ∀ i : Fin 128, (44161 + i.val = 6) ∨
      ¬ sexticValue (44161 + i.val) ∣ sexticCover (44161 + i.val) := by
  decide +kernel

private theorem check_44289 :
    ∀ i : Fin 128, (44289 + i.val = 6) ∨
      ¬ sexticValue (44289 + i.val) ∣ sexticCover (44289 + i.val) := by
  decide +kernel

private theorem check_44417 :
    ∀ i : Fin 128, (44417 + i.val = 6) ∨
      ¬ sexticValue (44417 + i.val) ∣ sexticCover (44417 + i.val) := by
  decide +kernel

private theorem check_44545 :
    ∀ i : Fin 128, (44545 + i.val = 6) ∨
      ¬ sexticValue (44545 + i.val) ∣ sexticCover (44545 + i.val) := by
  decide +kernel

private theorem check_44673 :
    ∀ i : Fin 128, (44673 + i.val = 6) ∨
      ¬ sexticValue (44673 + i.val) ∣ sexticCover (44673 + i.val) := by
  decide +kernel

private theorem check_44801 :
    ∀ i : Fin 128, (44801 + i.val = 6) ∨
      ¬ sexticValue (44801 + i.val) ∣ sexticCover (44801 + i.val) := by
  decide +kernel

private theorem check_44929 :
    ∀ i : Fin 71, (44929 + i.val = 6) ∨
      ¬ sexticValue (44929 + i.val) ∣ sexticCover (44929 + i.val) := by
  decide +kernel

theorem sextic_cover_part_43009 {n : ℕ} (lo : 43009 ≤ n) (hi : n < 45000)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 44033
  · by_cases hcut : n < 43521
    · by_cases hcut : n < 43265
      · by_cases hcut : n < 43137
        · have h := check_43009 ⟨n - 43009, by omega⟩
          have heq : 43009 + (n - 43009) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_43137 ⟨n - 43137, by omega⟩
          have heq : 43137 + (n - 43137) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 43393
        · have h := check_43265 ⟨n - 43265, by omega⟩
          have heq : 43265 + (n - 43265) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_43393 ⟨n - 43393, by omega⟩
          have heq : 43393 + (n - 43393) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 43777
      · by_cases hcut : n < 43649
        · have h := check_43521 ⟨n - 43521, by omega⟩
          have heq : 43521 + (n - 43521) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_43649 ⟨n - 43649, by omega⟩
          have heq : 43649 + (n - 43649) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 43905
        · have h := check_43777 ⟨n - 43777, by omega⟩
          have heq : 43777 + (n - 43777) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_43905 ⟨n - 43905, by omega⟩
          have heq : 43905 + (n - 43905) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
  · by_cases hcut : n < 44545
    · by_cases hcut : n < 44289
      · by_cases hcut : n < 44161
        · have h := check_44033 ⟨n - 44033, by omega⟩
          have heq : 44033 + (n - 44033) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_44161 ⟨n - 44161, by omega⟩
          have heq : 44161 + (n - 44161) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 44417
        · have h := check_44289 ⟨n - 44289, by omega⟩
          have heq : 44289 + (n - 44289) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_44417 ⟨n - 44417, by omega⟩
          have heq : 44417 + (n - 44417) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
    · by_cases hcut : n < 44801
      · by_cases hcut : n < 44673
        · have h := check_44545 ⟨n - 44545, by omega⟩
          have heq : 44545 + (n - 44545) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_44673 ⟨n - 44673, by omega⟩
          have heq : 44673 + (n - 44673) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
      · by_cases hcut : n < 44929
        · have h := check_44801 ⟨n - 44801, by omega⟩
          have heq : 44801 + (n - 44801) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
        · have h := check_44929 ⟨n - 44929, by omega⟩
          have heq : 44929 + (n - 44929) = n := by omega
          rw [heq] at h
          exact h.resolve_right (fun hnc => hnc hc)
