import CarmichaelCoverPart01
import CarmichaelCoverPart02
import CarmichaelCoverPart03
import CarmichaelCoverPart04
import CarmichaelCoverPart05
import CarmichaelCoverPart06
import CarmichaelCoverPart07
import CarmichaelCoverPart08
import CarmichaelCoverPart09
import CarmichaelCoverPart10
import CarmichaelCoverPart11
import CarmichaelCoverPart12
import CarmichaelCoverPart13
import CarmichaelCoverPart14
import CarmichaelCoverPart15
import CarmichaelCoverPart16
import CarmichaelCoverPart17
import CarmichaelCoverPart18
import CarmichaelCoverPart19
import CarmichaelCoverPart20
import CarmichaelCoverPart21
import CarmichaelCoverPart22

/-- Only six passes the divisibility screen below the exponent bound. -/
theorem sextic_exponent_of_cover {n : ℕ} (hn : 1 ≤ n) (hnBound : n < 45000)
    (hc : sexticValue n ∣ sexticCover n) : n = 6 := by
  by_cases hcut : n < 22529
  · by_cases hcut : n < 10241
    · by_cases hcut : n < 4097
      · by_cases hcut : n < 2049
        · exact sextic_cover_part_1 (by omega) (by omega) hc
        · exact sextic_cover_part_2049 (by omega) (by omega) hc
      · by_cases hcut : n < 6145
        · exact sextic_cover_part_4097 (by omega) (by omega) hc
        · by_cases hcut : n < 8193
          · exact sextic_cover_part_6145 (by omega) (by omega) hc
          · exact sextic_cover_part_8193 (by omega) (by omega) hc
    · by_cases hcut : n < 16385
      · by_cases hcut : n < 12289
        · exact sextic_cover_part_10241 (by omega) (by omega) hc
        · by_cases hcut : n < 14337
          · exact sextic_cover_part_12289 (by omega) (by omega) hc
          · exact sextic_cover_part_14337 (by omega) (by omega) hc
      · by_cases hcut : n < 18433
        · exact sextic_cover_part_16385 (by omega) (by omega) hc
        · by_cases hcut : n < 20481
          · exact sextic_cover_part_18433 (by omega) (by omega) hc
          · exact sextic_cover_part_20481 (by omega) (by omega) hc
  · by_cases hcut : n < 32769
    · by_cases hcut : n < 26625
      · by_cases hcut : n < 24577
        · exact sextic_cover_part_22529 (by omega) (by omega) hc
        · exact sextic_cover_part_24577 (by omega) (by omega) hc
      · by_cases hcut : n < 28673
        · exact sextic_cover_part_26625 (by omega) (by omega) hc
        · by_cases hcut : n < 30721
          · exact sextic_cover_part_28673 (by omega) (by omega) hc
          · exact sextic_cover_part_30721 (by omega) (by omega) hc
    · by_cases hcut : n < 38913
      · by_cases hcut : n < 34817
        · exact sextic_cover_part_32769 (by omega) (by omega) hc
        · by_cases hcut : n < 36865
          · exact sextic_cover_part_34817 (by omega) (by omega) hc
          · exact sextic_cover_part_36865 (by omega) (by omega) hc
      · by_cases hcut : n < 40961
        · exact sextic_cover_part_38913 (by omega) (by omega) hc
        · by_cases hcut : n < 43009
          · exact sextic_cover_part_40961 (by omega) (by omega) hc
          · exact sextic_cover_part_43009 (by omega) (by omega) hc
