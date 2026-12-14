module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

public section

set_option autoImplicit false

/-! Algebra of the specified two-species Cartesian parent and of its matched
four-derivative kernel. Loop power counting and analytic continuation are not encoded. -/
namespace GoldstoneMatching

/-- The two-field Euclidean radial resolvent, projected onto one Hessian column. -/
theorem radial_resolvent_split (A B ha η : ℝ) (hA : A ≠ 0) (hdet : A * B - η ^ 2 ≠ 0) :
    (ha ^ 2 * B - 2 * ha * η ^ 2 + η ^ 2 * A) / (A * B - η ^ 2) =
      ha ^ 2 / A + η ^ 2 * (A - ha) ^ 2 / (A * (A * B - η ^ 2)) := by
  generalize h : A * B - η ^ 2 = det at hdet ⊢
  field_simp [*]
  rw [← h]
  ring

/-- Zero-external-momentum cancellation in sector a (either sector by relabeling).
`hₐ = 2 λₐ vₐ²`, `hₐᵦ = 2 κ vₐ vᵦ`, and `G` is the explicit radial inverse.
`tad` represents the radial vacuum shift after multiplying by the cubic vertex;
`quartic` and `bubble` are the 1PI terms in the same routing. -/
theorem cartesian_zero_momentum_cancellation (la lb κ va vb Da Db : ℝ)
    (hva : va ≠ 0) (hDa : Da ≠ 0) (hDb : Db ≠ 0)
    (hdet : (Da + 2 * la * va ^ 2) * (Db + 2 * lb * vb ^ 2) - (2 * κ * va * vb) ^ 2 ≠ 0) :
    let A := Da + 2 * la * va ^ 2
    let B := Db + 2 * lb * vb ^ 2
    let C := 2 * κ * va * vb
    let det := A * B - C ^ 2
    let Gaa := B / det
    let Gab := -C / det
    let Gbb := A / det
    let tad := -(3 * la * va * Gaa + 2 * κ * vb * Gab + κ * va * Gbb +
      la * va / Da + κ * va / Db) / va
    let quartic := la * Gaa + κ * Gbb + 3 * la / Da + κ / Db
    let bubble := 4 * ((la * va) ^ 2 * Gaa +
      2 * (la * va) * (κ * vb) * Gab + (κ * vb) ^ 2 * Gbb) / Da
    tad + quartic - bubble = 0 := by
  dsimp only
  generalize h : (Da + 2 * la * va ^ 2) * (Db + 2 * lb * vb ^ 2) - (2 * κ * va * vb) ^ 2 = det at hdet ⊢
  field_simp [*]
  rw [← h]
  ring

/-- Feynman-parameter numerator left after projection onto the leading shell. -/
theorem parameter_null_projection (x y Sa Sb : ℝ) (hV : Sa + y * (Sb - Sa) ≠ 0) :
    let d := 1 - x - y
    let V := Sa + y * (Sb - Sa)
    d * Sa * (x * Sa + y * Sb) / V - Sa * (d * (x + y)) =
      d ^ 2 * Sa * y * (Sb - Sa) / V := by
  dsimp only
  field_simp [*]
  ring

/-- The resummation parameter stays below 1 for a positive radial Hessian. -/
theorem resummation_ratio_bounds (ha hb η u : ℝ) (hha : 0 < ha) (hhb : 0 < hb)
    (hdet : η ^ 2 < ha * hb) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let q := 4 * η ^ 2 * (1 - u) * u / ((1 - u) * ha + u * hb) ^ 2
    0 ≤ q ∧ q ≤ η ^ 2 / (ha * hb) ∧ η ^ 2 / (ha * hb) < 1 := by
  dsimp only
  have hv : 0 ≤ 1 - u := sub_nonneg.mpr hu'
  have hm : 0 < (1 - u) * ha + u * hb := by
    rcases eq_or_lt_of_le hu with rfl | hu0
    · simpa using hha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hv hha.le) (mul_pos hu0 hhb)
  have hab : 0 < ha * hb := mul_pos hha hhb
  have hsq : 4 * (1 - u) * u * (ha * hb) ≤ ((1 - u) * ha + u * hb) ^ 2 := by
    nlinarith only [sq_nonneg ((1 - u) * ha - u * hb)]
  refine ⟨by positivity, (div_le_div_iff₀ (sq_pos_of_pos hm) hab).2 ?_,
    (div_lt_one hab).2 hdet⟩
  nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg η)]

/-- The resummed factor, written with an inverse square root, is pointwise positive
on the interior for nonzero portal. This is not a derivation of the matching integral. -/
theorem resummed_factor_pos (ha hb η u : ℝ) (hha : 0 < ha) (hhb : 0 < hb)
    (hdet : η ^ 2 < ha * hb) (hη : η ≠ 0) (hu : 0 < u) (hu' : u < 1) :
    let q := 4 * η ^ 2 * (1 - u) * u / ((1 - u) * ha + u * hb) ^ 2
    0 < 1 / Real.sqrt (1 - q) - 1 := by
  dsimp only
  let q := 4 * η ^ 2 * (1 - u) * u / ((1 - u) * ha + u * hb) ^ 2
  change 0 < 1 / Real.sqrt (1 - q) - 1
  have hv : 0 < 1 - u := sub_pos.mpr hu'
  have hq : 0 < q := by dsimp [q]; positivity
  have hbounds := resummation_ratio_bounds ha hb η u hha hhb hdet hu.le hu'.le
  have hq' : q < 1 := lt_of_le_of_lt hbounds.2.1 hbounds.2.2
  have hpos : 0 < 1 - q := sub_pos.mpr hq'
  have hs : Real.sqrt (1 - q) < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hpos.le (sub_lt_self (1 : ℝ) hq)
  exact sub_pos.mpr ((lt_div_iff₀ (Real.sqrt_pos.2 hpos)).2 (by simpa using hs))

/-- Operators proportional to the leading two-derivative kernel change the three
quartic coefficients but not their on-shell combination. -/
theorem quartic_projection_field_redefinition (S Att Atx Axx α β : ℝ) :
    S ^ 2 * (Att + 2 * α) - S * (Atx + 2 * (β + S * α)) + (Axx + 2 * S * β) =
      S ^ 2 * Att - S * Atx + Axx := by ring

/-- Independent spatial matching coefficient `d` tunes the cubic dispersion correction.
This is a sign trichotomy at fixed positive kinetic normalization and speed. -/
theorem curvature_flip_threshold (B d Z u : ℝ) (hZ : 0 < Z) (hu : 0 < u) :
    let γ := (B + d) / (2 * Z * u)
    (γ < 0 ↔ d < -B) ∧ (γ = 0 ↔ d = -B) ∧ (0 < γ ↔ -B < d) := by
  dsimp only
  have h : 0 < 2 * Z * u := by positivity
  rw [div_lt_iff₀ h, lt_div_iff₀ h, div_eq_zero_iff]
  simp only [zero_mul, h.ne', or_false]
  constructor
  · constructor <;> intro e <;> linarith
  · constructor <;> constructor <;> intro e <;> linarith

end GoldstoneMatching
