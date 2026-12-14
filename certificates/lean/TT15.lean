module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic

public section

set_option autoImplicit false

open scoped Topology

/-! Exact polynomial identities for the specified TT cut and scalar edge
profile. The moving-domain TT asymptotic, other cuts, full spectral measure,
and pole/residue existence are not derived here. -/
namespace TT15

/-- Exact compact TT moment appearing in the formal plateau normalization. -/
theorem tt_plateau_moment : (∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2) = 16 / 15 := by
  rw [show (fun s : ℝ => (1 - s ^ 2) ^ 2) = (fun s => (1 : ℝ) - 2 * s ^ 2 + s ^ 4)
    by funext s; ring]
  have hi0 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume (-1) 1 := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun s : ℝ => (2 : ℝ) * s ^ 2) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun s : ℝ => s ^ 4) MeasureTheory.volume (-1) 1 :=
    (continuous_pow 4).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi0.sub hi2) hi4,
    intervalIntegral.integral_sub hi0 hi2,
    intervalIntegral.integral_const_mul]
  simp only [integral_pow]
  norm_num

/-- Exact rational-polynomial reduction underlying the fixed-`β` logarithmic edge
coefficient; this algebraic identity does not itself integrate the angular kernel. -/
theorem threshold_rational_reduction (β z : ℝ) (hβz : β ≠ z) :
    (1 - z ^ 2) ^ 2 / (β - z) ^ 2 =
      (β - z) ^ 2 - 4 * β * (β - z) + 2 * (3 * β ^ 2 - 1) -
        4 * β * (β ^ 2 - 1) / (β - z) + (β ^ 2 - 1) ^ 2 / (β - z) ^ 2 := by
  field_simp
  ring

/-- The fixed-`β > 1` angular coefficient, before any moving-domain limit. -/
theorem threshold_angular_integral (β : ℝ) (hβ : 1 < β) :
    (∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ 2 / (β - z) ^ 2) =
      8 * β ^ 2 - 16 / 3 - 4 * β * (β ^ 2 - 1) * Real.log ((β + 1) / (β - 1)) := by
  let f : ℝ → ℝ := fun u => u ^ 2 - 4 * β * u + 2 * (3 * β ^ 2 - 1) -
    (4 * β * (β ^ 2 - 1)) * u⁻¹ + (β ^ 2 - 1) ^ 2 * u⁻¹ ^ 2
  have h₁ : 0 < β - 1 := sub_pos.mpr hβ
  have h₂ : 0 < β + 1 := by linarith
  have hn : (0 : ℝ) ∉ Set.uIcc (β - 1) (β + 1) := Set.notMem_uIcc_of_lt h₁ h₂
  have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume (β - 1) (β + 1) :=
    (continuousOn_inv₀.mono (Set.subset_compl_singleton_iff.mpr hn)).intervalIntegrable
  have hinv2 : IntervalIntegrable (fun u : ℝ => u⁻¹ ^ 2) MeasureTheory.volume (β - 1) (β + 1) :=
    ((continuousOn_inv₀.mono (Set.subset_compl_singleton_iff.mpr hn)).pow 2).intervalIntegrable
  have hp2 : IntervalIntegrable (fun u : ℝ => u ^ 2) MeasureTheory.volume (β - 1) (β + 1) :=
    (continuous_pow 2).intervalIntegrable _ _
  have hp1 : IntervalIntegrable (fun u : ℝ => u) MeasureTheory.volume (β - 1) (β + 1) :=
    continuous_id.intervalIntegrable _ _
  have hp0 : IntervalIntegrable (fun _ : ℝ => 2 * (3 * β ^ 2 - 1))
      MeasureTheory.volume (β - 1) (β + 1) := intervalIntegrable_const
  have hintegral2 : (∫ u in β - 1..β + 1, u⁻¹ ^ 2) = (β - 1)⁻¹ - (β + 1)⁻¹ := by
    have hz := integral_zpow (a := β - 1) (b := β + 1) (n := -2)
      (Or.inr ⟨by norm_num, hn⟩)
    convert hz using 1 <;> norm_num [zpow_neg, inv_pow]; ring
  calc
    _ = ∫ z in (-1 : ℝ)..1, f (β - z) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
      change (1 - z ^ 2) ^ 2 / (β - z) ^ 2 = f (β - z)
      rw [threshold_rational_reduction β z (by linarith [hz.2])]
      simp only [f, div_eq_mul_inv, inv_pow]
    _ = ∫ u in β - 1..β + 1, f u := by
      rw [intervalIntegral.integral_comp_sub_left, sub_neg_eq_add]
    _ = _ := by
      change (∫ u in β - 1..β + 1, u ^ 2 - (4 * β) * u + 2 * (3 * β ^ 2 - 1) -
        (4 * β * (β ^ 2 - 1)) * u⁻¹ + (β ^ 2 - 1) ^ 2 * u⁻¹ ^ 2) = _
      rw [intervalIntegral.integral_add (((hp2.sub (hp1.const_mul _)).add hp0).sub (hinv.const_mul _))
          (hinv2.const_mul _),
        intervalIntegral.integral_sub ((hp2.sub (hp1.const_mul _)).add hp0) (hinv.const_mul _),
        intervalIntegral.integral_add (hp2.sub (hp1.const_mul _)) hp0,
        intervalIntegral.integral_sub hp2 (hp1.const_mul _)]
      rw [intervalIntegral.integral_const_mul (4 * β),
        intervalIntegral.integral_const_mul (4 * β * (β ^ 2 - 1)),
        intervalIntegral.integral_const_mul ((β ^ 2 - 1) ^ 2),
        intervalIntegral.integral_const, integral_id, integral_pow,
        integral_inv_of_pos h₁ h₂, hintegral2]
      simp only [smul_eq_mul]
      field_simp [h₁.ne', h₂.ne']
      ring

/-- The TT plateau angular average is a fixed rational function of the speed ratio. -/
theorem tt_plateau_normalization (β : ℝ) (hβ : 0 < β) :
    (∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2) / (β + 1) = 16 / (15 * (β + 1)) := by
  rw [tt_plateau_moment]
  have hden : β + 1 ≠ 0 := by linarith
  field_simp [hden]

/-- The log-ratio form of the isolated scalar finite-part edge value. -/
theorem edge_subtracted_value_log_ratio (ε Ω : ℝ) (hε : ε ≠ 0) (hΩ : Ω - ε ≠ 0) :
    Ω + ε * (Real.log |Ω - ε| - Real.log |ε|) =
      Ω + ε * Real.log (|Ω - ε| / |ε|) := by
  rw [Real.log_div (abs_ne_zero.mpr hΩ) (abs_ne_zero.mpr hε)]

/-- The singular-log product tends to zero at the shell. This is a value limit only. -/
theorem edge_shell_product_tends_zero :
    Filter.Tendsto (fun x : ℝ => x * Real.log |x|) (𝓝[Set.univ \ {0}] 0) (𝓝 0) := by
  have h : Filter.Tendsto (fun x : ℝ => x * Real.log x) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, zero_mul] using
      (Real.continuous_mul_log.continuousAt (x := (0 : ℝ)))
  simpa only [Real.log_abs] using h.mono_left nhdsWithin_le_nhds
end TT15
