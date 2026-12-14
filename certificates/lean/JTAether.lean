module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

public section

set_option autoImplicit false

/-! The explicit static AdS₂ ansatz. Surface gravity is evaluated in the common
Killing normalization using the given `F'(rₕ)/(2c)` formula, not derived geometrically. -/
namespace JTAether

/-- In EF coordinates `uᵛ = (r/L+a)⁻¹, uʳ = -a` has norm −1,
including on the future metric horizon. The restriction is `r ≥ 0`. -/
theorem future_aether_unit_norm (a L r : ℝ) (ha : 0 < a) (hL : 0 < L) (hr : 0 ≤ r) :
    let U := r / L
    let F := U ^ 2 - a ^ 2
    let uv := 1 / (U + a)
    (-F) * uv ^ 2 + 2 * uv * (-a) = -1 := by
  dsimp only
  have hn : r / L + a ≠ 0 := (add_pos_of_nonneg_of_pos (div_nonneg hr hL.le) ha).ne'
  field_simp [*]
  ring

/-- The given speed-c disformal EF metric has determinant −c². In particular
zeros of its Killing norm are not degeneracies of this metric ansatz. -/
theorem disformal_ef_determinant (a L c r : ℝ) (ha : 0 < a) (hL : 0 < L)
    (hc : 0 < c) (hr : 0 ≤ r) :
    let U := r / L
    let gvv := a ^ 2 - c ^ 2 * U ^ 2
    let gvr := 1 + (c ^ 2 - 1) * U / (U + a)
    let grr := -(c ^ 2 - 1) / (U + a) ^ 2
    gvv * grr - gvr ^ 2 = -c ^ 2 ∧ gvv * grr - gvr ^ 2 ≠ 0 := by
  dsimp only
  have hn : r / L + a ≠ 0 := (add_pos_of_nonneg_of_pos (div_nonneg hr hL.le) ha).ne'
  have h : (a ^ 2 - c ^ 2 * (r / L) ^ 2) * (-(c ^ 2 - 1) / (r / L + a) ^ 2) -
      (1 + (c ^ 2 - 1) * (r / L) / (r / L + a)) ^ 2 = -c ^ 2 := by
    field_simp [*]
    ring
  exact ⟨h, h.trans_ne (neg_ne_zero.mpr (pow_ne_zero _ hc.ne'))⟩

/-- Two different positive speeds give distinct positive Killing-norm zeros but
identical derivative-normalized surface gravities in this fixed ansatz. -/
theorem split_positive_roots_same_surface_gravity (a L c₁ c₂ : ℝ)
    (ha : 0 < a) (hL : 0 < L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hne : c₁ ≠ c₂) :
    let F := fun c r : ℝ => c ^ 2 * (r / L) ^ 2 - a ^ 2
    let r₁ := a * L / c₁
    let r₂ := a * L / c₂
    (0 < r₁ ∧ 0 < r₂ ∧ r₁ ≠ r₂) ∧ (F c₁ r₁ = 0 ∧ F c₂ r₂ = 0) ∧
    (|deriv (F c₁) r₁| / (2 * c₁) = a / L ∧ |deriv (F c₂) r₂| / (2 * c₂) = a / L) := by
  dsimp only
  have hone (c : ℝ) (hc : 0 < c) :
      c ^ 2 * (a * L / c / L) ^ 2 - a ^ 2 = 0 ∧
      |deriv (fun r : ℝ => c ^ 2 * (r / L) ^ 2 - a ^ 2) (a * L / c)| / (2 * c) = a / L := by
    have hder : deriv (fun r : ℝ => c ^ 2 * (r / L) ^ 2 - a ^ 2) (a * L / c) =
        c ^ 2 * (2 * (a * L / c / L) * (1 / L)) := by
      norm_num [deriv_sub, deriv_const_mul, deriv_pow, deriv_div_const, deriv_id]
    refine ⟨by field_simp [*]; ring, ?_⟩
    rw [hder, abs_of_pos (by positivity)]
    field_simp [hc.ne', hL.ne']
  have h₁ := hone c₁ hc₁
  have h₂ := hone c₂ hc₂
  refine ⟨⟨by positivity, by positivity, ?_⟩, ⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
  intro h
  have h' : a * L * c₂ = a * L * c₁ := (div_eq_div_iff hc₁.ne' hc₂.ne').mp h
  exact hne ((mul_left_cancel₀ (mul_pos ha hL).ne' h').symm)

end JTAether
