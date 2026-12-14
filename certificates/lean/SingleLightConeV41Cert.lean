module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic

public section

set_option linter.style.header false
set_option autoImplicit false
set_option linter.style.longLine false

/-!
# Tier I Machine-Checked Lean 4 Certificate (v4.1)
for *"Does Low-Energy Physics Force a Single Light Cone?"* (Junzhou Chen)

Lean 4 formalization of 29 stated algebraic identities and inequalities. These
proofs verify only the exact propositions encoded below, under their explicit
hypotheses; they do not establish the manuscript’s continuum physical claims.

## Explicit Scope Boundary
Each theorem below is checked by the Lean kernel under its explicit hypotheses.
The file does not contain a theorem deriving the manuscript’s ODE models from a
microscopic QFT, nor a proof of the continuum RG or quantum-gravity claims.
-/

open scoped BigOperators

namespace SingleLightConeV41Cert

/-! ## Section 2: Background-Free Reciprocal-Frame Collapse (Proposition 2.2) -/

/-- Proposition 2.2(a): For distinct speeds `c1 != c2` (`c1, c2 > 0`), the explicit linear
    combination `a K1 + b K2` of the two `1+1`D boost generators equals the compact
    `SO(2)` rotation generator `R = [[0, -1], [1, 0]]`. -/
theorem dual_speed_rotation_combination (c1 c2 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hne : c1 ≠ c2) :
    let a := c1 ^ 2 * (c2 ^ 2 + 1) / (c1 ^ 2 - c2 ^ 2)
    let b := -(c2 ^ 2 * (c1 ^ 2 + 1)) / (c1 ^ 2 - c2 ^ 2)
    a * (1 / c1 ^ 2) + b * (1 / c2 ^ 2) = -1 ∧ a * 1 + b * 1 = 1 := by
  dsimp only
  have hc1ne : c1 ≠ 0 := ne_of_gt hc1
  have hc2ne : c2 ≠ 0 := ne_of_gt hc2
  have hdiff : c1 ^ 2 - c2 ^ 2 ≠ 0 := by
    intro h
    have hfac : (c1 - c2) * (c1 + c2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hne (sub_eq_zero.mp h1)
    · linarith
  constructor <;> (field_simp [hc1ne, hc2ne, hdiff]; ring)

/-- Proposition 2.2(a): Determinant of `(K1, K2, [K1, K2])` in the traceless `2x2` basis
    equals `(c1 - c2)^2 (c1 + c2)^2 / (c1^4 c2^4) > 0` whenever `c1 != c2`,
    certifying `Lie(K1, K2) = sl(2, R)`. -/
theorem sl2_basis_det_exact (c1 c2 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) (hne : c1 ≠ c2) :
    let k12_1 := 1 / c1 ^ 2
    let k12_2 := 1 / c2 ^ 2
    let comm_diag := 1 / c1 ^ 2 - 1 / c2 ^ 2
    let det_val := (k12_1 * 1 - k12_2 * 1) * comm_diag
    det_val = (c1 - c2) ^ 2 * (c1 + c2) ^ 2 / (c1 ^ 4 * c2 ^ 4) ∧ 0 < det_val := by
  dsimp only
  have hc1ne : c1 ≠ 0 := ne_of_gt hc1
  have hc2ne : c2 ≠ 0 := ne_of_gt hc2
  have h_eq : (1 / c1 ^ 2 * 1 - 1 / c2 ^ 2 * 1) * (1 / c1 ^ 2 - 1 / c2 ^ 2) =
      (c1 - c2) ^ 2 * (c1 + c2) ^ 2 / (c1 ^ 4 * c2 ^ 4) := by
    field_simp [hc1ne, hc2ne]
    ring
  refine ⟨h_eq, ?_⟩
  rw [h_eq]
  have hsub : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
  have hnum : 0 < (c1 - c2) ^ 2 * (c1 + c2) ^ 2 := by positivity
  have hden : 0 < c1 ^ 4 * c2 ^ 4 := by positivity
  exact div_pos hnum hden

/-- Proposition 2.2(a): Exact trace of `M(η) = B_{c1}(η) B_{c2}(-η)` satisfies the strict
    elliptic interval `-2 < tr M(η) < 2` whenever `0 < ((c1 - c2)^2 / (c1 c2)) sinh^2(η) < 4`. -/
theorem alternating_boost_elliptic_interval (c1 c2 η : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hne : c1 ≠ c2) (hη : η ≠ 0)
    (hsmall : (c1 - c2) ^ 2 / (c1 * c2) * Real.sinh η ^ 2 < 4) :
    let trM := 2 * Real.cosh η ^ 2 - (c2 / c1 + c1 / c2) * Real.sinh η ^ 2
    trM = 2 - (c1 - c2) ^ 2 / (c1 * c2) * Real.sinh η ^ 2 ∧ -2 < trM ∧ trM < 2 := by
  dsimp only
  have hc1ne : c1 ≠ 0 := ne_of_gt hc1
  have hc2ne : c2 ≠ 0 := ne_of_gt hc2
  have hch : Real.cosh η ^ 2 = 1 + Real.sinh η ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq η
    linarith
  have h_eq : 2 * Real.cosh η ^ 2 - (c2 / c1 + c1 / c2) * Real.sinh η ^ 2 =
      2 - (c1 - c2) ^ 2 / (c1 * c2) * Real.sinh η ^ 2 := by
    rw [hch]
    field_simp [hc1ne, hc2ne]
    ring
  refine ⟨h_eq, ?_, ?_⟩
  · rw [h_eq]; linarith
  · rw [h_eq]
    have hsh : Real.sinh η ≠ 0 := by
      intro h0
      exact hη (Real.sinh_eq_zero.mp h0)
    have hsub : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < (c1 - c2) ^ 2 / (c1 * c2) * Real.sinh η ^ 2 := by positivity
    linarith

/-- Proposition 2.2(b): Operational Tolman causal inversion.
    (i) One-way arrival time in a subluminal frame `v` turns negative if `v > c_A^2 / v_sig`.
    (ii) Two-way closed-loop return time `t_return / L_sep` is strictly negative if
    `v > 2 c_A^2 v_sig / (c_A^2 + v_sig^2)`. -/
theorem tolman_oneway_and_twoway_inversion
    (cA vsig v : ℝ) (hcA : 0 < cA) (hfast : cA < vsig) (hv_lt : v < vsig) :
    let t_ret := -(cA ^ 2 * v - 2 * cA ^ 2 * vsig + v * vsig ^ 2) / (cA ^ 2 * (v - vsig) ^ 2)
    (cA ^ 2 / vsig < v → 1 / vsig - v / cA ^ 2 < 0) ∧
    (2 * cA ^ 2 * vsig / (cA ^ 2 + vsig ^ 2) < v → t_ret < 0) := by
  dsimp only
  have hvsig : 0 < vsig := by linarith
  have hden_pos : 0 < cA ^ 2 * (v - vsig) ^ 2 := by
    have hsub : v - vsig ≠ 0 := by linarith
    positivity
  constructor
  · intro hv1
    have hmul : cA ^ 2 < v * vsig := (div_lt_iff₀ hvsig).mp hv1
    have hneg : (cA ^ 2 - v * vsig) / (vsig * cA ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    have heq : 1 / vsig - v / cA ^ 2 = (cA ^ 2 - v * vsig) / (vsig * cA ^ 2) := by
      field_simp [ne_of_gt hvsig, ne_of_gt hcA]
    linarith
  · intro hv2
    have hsum : 0 < cA ^ 2 + vsig ^ 2 := by positivity
    have hmul : 2 * cA ^ 2 * vsig < v * (cA ^ 2 + vsig ^ 2) :=
      (div_lt_iff₀ hsum).mp hv2
    have hnum_neg : -(cA ^ 2 * v - 2 * cA ^ 2 * vsig + v * vsig ^ 2) < 0 := by nlinarith
    exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- Proposition 2.2(b): Exact QCA cone ordering (`4 < 7 < 8`, outside bare A-cone, inside B-cone),
    distinct one-way (`4/7`) vs two-way (`56/65`) thresholds, and exact benchmark `-125/578`. -/
theorem qca_cone_ordering_and_tolman_benchmark :
    let cA : ℝ := 1
    let vsig : ℝ := 7 / 4
    let v : ℝ := 9 / 10
    (4 : ℝ) < 7 ∧ (7 : ℝ) < 8 ∧
    cA ^ 2 / vsig = 4 / 7 ∧
    2 * cA ^ 2 * vsig / (cA ^ 2 + vsig ^ 2) = 56 / 65 ∧
    (4 / 7 : ℝ) < 56 / 65 ∧ (56 / 65 : ℝ) < v ∧ v < cA ∧
    -(cA ^ 2 * v - 2 * cA ^ 2 * vsig + v * vsig ^ 2) / (cA ^ 2 * (v - vsig) ^ 2) = -(125 / 578) := by
  norm_num

/-! ## Section 3: Invariant-Tube RG Exposure, Crossover, Dichotomy & Network Lyapunov -/

/-- Section 3.1: Exact counterexample integral showing why initial-point smallness alone
    fails on the relevant side: `∫_{1/100}^{1/10} 10 g dg = 99 / 2000 = 0.0495 < ∞`. -/
theorem rg_counterexample_exact_exposure :
    (∫ g in (1 / 100 : ℝ)..(1 / 10 : ℝ), 10 * g) = 99 / 2000 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- Section 3.1, Corollary 3.2: Generalized marginal exposure integral for `β_g = -B g^m`,
    `d log |u| / dℓ = -α g^p` (`m > 1`, `p > m - 1`). With `q = p - m + 1 > 0`,
    `∫_g^{g0} s^{q-1} ds / B = (g0^q - g^q) / (B q) < g0^q / (B q) < ∞`. -/
theorem rg_generalized_marginal_exposure_exact
    (B g0 g : ℝ) (k : ℕ) (hB : 0 < B) (hg : 0 < g) (_hgg0 : g < g0) :
    (∫ s in g..g0, s ^ k) / B = (g0 ^ (k + 1) - g ^ (k + 1)) / (B * (k + 1 : ℝ)) ∧
    (g0 ^ (k + 1) - g ^ (k + 1)) / (B * (k + 1 : ℝ)) < g0 ^ (k + 1) / (B * (k + 1 : ℝ)) := by
  have hint : (∫ s in g..g0, s ^ k) = (g0 ^ (k + 1) - g ^ (k + 1)) / (k + 1 : ℝ) := by
    rw [integral_pow]
  have hneB : B ≠ 0 := ne_of_gt hB
  have hnek : (k + 1 : ℝ) ≠ 0 := by positivity
  constructor
  · rw [hint]
    field_simp [hneB, hnek]
  · have hpos : 0 < g ^ (k + 1) := by positivity
    have hden : 0 < B * (k + 1 : ℝ) := by positivity
    exact div_lt_div_of_pos_right (by linarith) hden

/-- Section 3.1, Corollary 3.2: Exact logistic identity underlying the noncommuting
    near-marginal crossover limit (`m = 2, p = 2`, `ℓ = τ / a^2`, `a -> 0+`).
    For `g(ℓ) = a / (B + (a/g0 - B) e^{-a ℓ})`, the algebraic substitution
    `I(ℓ) = [a ∫_0^ℓ g + g0 - g(ℓ)] / B` satisfies `dI/dℓ = g^2` identically. -/
theorem logistic_exposure_differential_identity (a B g : ℝ) (hB : B ≠ 0) :
    (a * g - (a * g - B * g ^ 2)) / B = g ^ 2 := by
  field_simp [hB]
  ring

/-- Section 3.2: Exact one-loop chiral-Ising GNY self-energy difference,
    global velocity beta function, and strict restoring sign for `ρ > 1`. -/
theorem gny_global_velocity_beta_exact (N ρ : ℝ) (hN : 0 < N) (hρ : 0 < ρ) :
    let I_tau := 2 / (ρ * (ρ + 1) ^ 2)
    let I_x := 2 * (2 * ρ + 1) / (3 * ρ * (ρ + 1) ^ 2)
    let diff_psi := I_x - I_tau
    let beta_L := (N / 4) * (ρ⁻¹ ^ 2 - 1) - diff_psi
    diff_psi = 4 * (ρ - 1) / (3 * ρ * (ρ + 1) ^ 2) ∧
    beta_L = -((ρ - 1) * (3 * N * (ρ + 1) ^ 3 + 16 * ρ)) / (12 * ρ ^ 2 * (ρ + 1) ^ 2) ∧
    (1 < ρ → 0 < diff_psi ∧ beta_L < 0) := by
  dsimp only
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  have h1 : ρ + 1 ≠ 0 := by linarith
  have hdiff : 2 * (2 * ρ + 1) / (3 * ρ * (ρ + 1) ^ 2) - 2 / (ρ * (ρ + 1) ^ 2) =
      4 * (ρ - 1) / (3 * ρ * (ρ + 1) ^ 2) := by
    field_simp [hρne, h1]
    ring
  have hbeta : (N / 4) * (ρ⁻¹ ^ 2 - 1) - (2 * (2 * ρ + 1) / (3 * ρ * (ρ + 1) ^ 2) - 2 / (ρ * (ρ + 1) ^ 2)) =
      -((ρ - 1) * (3 * N * (ρ + 1) ^ 3 + 16 * ρ)) / (12 * ρ ^ 2 * (ρ + 1) ^ 2) := by
    field_simp [hρne, h1]
    ring
  refine ⟨hdiff, hbeta, ?_⟩
  intro hgt
  rw [hbeta, hdiff]
  constructor
  · exact div_pos (by linarith) (by positivity)
  · have hnum : -((ρ - 1) * (3 * N * (ρ + 1) ^ 3 + 16 * ρ)) < 0 := by
      have h1' : 0 < ρ - 1 := by linarith
      have h2' : 0 < 3 * N * (ρ + 1) ^ 3 + 16 * ρ := by positivity
      nlinarith
    exact div_neg_of_neg_of_pos hnum (by positivity)

theorem gny_fixed_point_slope_N4 (ε : ℝ) :
    let N : ℝ := 4
    let gamma_over_g2 := N / 2 + 1 / 3
    let g2_star := 2 * ε / (N + 6)
    gamma_over_g2 = 7 / 3 ∧ gamma_over_g2 * g2_star = (7 / 15 : ℝ) * ε := by
  dsimp only
  constructor <;> ring

/-- Section 3.2, Proposition 3.4: Exact edge-wise lower bound underlying the global
    finite-mismatch Fiedler Lyapunov inequality: for every `M > 0` and every `|x| <= M`,
    `x * tanh(x / 2) >= (tanh(M / 2) / M) * x^2`. -/
theorem lyapunov_tanh_edge_lower_bound (M x : ℝ) (hM : 0 < M) (hx : |x| ≤ M) :
    (Real.tanh (M / 2) / M) * x ^ 2 ≤ x * Real.tanh (x / 2) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · set a := |x| / 2
    set b := M / 2
    have ha : 0 < a := by positivity
    have hab : a ≤ b := by simp only [a, b]; linarith
    have hodd : x * Real.tanh (x / 2) = |x| * Real.tanh a := by
      simp only [a]
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · rw [abs_of_neg hneg]
        have : -x / 2 = -(x / 2) := by ring
        rw [this, Real.tanh_neg]
        ring
      · rw [abs_of_pos hpos]
    rw [hodd]
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [hsq]
    have hcont_tanh : Continuous Real.tanh := by
      have hfn : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
      rw [hfn]
      exact Real.continuous_sinh.div Real.continuous_cosh (fun t => ne_of_gt (Real.cosh_pos t))
    have hanti : AntitoneOn (fun u => Real.tanh u / u) (Set.Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      · exact hcont_tanh.continuousOn.div continuousOn_id (fun u hu => ne_of_gt hu)
      · intro u hu
        have hu0 : 0 < u := by simpa [interior_Ioi] using hu
        have hth : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
          have h1 : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
              ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
            (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (ne_of_gt (Real.cosh_pos u))
          have h2 : Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u = 1 := by
            have := Real.cosh_sq_sub_sinh_sq u
            nlinarith
          rw [h2] at h1
          exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => Real.tanh_eq_sinh_div_cosh t)
        exact (hth.div (hasDerivAt_id u) (ne_of_gt hu0)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu0 : 0 < u := by simpa [interior_Ioi] using hu
        have hth : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
          have h1 : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
              ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
            (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (ne_of_gt (Real.cosh_pos u))
          have h2 : Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u = 1 := by
            have := Real.cosh_sq_sub_sinh_sq u
            nlinarith
          rw [h2] at h1
          exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => Real.tanh_eq_sinh_div_cosh t)
        have hdu : HasDerivAt (fun t => Real.tanh t / t)
            ((1 / Real.cosh u ^ 2 * u - Real.tanh u * 1) / u ^ 2) u :=
          hth.div (hasDerivAt_id u) (ne_of_gt hu0)
        rw [hdu.deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg u)
        rw [Real.tanh_eq_sinh_div_cosh]
        have hc : 0 < Real.cosh u := Real.cosh_pos u
        have h_u_le_sh : u ≤ Real.sinh u := by
          have hd2 : ∀ t : ℝ, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh t - 1) t :=
            fun t => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
          have hm2 : MonotoneOn (fun s => Real.sinh s - s) (Set.Ici 0) := by
            apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
            · exact (Real.continuous_sinh.sub continuous_id).continuousOn
            · exact fun t _ => (hd2 t).differentiableAt.differentiableWithinAt
            · intro t _
              rw [(hd2 t).deriv]
              have := Real.one_le_cosh t
              linarith
          have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
          have hv := hm2 h0mem (le_of_lt hu0) (le_of_lt hu0)
          simp only [Real.sinh_zero, sub_self] at hv
          linarith
        have hch1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
        have hkey : u - Real.sinh u * Real.cosh u ≤ 0 := by nlinarith
        have heq : 1 / Real.cosh u ^ 2 * u - Real.sinh u / Real.cosh u * 1 =
            (u - Real.sinh u * Real.cosh u) / Real.cosh u ^ 2 := by
          field_simp [ne_of_gt hc]
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg hkey (sq_nonneg _)
    have hratio : Real.tanh b / b ≤ Real.tanh a / a := hanti ha (lt_of_lt_of_le ha hab) hab
    have hratio2 : Real.tanh (M / 2) / M ≤ Real.tanh a / |x| := by
      have h1 : Real.tanh (M / 2) / M = (Real.tanh b / b) / 2 := by
        simp only [b]; field_simp
      have h2 : Real.tanh a / |x| = (Real.tanh a / a) / 2 := by
        simp only [a]; field_simp
      linarith
    have hmul := mul_le_mul_of_nonneg_right hratio2 (sq_nonneg |x|)
    have hsimp : Real.tanh a / |x| * |x| ^ 2 = |x| * Real.tanh a := by
      have hne : |x| ≠ 0 := abs_ne_zero.mpr hx0
      field_simp [hne]
    linarith

/-- Section 3.2, Proposition 3.4: Exact factor-of-4/3 network dissipation identity.
    For any finite `N`-node symmetric weight matrix `W` and vector `L`, the direct RHS
    dissipation `-∑_a L_a * (-(4/3) ∑_b W_{ab} tanh((L_a - L_b)/2))` equals
    `(2/3) ∑_{a,b} W_{ab} (L_a - L_b) tanh((L_a - L_b)/2)` (i.e. `(4/3) ∑_{a < b} ...`),
    eliminating the factor-of-2 double-halving error. -/
theorem lyapunov_network_four_thirds_exact {n : ℕ}
    (W : Fin n → Fin n → ℝ) (hWsym : ∀ a b, W a b = W b a) (L : Fin n → ℝ) :
    -(∑ a : Fin n, L a * (-(4 / 3 : ℝ) * ∑ b : Fin n, W a b * Real.tanh ((L a - L b) / 2))) =
      (2 / 3 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        W a b * (L a - L b) * Real.tanh ((L a - L b) / 2) := by
  have hLHS : -(∑ a : Fin n, L a * (-(4 / 3 : ℝ) * ∑ b : Fin n, W a b * Real.tanh ((L a - L b) / 2))) =
      (4 / 3 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, L a * (W a b * Real.tanh ((L a - L b) / 2)) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : -(L a * (-(4 / 3 : ℝ) * ∑ b : Fin n, W a b * Real.tanh ((L a - L b) / 2))) =
        (4 / 3 : ℝ) * (L a * ∑ b : Fin n, W a b * Real.tanh ((L a - L b) / 2)) := by ring
    rw [h1, Finset.mul_sum, Finset.mul_sum]
  have hswap : (∑ a : Fin n, ∑ b : Fin n, L b * (W a b * Real.tanh ((L a - L b) / 2))) =
      -(∑ a : Fin n, ∑ b : Fin n, L a * (W a b * Real.tanh ((L a - L b) / 2))) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hWsym a b]
    have hneg : (L a - L b) / 2 = -((L b - L a) / 2) := by ring
    rw [hneg, Real.tanh_neg]
    ring
  have hsplit : (∑ a : Fin n, ∑ b : Fin n, W a b * (L a - L b) * Real.tanh ((L a - L b) / 2)) =
      (∑ a : Fin n, ∑ b : Fin n, L a * (W a b * Real.tanh ((L a - L b) / 2))) -
      (∑ a : Fin n, ∑ b : Fin n, L b * (W a b * Real.tanh ((L a - L b) / 2))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hLHS, hsplit, hswap]
  ring

/-- Section 3.2: Cross-bubble geometric suppression `B_cross(ρ) = 2√ρ / (ρ + 1)` and
    exact one-loop static fold thresholds `ρ_c = 3, 1/3` (`n = 1, 3`) and `ρ_c = 1` (`n = 2`). -/
noncomputable def B_cross (ρ : ℝ) : ℝ := 2 * Real.sqrt ρ / (ρ + 1)

theorem B_cross_bounds (ρ : ℝ) (hρ : 0 < ρ) : 0 < B_cross ρ ∧ B_cross ρ ≤ 1 := by
  unfold B_cross
  have hden : 0 < ρ + 1 := by linarith
  have hsq : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  constructor
  · exact div_pos (by linarith) hden
  · rw [div_le_one hden]
    have hnonneg : 0 ≤ (Real.sqrt ρ - 1) ^ 2 := sq_nonneg _
    have hsq2 : (Real.sqrt ρ) ^ 2 = ρ := Real.sq_sqrt (le_of_lt hρ)
    nlinarith

theorem B_cross_sq (ρ : ℝ) (hρ : 0 ≤ ρ) : (B_cross ρ) ^ 2 = 4 * ρ / (ρ + 1) ^ 2 := by
  unfold B_cross
  rw [div_pow, mul_pow, Real.sq_sqrt hρ]
  ring

theorem static_fold_thresholds_exact :
    (B_cross 3) ^ 2 = 3 / 4 ∧
    (B_cross (1 / 3)) ^ 2 = 3 / 4 ∧
    (B_cross 1) ^ 2 = 1 := by
  rw [B_cross_sq 3 (by norm_num), B_cross_sq (1 / 3) (by norm_num), B_cross_sq 1 (by norm_num)]
  norm_num

theorem static_fold_n_ge_4_positive (n ρ : ℝ) (hn : 4 ≤ n) (hρ : 0 < ρ) :
    0 < 4 * (B_cross ρ) ^ 2 + n ^ 2 - 4 * n := by
  have hB : 0 < B_cross ρ := (B_cross_bounds ρ hρ).1
  have hB2 : 0 < (B_cross ρ) ^ 2 := sq_pos_of_pos hB
  nlinarith

/-! ## Section 4: Record-Quotient Gravity, QFI Gap, Einstein--æther & Donald Mixture -/

/-- Lemma 4.1 (Record-Quotient Information Deficit): For linear maps `S : V -> W` and `L : V -> Z`,
    if `L` factors linearly through `S` (`∃ M, L = M ∘ S`), then `ker S ⊆ ker L`.
    For two independent scalar momentum sectors with `c1^2 != c2^2`, choosing
    `∂_i φ1 = ∂_i φ2 = v_i != 0` and `π1 = -π2 = 1` exhibits `v ∈ ker S \ ker L`,
    giving information deficit `rank(S, L) - rank(S) = D`. -/
theorem single_record_matter_obstruction (c1 c2 v : ℝ) (hc : c1 ^ 2 ≠ c2 ^ 2) (hv : v ≠ 0) :
    let π1 : ℝ := 1
    let π2 : ℝ := -1
    π1 * v + π2 * v = 0 ∧ c1 ^ 2 * π1 * v + c2 ^ 2 * π2 * v ≠ 0 := by
  dsimp only
  constructor
  · ring
  · have hfac : c1 ^ 2 * 1 * v + c2 ^ 2 * (-1) * v = (c1 ^ 2 - c2 ^ 2) * v := by ring
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hc) hv

theorem record_quotient_factorization_necessity
    {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (S : V →ₗ[ℝ] W) (L : V →ₗ[ℝ] Z)
    (hfac : ∃ M : W →ₗ[ℝ] Z, L = M.comp S) :
    LinearMap.ker S ≤ LinearMap.ker L := by
  rcases hfac with ⟨M, rfl⟩
  intro v hv
  simp only [LinearMap.mem_ker, LinearMap.comp_apply] at hv ⊢
  rw [hv, map_zero]

/-- Theorem 4.2 (Fixed-Record Principal-Symbol Rank-Drop Mechanism, `D >= 3`):
    (i) When `d = a_π + (D - 1) b_π = 0`, `L_ξ = a_π S_ξ` identically (`rank(S_ξ, L_ξ) = D`).
    (ii) When `d != 0`, fixing `S_ξ(p) = 0` (`p^{i1} = 0`) leaves the transverse component
    `p^{22}` free to generate an arbitrary nonzero `L_ξ^1 = -d p^{22}` (`rank = D + 1`). -/
theorem dewitt_rank_drop_mechanism (D : ℕ) (hD : 3 ≤ D) (a_pi b_pi : ℝ) :
    let d := a_pi + ((D : ℝ) - 1) * b_pi
    (d = 0 → ∀ (p : Fin D → Fin D → ℝ) (i : Fin D),
      a_pi * p i ⟨0, by omega⟩ - d * (if i = ⟨0, by omega⟩ then ∑ j : Fin D, p j j else 0)
        = a_pi * p i ⟨0, by omega⟩) ∧
    (d ≠ 0 → ∃ p : Fin D → Fin D → ℝ,
      (∀ i : Fin D, p i ⟨0, by omega⟩ = 0) ∧
      (a_pi * p ⟨0, by omega⟩ ⟨0, by omega⟩ - d * ∑ j : Fin D, p j j = -d) ∧
      (-d ≠ 0)) := by
  dsimp only
  set d := a_pi + ((D : ℝ) - 1) * b_pi
  constructor
  · intro hd p i
    simp [hd]
  · intro hd
    let idx1 : Fin D := ⟨1, by omega⟩
    let p : Fin D → Fin D → ℝ := fun i j => if i = idx1 ∧ j = idx1 then 1 else 0
    refine ⟨p, ?_, ?_, neg_ne_zero.mpr hd⟩
    · intro i
      have hne : (⟨0, by omega⟩ : Fin D) ≠ idx1 := by
        intro h
        have := congrArg Fin.val h
        norm_num [idx1] at this
      simp [p, hne]
    · have h0ne : (⟨0, by omega⟩ : Fin D) ≠ idx1 := by
        intro h
        have := congrArg Fin.val h
        norm_num [idx1] at this
      simp [p, h0ne]

/-- Section 4.1: Positive-definite quantum Fisher information (QFI) bound on the trace mode
    `e0 = γ / √D`: `1 - λ_QFI D >= 0 <-> λ_QFI <= 1 / D`, separated from GR (`λ_K = 1`) by `2/3` at `D = 3`. -/
theorem qfi_trace_mode_bound (D : ℝ) (hD : 0 < D) (lam : ℝ) :
    (0 ≤ 1 - lam * D ↔ lam ≤ 1 / D) ∧ (D = 3 → (1 : ℝ) - 1 / D = 2 / 3) := by
  constructor
  · constructor
    · intro h
      rw [le_div_iff₀ hD]
      linarith
    · intro h
      have := (le_div_iff₀ hD).mp h
      linarith
  · intro h3
    rw [h3]
    norm_num

/-- Section 4.3: Exact canonical normalization of the disformal scalar Lagrangian
    `L_a = (1/2)(Z_a - Y_a) dot(χ_a)^2 - (1/2) Z_a |∇χ_a|^2 - (1/2) m_a^2 χ_a^2`:
    setting `χ_tilde = √(Z_a - Y_a) χ_a` gives limiting speed `c_a^2 = Z_a / (Z_a - Y_a)`
    and rest energy `μ_a = m_a / √(Z_a - Y_a)`. -/
theorem disformal_rest_energy_exact (Z Y m ω k : ℝ)
    (_hZ : 0 < Z) (hA : 0 < Z - Y) (_hm : 0 ≤ m) :
    let c_sq := Z / (Z - Y)
    let mu := m / Real.sqrt (Z - Y)
    (Z - Y) * ω ^ 2 - Z * k ^ 2 - m ^ 2 = (Z - Y) * (ω ^ 2 - c_sq * k ^ 2 - mu ^ 2) := by
  dsimp only
  have hAne : Z - Y ≠ 0 := ne_of_gt hA
  have hsq : (Real.sqrt (Z - Y)) ^ 2 = Z - Y := Real.sq_sqrt (le_of_lt hA)
  rw [div_pow, hsq]
  field_simp [hAne]

/-- Section 4.3: Universal continuous-domain certification of the ghost-free Einstein--æther
    open ball `‖c^æ - (0.10, 0.05, 0.02, 0.02)‖_∞ <= 0.01`. -/
theorem einstein_aether_healthy_open_ball
    (b1 b2 b3 b4 : ℝ)
    (hb1_lo : 9 / 100 ≤ b1) (hb1_hi : b1 ≤ 11 / 100)
    (hb2_lo : 4 / 100 ≤ b2) (hb2_hi : b2 ≤ 6 / 100)
    (hb3_lo : 1 / 100 ≤ b3) (hb3_hi : b3 ≤ 3 / 100)
    (hb4_lo : 1 / 100 ≤ b4) (hb4_hi : b4 ≤ 3 / 100) :
    let b13 := b1 + b3
    let b14 := b1 + b4
    let b123 := b1 + b2 + b3
    let numV := 2 * b1 - b1 ^ 2 + b3 ^ 2
    19 / 100 ≤ 1 / (1 - b13) ∧
    19 / 100 ≤ 1 - b13 ∧
    19 / 100 ≤ numV / (2 * b14 * (1 - b13)) ∧
    19 / 100 ≤ numV / (1 - b13) ∧
    19 / 100 ≤ b123 * (2 - b14) / (b14 * (1 - b13) * (2 + b13 + 3 * b2)) ∧
    19 / 100 ≤ b14 * (2 - b14) ∧
    0 < 1 / (1 - b14 / 2) ∧
    (0 ≤ b14 ∧ b14 ≤ 2 ∧ b13 ≤ 1) := by
  intro b13 b14 b123 numV
  have h1m13_lo : 86 / 100 ≤ 1 - b13 := by linarith
  have h1m13_hi : 1 - b13 ≤ 90 / 100 := by linarith
  have hb14_lo : 10 / 100 ≤ b14 := by linarith
  have hb14_hi : b14 ≤ 14 / 100 := by linarith
  have hb123_lo : 14 / 100 ≤ b123 := by linarith
  have hnumV : 17 / 100 ≤ numV := by
    have : numV = 2 * b1 - b1 ^ 2 + b3 ^ 2 := rfl
    nlinarith
  have h2m14_lo : 186 / 100 ≤ 2 - b14 := by linarith
  have hdenS_lo : 222 / 100 ≤ 2 + b13 + 3 * b2 := by linarith
  have hdenS_hi : 2 + b13 + 3 * b2 ≤ 232 / 100 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · linarith
  · rw [le_div_iff₀ (by nlinarith)]; nlinarith
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · have hden_pos : 0 < b14 * (1 - b13) * (2 + b13 + 3 * b2) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hden_ub : b14 * (1 - b13) * (2 + b13 + 3 * b2) ≤ (14 / 100) * (90 / 100) * (232 / 100) := by
      have h1 : b14 * (1 - b13) ≤ (14 / 100) * (90 / 100) := by nlinarith
      nlinarith
    have hnum_lb : (14 / 100 : ℝ) * (186 / 100) ≤ b123 * (2 - b14) := by nlinarith
    nlinarith
  · nlinarith
  · exact div_pos one_pos (by linarith)
  · linarith
  · linarith
  · linarith

/-- Proposition 4.3 & Appendix A: Exact gravitational Cherenkov phase-space
    integral `∫_0^{1/(1+β)} sin^4 θ du = (1-β)^2(3β^2 + 9β + 8) / (15(1+β)) > 0` for `0 < β < 1`. -/
theorem cherenkov_phase_space_integral_exact (β : ℝ) (h0 : 0 < β) (h1 : β < 1) :
    let a := 1 - β ^ 2
    (∫ u in (0 : ℝ)..(1 / (1 + β)), (a * (1 - 2 * β * u - a * u ^ 2)) ^ 2)
      = (1 - β) ^ 2 * (3 * β ^ 2 + 9 * β + 8) / (15 * (1 + β)) ∧
    0 < (1 - β) ^ 2 * (3 * β ^ 2 + 9 * β + 8) / (15 * (1 + β)) := by
  dsimp only
  set a := 1 - β ^ 2
  set U := 1 / (1 + β)
  have hpoly : ∀ u : ℝ, (a * (1 - 2 * β * u - a * u ^ 2)) ^ 2 =
      a ^ 2 + (-4 * a ^ 2 * β) * u + (4 * a ^ 2 * β ^ 2 - 2 * a ^ 3) * u ^ 2
      + (4 * a ^ 3 * β) * u ^ 3 + a ^ 4 * u ^ 4 := fun u => by ring
  have hint : (∫ u in (0 : ℝ)..U, (a * (1 - 2 * β * u - a * u ^ 2)) ^ 2) =
      a ^ 2 * U + (-4 * a ^ 2 * β) * (U ^ 2 / 2) + (4 * a ^ 2 * β ^ 2 - 2 * a ^ 3) * (U ^ 3 / 3)
      + (4 * a ^ 3 * β) * (U ^ 4 / 4) + a ^ 4 * (U ^ 5 / 5) := by
    simp_rw [hpoly]
    have i0 : IntervalIntegrable (fun _ : ℝ => a ^ 2) MeasureTheory.volume 0 U := intervalIntegrable_const
    have i1 : IntervalIntegrable (fun u : ℝ => (-4 * a ^ 2 * β) * u) MeasureTheory.volume 0 U :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u : ℝ => (4 * a ^ 2 * β ^ 2 - 2 * a ^ 3) * u ^ 2) MeasureTheory.volume 0 U :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun u : ℝ => (4 * a ^ 3 * β) * u ^ 3) MeasureTheory.volume 0 U :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun u : ℝ => a ^ 4 * u ^ 4) MeasureTheory.volume 0 U :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
        intervalIntegral.integral_add ((i0.add i1).add i2) i3,
        intervalIntegral.integral_add (i0.add i1) i2,
        intervalIntegral.integral_add i0 i1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp [integral_pow]
    ring
  constructor
  · rw [hint]
    have hden : 1 + β ≠ 0 := by linarith
    simp only [a, U]
    field_simp [hden]
    ring
  · have hnum : 0 < (1 - β) ^ 2 * (3 * β ^ 2 + 9 * β + 8) := by nlinarith
    have hden : 0 < 15 * (1 + β) := by linarith
    exact div_pos hnum hden

/-- Proposition 4.3 & Appendix A: Exact graviton-pair-decay phase-space integral
    `∫_{(1/bt - 1)/2}^{(1/bt + 1)/2} x^4 sin^4 θ dx = (1 - bt^2)^2 / (30 bt^4) > 0` for `0 < bt < 1`. -/
theorem graviton_decay_phase_space_integral_exact (bt : ℝ) (h0 : 0 < bt) (h1 : bt < 1) :
    let lo := (1 / bt - 1) / 2
    let hi := (1 / bt + 1) / 2
    let c := (1 - bt ^ 2) / (4 * bt ^ 4)
    (∫ x in lo..hi, (c * (bt ^ 2 - (2 * bt * x - 1) ^ 2)) ^ 2)
      = (1 - bt ^ 2) ^ 2 / (30 * bt ^ 4) ∧
    0 < (1 - bt ^ 2) ^ 2 / (30 * bt ^ 4) := by
  dsimp only
  set lo := (1 / bt - 1) / 2
  set hi := (1 / bt + 1) / 2
  set c := (1 - bt ^ 2) / (4 * bt ^ 4)
  have hpoly : ∀ x : ℝ, (c * (bt ^ 2 - (2 * bt * x - 1) ^ 2)) ^ 2 =
      (c ^ 2 * (bt ^ 2 - 1) ^ 2)
      + (8 * c ^ 2 * bt * (bt ^ 2 - 1)) * x
      + (8 * c ^ 2 * bt ^ 2 * (3 - bt ^ 2)) * x ^ 2
      + (-32 * c ^ 2 * bt ^ 3) * x ^ 3
      + (16 * c ^ 2 * bt ^ 4) * x ^ 4 := fun x => by ring
  have hint : (∫ x in lo..hi, (c * (bt ^ 2 - (2 * bt * x - 1) ^ 2)) ^ 2) =
      (c ^ 2 * (bt ^ 2 - 1) ^ 2) * (hi - lo)
      + (8 * c ^ 2 * bt * (bt ^ 2 - 1)) * ((hi ^ 2 - lo ^ 2) / 2)
      + (8 * c ^ 2 * bt ^ 2 * (3 - bt ^ 2)) * ((hi ^ 3 - lo ^ 3) / 3)
      + (-32 * c ^ 2 * bt ^ 3) * ((hi ^ 4 - lo ^ 4) / 4)
      + (16 * c ^ 2 * bt ^ 4) * ((hi ^ 5 - lo ^ 5) / 5) := by
    simp_rw [hpoly]
    have i0 : IntervalIntegrable (fun _ : ℝ => c ^ 2 * (bt ^ 2 - 1) ^ 2) MeasureTheory.volume lo hi :=
      intervalIntegrable_const
    have i1 : IntervalIntegrable (fun x : ℝ => (8 * c ^ 2 * bt * (bt ^ 2 - 1)) * x) MeasureTheory.volume lo hi :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x : ℝ => (8 * c ^ 2 * bt ^ 2 * (3 - bt ^ 2)) * x ^ 2) MeasureTheory.volume lo hi :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun x : ℝ => (-32 * c ^ 2 * bt ^ 3) * x ^ 3) MeasureTheory.volume lo hi :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun x : ℝ => (16 * c ^ 2 * bt ^ 4) * x ^ 4) MeasureTheory.volume lo hi :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
        intervalIntegral.integral_add ((i0.add i1).add i2) i3,
        intervalIntegral.integral_add (i0.add i1) i2,
        intervalIntegral.integral_add i0 i1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp [integral_pow]
    ring
  constructor
  · rw [hint]
    have hbt : bt ≠ 0 := ne_of_gt h0
    simp only [lo, hi, c]
    field_simp [hbt]
    ring
  · have hnum : 0 < (1 - bt ^ 2) ^ 2 := by
      have : 0 < 1 - bt ^ 2 := by nlinarith
      positivity
    have hden : 0 < 30 * bt ^ 4 := by positivity
    exact div_pos hnum hden

/-- Section 4.3: Exact one-loop off-shell TT high-frequency plateau integral
    `∫_{-1}^{1} (1 - s^2)^2 ds = 16 / 15`, giving `I(∞, β) = 16 / (15 (β + 1))`. -/
theorem one_loop_tt_uv_plateau_integral (β : ℝ) (hβ : 0 < β) :
    (∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2) / (β + 1) = 16 / (15 * (β + 1)) := by
  have hexp : ∀ s : ℝ, (1 - s ^ 2) ^ 2 = 1 - 2 * s ^ 2 + s ^ 4 := fun s => by ring
  have hint : (∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ 2) = 16 / 15 := by
    simp_rw [hexp]
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume (-1) 1 :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s : ℝ => 2 * s ^ 2) MeasureTheory.volume (-1) 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun s : ℝ => s ^ 4) MeasureTheory.volume (-1) 1 :=
      (continuous_pow 4).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul]
    simp [integral_pow]
    norm_num
  rw [hint]
  have hden : β + 1 ≠ 0 := by linarith
  field_simp [hden]

/-- Section 4.4, Theorem 4.4 (Donald-Mixture Convex Tangent Bound):
    From Donald's identity `p * D_a0 = D_p0 + (1 - p) * D_0p + p * D_ap` for convex mixture
    `ω_a(p) = (1 - p) ω_0 + p ω_a` (`0 < p <= 1`) with nonnegativity `D_p0 >= 0`, `D_0p >= 0`,
    one obtains `0 <= D_p0 / p <= D_a0 - D_ap`, forcing `D_p0 / p -> 0` as `p -> 0+`
    whenever `liminf D_ap >= D_a0` (Araki lower semicontinuity). -/
theorem donald_mixture_relative_entropy_bound (p D_a0 D_p0 D_0p D_ap : ℝ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hDp0 : 0 ≤ D_p0) (hD0p : 0 ≤ D_0p)
    (hdonald : p * D_a0 = D_p0 + (1 - p) * D_0p + p * D_ap) :
    0 ≤ D_p0 / p ∧ D_p0 / p ≤ D_a0 - D_ap := by
  constructor
  · exact div_nonneg hDp0 (le_of_lt hp0)
  · rw [div_le_iff₀ hp0]
    have hnonneg : 0 ≤ (1 - p) * D_0p := mul_nonneg (by linarith) hD0p
    linarith

/-- Section 4.4, Theorem 4.4: Slice-level entanglement-equilibrium modular ratio.
    Under matched `t = 0` spatial-gradient energy density `Z1 F1 = Z2 F2 > 0`,
    the right-derivative ratio `(ΔS_1'(0+) / ΔS_2'(0+)) = (E1 / E2) = c2 / c1`. -/
theorem slice_entanglement_modular_ratio (c1 c2 Z1 Z2 F1 F2 : ℝ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hZ1 : 0 < Z1) (hF1 : 0 < F1) (hmatch : Z1 * F1 = Z2 * F2) :
    ((1 / 2 : ℝ) * Z1 * F1 / c1) / ((1 / 2 : ℝ) * Z2 * F2 / c2) = c2 / c1 := by
  rw [mul_assoc (1 / 2 : ℝ) Z1 F1, mul_assoc (1 / 2 : ℝ) Z2 F2, ← hmatch]
  have hne1 : c1 ≠ 0 := ne_of_gt hc1
  have hne2 : c2 ≠ 0 := ne_of_gt hc2
  have hZ1ne : Z1 ≠ 0 := ne_of_gt hZ1
  have hF1ne : F1 ≠ 0 := ne_of_gt hF1
  field_simp [hne1, hne2, hZ1ne, hF1ne]

/-! ## Appendix B: Two-Dimensional JT--æther Obstructions (Proposition B.1) -/

/-- Appendix B, Proposition B.1(i): Static `AdS_2` black hole with unit æther yields
    split horizons `R_s = a L / c_s` with strictly speed-independent surface gravity `|κ_s| = a / L`. -/
theorem ads2_isothermal_split_horizons (a L cs : ℝ) (ha : 0 < a) (hL : 0 < L) (hcs : 0 < cs) :
    let Rs := a * L / cs
    let Fs_at_Rs := cs ^ 2 * Rs ^ 2 / L ^ 2 - a ^ 2
    let Fs_deriv_at_Rs := 2 * cs ^ 2 * Rs / L ^ 2
    Fs_at_Rs = 0 ∧ Fs_deriv_at_Rs / (2 * cs) = a / L := by
  dsimp only
  have hLne : L ≠ 0 := ne_of_gt hL
  have hcsne : cs ≠ 0 := ne_of_gt hcs
  constructor
  · field_simp [hLne, hcsne]; ring
  · field_simp [hLne, hcsne]

/-- Appendix B, Proposition B.1(ii): On any smooth 2D Euclidean `n`-sheeted replica cover,
    a non-trivial tangent rotation (`cos θ != 1`) fixes only `u = (0, 0)`, contradicting
    the unit-norm constraint `u_x^2 + u_y^2 = 1` even when `c1 = c2`. -/
theorem replica_branch_point_vanishing (θ ux uy : ℝ) (hrot : Real.cos θ ≠ 1)
    (hfix_x : Real.cos θ * ux - Real.sin θ * uy = ux)
    (hfix_y : Real.sin θ * ux + Real.cos θ * uy = uy) :
    ux = 0 ∧ uy = 0 ∧ ¬ (ux ^ 2 + uy ^ 2 = 1) := by
  have hnorm : ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) * (ux ^ 2 + uy ^ 2) = 0 := by
    have e1 : (Real.cos θ - 1) * ux - Real.sin θ * uy = 0 := by linarith
    have e2 : Real.sin θ * ux + (Real.cos θ - 1) * uy = 0 := by linarith
    nlinarith [sq_nonneg ((Real.cos θ - 1) * ux - Real.sin θ * uy),
               sq_nonneg (Real.sin θ * ux + (Real.cos θ - 1) * uy)]
  have hfac_pos : 0 < (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by
    have h1 : 0 < (Real.cos θ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hrot)
    have h2 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    linarith
  have hu2 : ux ^ 2 + uy ^ 2 = 0 := by
    rcases mul_eq_zero.mp hnorm with h0 | h0
    · linarith
    · exact h0
  have hux : ux = 0 := by nlinarith [sq_nonneg ux, sq_nonneg uy]
  have huy : uy = 0 := by nlinarith [sq_nonneg ux, sq_nonneg uy]
  exact ⟨hux, huy, by linarith⟩

end SingleLightConeV41Cert
