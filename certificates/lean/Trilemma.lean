module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic

public section

set_option autoImplicit false

/-! Auxiliary identities for the conditional small-ball response (`thm:trilemma`, Sec. 5.5).
The two equilibrium equations are hypotheses. This module certifies the
4D small-ball modular weight integral, UV symplectic-product speed invariance,
equilibrium-forced inverse-speed coupling `G_a/G_b = c_b/c_a` and active Eötvös ratio,
the divergence residual for the specified weighted source, the constrained Einstein--æther lapse
identity `ρ_act = H_a`, and the conformal dilaton trace sign obstruction. -/
namespace Trilemma

/-- Exact 4D small-ball radial weight integral `∫₀ᴿ 4π r² (R² - r²)/(2R) dr = 4π R⁴ / 15`. -/
theorem ball_weight_radial_integral (R : ℝ) (hR : R ≠ 0) :
    (∫ r in (0 : ℝ)..R, 4 * Real.pi * r ^ 2 * ((R ^ 2 - r ^ 2) / (2 * R))) =
      4 * Real.pi * R ^ 4 / 15 := by
  have hrew : (fun r : ℝ => 4 * Real.pi * r ^ 2 * ((R ^ 2 - r ^ 2) / (2 * R))) =
      (fun r : ℝ => (2 * Real.pi * R) * r ^ 2 - (2 * Real.pi / R) * r ^ 4) := by
    funext r
    field_simp [hR]
    ring
  rw [hrew]
  have hi2 : IntervalIntegrable (fun r : ℝ => (2 * Real.pi * R) * r ^ 2)
      MeasureTheory.volume 0 R :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun r : ℝ => (2 * Real.pi / R) * r ^ 4)
      MeasureTheory.volume 0 R :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi2 hi4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [integral_pow]
  field_simp [hR]
  ring

/-- In the massless UV limit, rescaling `X_A ↦ c⁻¹ X₀`, `P_A ↦ c P₀` leaves the
subregion symplectic product `X_A P_A` strictly independent of the propagation speed `c`. -/
theorem uv_symplectic_product_speed_invariant {n : ℕ} (c : ℝ) (hc : c ≠ 0)
    (X₀ P₀ : Matrix (Fin n) (Fin n) ℝ) :
    (c⁻¹ • X₀) * (c • P₀) = X₀ * P₀ := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The two assumed small-ball balance equations determine species-dependent
active couplings `G_a = G_eff * c_* / c_a`, ratio `G₁ / G₂ = c₂ / c₁`, and nonzero
active Eötvös ratio `2 (c₂ - c₁) / (c₁ + c₂)` whenever `c₁ ≠ c₂`. -/
theorem equilibrium_forces_inverse_speed_coupling_and_eotvos
    (R c₁ c₂ cStar G_eff G₁ G₂ : ℝ)
    (hR : 0 < R) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcStar : 0 < cStar) (hG : 0 < G_eff)
    (heq₁ : -(cStar ^ 3 / (4 * G_eff)) * (4 * Real.pi * R ^ 4 / 15) *
        (8 * Real.pi * G₁ / cStar ^ 4) + 8 * Real.pi ^ 2 * R ^ 4 / (15 * c₁) = 0)
    (heq₂ : -(cStar ^ 3 / (4 * G_eff)) * (4 * Real.pi * R ^ 4 / 15) *
        (8 * Real.pi * G₂ / cStar ^ 4) + 8 * Real.pi ^ 2 * R ^ 4 / (15 * c₂) = 0) :
    G₁ = G_eff * cStar / c₁ ∧
    G₂ = G_eff * cStar / c₂ ∧
    G₁ / G₂ = c₂ / c₁ ∧
    2 * (G₁ - G₂) / (G₁ + G₂) = 2 * (c₂ - c₁) / (c₁ + c₂) ∧
    (c₁ ≠ c₂ → G₁ ≠ G₂ ∧ 2 * (G₁ - G₂) / (G₁ + G₂) ≠ 0) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsolve : ∀ c G : ℝ, 0 < c →
      -(cStar ^ 3 / (4 * G_eff)) * (4 * Real.pi * R ^ 4 / 15) *
        (8 * Real.pi * G / cStar ^ 4) + 8 * Real.pi ^ 2 * R ^ 4 / (15 * c) = 0 →
      G = G_eff * cStar / c := by
    intro c G hc heq
    have hfac : 8 * Real.pi ^ 2 * R ^ 4 / (15 * G_eff * cStar * c) ≠ 0 := by positivity
    have hlin : (8 * Real.pi ^ 2 * R ^ 4 / (15 * G_eff * cStar * c)) *
        (G_eff * cStar - G * c) = 0 := by
      have h' : -(cStar ^ 3 / (4 * G_eff)) * (4 * Real.pi * R ^ 4 / 15) *
          (8 * Real.pi * G / cStar ^ 4) + 8 * Real.pi ^ 2 * R ^ 4 / (15 * c) =
          (8 * Real.pi ^ 2 * R ^ 4 / (15 * G_eff * cStar * c)) *
            (G_eff * cStar - G * c) := by
        field_simp [hG.ne', hcStar.ne', hc.ne']
        ring
      linarith
    have hzero : G_eff * cStar - G * c = 0 := (mul_eq_zero.mp hlin).resolve_left hfac
    have hmul : G * c = G_eff * cStar := by linarith
    exact (eq_div_iff hc.ne').mpr hmul
  have hG₁ : G₁ = G_eff * cStar / c₁ := hsolve c₁ G₁ hc₁ heq₁
  have hG₂ : G₂ = G_eff * cStar / c₂ := hsolve c₂ G₂ hc₂ heq₂
  have hsum_c : c₁ + c₂ ≠ 0 := by positivity
  have hsum_G : G₁ + G₂ ≠ 0 := by rw [hG₁, hG₂]; positivity
  refine ⟨hG₁, hG₂, ?_, ?_, ?_⟩
  · rw [hG₁, hG₂]
    field_simp [hG.ne', hcStar.ne', hc₁.ne', hc₂.ne']
  · rw [hG₁, hG₂]
    field_simp [hG.ne', hcStar.ne', hc₁.ne', hc₂.ne', hsum_c]
    ring
  · intro hne
    have hdiff : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    refine ⟨?_, ?_⟩
    · intro hGeq
      rw [hG₁, hG₂] at hGeq
      have h' : G_eff * cStar * c₂ = G_eff * cStar * c₁ :=
        (div_eq_div_iff hc₁.ne' hc₂.ne').mp hGeq
      exact hne ((mul_left_cancel₀ (mul_pos hG hcStar).ne' h').symm)
    · rw [show 2 * (G₁ - G₂) / (G₁ + G₂) = 2 * (c₂ - c₁) / (c₁ + c₂) by
        rw [hG₁, hG₂]; field_simp [hG.ne', hcStar.ne', hc₁.ne', hc₂.ne', hsum_c]; ring]
      exact div_ne_zero (mul_ne_zero two_ne_zero hdiff) hsum_c

/-- For the postulated inverse-speed weighted source alone, unequal speeds and
nonzero exchange give a nonzero divergence component. Extra stresses are outside this calculation. -/
theorem bianchi_divergence_obstruction (c₁ c₂ cStar G_eff F : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hcStar : 0 < cStar) (hG : 0 < G_eff)
    (hne : c₁ ≠ c₂) (hF : F ≠ 0) :
    (8 * Real.pi * G_eff / cStar ^ 3) * (F / c₁ + (-F) / c₂) =
      8 * Real.pi * G_eff * (c₂ - c₁) * F / (cStar ^ 3 * c₁ * c₂) ∧
    (8 * Real.pi * G_eff / cStar ^ 3) * (F / c₁ + (-F) / c₂) ≠ 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have heq : (8 * Real.pi * G_eff / cStar ^ 3) * (F / c₁ + (-F) / c₂) =
      8 * Real.pi * G_eff * (c₂ - c₁) * F / (cStar ^ 3 * c₁ * c₂) := by
    field_simp [hcStar.ne', hc₁.ne', hc₂.ne']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnum : 8 * Real.pi * G_eff * (c₂ - c₁) * F ≠ 0 := by
    have h1 : 8 * Real.pi * G_eff ≠ 0 := by positivity
    have h2 : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    exact mul_ne_zero (mul_ne_zero h1 h2) hF
  have hden : cStar ^ 3 * c₁ * c₂ ≠ 0 := by positivity
  exact div_ne_zero hnum hden

/-- With unit-norm æther constraint `λ (g_{μν} u^μ u^ν + 1)`, solving the `u⁰` equation
of motion at the flat aligned background yields `λ = -Y φ̇² / 2`, and substituting back
gives the exact active-mass lapse identity `-∂L_tot/∂N|_{N=1} = H_a` (unit weight for every `c_a`). -/
theorem constrained_aether_lapse_identity (Z Y m dt_phi dx_phi phi lam : ℝ) :
    let L_u0 : ℝ → ℝ := fun u0 =>
      (1 / 2 * (Z - Y * u0 ^ 2) * dt_phi ^ 2 - 1 / 2 * Z * dx_phi ^ 2 - 1 / 2 * m ^ 2 * phi ^ 2) +
        lam * (-u0 ^ 2 + 1)
    let L_N : ℝ → ℝ := fun N =>
      N * (1 / 2 * (Z / N ^ 2 - Y) * dt_phi ^ 2 - 1 / 2 * Z * dx_phi ^ 2 -
        1 / 2 * m ^ 2 * phi ^ 2) + N * (-1 / 2 * Y * dt_phi ^ 2) * (-N ^ 2 + 1)
    (deriv L_u0 1 = 0 ↔ lam = -1 / 2 * Y * dt_phi ^ 2) ∧
    (-deriv L_N 1 = 1 / 2 * (Z - Y) * dt_phi ^ 2 + 1 / 2 * Z * dx_phi ^ 2 +
      1 / 2 * m ^ 2 * phi ^ 2) := by
  dsimp only
  have hdu0 : deriv (fun u0 : ℝ =>
      (1 / 2 * (Z - Y * u0 ^ 2) * dt_phi ^ 2 - 1 / 2 * Z * dx_phi ^ 2 - 1 / 2 * m ^ 2 * phi ^ 2) +
        lam * (-u0 ^ 2 + 1)) 1 = -Y * dt_phi ^ 2 - 2 * lam := by
    have h1 : HasDerivAt (fun u0 : ℝ =>
        (1 / 2 * (Z - Y * u0 ^ 2) * dt_phi ^ 2 - 1 / 2 * Z * dx_phi ^ 2 - 1 / 2 * m ^ 2 * phi ^ 2) +
          lam * (-u0 ^ 2 + 1)) (-Y * dt_phi ^ 2 - 2 * lam) 1 := by
      have hpow : HasDerivAt (fun u0 : ℝ => u0 ^ 2) (2 * (1 : ℝ) ^ (2 - 1)) 1 :=
        hasDerivAt_pow 2 1
      have ha : HasDerivAt (fun u0 : ℝ => 1 / 2 * (Z - Y * u0 ^ 2) * dt_phi ^ 2 -
          1 / 2 * Z * dx_phi ^ 2 - 1 / 2 * m ^ 2 * phi ^ 2)
          (1 / 2 * (0 - Y * (2 * (1 : ℝ) ^ (2 - 1))) * dt_phi ^ 2 - 0 - 0) 1 :=
        ((((hasDerivAt_const 1 Z).sub (hpow.const_mul Y)).const_mul (1 / 2)).mul_const
          (dt_phi ^ 2)).sub (hasDerivAt_const 1 _) |>.sub (hasDerivAt_const 1 _)
      have hb : HasDerivAt (fun u0 : ℝ => lam * (-u0 ^ 2 + 1))
          (lam * (-(2 * (1 : ℝ) ^ (2 - 1)) + 0)) 1 :=
        (hpow.neg.add (hasDerivAt_const 1 1)).const_mul lam
      convert ha.add hb using 1
      ring
    exact h1.deriv
  have hdN : deriv (fun N : ℝ =>
      N * (1 / 2 * (Z / N ^ 2 - Y) * dt_phi ^ 2 - 1 / 2 * Z * dx_phi ^ 2 -
        1 / 2 * m ^ 2 * phi ^ 2) + N * (-1 / 2 * Y * dt_phi ^ 2) * (-N ^ 2 + 1)) 1 =
      -(1 / 2 * (Z - Y) * dt_phi ^ 2 + 1 / 2 * Z * dx_phi ^ 2 + 1 / 2 * m ^ 2 * phi ^ 2) := by
    have h2 : HasDerivAt (fun N : ℝ =>
        N * (1 / 2 * (Z / N ^ 2 - Y) * dt_phi ^ 2 - 1 / 2 * Z * dx_phi ^ 2 -
          1 / 2 * m ^ 2 * phi ^ 2) + N * (-1 / 2 * Y * dt_phi ^ 2) * (-N ^ 2 + 1))
        (-(1 / 2 * (Z - Y) * dt_phi ^ 2 + 1 / 2 * Z * dx_phi ^ 2 + 1 / 2 * m ^ 2 * phi ^ 2)) 1 := by
      have hid : HasDerivAt (fun N : ℝ => N) 1 1 := hasDerivAt_id 1
      have hpow : HasDerivAt (fun N : ℝ => N ^ 2) (2 * (1 : ℝ) ^ (2 - 1)) 1 :=
        hasDerivAt_pow 2 1
      have hdiv : HasDerivAt (fun N : ℝ => Z / N ^ 2)
          ((0 * (1 : ℝ) ^ 2 - Z * (2 * (1 : ℝ) ^ (2 - 1))) / ((1 : ℝ) ^ 2) ^ 2) 1 :=
        (hasDerivAt_const 1 Z).div hpow (by norm_num)
      have hinner : HasDerivAt (fun N : ℝ => 1 / 2 * (Z / N ^ 2 - Y) * dt_phi ^ 2 -
          1 / 2 * Z * dx_phi ^ 2 - 1 / 2 * m ^ 2 * phi ^ 2)
          (1 / 2 * (((0 * (1 : ℝ) ^ 2 - Z * (2 * (1 : ℝ) ^ (2 - 1))) / ((1 : ℝ) ^ 2) ^ 2) - 0) *
            dt_phi ^ 2 - 0 - 0) 1 :=
        (((hdiv.sub (hasDerivAt_const 1 Y)).const_mul (1 / 2)).mul_const (dt_phi ^ 2)).sub
          (hasDerivAt_const 1 _) |>.sub (hasDerivAt_const 1 _)
      have hterm1 := hid.mul hinner
      have hterm2 := (hid.mul_const (-1 / 2 * Y * dt_phi ^ 2)).mul
        (hpow.neg.add (hasDerivAt_const 1 1))
      convert hterm1.add hterm2 using 1
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    exact h2.deriv
  refine ⟨?_, ?_⟩
  · rw [hdu0]
    constructor <;> intro h <;> linarith
  · rw [hdN]; ring

/-- The flat-frame stress-tensor trace `T^μ_μ = 2 E_kin - 2 E_grad - 4 E_pot` has ratios
`+2`, `-2`, `-4` relative to `H = E_kin + E_grad + E_pot` on pure kinetic, gradient,
and potential states; hence no scalar trace coupling `β T^μ_μ` can reproduce `H / c`.
-/
theorem conformal_dilaton_trace_sign_conflict (c : ℝ) (hc : c ≠ 0) :
    let H : ℝ → ℝ → ℝ → ℝ := fun Ek Eg Ep => Ek + Eg + Ep
    let Ttr : ℝ → ℝ → ℝ → ℝ := fun Ek Eg Ep => 2 * Ek - 2 * Eg - 4 * Ep
    (∀ Ek : ℝ, 0 < Ek → Ttr Ek 0 0 / H Ek 0 0 = 2) ∧
    (∀ Eg : ℝ, 0 < Eg → Ttr 0 Eg 0 / H 0 Eg 0 = -2) ∧
    (∀ Ep : ℝ, 0 < Ep → Ttr 0 0 Ep / H 0 0 Ep = -4) ∧
    ¬ ∃ β : ℝ, ∀ Ek Eg Ep : ℝ, β * Ttr Ek Eg Ep = H Ek Eg Ep / c := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ek hEk; field_simp [hEk.ne']; ring
  · intro Eg hEg; field_simp [hEg.ne']; ring
  · intro Ep hEp; field_simp [hEp.ne']; ring
  · rintro ⟨β, hβ⟩
    have h1 := hβ 1 0 0
    have h2 := hβ 0 1 0
    have h3 : (2 : ℝ) / c = 0 := by
      calc (2 : ℝ) / c = (1 + 0 + 0) / c + (0 + 1 + 0) / c := by ring
      _ = β * (2 * 1 - 2 * 0 - 4 * 0) + β * (2 * 0 - 2 * 1 - 4 * 0) := by rw [← h1, ← h2]
      _ = 0 := by ring
    exact div_ne_zero two_ne_zero hc h3

end Trilemma
