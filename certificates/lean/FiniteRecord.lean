module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

public section

set_option autoImplicit false
open scoped BigOperators

/-! Finite moment records of normalized weights. Jet-to-moment identification
in any matter model is separate from these finite-dimensional statements. -/
namespace FiniteRecord

/-- The monomial record up to degree `Fin n` (degree 0 is normalization). -/
noncomputable def moment {n : ℕ} (q w : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i, w i * q i ^ j

/-- With `n` known distinct nodes, the first `n` moments recover all weights. -/
theorem full_moment_record_injective {n : ℕ} (q : Fin n → ℝ) (hq : Function.Injective q)
    (w v : Fin n → ℝ) (h : ∀ j : Fin n, moment q w j = moment q v j) : w = v := by
  have hz : (fun i => w i - v i) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hq
    intro j
    change ∑ i, (w i - v i) * q i ^ (j : ℕ) = 0
    calc
      _ = ∑ i, (w i * q i ^ (j : ℕ) - v i * q i ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = moment q w j - moment q v j := by rw [Finset.sum_sub_distrib, moment, moment]
      _ = 0 := sub_eq_zero.mpr (h j)
  funext i
  exact sub_eq_zero.mp (congrFun hz i)

/-- A degree-`k` approximant to a response gives twice its uniform error as
an upper bound for gaps between any two matching normalized mixtures.
The argument is finite weak duality; it does not assert general attainment. -/
theorem response_gap_le_twice_uniform_error {n k : ℕ} (q w v R : Fin n → ℝ)
    (a : Fin k → ℝ) (ε : ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw1 : ∑ i, w i = 1) (hv1 : ∑ i, v i = 1)
    (hmatch : ∀ j : Fin k, moment q w j = moment q v j)
    (herr : ∀ i, |R i - ∑ j, a j * q i ^ (j : ℕ)| ≤ ε) :
    |(∑ i, w i * R i) - (∑ i, v i * R i)| ≤ 2 * ε := by
  let P := fun i : Fin n => ∑ j : Fin k, a j * q i ^ (j : ℕ)
  have hpol (p : Fin n → ℝ) : (∑ i, p i * P i) = ∑ j : Fin k, a j * moment q p j := by
    simp only [P, Finset.mul_sum, moment]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have heq : (∑ i, w i * P i) = ∑ i, v i * P i := by
    simp only [hpol, hmatch]
  have hb (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
      |∑ i, p i * (R i - P i)| ≤ ε := calc
    _ ≤ ∑ i, |p i * (R i - P i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i * ε := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (herr i) (hp i)
    _ = ε := by rw [← Finset.sum_mul, hp1, one_mul]
  have hgap : (∑ i, w i * R i) - (∑ i, v i * R i) =
      (∑ i, w i * (R i - P i)) - (∑ i, v i * (R i - P i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  rw [hgap]
  exact (abs_sub _ _).trans (by linarith [hb w hw hw1, hb v hv hv1])

/-- Exact separating mixtures for squared speeds `(1,4,9)`, with equal first
moments and response `q⁻¹ᐟ²`. The exact gap is `1/4`. -/
theorem three_node_separation :
    let q : Fin 3 → ℝ := ![1, 4, 9]
    let w : Fin 3 → ℝ := ![5 / 8, 0, 3 / 8]
    let v : Fin 3 → ℝ := ![0, 1, 0]
    (∀ i, 0 ≤ w i ∧ 0 ≤ v i) ∧ moment q w 0 = 1 ∧ moment q v 0 = 1 ∧
    moment q w 1 = moment q v 1 ∧
    ((∑ i, w i / Real.sqrt (q i)) - ∑ i, v i / Real.sqrt (q i)) = 1 / 4 := by
  have h4 : Real.sqrt 4 = 2 := Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num) |>.2 (by norm_num)
  have h9 : Real.sqrt 9 = 3 := Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num) |>.2 (by norm_num)
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [moment, Fin.sum_univ_three, h4, h9]

end FiniteRecord
