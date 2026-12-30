import Target
import Focus

open Polynomial

open BKMFocus in
theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨2, 1, ?_⟩
  intro Configuration Phase characteristic companion cometric adjugateCoefficient
    normalizedNumerator regularConfiguration representsPotential integral quadraticPart
    omega coordinate williamsonQuadratic isFocusEquilibrium
  -- The rational separation function reduces to (X² + 1)² / 2.
  let coeff : ℕ → ℝ := fun j => if j = 2 then 2 else if j = 4 then 1 else 0
  let m : Polynomial ℝ := 2 * X
  let denominator : Polynomial ℝ := C 2
  have denominator_coprime (f : Polynomial ℝ) : IsCoprime f denominator := by
    refine ⟨0, C (1 / 2), ?_⟩
    rw [zero_mul, zero_add]
    change C (1 / 2 : ℝ) * C 2 = 1
    rw [← map_mul]
    norm_num
  have characteristic_eq (w : Configuration) :
      characteristic w = X ^ 2 + C (w 0) * X + C (w 1) := by
    simp [characteristic, Fin.sum_univ_two, add_assoc]
  have adj_zero (w : Configuration) : adjugateCoefficient w 0 = 1 := by
    unfold adjugateCoefficient
    simp only [show (0 : Fin 2).val = 0 from rfl, pow_zero, Nat.not_lt_zero, ite_false,
      Finset.sum_const_zero, add_zero]
  have adj_one (w : Configuration) : adjugateCoefficient w 1 = companion w + w 0 • 1 := by
    unfold adjugateCoefficient
    simp only [show (1 : Fin 2).val = 1 from rfl, pow_one, Fin.sum_univ_two]
    norm_num [Fin.val_zero, Fin.val_one]
  have integral_zero : integral potential 0 = h0 := by
    funext v
    simp only [integral, adj_zero]
    norm_num [potential, cometric, h0, Fin.sum_univ_two, Matrix.one_apply]
    ring
  have integral_one : integral potential 1 = h1 := by
    funext v
    simp only [integral, adj_one, Matrix.add_apply, Matrix.smul_apply]
    norm_num [potential, cometric, companion, h1, Fin.sum_univ_two, Matrix.one_apply]
    ring
  refine ⟨coeff, m, X, basePolynomial ^ 2, denominator, potential, equilibrium,
    by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (by norm_num) X_ne_zero
  · exact natDegree_mul_le.trans (by simp)
  · norm_num [normalizedNumerator, coeff, basePolynomial, Finset.sum_range_succ]
    rw [show C (2 : ℝ) = (2 : Polynomial ℝ) from rfl]
    ring
  · change (2 : Polynomial ℝ) * X = X * 2
    exact mul_comm _ _
  · exact denominator_coprime _
  · intro w _
    unfold representsPotential
    rw [characteristic_eq w]
    -- Expand the square of the difference of the two characteristic polynomials.
    refine ⟨X ^ 2 + C (w 0) * X + C (w 1) - 2 * basePolynomial - C (w 0 ^ 2), ?_⟩
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_one, pow_zero,
      potential, Matrix.cons_val_zero, Matrix.cons_val_one,
      show denominator = (2 : Polynomial ℝ) from rfl, mul_add, ← mul_assoc]
    rw [show w 0 * (w 1 - 1) - w 0 ^ 3 / 2 =
      (2 * w 0 * (w 1 - 1) - w 0 ^ 3) / 2 by ring, two_C_half, two_C_half]
    simp only [basePolynomial, C_sub, C_mul, C_pow, C_1, C_ofNat]
    ring
  · exact denominator_coprime _
  · unfold isFocusEquilibrium
    refine ⟨?_, 0, 0, 1, by decide, by decide, focusChange, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [integral_zero] using h0_stationary
      · simpa [integral_one] using h1_stationary
    · intro u v
      simp [omega, focusChange, Fin.sum_univ_two]
      ring
    · congr 1
      have calc0 (v : Phase) : quadraticPart (integral potential 0) equilibrium (focusChange v) =
          williamsonQuadratic 0 0 1 v := by
        simp only [quadraticPart, integral_zero]
        rw [h0_second (focusChange v)]
        norm_num [williamsonQuadratic, coordinate, focusChange]
        ring
      have calc1 (v : Phase) : quadraticPart (integral potential 1) equilibrium (focusChange v) =
          williamsonQuadratic 0 0 0 v := by
        simp only [quadraticPart, integral_one]
        rw [h1_second (focusChange v)]
        norm_num [williamsonQuadratic, coordinate, focusChange]
        ring
      ext f
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨1, (funext calc0).symm⟩
        · exact ⟨0, (funext calc1).symm⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨1, funext calc1⟩
        · exact ⟨0, funext calc0⟩
