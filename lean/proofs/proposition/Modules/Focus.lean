import Target

open Polynomial

namespace BKMFocus

abbrev Configuration := Fin 2 → ℝ
abbrev Phase := Configuration × Configuration

noncomputable def equilibrium : Phase := (![0, 1], 0)

/-- Coefficients of the reduced potential in the companion basis. -/
noncomputable def potential (w : Configuration) : Configuration :=
  ![w 0 * (w 1 - 1) - w 0 ^ 3 / 2, ((w 1 - 1) ^ 2 - w 0 ^ 2 * w 1) / 2]

noncomputable def h0 (x : Phase) : ℝ :=
  x.2 0 * x.2 1 + x.1 0 * x.2 1 ^ 2 / 2 +
    x.1 0 * (x.1 1 - 1) - x.1 0 ^ 3 / 2

noncomputable def h1 (x : Phase) : ℝ :=
  (x.2 0 ^ 2 + 2 * x.1 0 * x.2 0 * x.2 1 + (x.1 0 ^ 2 - x.1 1) * x.2 1 ^ 2) / 2 +
    ((x.1 1 - 1) ^ 2 - x.1 0 ^ 2 * x.1 1) / 2

private noncomputable def firstDirectional (H : Phase → ℝ) (x v : Phase) : ℝ := fderiv ℝ H x v

private theorem directional_eq_deriv (H : Phase → ℝ) {x : Phase}
    (hx : DifferentiableAt ℝ H x) (v : Phase) :
    firstDirectional H x v = deriv (fun t : ℝ => H (x + t • v)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hH : HasFDerivAt H (fderiv ℝ H x) ((fun t : ℝ => x + t • v) 0) := by
    simpa using hx.hasFDerivAt
  exact (hH.comp_hasDerivAt 0 hline).deriv.symm

private theorem h0_smooth : ContDiff ℝ 2 h0 := by unfold h0; fun_prop
private theorem h1_smooth : ContDiff ℝ 2 h1 := by unfold h1; fun_prop

private noncomputable def velocity0 (x v : Phase) : ℝ :=
  v.2 0 * x.2 1 + x.2 0 * v.2 1 + v.1 0 * x.2 1 ^ 2 / 2 +
    x.1 0 * x.2 1 * v.2 1 + v.1 0 * (x.1 1 - 1) + x.1 0 * v.1 1 -
    3 * x.1 0 ^ 2 * v.1 0 / 2

private noncomputable def velocity1 (x v : Phase) : ℝ :=
  x.2 0 * v.2 0 + v.1 0 * x.2 0 * x.2 1 + x.1 0 * v.2 0 * x.2 1 +
    x.1 0 * x.2 0 * v.2 1 + (2 * x.1 0 * v.1 0 - v.1 1) * x.2 1 ^ 2 / 2 +
    (x.1 0 ^ 2 - x.1 1) * x.2 1 * v.2 1 + (x.1 1 - 1) * v.1 1 -
    (2 * x.1 0 * v.1 0 * x.1 1 + x.1 0 ^ 2 * v.1 1) / 2

private theorem fst_line (x v : Phase) (t : ℝ) (i : Fin 2) :
    (x + t • v).1 i = x.1 i + t * v.1 i := rfl

private theorem snd_line (x v : Phase) (t : ℝ) (i : Fin 2) :
    (x + t • v).2 i = x.2 i + t * v.2 i := rfl

private theorem h0_directional (x v : Phase) : firstDirectional h0 x v = velocity0 x v := by
  rw [directional_eq_deriv h0 (h0_smooth.differentiable (by norm_num) x)]
  simp only [h0, velocity0, fst_line, snd_line]
  simp (disch := fun_prop) [deriv_div_const]
  ring

private theorem h1_directional (x v : Phase) : firstDirectional h1 x v = velocity1 x v := by
  rw [directional_eq_deriv h1 (h1_smooth.differentiable (by norm_num) x)]
  simp only [h1, velocity1, fst_line, snd_line]
  simp (disch := fun_prop) [deriv_div_const]
  ring

private theorem directional_second (H : Phase → ℝ) (hH : ContDiff ℝ 2 H) (x v : Phase) :
    fderiv ℝ (fderiv ℝ H) x v v = firstDirectional (fun y => firstDirectional H y v) x v := by
  have hs : DifferentiableAt ℝ (fderiv ℝ H) x :=
    (hH.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable (by norm_num) x
  unfold firstDirectional
  rw [fderiv_clm_apply hs (differentiableAt_const (c := v))]
  simp

/-- The Hessian of the first integral evaluated on a tangent vector. -/
theorem h0_second (v : Phase) :
    fderiv ℝ (fderiv ℝ h0) equilibrium v v / 2 = v.2 0 * v.2 1 + v.1 0 * v.1 1 := by
  rw [directional_second h0 h0_smooth, show (fun y => firstDirectional h0 y v) =
    (fun y => velocity0 y v) from funext fun y => h0_directional y v,
    directional_eq_deriv _ (by unfold velocity0; fun_prop)]
  simp only [velocity0, fst_line, snd_line, equilibrium]
  simp (disch := fun_prop) [deriv_div_const]
  ring

theorem h1_second (v : Phase) :
    fderiv ℝ (fderiv ℝ h1) equilibrium v v / 2 =
      (v.2 0 ^ 2 - v.2 1 ^ 2 + v.1 1 ^ 2 - v.1 0 ^ 2) / 2 := by
  rw [directional_second h1 h1_smooth, show (fun y => firstDirectional h1 y v) =
    (fun y => velocity1 y v) from funext fun y => h1_directional y v,
    directional_eq_deriv _ (by unfold velocity1; fun_prop)]
  simp only [velocity1, fst_line, snd_line, equilibrium]
  simp (disch := fun_prop) [deriv_div_const]
  ring

/-- Linear symplectic coordinates for the two quadratic parts. -/
noncomputable def focusChange : Phase ≃ₗ[ℝ] Phase where
  toFun v := (![v.1 0 - v.2 0 / 2, v.1 1 + v.2 1 / 2],
              ![v.1 0 + v.2 0 / 2, -v.1 1 + v.2 1 / 2])
  invFun v := (![(v.1 0 + v.2 0) / 2, (v.1 1 - v.2 1) / 2],
               ![v.2 0 - v.1 0, v.1 1 + v.2 1])
  left_inv v := by ext i <;> fin_cases i <;> simp; all_goals ring
  right_inv v := by ext i <;> fin_cases i <;> simp; all_goals ring
  map_add' u v := by ext i <;> fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i <;> fin_cases i <;> simp <;> ring

theorem h0_stationary : fderiv ℝ h0 equilibrium = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change firstDirectional h0 equilibrium v = 0
  rw [h0_directional]
  simp [velocity0, equilibrium]

theorem h1_stationary : fderiv ℝ h1 equilibrium = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change firstDirectional h1 equilibrium v = 0
  rw [h1_directional]
  simp [velocity1, equilibrium]

theorem two_C_half (r : ℝ) : (2 : Polynomial ℝ) * C (r / 2) = C r := by
  rw [show (2 : Polynomial ℝ) = C (2 : ℝ) by rfl, ← map_mul]
  congr 1
  ring

noncomputable def basePolynomial : Polynomial ℝ := X ^ 2 + 1

end BKMFocus
