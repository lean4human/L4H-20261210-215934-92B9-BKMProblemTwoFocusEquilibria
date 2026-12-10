import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (N n : ℕ),
    let Configuration : Type := Fin N → ℝ
    let Phase : Type := Configuration × Configuration
    let characteristic (w : Configuration) : Polynomial ℝ :=
      Polynomial.X ^ N +
        Finset.univ.sum (fun i : Fin N =>
          Polynomial.C (w i) * Polynomial.X ^ (N - 1 - i.val))
    let companion (w : Configuration) : Matrix (Fin N) (Fin N) ℝ :=
      fun i j => if j.val = 0 then -w i else if j.val = i.val + 1 then 1 else 0
    let cometric (w : Configuration) : Matrix (Fin N) (Fin N) ℝ :=
      fun i j =>
        if i.val + j.val + 1 < N then 0
        else if i.val + j.val + 1 = N then 1
        else if hk : i.val + j.val - N < N then w ⟨i.val + j.val - N, hk⟩
        else 0
    let adjugateCoefficient (w : Configuration) (i : Fin N) :
        Matrix (Fin N) (Fin N) ℝ :=
      let M := companion w
      M ^ i.val + Finset.univ.sum (fun j : Fin N =>
        if j.val < i.val then w j • M ^ (i.val - 1 - j.val) else 0)
    let normalizedNumerator (c : ℕ → ℝ) : Polynomial ℝ :=
      Polynomial.X ^ (2 * N + n) +
        (Finset.range (2 * N + n - 1)).sum (fun j =>
          Polynomial.C (c (j + 2)) * Polynomial.X ^ (2 * N + n - 2 - j))
    let regularConfiguration (denominator : Polynomial ℝ) (w : Configuration) : Prop :=
      IsCoprime (characteristic w) denominator
    let representsPotential (numerator denominator : Polynomial ℝ)
        (w coefficients : Configuration) : Prop :=
      let R : Polynomial ℝ :=
        Finset.univ.sum (fun i : Fin N =>
          Polynomial.C (coefficients i) * Polynomial.X ^ (N - 1 - i.val))
      characteristic w ∣ denominator * R - numerator
    let integral (g : Configuration → Configuration) (i : Fin N) (x : Phase) : ℝ :=
      let A := adjugateCoefficient x.1 i
      let G := cometric x.1
      (Finset.univ.sum (fun j : Fin N =>
        Finset.univ.sum (fun k : Fin N =>
          (Finset.univ.sum (fun l : Fin N => A l j * x.2 l)) * G j k * x.2 k))) / 2
        + g x.1 i
    let quadraticPart (H : Phase → ℝ) (x : Phase) : Phase → ℝ :=
      fun v => ((fderiv ℝ (fderiv ℝ H) x) v) v / 2
    let omega (u v : Phase) : ℝ :=
      Finset.univ.sum (fun i : Fin N => u.1 i * v.2 i - u.2 i * v.1 i)
    let coordinate (q : Configuration) (j : ℕ) : ℝ :=
      if hj : j < N then q ⟨j, hj⟩ else 0
    let williamsonQuadratic (e h : ℕ) (i : Fin N) (v : Phase) : ℝ :=
      let q := coordinate v.1
      let p := coordinate v.2
      if i.val < e then (q i.val ^ 2 + p i.val ^ 2) / 2
      else if i.val < e + h then q i.val * p i.val
      else
        let offset := i.val - (e + h)
        let j := e + h + 2 * (offset / 2)
        if offset % 2 = 0 then q j * p j + q (j + 1) * p (j + 1)
        else q j * p (j + 1) - q (j + 1) * p j
    let isFocusEquilibrium (H : Fin N → Phase → ℝ) (x : Phase) : Prop :=
      (∀ i, fderiv ℝ (H i) x = 0) ∧
      ∃ e h b : ℕ, 0 < b ∧ e + h + 2 * b = N ∧
        ∃ T : Phase ≃ₗ[ℝ] Phase,
          (∀ u v, omega (T u) (T v) = omega u v) ∧
          Submodule.span ℝ (Set.range fun i : Fin N => fun v : Phase =>
            quadraticPart (H i) x (T v)) =
          Submodule.span ℝ (Set.range (williamsonQuadratic e h : Fin N → Phase → ℝ))
    ∃ (c : ℕ → ℝ) (m common numerator denominator : Polynomial ℝ)
      (g : Configuration → Configuration) (x : Phase),
      0 < N ∧ 0 < n ∧ m ≠ 0 ∧ m.natDegree ≤ n ∧
      normalizedNumerator c = common * numerator ∧
      m = common * denominator ∧ IsCoprime numerator denominator ∧
      (∀ w : Configuration,
        regularConfiguration denominator w →
          representsPotential numerator denominator w (g w)) ∧
      regularConfiguration denominator x.1 ∧
      isFocusEquilibrium (integral g) x
