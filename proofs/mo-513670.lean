import OMAStatements.S_mo_513670

/-!
# A symmetric generating function and its real-parameter obstruction

Source: https://mathoverflow.net/questions/513670
Credit: @vaedprasad

The integer formula also follows from a terminating basic hypergeometric
transformation (Gasper and Rahman, Basic Hypergeometric Series, §3.2;
https://dlmf.nist.gov/17.9.E9). Here a division-free q-Pascal argument
establishes the formula directly from the hunting recurrence, including at
q = 0 and q = 1.

For real exponents take q = 1/16. With inputs (1, 1/2, 1/2) only the first
two terms survive and sum to 7/16. With inputs (1/2, 1/2, 1) every term is
nonnegative and the first is 1/2. A geometric majorant gives convergence.
-/

namespace OMA.S_mo_513670

private theorem chooseQ_zero (q : ℝ) (n : ℕ) : chooseQ q n 0 = 1 := by
  cases n <;> rfl

theorem coeff_mul (q : ℝ) (n j : ℕ) :
    (1 - q ^ (n + 1)) * chooseQ q n j =
      (1 - q ^ (j + 1)) * chooseQ q (n + 1) (j + 1) := by
  induction n generalizing j with
  | zero => cases j <;> simp [chooseQ]
  | succ n ih =>
    cases j with
    | zero =>
      have h := ih 0
      simp only [chooseQ_zero, Nat.zero_add, pow_one, mul_one] at h ⊢
      rw [chooseQ]
      rw [chooseQ_zero, pow_one]
      rw [pow_succ q (n + 1)]
      linear_combination q * h
    | succ j =>
      have h₀ := ih j
      have h₁ := ih (j + 1)
      simp only [chooseQ] at h₀ h₁ ⊢
      simp only [pow_succ] at h₀ h₁ ⊢
      linear_combination q * h₀ + (q ^ j * q * q) * h₁

theorem chooseQ_eq_zero (q : ℝ) (n j : ℕ) (h : n < j) : chooseQ q n j = 0 := by
  induction n generalizing j with
  | zero => cases j with
    | zero => omega
    | succ j => rfl
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => simp [chooseQ, ih j (by omega), ih (j + 1) (by omega)]

theorem trimT (q : ℝ) (w r s : ℕ) :
    ∑ j ∈ Finset.range (w + 1), tailT q w r s j =
    ∑ j ∈ Finset.range (min w (min r s) + 1), tailT q w r s j := by
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hjw hsmall
  simp only [Finset.mem_range] at hjw hsmall
  by_cases hr : r < j
  · simp [tailT, chooseQ_eq_zero q r j hr]
  · have hs : s < j := by omega
    simp [tailT, chooseQ_eq_zero q s j hs]

/-- Shift the upper index with the lower index held fixed. -/
theorem qvertical (q : ℝ) (n j : ℕ) :
    (q ^ j - q ^ (n + 1)) * chooseQ q (n + 1) j =
      q ^ j * (1 - q ^ (n + 1)) * chooseQ q n j := by
  cases j with
  | zero => simp [chooseQ_zero]
  | succ j =>
    have h := coeff_mul q n j
    simp only [chooseQ] at h ⊢
    linear_combination h

theorem qhorizontal (q : ℝ) (n j : ℕ) :
    q ^ j * (1 - q ^ (j + 1)) * chooseQ q n (j + 1) =
      (q ^ j - q ^ n) * chooseQ q n j := by
  cases n with
  | zero => cases j <;> simp [chooseQ]
  | succ n =>
    rw [mul_assoc, ← coeff_mul q n j, ← mul_assoc, ← qvertical q n j]

private def kernelFactor (q : ℝ) (r s j : ℕ) : ℝ :=
  weight q j * chooseQ q r j * chooseQ q s j

/-- The adjacent summands combine to give the two hunting outcomes. -/
private theorem kernel_step (q : ℝ) (r s j : ℕ) :
    kernelFactor q (r + 1) s (j + 1) + q ^ j * kernelFactor q (r + 1) s j =
    q ^ (r + 1) * kernelFactor q (r + 1) s j +
    (1 - q ^ (r + 1)) * q ^ s * kernelFactor q r s j := by
  have hw : weight q (j + 1) =
      weight q j * (-(q ^ j) * (1 - q ^ (j + 1)) ^ 2) := Finset.prod_range_succ _ _
  unfold kernelFactor
  rw [hw]
  linear_combination
    (weight q j * chooseQ q s j) * qvertical q r j -
    (weight q j * (1 - q ^ (j + 1)) * chooseQ q (r + 1) (j + 1)) * qhorizontal q s j +
    (weight q j * (q ^ j - q ^ s) * chooseQ q s j) * coeff_mul q r j

/-- Collect like terms after expanding the first Gaussian coefficient. -/
theorem sum_chooseQ_step (q : ℝ) (w : ℕ) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range (w + 2), chooseQ q (w + 1) j * F j =
    ∑ j ∈ Finset.range (w + 1), chooseQ q w j * (F (j + 1) + q ^ j * F j) := by
  have hshift :
      (∑ j ∈ Finset.range (w + 1), q ^ (j + 1) * chooseQ q w (j + 1) * F (j + 1)) + F 0 =
        ∑ j ∈ Finset.range (w + 1), q ^ j * chooseQ q w j * F j := by
    calc
      _ = ∑ j ∈ Finset.range (w + 2), q ^ j * chooseQ q w j * F j := by
        rw [Finset.sum_range_succ' (fun j => q ^ j * chooseQ q w j * F j)]
        simp [chooseQ_zero]
      _ = _ := by
        rw [Finset.sum_range_succ]
        simp [chooseQ_eq_zero q w (w + 1) (by omega)]
  rw [Finset.sum_range_succ' (fun j => chooseQ q (w + 1) j * F j)]
  simp only [chooseQ, one_mul, add_mul, mul_add, Finset.sum_add_distrib]
  rw [add_assoc, hshift]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem kernel_zero (q : ℝ) (r s : ℕ) : kernelFactor q r s 0 = 1 := by
  simp [kernelFactor, weight, chooseQ_zero]

theorem huntingGF_sum (q : ℝ)
    (w r s : ℕ) :
    huntingGF q w r s =
      ∑ j ∈ Finset.range (w + 1), chooseQ q w j * kernelFactor q r s j := by
  induction w generalizing r with
  | zero => simp [huntingGF, chooseQ, kernel_zero]
  | succ w ih =>
    cases r with
    | zero =>
      rw [Finset.sum_range_succ' (fun j => chooseQ q (w + 1) j * kernelFactor q 0 s j)]
      simp [kernelFactor, weight, huntingGF, chooseQ, chooseQ_zero]
    | succ r =>
      rw [huntingGF, ih (r + 1), ih r, sum_chooseQ_step]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [kernel_step]
      ring

theorem huntingGF_symmetric_sum (q : ℝ)
    (w r s : ℕ) :
    huntingGF q w r s = ∑ j ∈ Finset.range (min w (min r s) + 1), tailT q w r s j := by
  rw [huntingGF_sum q, ← trimT]
  apply Finset.sum_congr rfl
  intro j _
  simp only [kernelFactor, tailT]
  ring

/-- The successive terms of a basic hypergeometric series with denominator
parameter zero, normalized to start at one. -/
noncomputable def realTerm (q a b z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => realTerm q a b z n *
      (z * (1 - a * q ^ n) * (1 - b * q ^ n) / (1 - q ^ (n + 1)))

private theorem realProduct_eq (q w r s : ℝ) (hq : 0 < q) (h : ℕ) :
    realProductTerm q w r s h =
      q ^ (w * r) * realTerm q (q ^ (-w)) (q ^ (-r)) (q ^ (s + 1)) h := by
  induction h with
  | zero => simp [realProductTerm, realTerm]
  | succ h ih =>
    let e := (w - (h : ℝ)) * (r - h) + s * h
    have hfactor (t : ℝ) :
        q ^ ((h : ℝ) - t) * (1 - q ^ (t - h)) = -(1 - q ^ (-t) * q ^ h) := by
      rw [mul_sub, mul_one, ← Real.rpow_add hq]
      have hcancel : ((h : ℝ) - t) + (t - h) = 0 := by ring
      rw [hcancel, Real.rpow_zero, show (h : ℝ) - t = -t + h by ring,
        Real.rpow_add hq, Real.rpow_natCast]
      ring
    have he : (w - ((h : ℝ) + 1)) * (r - ((h : ℝ) + 1)) + s * ((h : ℝ) + 1) =
        ((e + (s + 1)) + ((h : ℝ) - w)) + ((h : ℝ) - r) := by dsimp [e]; ring
    rw [realTerm, ← mul_assoc, ← ih]
    unfold realProductTerm
    rw [Nat.cast_succ, he, Real.rpow_add hq, Real.rpow_add hq, Real.rpow_add hq,
      Finset.prod_range_succ]
    have hw := hfactor w
    have hr := hfactor r
    let p := ∏ i ∈ Finset.range h, (1 - q ^ (w - i)) * (1 - q ^ (r - i)) / (1 - q ^ (i + 1))
    let d := 1 - q ^ (h + 1)
    change q ^ e * q ^ (s + 1) * q ^ ((h : ℝ) - w) * q ^ ((h : ℝ) - r) *
      (p * ((1 - q ^ (w - h)) * (1 - q ^ (r - h)) / d)) = _
    calc _ = q ^ e * p * (q ^ (s + 1) * (q ^ ((h : ℝ) - w) * (1 - q ^ (w - h))) *
            (q ^ ((h : ℝ) - r) * (1 - q ^ (r - h))) / d) := by ring
         _ = _ := by rw [hw, hr]; dsimp only [e, p, d]; ring

private theorem realGenerating_eq (q w r s : ℝ) (hq : 0 < q) :
    realGenerating q w r s =
      q ^ (w * r) * ∑' n, realTerm q (q ^ (-w)) (q ^ (-r)) (q ^ (s + 1)) n := by
  simp only [realGenerating, realProduct_eq _ _ _ _ hq, tsum_mul_left]

private theorem square_multiplier_bounds (n : ℕ) :
    let q : ℝ := 1 / 16
    let t := (1 / 256 : ℝ) * (1 - 4 * q ^ n) * (1 - 4 * q ^ n) /
      (1 - q ^ (n + 1))
    0 ≤ t ∧ t ≤ 1 / 2 := by
  dsimp only
  have h₀ : 0 ≤ (1 / 16 : ℝ) ^ n := by positivity
  have h₁ : (1 / 16 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [pow_succ]
  have hd : 0 < 1 - (1 / 16 : ℝ) ^ n * (1 / 16) := by linarith
  constructor
  · apply div_nonneg _ hd.le
    nlinarith [sq_nonneg (1 - 4 * (1 / 16 : ℝ) ^ n)]
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

private theorem square_nonneg (n : ℕ) :
    0 ≤ realTerm (1 / 16) 4 4 (1 / 256) n := by
  induction n with
  | zero => norm_num [realTerm]
  | succ n ih => exact mul_nonneg ih (square_multiplier_bounds n).1

private theorem square_summable : Summable (realTerm (1 / 16) 4 4 (1 / 256)) := by
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  apply Filter.Eventually.of_forall
  intro n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (square_nonneg _),
    abs_of_nonneg (square_nonneg _), realTerm, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (square_multiplier_bounds n).2 (square_nonneg _)

private theorem short_tail (n : ℕ) : realTerm (1 / 16) 16 4 (1 / 64) (n + 2) = 0 := by
  induction n with
  | zero => norm_num [realTerm]
  | succ n ih =>
    change realTerm (1 / 16) 16 4 (1 / 64) (n + 2) * _ = 0
    rw [ih, zero_mul]

private theorem short_summable : Summable (realTerm (1 / 16) 16 4 (1 / 64)) := by
  apply (summable_nat_add_iff (f := realTerm (1 / 16) 16 4 (1 / 64)) 2).mp
  simp only [short_tail]
  exact summable_zero

private theorem short_sum : (∑' n, realTerm (1 / 16) 16 4 (1 / 64) n) = 7 / 4 := by
  rw [← short_summable.sum_add_tsum_nat_add 2]
  simp only [short_tail, tsum_zero, add_zero]
  norm_num [Finset.sum_range_succ, realTerm]

private theorem q16_exp (u : ℝ) : (1 / 16 : ℝ) ^ u = (1 / 2 : ℝ) ^ (4 * u) := by
  rw [Real.rpow_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  norm_num

theorem counterexample_summable :
    Summable (realProductTerm (1 / 16) 1 (1 / 2) (1 / 2)) ∧
    Summable (realProductTerm (1 / 16) (1 / 2) (1 / 2) 1) := by
  have hm (w r s : ℝ) : realProductTerm (1 / 16) w r s =
      fun n ↦ (1 / 16 : ℝ) ^ (w * r) * realTerm (1 / 16) ((1 / 16 : ℝ) ^ (-w))
        ((1 / 16 : ℝ) ^ (-r)) ((1 / 16 : ℝ) ^ (s + 1)) n := by
    funext n
    exact realProduct_eq _ _ _ _ (by norm_num) _
  rw [hm, hm]
  simp only [q16_exp]
  norm_num
  exact ⟨short_summable.mul_left _, square_summable.mul_left _⟩

theorem real_counterexample :
    realGenerating (1 / 16) 1 (1 / 2) (1 / 2) <
      realGenerating (1 / 16) (1 / 2) (1 / 2) 1 := by
  have h := square_summable.le_tsum 0 (fun i _ ↦ square_nonneg i)
  change 1 ≤ ∑' n, realTerm (1 / 16) 4 4 (1 / 256) n at h
  rw [realGenerating_eq _ _ _ _ (by norm_num), realGenerating_eq _ _ _ _ (by norm_num)]
  simp only [q16_exp]
  norm_num [short_sum]
  linarith

end OMA.S_mo_513670

open OMA.S_mo_513670

theorem OMA.solution : type_of% @OMA.S_mo_513670.main := by
  exact ⟨fun q _ _ w r s ↦ huntingGF_symmetric_sum q w r s,
    counterexample_summable.1, counterexample_summable.2, real_counterexample⟩
