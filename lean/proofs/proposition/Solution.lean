import Target
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

private noncomputable def zVal (n : ℕ) : ℝ :=
  ∑' m : ℕ, 1 / (m : ℝ) ^ (2 * n)

private noncomputable def lVal (n : ℕ) : ℝ :=
  (1 - 1 / (2 : ℝ) ^ (2 * n)) * zVal n

private noncomputable def aVal (j : ℕ) : ℝ :=
  (1 - 1 / (2 : ℝ) ^ (2 * j + 1)) * zVal (j + 1)

private noncomputable def eVal (j : ℕ) : ℝ :=
  1 - aVal j

private noncomputable def dVal (m : ℕ) : ℝ :=
  lVal m - 1

private noncomputable def sVal (r : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (r + 1), aVal j * lVal (r - j + 2)) / ((r : ℝ) + 1)

private noncomputable def eSum (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), (eVal j - dVal (j + 2) + eVal j * dVal (r - j + 2))

private lemma summable_zTerm {n : ℕ} (hn : n ≠ 0) :
    Summable (fun m : ℕ => 1 / (m : ℝ) ^ (2 * n)) :=
  (hasSum_zeta_nat hn).summable

private lemma zVal_eq_bernoulli {n : ℕ} (hn : n ≠ 0) :
    zVal n = (-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) *
      (bernoulli (2 * n) : ℝ) / (Nat.factorial (2 * n) : ℝ) :=
  (hasSum_zeta_nat hn).tsum_eq

private lemma zVal_gt_one {n : ℕ} (hn : n ≠ 0) : 1 < zVal n := by
  have hs := summable_zTerm hn
  have h1 : (1 : ℝ) + 1 / (2 : ℝ) ^ (2 * n) ≤ zVal n := by
    have hsub : (∑ m ∈ ({1, 2} : Finset ℕ), 1 / (m : ℝ) ^ (2 * n)) ≤ zVal n :=
      hs.sum_le_tsum ({1, 2} : Finset ℕ) (fun m _ => by positivity)
    simpa [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] using hsub
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (2 * n) := by positivity
  linarith

private lemma qiT_cast_eq {n : ℕ} (hn : n ≠ 0) :
    ((qiT n : ℚ) : ℝ) = 2 / Real.pi ^ (2 * n) * zVal n := by
  have hzpos : 0 < zVal n := lt_trans zero_lt_one (zVal_gt_one hn)
  have h2 : (2 : ℝ) ^ (2 * n - 1) = (2 : ℝ) ^ (2 * n) / 2 := by
    rw [eq_div_iff (two_ne_zero' ℝ)]
    have h1 : 2 * n - 1 + 1 = 2 * n := by omega
    calc (2 : ℝ) ^ (2 * n - 1) * 2
        = (2 : ℝ) ^ (2 * n - 1 + 1) := by rw [pow_succ]
      _ = (2 : ℝ) ^ (2 * n) := by rw [h1]
  have habs : |(-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) *
      (bernoulli (2 * n) : ℝ) / (Nat.factorial (2 * n) : ℝ)| =
      (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) * |(bernoulli (2 * n) : ℝ)| /
        (Nat.factorial (2 * n) : ℝ) := by
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 1))]
    rw [abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ (2 * n))]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (2 * n) : ℝ))]
  have hz : zVal n =
      (2 : ℝ) ^ (2 * n) / 2 * Real.pi ^ (2 * n) * |(bernoulli (2 * n) : ℝ)| /
        (Nat.factorial (2 * n) : ℝ) := by
    calc zVal n = |zVal n| := (abs_of_pos hzpos).symm
      _ = |(-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) *
            (bernoulli (2 * n) : ℝ) / (Nat.factorial (2 * n) : ℝ)| := by rw [zVal_eq_bernoulli hn]
      _ = (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) * |(bernoulli (2 * n) : ℝ)| /
            (Nat.factorial (2 * n) : ℝ) := habs
      _ = (2 : ℝ) ^ (2 * n) / 2 * Real.pi ^ (2 * n) * |(bernoulli (2 * n) : ℝ)| /
            (Nat.factorial (2 * n) : ℝ) := by rw [h2]
  have hpi : Real.pi ^ (2 * n) ≠ 0 := by positivity
  unfold qiT
  push_cast
  rw [hz]
  field_simp [hpi]

private lemma qiD_cast_eq {n : ℕ} (hn : n ≠ 0) :
    ((qiD n : ℚ) : ℝ) = 2 * (4 / Real.pi ^ 2) ^ n * lVal n := by
  unfold qiD lVal
  push_cast
  rw [qiT_cast_eq hn]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2pow : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
    rw [pow_mul]; norm_num
  have hpipow : Real.pi ^ (2 * n) = (Real.pi ^ 2) ^ n := by
    rw [pow_mul]
  rw [div_pow, hpipow, h2pow]
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpi, h4]

private lemma summable_oddTerm {n : ℕ} (hn : n ≠ 0) :
    Summable (fun m : ℕ => 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * n)) := by
  have hs := summable_zTerm hn
  exact hs.comp_injective (i := fun m : ℕ => 2 * m + 1) (fun a b h => by simp only at h; omega)

private lemma lVal_eq_tsum_odd {n : ℕ} (hn : n ≠ 0) :
    lVal n = ∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * n) := by
  have hs := summable_zTerm hn
  have hEven : Summable (fun m : ℕ => 1 / ((2 * m : ℕ) : ℝ) ^ (2 * n)) :=
    hs.comp_injective (i := fun m : ℕ => 2 * m) (fun a b h => by simp only at h; omega)
  have hOdd := summable_oddTerm hn
  have hsplit : zVal n =
      (∑' m : ℕ, 1 / ((2 * m : ℕ) : ℝ) ^ (2 * n)) +
      (∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * n)) := by
    unfold zVal
    exact (tsum_even_add_odd (f := fun m : ℕ => 1 / (m : ℝ) ^ (2 * n)) hEven hOdd).symm
  have heven_val : (∑' m : ℕ, 1 / ((2 * m : ℕ) : ℝ) ^ (2 * n)) =
      (1 / (2 : ℝ) ^ (2 * n)) * zVal n := by
    unfold zVal
    rw [← tsum_mul_left]
    congr 1
    ext m
    push_cast
    rw [mul_pow]
    ring
  unfold lVal
  linarith

private lemma lVal_gt_one {n : ℕ} (hn : n ≠ 0) : 1 < lVal n := by
  rw [lVal_eq_tsum_odd hn]
  have hs := summable_oddTerm hn
  have hsub : (∑ m ∈ ({0, 1} : Finset ℕ), 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * n)) ≤
      ∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * n) :=
    hs.sum_le_tsum ({0, 1} : Finset ℕ) (fun m _ => by positivity)
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hsub
  simp only [mul_zero, zero_add, Nat.cast_one, one_pow, div_one, mul_one] at hsub
  have hpos : (0 : ℝ) < 1 / ((3 : ℕ) : ℝ) ^ (2 * n) := by positivity
  linarith

private lemma lVal_strict_anti {n : ℕ} (hn : n ≠ 0) : lVal (n + 1) < lVal n := by
  rw [lVal_eq_tsum_odd (Nat.succ_ne_zero n), lVal_eq_tsum_odd hn]
  apply Summable.tsum_lt_tsum (i := 1)
  · intro m
    have hge : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (2 * m)))
    have hpow : ((2 * m + 1 : ℕ) : ℝ) ^ (2 * n) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ (2 * (n + 1)) :=
      pow_le_pow_right₀ hge (by omega)
    exact one_div_le_one_div_of_le (by positivity) hpow
  · have hlt : ((3 : ℕ) : ℝ) ^ (2 * n) < ((3 : ℕ) : ℝ) ^ (2 * (n + 1)) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    exact one_div_lt_one_div_of_lt (by positivity) hlt
  · exact summable_oddTerm (Nat.succ_ne_zero n)
  · exact summable_oddTerm hn

private lemma dVal_pos {n : ℕ} (hn : n ≠ 0) : 0 < dVal n := by
  unfold dVal; linarith [lVal_gt_one hn]

private lemma dVal_strict_anti {n : ℕ} (hn : n ≠ 0) : dVal (n + 1) < dVal n := by
  unfold dVal; linarith [lVal_strict_anti hn]

private lemma qiMean_cast_eq (r : ℕ) :
    ((qiMean r : ℚ) : ℝ) = 2 * (4 / Real.pi ^ 2) ^ (r + 3) * sVal r := by
  unfold qiMean sVal
  push_cast
  have hsum :
      (∑ j ∈ Finset.range (r + 1),
        ((2 : ℝ) ^ (2 * j + 1) - 1) * ((qiT (j + 1) : ℚ) : ℝ) * ((qiD (r - j + 2) : ℚ) : ℝ)) =
      2 * (4 / Real.pi ^ 2) ^ (r + 3) *
        ∑ j ∈ Finset.range (r + 1), aVal j * lVal (r - j + 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [qiT_cast_eq (Nat.succ_ne_zero j), qiD_cast_eq (by omega)]
    unfold aVal
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hexp : j + 1 + (r - j + 2) = r + 3 := by omega
    have hpow_add : (4 / Real.pi ^ 2) ^ (r + 3) =
        (4 / Real.pi ^ 2) ^ (j + 1) * (4 / Real.pi ^ 2) ^ (r - j + 2) := by
      rw [← pow_add, hexp]
    simp only [Nat.succ_eq_add_one]
    rw [hpow_add, div_pow, div_pow]
    have h4 : (4 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (2 * j + 2) := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, ← pow_mul]
      ring_nf
    have hpipow : Real.pi ^ (2 * (j + 1)) = (Real.pi ^ 2) ^ (j + 1) := by
      rw [pow_mul]
    rw [h4, hpipow]
    have h2pos : (2 : ℝ) ^ (2 * j + 1) ≠ 0 := by positivity
    have h2succ : (2 : ℝ) ^ (2 * j + 2) = 2 * (2 : ℝ) ^ (2 * j + 1) := by
      rw [pow_succ']
    rw [h2succ]
    field_simp [hpi, h2pos]
  rw [hsum]
  ring

private lemma sVal_eq_one_sub_eSum (r : ℕ) :
    sVal r = 1 - eSum r / ((r : ℝ) + 1) := by
  unfold sVal eSum
  have h1 : (∑ j ∈ Finset.range (r + 1), aVal j * lVal (r - j + 2)) =
      ((r : ℝ) + 1) -
        ∑ j ∈ Finset.range (r + 1), (eVal j - dVal (r - j + 2) + eVal j * dVal (r - j + 2)) := by
    have hterm : ∀ j ∈ Finset.range (r + 1),
        aVal j * lVal (r - j + 2) =
          1 - (eVal j - dVal (r - j + 2) + eVal j * dVal (r - j + 2)) := by
      intro j _
      unfold eVal dVal
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    simp
  have hrev : (∑ j ∈ Finset.range (r + 1), dVal (r - j + 2)) =
      ∑ j ∈ Finset.range (r + 1), dVal (j + 2) := by
    rw [← Finset.sum_range_reflect (fun j => dVal (j + 2)) (r + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : r + 1 - 1 - j = r - j := by omega
    rw [this]
  have h2 :
      (∑ j ∈ Finset.range (r + 1), (eVal j - dVal (r - j + 2) + eVal j * dVal (r - j + 2))) =
      (∑ j ∈ Finset.range (r + 1), (eVal j - dVal (j + 2) + eVal j * dVal (r - j + 2))) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hrev]
  rw [h1, h2]
  have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hr]

private lemma tsum_shift3_sq_le :
    (∑' m : ℕ, 1 / ((m + 3 : ℕ) : ℝ) ^ 2) ≤ 1 / 2 := by
  have hs : Summable (fun m : ℕ => 1 / ((m + 3 : ℕ) : ℝ) ^ 2) := by
    have h0 := summable_zTerm one_ne_zero
    have h1 := h0.comp_injective (i := fun m : ℕ => m + 3) (fun a b h => by simp only at h; omega)
    simpa [Function.comp_def, mul_one] using h1
  apply Real.tsum_le_of_sum_range_le (fun m => by positivity)
  intro N
  have htele : ∀ m : ℕ, 1 / ((m + 3 : ℕ) : ℝ) ^ 2 ≤
      1 / ((m + 2 : ℕ) : ℝ) - 1 / ((m + 3 : ℕ) : ℝ) := by
    intro m
    have h2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
    have hdiff : 1 / ((m + 2 : ℕ) : ℝ) - 1 / ((m + 3 : ℕ) : ℝ) =
        1 / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
      field_simp [h2.ne', h3.ne']
      push_cast; ring
    rw [hdiff]
    apply one_div_le_one_div_of_le (by positivity)
    have hle : ((m + 2 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 2)
    nlinarith
  have hsum_eq : (∑ m ∈ Finset.range N, (1 / ((m + 2 : ℕ) : ℝ) - 1 / ((m + 3 : ℕ) : ℝ))) =
      1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := by
    induction N with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hsum_le : (∑ m ∈ Finset.range N, 1 / ((m + 3 : ℕ) : ℝ) ^ 2) ≤
      ∑ m ∈ Finset.range N, (1 / ((m + 2 : ℕ) : ℝ) - 1 / ((m + 3 : ℕ) : ℝ)) :=
    Finset.sum_le_sum (fun m _ => htele m)
  have hpos : (0 : ℝ) < 1 / ((N + 2 : ℕ) : ℝ) := by positivity
  linarith

private lemma tsum_shift3_pow_le {s : ℕ} (hs2 : 2 ≤ s) :
    (∑' m : ℕ, 1 / ((m + 3 : ℕ) : ℝ) ^ s) ≤ 1 / (2 * (3 : ℝ) ^ (s - 2)) := by
  have hs_sq : Summable (fun m : ℕ => 1 / ((m + 3 : ℕ) : ℝ) ^ 2) := by
    have h0 := summable_zTerm one_ne_zero
    have h1 := h0.comp_injective (i := fun m : ℕ => m + 3) (fun a b h => by simp only at h; omega)
    simpa [Function.comp_def, mul_one] using h1
  have hs_s : Summable (fun m : ℕ => 1 / ((m + 3 : ℕ) : ℝ) ^ s) := by
    apply Summable.of_nonneg_of_le (fun m => by positivity) _ (hs_sq.mul_left (1 / (3 : ℝ) ^ (s - 2)))
    intro m
    have h3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 m
    have hp : (3 : ℝ) ^ (s - 2) * ((m + 3 : ℕ) : ℝ) ^ 2 ≤ ((m + 3 : ℕ) : ℝ) ^ s := by
      have hpow : (3 : ℝ) ^ (s - 2) ≤ ((m + 3 : ℕ) : ℝ) ^ (s - 2) := pow_le_pow_left₀ (by norm_num) h3 (s - 2)
      calc (3 : ℝ) ^ (s - 2) * ((m + 3 : ℕ) : ℝ) ^ 2
          ≤ ((m + 3 : ℕ) : ℝ) ^ (s - 2) * ((m + 3 : ℕ) : ℝ) ^ 2 := by gcongr
        _ = ((m + 3 : ℕ) : ℝ) ^ (s - 2 + 2) := by rw [← pow_add]
        _ = ((m + 3 : ℕ) : ℝ) ^ s := by rw [Nat.sub_add_cancel hs2]
    calc 1 / ((m + 3 : ℕ) : ℝ) ^ s
        ≤ 1 / ((3 : ℝ) ^ (s - 2) * ((m + 3 : ℕ) : ℝ) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hp
      _ = (1 / (3 : ℝ) ^ (s - 2)) * (1 / ((m + 3 : ℕ) : ℝ) ^ 2) := by ring
  have hle : (∑' m : ℕ, 1 / ((m + 3 : ℕ) : ℝ) ^ s) ≤
      (1 / (3 : ℝ) ^ (s - 2)) * (∑' m : ℕ, 1 / ((m + 3 : ℕ) : ℝ) ^ 2) := by
    rw [← tsum_mul_left]
    apply hs_s.tsum_le_tsum _ (hs_sq.mul_left _)
    intro m
    have h3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 m
    have hp : (3 : ℝ) ^ (s - 2) * ((m + 3 : ℕ) : ℝ) ^ 2 ≤ ((m + 3 : ℕ) : ℝ) ^ s := by
      have hpow : (3 : ℝ) ^ (s - 2) ≤ ((m + 3 : ℕ) : ℝ) ^ (s - 2) := pow_le_pow_left₀ (by norm_num) h3 (s - 2)
      calc (3 : ℝ) ^ (s - 2) * ((m + 3 : ℕ) : ℝ) ^ 2
          ≤ ((m + 3 : ℕ) : ℝ) ^ (s - 2) * ((m + 3 : ℕ) : ℝ) ^ 2 := by gcongr
        _ = ((m + 3 : ℕ) : ℝ) ^ (s - 2 + 2) := by rw [← pow_add]
        _ = ((m + 3 : ℕ) : ℝ) ^ s := by rw [Nat.sub_add_cancel hs2]
    calc 1 / ((m + 3 : ℕ) : ℝ) ^ s
        ≤ 1 / ((3 : ℝ) ^ (s - 2) * ((m + 3 : ℕ) : ℝ) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hp
      _ = (1 / (3 : ℝ) ^ (s - 2)) * (1 / ((m + 3 : ℕ) : ℝ) ^ 2) := by ring
  have hsq := tsum_shift3_sq_le
  calc (∑' m : ℕ, 1 / ((m + 3 : ℕ) : ℝ) ^ s)
      ≤ (1 / (3 : ℝ) ^ (s - 2)) * (∑' m : ℕ, 1 / ((m + 3 : ℕ) : ℝ) ^ 2) := hle
    _ ≤ (1 / (3 : ℝ) ^ (s - 2)) * (1 / 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (2 * (3 : ℝ) ^ (s - 2)) := by ring

private lemma zVal_le_bound {n : ℕ} (hn : 1 ≤ n) :
    zVal n ≤ 1 + 1 / (2 : ℝ) ^ (2 * n) + 1 / (2 * (3 : ℝ) ^ (2 * n - 2)) := by
  have hs := summable_zTerm (by omega : n ≠ 0)
  have hsplit : zVal n =
      (∑ m ∈ Finset.range 3, 1 / (m : ℝ) ^ (2 * n)) +
      (∑' m : ℕ, 1 / ((m + 3 : ℕ) : ℝ) ^ (2 * n)) := by
    unfold zVal
    exact (hs.sum_add_tsum_nat_add 3).symm
  rw [hsplit]
  have h3 : (∑ m ∈ Finset.range 3, 1 / (m : ℝ) ^ (2 * n)) = 1 + 1 / (2 : ℝ) ^ (2 * n) := by
    simp [Finset.sum_range_succ, zero_pow (by omega : 2 * n ≠ 0)]
  rw [h3]
  linarith [tsum_shift3_pow_le (s := 2 * n) (by omega)]

private lemma dVal_le_bound {n : ℕ} (hn : 1 ≤ n) :
    dVal n ≤ 1 / (2 * (3 : ℝ) ^ (2 * n - 2)) := by
  unfold dVal
  rw [lVal_eq_tsum_odd (by omega : n ≠ 0)]
  have hs := summable_oddTerm (by omega : n ≠ 0)
  have hsplit : (∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℝ) ^ (2 * n)) =
      1 + ∑' m : ℕ, 1 / ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ (2 * n) := by
    have h1 := (hs.sum_add_tsum_nat_add 1).symm
    simpa using h1
  rw [hsplit]
  have hs_shift : Summable (fun m : ℕ => 1 / ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ (2 * n)) :=
    hs.comp_injective (i := fun m : ℕ => m + 1) (fun a b h => by simp only at h; omega)
  have hs_3 : Summable (fun m : ℕ => 1 / ((m + 3 : ℕ) : ℝ) ^ (2 * n)) := by
    have h0 := summable_zTerm (by omega : n ≠ 0)
    exact h0.comp_injective (i := fun m : ℕ => m + 3) (fun a b h => by simp only at h; omega)
  have hle : (∑' m : ℕ, 1 / ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ (2 * n)) ≤
      ∑' m : ℕ, 1 / ((m + 3 : ℕ) : ℝ) ^ (2 * n) := by
    apply hs_shift.tsum_le_tsum _ hs_3
    intro m
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (by omega : m + 3 ≤ 2 * (m + 1) + 1)
  linarith [tsum_shift3_pow_le (s := 2 * n) (by omega)]

private lemma eVal_lt_inv_pow (j : ℕ) : eVal j < 1 / (2 : ℝ) ^ (2 * j + 1) := by
  unfold eVal aVal
  have hz : 1 < zVal (j + 1) := zVal_gt_one (Nat.succ_ne_zero j)
  have hcoeff : 0 < 1 - 1 / (2 : ℝ) ^ (2 * j + 1) := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * j + 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have : 1 / (2 : ℝ) ^ (2 * j + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  nlinarith

private lemma five_mul_two_pow_lt_three_pow {s : ℕ} (hs : 4 ≤ s) :
    5 * (2 : ℝ) ^ s < (3 : ℝ) ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    linarith

private lemma eVal_gt_dVal {j : ℕ} (hj : 1 ≤ j) : dVal (j + 2) < eVal j := by
  set s := 2 * j + 2
  have hs4 : 4 ≤ s := by omega
  have hz := zVal_le_bound (n := j + 1) (by omega)
  have hd := dVal_le_bound (n := j + 2) (by omega)
  have h2s : 2 * (j + 1) = s := by omega
  have h2s2 : 2 * (j + 2) - 2 = s := by omega
  rw [h2s] at hz
  rw [h2s2] at hd
  have h1 : eVal j ≥ 1 / (2 : ℝ) ^ (2 * j + 1) - (zVal (j + 1) - 1) := by
    unfold eVal aVal
    have hzp : 0 ≤ zVal (j + 1) - 1 := by linarith [zVal_gt_one (Nat.succ_ne_zero j)]
    have h2p : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * j + 1) := by positivity
    nlinarith
  have h2pow : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (2 * j + 1) := by
    have : s = (2 * j + 1) + 1 := by omega
    rw [this, pow_succ']
  have h3pow : (3 : ℝ) ^ s = 9 * (3 : ℝ) ^ (s - 2) := by
    have : s = (s - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hmain : 1 / (2 * (3 : ℝ) ^ s) < 1 / (2 : ℝ) ^ s - 1 / (2 * (3 : ℝ) ^ (s - 2)) := by
    have h5 := five_mul_two_pow_lt_three_pow hs4
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (s - 2) := by positivity
    rw [h3pow] at h5 ⊢
    rw [sub_eq_add_neg, lt_add_neg_iff_add_lt]
    have hcomb : 1 / (2 * (9 * (3 : ℝ) ^ (s - 2))) + 1 / (2 * (3 : ℝ) ^ (s - 2)) =
        5 / (9 * (3 : ℝ) ^ (s - 2)) := by field_simp; ring
    rw [hcomb]
    rw [div_lt_div_iff₀ (by positivity) h2pos]
    linarith
  have hsub : 1 / (2 : ℝ) ^ (2 * j + 1) - 1 / (2 : ℝ) ^ s = 1 / (2 : ℝ) ^ s := by
    rw [h2pow]; field_simp; ring
  linarith

private lemma zVal_one : zVal 1 = Real.pi ^ 2 / 6 := by
  unfold zVal; simpa [mul_one] using hasSum_zeta_two.tsum_eq

private lemma zVal_two : zVal 2 = Real.pi ^ 4 / 90 := by
  unfold zVal; simpa using hasSum_zeta_four.tsum_eq

private lemma eVal_zero_val : eVal 0 = 1 - Real.pi ^ 2 / 12 := by
  unfold eVal aVal; rw [zVal_one]; norm_num; ring

private lemma dVal_two_val : dVal 2 = Real.pi ^ 4 / 96 - 1 := by
  unfold dVal lVal; rw [zVal_two]; norm_num; ring

private lemma pi_sq_lt : Real.pi ^ 2 < 993 / 100 := by
  have h1 : Real.pi < 3.15 := Real.pi_lt_d2
  have h0 : 0 < Real.pi := Real.pi_pos
  nlinarith

private lemma eVal_zero_sub_dVal_two : 14 / 100 < eVal 0 - dVal 2 := by
  rw [eVal_zero_val, dVal_two_val]
  have hpi2 := pi_sq_lt
  have hpi2_pos : 0 < Real.pi ^ 2 := by positivity
  have hpi4 : Real.pi ^ 4 < (993 / 100 : ℝ) ^ 2 := by nlinarith
  linarith

private lemma dVal_two_lt : dVal 2 < 3 / 100 := by
  rw [dVal_two_val]
  have hpi2 := pi_sq_lt
  have hpi2_pos : 0 < Real.pi ^ 2 := by positivity
  have hpi4 : Real.pi ^ 4 < (993 / 100 : ℝ) ^ 2 := by nlinarith
  linarith

private lemma eVal_pos (j : ℕ) : 0 < eVal j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [eVal_zero_val]; linarith [pi_sq_lt]
  · exact lt_trans (dVal_pos (by omega)) (eVal_gt_dVal hj)

private lemma eSum_gt (k : ℕ) : 14 / 100 < eSum k := by
  unfold eSum
  rw [Finset.sum_range_succ']
  have htail : 0 ≤ ∑ j ∈ Finset.range k,
      (eVal (j + 1) - dVal (j + 1 + 2) + eVal (j + 1) * dVal (k - (j + 1) + 2)) := by
    apply Finset.sum_nonneg
    intro j _
    have h1 : dVal (j + 1 + 2) < eVal (j + 1) := eVal_gt_dVal (Nat.succ_le_succ (Nat.zero_le j))
    have h2 : 0 ≤ eVal (j + 1) * dVal (k - (j + 1) + 2) :=
      mul_nonneg (eVal_pos _).le (dVal_pos (by omega)).le
    linarith
  have h0 : 0 ≤ eVal 0 * dVal (k + 2) :=
    mul_nonneg (eVal_pos 0).le (dVal_pos (by omega)).le
  simp only [Nat.sub_zero, zero_add]
  linarith [eVal_zero_sub_dVal_two]

private lemma eSum_step_lt (k : ℕ) :
    eSum (k + 1) - eSum k < eVal (k + 1) * (1 + dVal 2) := by
  unfold eSum
  rw [Finset.sum_range_succ]
  have hdiff :
      (∑ j ∈ Finset.range (k + 1), (eVal j - dVal (j + 2) + eVal j * dVal (k + 1 - j + 2))) -
      (∑ j ∈ Finset.range (k + 1), (eVal j - dVal (j + 2) + eVal j * dVal (k - j + 2))) ≤ 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_nonpos
    intro j hj
    have hjr : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k + 1 - j + 2 = (k - j + 2) + 1 := by omega
    rw [hsub]
    have hanti : dVal ((k - j + 2) + 1) < dVal (k - j + 2) := dVal_strict_anti (by omega)
    have he : 0 < eVal j := eVal_pos j
    nlinarith
  have hdpos : 0 < dVal (k + 1 + 2) := dVal_pos (by omega)
  simp only [Nat.sub_self, zero_add]
  linarith

private lemma nat_succ_le_four_pow (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * k) := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    push_cast
    have : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
      rw [mul_add, pow_add]; norm_num; ring
    rw [this]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith

private lemma sVal_strict_mono (k : ℕ) : sVal k < sVal (k + 1) := by
  rw [sVal_eq_one_sub_eSum k, sVal_eq_one_sub_eSum (k + 1)]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  rw [sub_lt_sub_iff_left, div_lt_div_iff₀ hk2 hk1]
  have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
  rw [hcast]
  have hstep := eSum_step_lt k
  have hek := eSum_gt k
  have hev := eVal_lt_inv_pow (k + 1)
  have hd2 := dVal_two_lt
  have hpow : (2 : ℝ) ^ (2 * (k + 1) + 1) = 8 * (2 : ℝ) ^ (2 * k) := by
    have : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [this, pow_add]; norm_num; ring
  have hkpow : ((k : ℝ) + 1) / (2 : ℝ) ^ (2 * (k + 1) + 1) ≤ 1 / 8 := by
    rw [hpow]
    have h4 := nat_succ_le_four_pow k
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hprod : ((k : ℝ) + 1) * (eVal (k + 1) * (1 + dVal 2)) < 14 / 100 := by
    have h1 : eVal (k + 1) * (1 + dVal 2) < (1 / (2 : ℝ) ^ (2 * (k + 1) + 1)) * (103 / 100) := by
      have h1d : 0 < 1 + dVal 2 := by linarith [dVal_pos (by decide : (2 : ℕ) ≠ 0)]
      have hepos : 0 < eVal (k + 1) := eVal_pos (k + 1)
      nlinarith
    have h2 : ((k : ℝ) + 1) * ((1 / (2 : ℝ) ^ (2 * (k + 1) + 1)) * (103 / 100)) =
        (((k : ℝ) + 1) / (2 : ℝ) ^ (2 * (k + 1) + 1)) * (103 / 100) := by ring
    nlinarith
  nlinarith

private lemma sVal_pos (r : ℕ) : 0 < sVal r := by
  unfold sVal
  apply div_pos _ (by positivity)
  apply Finset.sum_pos
  · intro j _
    have ha : 0 < aVal j := by
      unfold aVal
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * j + 1) := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using this
      have h1 : 0 < 1 - 1 / (2 : ℝ) ^ (2 * j + 1) := by
        have := one_div_le_one_div_of_le (by norm_num) h2
        linarith
      exact mul_pos h1 (lt_trans zero_lt_one (zVal_gt_one (Nat.succ_ne_zero j)))
    have hl : 0 < lVal (r - j + 2) := lt_trans zero_lt_one (lVal_gt_one (by omega))
    exact mul_pos ha hl
  · exact Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero r)

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  rw [gt_iff_lt, ← Rat.cast_lt (K := ℝ)]
  push_cast
  rw [qiMean_cast_eq (k + 1), qiMean_cast_eq k, qiD_cast_eq (by omega), qiD_cast_eq (by omega)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h4pi : (0 : ℝ) < 4 / Real.pi ^ 2 := by positivity
  have hspos : 0 < sVal k := sVal_pos k
  have hlpos : 0 < lVal (k + 3) := lt_trans zero_lt_one (lVal_gt_one (by omega))
  have hL : 2 * (4 / Real.pi ^ 2) ^ (k + 1 + 3) * sVal (k + 1) /
      (2 * (4 / Real.pi ^ 2) ^ (k + 3) * sVal k) =
      (4 / Real.pi ^ 2) * (sVal (k + 1) / sVal k) := by
    have hexp : k + 1 + 3 = (k + 3) + 1 := by omega
    rw [hexp, pow_succ]
    have hpow : (4 / Real.pi ^ 2) ^ (k + 3) ≠ 0 := by positivity
    field_simp [hpow, hspos.ne']
  have hR : 2 * (4 / Real.pi ^ 2) ^ (k + 4) * lVal (k + 4) /
      (2 * (4 / Real.pi ^ 2) ^ (k + 3) * lVal (k + 3)) =
      (4 / Real.pi ^ 2) * (lVal (k + 4) / lVal (k + 3)) := by
    have hexp : k + 4 = (k + 3) + 1 := by omega
    rw [hexp, pow_succ]
    have hpow : (4 / Real.pi ^ 2) ^ (k + 3) ≠ 0 := by positivity
    field_simp [hpow, hlpos.ne']
  rw [hL, hR]
  have h1 : lVal (k + 4) / lVal (k + 3) < 1 :=
    (div_lt_one hlpos).mpr (lVal_strict_anti (by omega))
  have h2 : 1 < sVal (k + 1) / sVal k :=
    (one_lt_div hspos).mpr (sVal_strict_mono k)
  nlinarith
