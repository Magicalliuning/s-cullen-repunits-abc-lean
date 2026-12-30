import Theorems.Abc
import SCullenRepunits.Statement

/-!
# Unconditional Finiteness of $s$-Cullen Repunits (`arXiv:2009.04052`)

Proves unconditionally (via `Theorems.abc_finite` from `lsernau/abc-lean`) every theorem and
corollary of:
Jon Grantham and Hester Graves,
*The abc Conjecture Implies That Only Finitely Many $s$-Cullen Numbers Are Repunits*,
*Journal of Integer Sequences*, Vol. 24 (2021), Article 21.5.3 (`arXiv:2009.04052`).
-/

open UniqueFactorizationMonoid

namespace SCullenRepunits

/-! ### Elementary helper lemmas on `repunit`, `radical`, and exponent bounds -/

private lemma radical_le_self_of_pos {n : ℕ} (hn : 0 < n) : radical n ≤ n :=
  Nat.le_of_dvd hn radical_dvd_self

private lemma radical_mul_le (a b : ℕ) : radical (a * b) ≤ radical a * radical b :=
  Nat.le_of_dvd (mul_pos (Nat.radical_pos a) (Nat.radical_pos b)) radical_mul_dvd

private lemma radical_mul_eq_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    radical (a * b) = radical a * radical b := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
    Nat.radical_eq_prod_primeFactors, hab.primeFactors_mul,
    Finset.prod_union hab.disjoint_primeFactors]

private lemma repunit_three (b : ℕ) : repunit b 3 = b ^ 2 + b + 1 := by
  unfold repunit
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one]
  ring

private lemma repunit_succ_eq (b m : ℕ) : repunit b (m + 1) = 1 + b * repunit b m := by
  unfold repunit
  rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ']

private lemma mul_sub_one_repunit (b q : ℕ) (hb : 1 ≤ b) :
    (b - 1) * repunit b q = b ^ q - 1 := by
  have h1 : (1 : ℕ) ≤ b ^ q := one_le_pow₀ hb
  zify [hb, h1]
  unfold repunit
  push_cast
  rw [mul_comm, geom_sum_mul]

private lemma cullen_eq_repunit_mul {s n b q : ℕ} (hb : 2 ≤ b) (hq : 1 ≤ q)
    (heq : cullen s n = repunit b q) :
    (b - 1) * (n * s ^ n) = b * (b ^ (q - 1) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [cullen, repunit_succ_eq] at heq
  have hns : n * s ^ n = b * repunit b m := by omega
  calc (b - 1) * (n * s ^ n)
      = (b - 1) * (b * repunit b m) := by rw [hns]
    _ = b * ((b - 1) * repunit b m) := by ring
    _ = b * (b ^ m - 1) := by rw [mul_sub_one_repunit b m (by omega)]
    _ = b * (b ^ (m + 1 - 1) - 1) := by simp

private lemma pow_six_le_pow_seven_of_rpow {c r : ℕ}
    (h : (c : ℝ) ≤ (r : ℝ) ^ (1 + 1 / 6 : ℝ)) : c ^ 6 ≤ r ^ 7 := by
  have h6 : (c : ℝ) ^ (6 : ℕ) ≤ ((r : ℝ) ^ (1 + 1 / 6 : ℝ)) ^ (6 : ℕ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg c) h 6
  have hr : ((r : ℝ) ^ (1 + 1 / 6 : ℝ)) ^ (6 : ℕ) = (r : ℝ) ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r)]
    have hexp : (1 + 1 / 6 : ℝ) * (6 : ℕ) = (7 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  rw [hr] at h6
  exact_mod_cast h6

private lemma pow_four_le_nine_pow (n : ℕ) (hn : 3 ≤ n) : n ^ 4 ≤ 9 ^ (3 * n - 7) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => decide
  | succ m ih =>
    have hm : 3 * (3 + (m + 1)) - 7 = (3 * (3 + m) - 7) + 3 := by omega
    rw [hm, pow_add]
    have hstep : (3 + (m + 1)) ^ 4 ≤ (3 + m) ^ 4 * 9 ^ 3 := by
      have h2 : 3 + (m + 1) ≤ 2 * (3 + m) := by omega
      calc (3 + (m + 1)) ^ 4
          ≤ (2 * (3 + m)) ^ 4 := Nat.pow_le_pow_left h2 4
        _ = (3 + m) ^ 4 * 16 := by ring
        _ ≤ (3 + m) ^ 4 * 9 ^ 3 := Nat.mul_le_mul_left _ (by decide)
    exact le_trans hstep (Nat.mul_le_mul_right _ ih)

private lemma pow_four_le_two_pow (n : ℕ) (hn : 6 ≤ n) : n ^ 4 ≤ 2 ^ (3 * n - 7) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => decide
  | succ m ih =>
    have hm : 3 * (6 + (m + 1)) - 7 = (3 * (6 + m) - 7) + 3 := by omega
    rw [hm, pow_add]
    have hstep : (6 + (m + 1)) ^ 4 ≤ (6 + m) ^ 4 * 2 ^ 3 := by
      set a := 6 + m
      have ha : 6 ≤ a := by omega
      have h1 : 4 * a ^ 3 ≤ a ^ 4 := by
        calc 4 * a ^ 3 ≤ a * a ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = a ^ 4 := by ring
      have h2 : 6 * a ^ 2 ≤ a ^ 4 := by
        calc 6 * a ^ 2 ≤ a * (a * a ^ 2) := by
              have h6a : 6 ≤ a * a := by nlinarith
              calc 6 * a ^ 2 ≤ (a * a) * a ^ 2 := Nat.mul_le_mul_right _ h6a
                _ = a * (a * a ^ 2) := by ring
          _ = a ^ 4 := by ring
      have h3 : 4 * a ≤ a ^ 4 := by
        have ha3 : 4 ≤ a ^ 3 := by
          have : 6 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left ha 3
          omega
        calc 4 * a ≤ a ^ 3 * a := Nat.mul_le_mul_right _ ha3
          _ = a ^ 4 := by ring
      have h4 : 1 ≤ a ^ 4 := Nat.one_le_pow _ _ (by omega)
      have hexp : (a + 1) ^ 4 = a ^ 4 + 4 * a ^ 3 + 6 * a ^ 2 + 4 * a + 1 := by ring
      have hcalc : (a + 1) ^ 4 ≤ a ^ 4 * 2 ^ 3 := by omega
      simpa only [a, Nat.add_assoc] using hcalc
    exact le_trans hstep (Nat.mul_le_mul_right _ ih)

private lemma le_two_pow_sub (n : ℕ) (hn : 2 ≤ n) : n ≤ 2 ^ (6 * n - 7) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => decide
  | succ m ih =>
    have hm : 6 * (2 + (m + 1)) - 7 = (6 * (2 + m) - 7) + 6 := by omega
    rw [hm, pow_add]
    have hpow : 1 ≤ 2 ^ (6 * (2 + m) - 7) := Nat.one_le_pow _ _ (by decide)
    omega

private lemma pow_ten_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 10 ≤ 2 ^ (11 * n - 21) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => decide
  | succ m ih =>
    have hm : 11 * (4 + (m + 1)) - 21 = (11 * (4 + m) - 21) + 11 := by omega
    rw [hm, pow_add]
    have hstep : (4 + (m + 1)) ^ 10 ≤ (4 + m) ^ 10 * 2 ^ 11 := by
      have h2 : 4 + (m + 1) ≤ 2 * (4 + m) := by omega
      calc (4 + (m + 1)) ^ 10
          ≤ (2 * (4 + m)) ^ 10 := Nat.pow_le_pow_left h2 10
        _ = (4 + m) ^ 10 * 2 ^ 10 := by ring
        _ ≤ (4 + m) ^ 10 * 2 ^ 11 := Nat.mul_le_mul_left _ (by decide)
    exact le_trans hstep (Nat.mul_le_mul_right _ ih)

private lemma lt_pow_of_two_le {b k : ℕ} (hb : 2 ≤ b) : k < b ^ k :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb k)

private lemma abc_one_sixth_bounded :
    ∃ M : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) < (c : ℝ) → c ≤ M := by
  have habc := Theorems.abc_finite (ε := (1 / 6 : ℝ)) (by norm_num)
  obtain ⟨S, hS⟩ := habc.exists_finset_coe
  refine ⟨S.sup (fun p => p.2.2), fun a b c ha hb hcop hadd hlt => ?_⟩
  have hpS : (a, b, c) ∈ S := by
    rw [← Finset.mem_coe, hS]
    exact ⟨ha, hb, hcop, hadd, hlt⟩
  exact Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => t.2.2) hpS

/-! ### Proposition 1: Length-three repunits (`n ≥ 3`) -/

/-- **Proposition 1 (`arXiv:2009.04052`, unconditional)**: Only finitely many tuples `(s, n, b)`
with `s ≥ 2`, `n ≥ 3`, `b ≥ 2` satisfy `C_{s, n} = b ^ 2 + b + 1`. -/
theorem s_cullen_repunit_len3_finite : LengthThreeTuplesFiniteStatement := by
  obtain ⟨M, hM⟩ := abc_one_sixth_bounded
  let B : ℕ := max (M * M) (5 * 8 ^ 5)
  refine (Set.finite_Iic (B, B, B)).subset ?_
  rintro ⟨s, n, b⟩ ⟨hs, hn, hb, heq⟩
  dsimp only at hs hn hb heq
  rw [cullen, repunit_three] at heq
  have hns : n * s ^ n = b * (b + 1) := by linarith
  have hsn_ge_s : s ≤ n * s ^ n := by
    calc s = 1 * s ^ 1 := by ring
      _ ≤ n * s ^ n := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have hsn_ge_n : n ≤ n * s ^ n := Nat.le_mul_of_pos_right n (Nat.pow_pos (by omega))
  by_cases hex : ((radical (b * 1 * (b + 1)) : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) < ((b + 1 : ℕ) : ℝ)
  · have hb1_le : b + 1 ≤ M := hM b 1 (b + 1) (by omega) (by omega) (Nat.coprime_one_right b) rfl hex
    have hprod_le : n * s ^ n ≤ M * M := by
      rw [hns]
      exact Nat.mul_le_mul (by omega) hb1_le
    have hb_le_prod : b ≤ b * (b + 1) := Nat.le_mul_of_pos_right b (by omega)
    simp only [Set.mem_Iic, Prod.mk_le_mk]
    refine ⟨le_trans (le_trans hsn_ge_s hprod_le) (le_max_left _ _),
      le_trans (le_trans hsn_ge_n hprod_le) (le_max_left _ _),
      le_trans (le_trans hb_le_prod (hns ▸ hprod_le)) (le_max_left _ _)⟩
  · push Not at hex
    have hrad_le : radical (b * 1 * (b + 1)) ≤ n * s := by
      rw [mul_one, ← hns]
      calc radical (n * s ^ n)
          ≤ radical n * radical (s ^ n) := radical_mul_le n (s ^ n)
        _ = radical n * radical s := by rw [radical_pow s (by omega)]
        _ ≤ n * s := Nat.mul_le_mul (radical_le_self_of_pos (by omega))
            (radical_le_self_of_pos (by omega))
    have hle_rpow : ((b + 1 : ℕ) : ℝ) ≤ ((n * s : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) := by
      calc ((b + 1 : ℕ) : ℝ)
          ≤ ((radical (b * 1 * (b + 1)) : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) := hex
        _ ≤ ((n * s : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hrad_le) (by norm_num)
    have hpow6 : (b + 1) ^ 6 ≤ (n * s) ^ 7 := pow_six_le_pow_seven_of_rpow hle_rpow
    have hlt_sq : n * s ^ n < (b + 1) ^ 2 := by rw [hns]; nlinarith
    have hlt_cube : (n * s ^ n) ^ 3 < (n * s) ^ 7 := by
      calc (n * s ^ n) ^ 3
          < ((b + 1) ^ 2) ^ 3 := Nat.pow_lt_pow_left hlt_sq (by decide)
        _ = (b + 1) ^ 6 := by ring
        _ ≤ (n * s) ^ 7 := hpow6
    have hexp_split : 3 * n = (3 * n - 7) + 7 := by omega
    have hmul_lt : n ^ 3 * s ^ 7 * s ^ (3 * n - 7) < n ^ 3 * s ^ 7 * n ^ 4 := by
      calc n ^ 3 * s ^ 7 * s ^ (3 * n - 7)
          = n ^ 3 * s ^ ((3 * n - 7) + 7) := by rw [pow_add]; ring
        _ = n ^ 3 * s ^ (3 * n) := by rw [← hexp_split]
        _ = (n * s ^ n) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm n 3]
        _ < (n * s) ^ 7 := hlt_cube
        _ = n ^ 3 * s ^ 7 * n ^ 4 := by ring
    have hs_lt : s ^ (3 * n - 7) < n ^ 4 :=
      Nat.lt_of_mul_lt_mul_left hmul_lt
    have hs_le8 : s ≤ 8 := by
      by_contra h9
      have hge9 : 9 ≤ s := by omega
      have h1 : n ^ 4 ≤ s ^ (3 * n - 7) :=
        le_trans (pow_four_le_nine_pow n hn) (Nat.pow_le_pow_left hge9 _)
      omega
    have hn_le5 : n ≤ 5 := by
      by_contra h6
      have hge6 : 6 ≤ n := by omega
      have h1 : n ^ 4 ≤ s ^ (3 * n - 7) :=
        le_trans (pow_four_le_two_pow n hge6) (Nat.pow_le_pow_left hs _)
      omega
    have hprod_le : n * s ^ n ≤ 5 * 8 ^ 5 :=
      Nat.mul_le_mul hn_le5 (le_trans (Nat.pow_le_pow_left hs_le8 n)
        (Nat.pow_le_pow_right (by decide) hn_le5))
    have hb_le : b ≤ 5 * 8 ^ 5 := by
      have : b ≤ b * (b + 1) := Nat.le_mul_of_pos_right b (by omega)
      omega
    simp only [Set.mem_Iic, Prod.mk_le_mk]
    refine ⟨le_trans (by omega : s ≤ 5 * 8 ^ 5) (le_max_right _ _),
      le_trans (by omega : n ≤ 5 * 8 ^ 5) (le_max_right _ _),
      le_trans hb_le (le_max_right _ _)⟩

/-! ### Proposition 2: Repunits of length at least four (`n ≥ 2`) -/

/-- **Proposition 2 (`arXiv:2009.04052`, unconditional)**: Only finitely many tuples `(s, n, b, q)`
with `s ≥ 2`, `n ≥ 2`, `b ≥ 2`, `q ≥ 4` satisfy `C_{s, n} = repunit b q`. -/
theorem s_cullen_repunit_len_ge4_finite : LengthGeFourTuplesFiniteStatement := by
  obtain ⟨M, hM⟩ := abc_one_sixth_bounded
  let Cbig : ℕ := 3 * 1023 ^ 3
  let B : ℕ := max (M * M + 1) (Cbig + 1)
  refine (Set.finite_Iic (B, B, B, B)).subset ?_
  rintro ⟨s, n, b, q⟩ ⟨hs, hn, hb, hq, heq⟩
  dsimp only at hs hn hb hq heq
  have hmul := cullen_eq_repunit_mul hb (by omega) heq
  have hbq1_gt_b : b < b ^ (q - 1) := by
    calc b = b ^ 1 := (pow_one b).symm
      _ < b ^ (q - 1) := Nat.pow_lt_pow_right hb (by omega)
  have hbq1_pos : 1 < b ^ (q - 1) := by omega
  have hsn_ge_s : s ≤ n * s ^ n := by
    calc s = 1 * s ^ 1 := by ring
      _ ≤ n * s ^ n := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have hsn_ge_n : n ≤ n * s ^ n := Nat.le_mul_of_pos_right n (Nat.pow_pos (by omega))
  have hq_lt_pow : q - 1 < b ^ (q - 1) := lt_pow_of_two_le hb
  by_cases hex : ((radical (1 * (b ^ (q - 1) - 1) * b ^ (q - 1)) : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) <
      ((b ^ (q - 1) : ℕ) : ℝ)
  · have hpow_le : b ^ (q - 1) ≤ M :=
      hM 1 (b ^ (q - 1) - 1) (b ^ (q - 1))
        (by omega) (by omega) (Nat.coprime_one_left _) (by omega) hex
    have hb_le : b ≤ M := le_trans (le_of_lt hbq1_gt_b) hpow_le
    have hq_le : q ≤ M + 1 := by omega
    have hprod_le : n * s ^ n ≤ M * M := by
      have h1 : n * s ^ n ≤ (b - 1) * (n * s ^ n) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : b * (b ^ (q - 1) - 1) ≤ M * M := Nat.mul_le_mul hb_le (by omega)
      omega
    have hM_le_MM : M ≤ M * M := Nat.le_mul_self M
    have hMM_le_B : M * M + 1 ≤ B := le_max_left _ _
    simp only [Set.mem_Iic, Prod.mk_le_mk]
    refine ⟨le_trans (le_trans hsn_ge_s hprod_le) (le_trans (Nat.le_succ _) hMM_le_B),
      le_trans (le_trans hsn_ge_n hprod_le) (le_trans (Nat.le_succ _) hMM_le_B),
      le_trans (le_trans hb_le hM_le_MM) (le_trans (Nat.le_succ _) hMM_le_B),
      le_trans (le_trans hq_le (Nat.add_le_add_right hM_le_MM 1)) hMM_le_B⟩
  · push Not at hex
    have hcop_pow : (b ^ (q - 1) - 1).Coprime (b ^ (q - 1)) := by
      have hadd : (b ^ (q - 1) - 1) + 1 = b ^ (q - 1) := by omega
      rw [← hadd]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hcop_b : b.Coprime (b ^ (q - 1) - 1) :=
      (hcop_pow.coprime_dvd_right (dvd_pow_self b (by omega))).symm
    have hrad_le : radical (1 * (b ^ (q - 1) - 1) * b ^ (q - 1)) ≤ (b - 1) * n * s := by
      rw [one_mul, radical_mul_eq_of_coprime hcop_pow, radical_pow b (by omega), mul_comm,
        ← radical_mul_eq_of_coprime hcop_b, ← hmul, ← mul_assoc]
      calc radical ((b - 1) * n * s ^ n)
          ≤ radical ((b - 1) * n) * radical (s ^ n) := radical_mul_le _ _
        _ = radical ((b - 1) * n) * radical s := by rw [radical_pow s (by omega)]
        _ ≤ ((b - 1) * n) * s := Nat.mul_le_mul (radical_le_self_of_pos (Nat.mul_pos (by omega) (by omega)))
            (radical_le_self_of_pos (by omega))
    have hle_rpow : ((b ^ (q - 1) : ℕ) : ℝ) ≤ (((b - 1) * n * s : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) := by
      calc ((b ^ (q - 1) : ℕ) : ℝ)
          ≤ ((radical (1 * (b ^ (q - 1) - 1) * b ^ (q - 1)) : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) := hex
        _ ≤ (((b - 1) * n * s : ℕ) : ℝ) ^ (1 + 1 / 6 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hrad_le) (by norm_num)
    have hpow6 : (b ^ (q - 1)) ^ 6 ≤ ((b - 1) * n * s) ^ 7 :=
      pow_six_le_pow_seven_of_rpow hle_rpow
    -- Step 1: s ^ (6 * n - 7) < n * b ^ 7.
    have hstep1 : s ^ (6 * n - 7) < n * b ^ 7 := by
      have hlt_main : ((b - 1) * (n * s ^ n)) ^ 6 < b ^ 6 * ((b - 1) * n * s) ^ 7 := by
        rw [hmul, mul_pow]
        have hlt_sub : (b ^ (q - 1) - 1) ^ 6 < (b ^ (q - 1)) ^ 6 :=
          Nat.pow_lt_pow_left (by omega) (by decide)
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt_sub (Nat.pow_pos (by omega)))
          (Nat.mul_le_mul_left _ hpow6)
      have hb1_lt : b - 1 < b := by omega
      have hlt_b7 : b ^ 6 * ((b - 1) * n * s) ^ 7 < (b - 1) ^ 6 * b ^ 7 * n ^ 7 * s ^ 7 := by
        have heq1 : b ^ 6 * ((b - 1) * n * s) ^ 7 =
            ((b - 1) ^ 6 * b ^ 6 * n ^ 7 * s ^ 7) * (b - 1) := by ring
        have heq2 : (b - 1) ^ 6 * b ^ 7 * n ^ 7 * s ^ 7 =
            ((b - 1) ^ 6 * b ^ 6 * n ^ 7 * s ^ 7) * b := by ring
        rw [heq1, heq2]
        have hb1_pos : 0 < b - 1 := by omega
        exact Nat.mul_lt_mul_of_pos_left hb1_lt (by positivity)
      have hcomb := lt_trans hlt_main hlt_b7
      have h6n : 6 * n = (6 * n - 7) + 7 := by omega
      have hfactor : ((b - 1) ^ 6 * n ^ 6 * s ^ 7) * s ^ (6 * n - 7) <
          ((b - 1) ^ 6 * n ^ 6 * s ^ 7) * (n * b ^ 7) := by
        calc ((b - 1) ^ 6 * n ^ 6 * s ^ 7) * s ^ (6 * n - 7)
            = (b - 1) ^ 6 * n ^ 6 * s ^ ((6 * n - 7) + 7) := by rw [pow_add]; ring
          _ = (b - 1) ^ 6 * n ^ 6 * s ^ (6 * n) := by rw [← h6n]
          _ = ((b - 1) * (n * s ^ n)) ^ 6 := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 6]; ring
          _ < (b - 1) ^ 6 * b ^ 7 * n ^ 7 * s ^ 7 := hcomb
          _ = ((b - 1) ^ 6 * n ^ 6 * s ^ 7) * (n * b ^ 7) := by ring
      exact Nat.lt_of_mul_lt_mul_left hfactor
    -- Step 2: b ^ (q - 1) < n * s ^ n.
    have hbq1_lt_nsn : b ^ (q - 1) < n * s ^ n := by
      have h1 : (b - 1) * b ^ (q - 1) < (b - 1) * (n * s ^ n) := by
        rw [hmul]
        have hsub1 : (b - 1) * b ^ (q - 1) = b * b ^ (q - 1) - b ^ (q - 1) := by
          rw [Nat.sub_mul, one_mul]
        have hsub2 : b * (b ^ (q - 1) - 1) = b * b ^ (q - 1) - b := by
          rw [Nat.mul_sub, mul_one]
        rw [hsub1, hsub2]
        have hge : b ^ (q - 1) ≤ b * b ^ (q - 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      exact Nat.lt_of_mul_lt_mul_left h1
    -- Step 3: Eliminate `b` and `q` to get `s ^ (11 * n - 21) < n ^ 10`.
    have hstep2 : s ^ (11 * n - 21) < n ^ 10 := by
      have hpow_q1 : s ^ ((6 * n - 7) * (q - 1)) < n ^ (q - 1) * (b ^ (q - 1)) ^ 7 := by
        calc s ^ ((6 * n - 7) * (q - 1))
            = (s ^ (6 * n - 7)) ^ (q - 1) := by rw [pow_mul]
          _ < (n * b ^ 7) ^ (q - 1) := Nat.pow_lt_pow_left hstep1 (by omega)
          _ = n ^ (q - 1) * (b ^ (q - 1)) ^ 7 := by
              rw [mul_pow, ← pow_mul, mul_comm 7 (q - 1), pow_mul]
      have hsub_b : n ^ (q - 1) * (b ^ (q - 1)) ^ 7 < n ^ (q + 6) * s ^ (7 * n) := by
        calc n ^ (q - 1) * (b ^ (q - 1)) ^ 7
            < n ^ (q - 1) * (n * s ^ n) ^ 7 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hbq1_lt_nsn (by decide)) (by positivity)
          _ = n ^ ((q - 1) + 7) * s ^ (7 * n) := by
              rw [mul_pow, ← pow_mul, mul_comm n 7, ← mul_assoc, ← pow_add]
          _ = n ^ (q + 6) * s ^ (7 * n) := by congr 2; omega
      have hlt_ns : s ^ ((6 * n - 7) * (q - 1)) < n ^ (q + 6) * s ^ (7 * n) :=
        lt_trans hpow_q1 hsub_b
      have hexp_q : (6 * n - 7) * (q - 1) = (6 * n - 7) * (q - 4) + (11 * n - 21) + 7 * n := by
        have : q - 1 = (q - 4) + 3 := by omega
        rw [this, mul_add]
        omega
      have hq6_split : q + 6 = (q - 4) + 10 := by omega
      have hbase_ge : n ^ (q - 4) ≤ s ^ ((6 * n - 7) * (q - 4)) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (le_trans (le_two_pow_sub n hn) (Nat.pow_le_pow_left hs _)) _
      have hmul_cancel : (n ^ (q - 4) * s ^ (7 * n)) * s ^ (11 * n - 21) <
          (n ^ (q - 4) * s ^ (7 * n)) * n ^ 10 := by
        calc (n ^ (q - 4) * s ^ (7 * n)) * s ^ (11 * n - 21)
            = n ^ (q - 4) * (s ^ (11 * n - 21) * s ^ (7 * n)) := by ring
          _ ≤ s ^ ((6 * n - 7) * (q - 4)) * (s ^ (11 * n - 21) * s ^ (7 * n)) :=
              Nat.mul_le_mul_right _ hbase_ge
          _ = s ^ ((6 * n - 7) * (q - 4) + (11 * n - 21) + 7 * n) := by
              rw [pow_add, pow_add]; ring
          _ = s ^ ((6 * n - 7) * (q - 1)) := by rw [← hexp_q]
          _ < n ^ (q + 6) * s ^ (7 * n) := hlt_ns
          _ = n ^ ((q - 4) + 10) * s ^ (7 * n) := by rw [hq6_split]
          _ = (n ^ (q - 4) * s ^ (7 * n)) * n ^ 10 := by rw [pow_add]; ring
      exact Nat.lt_of_mul_lt_mul_left hmul_cancel
    -- Step 4: Bound n ≤ 3 and s ≤ 1023, hence b and q.
    have hn_le3 : n ≤ 3 := by
      by_contra h4
      have hge4 : 4 ≤ n := by omega
      have h1 : n ^ 10 ≤ s ^ (11 * n - 21) :=
        le_trans (pow_ten_le_two_pow n hge4) (Nat.pow_le_pow_left hs _)
      omega
    have hs_le1023 : s ≤ 1023 := by
      interval_cases n
      · norm_num at hstep2; omega
      · by_contra h1024
        have h3 : 3 ≤ s := by omega
        have h1 : 3 ^ 12 ≤ s ^ 12 := Nat.pow_le_pow_left h3 12
        norm_num at hstep2
        omega
    have hprod_le : n * s ^ n ≤ Cbig :=
      Nat.mul_le_mul hn_le3 (le_trans (Nat.pow_le_pow_left hs_le1023 n)
        (Nat.pow_le_pow_right (by decide) hn_le3))
    have hCbig_le_B : Cbig + 1 ≤ B := le_max_right _ _
    have hs_le_C : s ≤ Cbig := le_trans hsn_ge_s hprod_le
    have hn_le_C : n ≤ Cbig := le_trans hsn_ge_n hprod_le
    have hb_le_C : b ≤ Cbig := le_of_lt (lt_of_lt_of_le (lt_trans hbq1_gt_b hbq1_lt_nsn) hprod_le)
    have hq_le_C1 : q ≤ Cbig + 1 := by
      have hqm1 : q - 1 < Cbig := lt_of_lt_of_le (lt_trans hq_lt_pow hbq1_lt_nsn) hprod_le
      omega
    simp only [Set.mem_Iic, Prod.mk_le_mk]
    refine ⟨le_trans hs_le_C (le_trans (Nat.le_succ _) hCbig_le_B),
      le_trans hn_le_C (le_trans (Nat.le_succ _) hCbig_le_B),
      le_trans hb_le_C (le_trans (Nat.le_succ _) hCbig_le_B),
      le_trans hq_le_C1 hCbig_le_B⟩

/-! ### Main Theorem (`Theorem 1`) and Fixed-`s` Corollary -/

/-- **Main Theorem (tuple form, `arXiv:2009.04052`, unconditional)**: Only finitely many tuples
`(s, n, b, q)` with `s, b ≥ 2` and `n, q ≥ 3` satisfy `C_{s, n} = repunit b q`. -/
theorem s_cullen_repunit_tuples_finite : MainTuplesFiniteStatement := by
  refine ((s_cullen_repunit_len3_finite.image
    (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1, t.2.2, 3))).union
      s_cullen_repunit_len_ge4_finite).subset ?_
  rintro ⟨s, n, b, q⟩ ⟨hs, hn, hb, hq, heq⟩
  dsimp only at hs hn hb hq heq
  by_cases hq3 : q = 3
  · subst hq3
    exact Or.inl ⟨(s, n, b), ⟨hs, hn, hb, heq⟩, rfl⟩
  · exact Or.inr ⟨hs, le_trans (by decide : 2 ≤ 3) hn, hb,
      Nat.lt_of_le_of_ne hq (Ne.symm hq3), heq⟩

/-- **Main Theorem (value-set form, `arXiv:2009.04052`, unconditional)**: Only finitely many
integers `m` are simultaneously an `s`-Cullen number (`s ≥ 2, n ≥ 3`) and a repunit
(`b ≥ 2, q ≥ 3`). -/
theorem s_cullen_repunits_finite : MainValuesFiniteStatement := by
  refine (s_cullen_repunit_tuples_finite.image (fun p : ℕ × ℕ × ℕ × ℕ => cullen p.1 p.2.1)).subset ?_
  rintro m ⟨s, n, b, q, hs, hn, hb, hq, rfl, hrep⟩
  exact ⟨(s, n, b, q), ⟨hs, hn, hb, hq, hrep⟩, rfl⟩

/-- **Fixed-`s` Corollary (`arXiv:2009.04052`, unconditional)**: For every fixed `s ≥ 2`, only
finitely many tuples `(n, b, q)` with `n ≥ 1`, `b ≥ 2`, `q ≥ 3` satisfy `C_{s, n} = repunit b q`. -/
theorem s_cullen_repunit_fixed_s_finite : FixedSCorollaryStatement := by
  intro s hs
  refine ((Set.finite_Iic (2, cullen s 2, cullen s 2)).union
    (s_cullen_repunit_tuples_finite.image
      (fun p : ℕ × ℕ × ℕ × ℕ => (p.2.1, p.2.2.1, p.2.2.2)))).subset ?_
  rintro ⟨n, b, q⟩ ⟨hn, hb, hq, heq⟩
  dsimp only at hn hb hq heq
  by_cases hn3 : 3 ≤ n
  · exact Or.inr ⟨(s, n, b, q), ⟨hs, hn3, hb, hq, heq⟩, rfl⟩
  · left
    have hn_le2 : n ≤ 2 := by omega
    have hc_le : cullen s n ≤ cullen s 2 := by
      unfold cullen
      have : n * s ^ n ≤ 2 * s ^ 2 :=
        Nat.mul_le_mul hn_le2 (Nat.pow_le_pow_right (by omega) hn_le2)
      omega
    have hrep_ge_b : b ≤ repunit b q := by
      have h1 : 1 + b * repunit b (q - 1) = repunit b q := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
        simpa using (repunit_succ_eq b m).symm
      have h2 : 1 ≤ repunit b (q - 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q - 1 ≠ 0)
        rw [hm, repunit_succ_eq]; omega
      nlinarith
    have hrep_ge_q : q ≤ repunit b q := by
      unfold repunit
      calc q = ∑ _j ∈ Finset.range q, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range q, b ^ j := Finset.sum_le_sum fun j _ => one_le_pow₀ (by omega)
    simp only [Set.mem_Iic, Prod.mk_le_mk]
    exact ⟨hn_le2, by omega, by omega⟩

/-! ### Section 3: The two known infinite families -/

/-- **Infinite Family 1 (`n = 1`)**: Infinitely many `s ≥ 2` satisfy `C_{s, 1} = repunit b q`
for some `b ≥ 2, q ≥ 3`. -/
theorem s_cullen_infinite_family_n1 : InfiniteFamilyN1Statement := by
  let f : ℕ → ℕ := fun k => (k + 2) ^ 2 + (k + 2)
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    nlinarith
  refine Set.infinite_of_injective_forall_mem hf_inj fun k => ?_
  refine ⟨by dsimp only [f]; nlinarith, k + 2, 3, by omega, le_rfl, ?_⟩
  rw [cullen, repunit_three]
  dsimp only [f]
  ring

private def eulerPair : ℕ → ℕ × ℕ
  | 0 => (6, 8)
  | k + 1 =>
    let p := eulerPair k
    (3 * p.1 + 2 * p.2 + 1, 4 * p.1 + 3 * p.2 + 1)

private lemma eulerPair_spec (k : ℕ) :
    2 ≤ (eulerPair k).1 ∧ 2 ≤ (eulerPair k).2 ∧
      2 * (eulerPair k).1 ^ 2 = (eulerPair k).2 * ((eulerPair k).2 + 1) := by
  induction k with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨hs, hb, heq⟩
    dsimp only [eulerPair]
    refine ⟨by omega, by omega, ?_⟩
    nlinarith

private lemma eulerPair_fst_strictMono : StrictMono (fun k => (eulerPair k).1) :=
  strictMono_nat_of_lt_succ fun k => by
    have ⟨hs, hb, _⟩ := eulerPair_spec k
    dsimp only [eulerPair]
    omega

/-- **Infinite Family 2 (`n = 2, q = 3`, Euler's square triangular numbers)**: Infinitely many
`s ≥ 2` satisfy `C_{s, 2} = repunit b 3` (`2 * s ^ 2 = b * (b + 1)`). -/
theorem s_cullen_infinite_family_n2_len3 : InfiniteFamilyN2Len3Statement := by
  refine Set.infinite_of_injective_forall_mem eulerPair_fst_strictMono.injective fun k => ?_
  have ⟨hs, hb, heq⟩ := eulerPair_spec k
  refine ⟨hs, (eulerPair k).2, hb, ?_⟩
  rw [cullen, repunit_three]
  linarith

end SCullenRepunits
