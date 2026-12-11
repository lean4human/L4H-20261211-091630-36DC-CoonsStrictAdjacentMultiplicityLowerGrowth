import Target

private def binaryWeight (a : ℕ →₀ ℕ) : ℕ := a.sum (fun i d => d * 2 ^ i)

private def binaryPartitions (k n : ℕ) := {a : ℕ →₀ ℕ // (∀ i, a i ≤ k) ∧ binaryWeight a = n}

private def binaryWindow (u : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, u i * 2 ^ i

private lemma binaryWindow_succ (u : ℕ → ℕ) (m : ℕ) :
    binaryWindow u (m + 1) = u 0 + 2 * binaryWindow (fun i => u (i + 1)) m := by
  simp only [binaryWindow, Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private def repunit (m : ℕ) := 2 ^ m - 1

private lemma repunit_succ (m : ℕ) : repunit (m + 1) = 1 + 2 * repunit m := by
  have hp : 0 < (2 : ℕ) ^ m := by positivity
  unfold repunit
  rw [pow_succ]
  omega

private lemma ones_window (m : ℕ) : binaryWindow (fun _ => 1) m = repunit m := by
  induction m with
  | zero => simp [binaryWindow, repunit]
  | succ m ih => rw [binaryWindow_succ, repunit_succ, ih]

private lemma repunit_digits (m : ℕ) (u : ℕ → ℕ) (hu : ∀ i, u i ≤ 2)
    (hw : binaryWindow u m = repunit m) : ∀ i < m, u i = 1 := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [binaryWindow_succ, repunit_succ] at hw
    have hz : u 0 = 1 := by have := hu 0; omega
    have htail : binaryWindow (fun i => u (i + 1)) m = repunit m := by omega
    intro i hi
    cases i with
    | zero => exact hz
    | succ i => exact ih _ (fun j => hu (j + 1)) htail i (by omega)

private lemma nonsupport_of_large_index {m : ℕ} (a : ℕ →₀ ℕ)
    (hweight : binaryWeight a = repunit m) (i : ℕ) (hi : m ≤ i) : a i = 0 := by
  by_contra hne
  have hterm : a i * 2 ^ i ≤ binaryWeight a :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (a j * 2 ^ j)) (Finsupp.mem_support_iff.mpr hne)
  have hpow : (2 : ℕ) ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have hterm' : 2 ^ i ≤ a i * 2 ^ i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
  have hp : 0 < (2 : ℕ) ^ m := by positivity
  unfold repunit at hweight
  omega

private lemma weight_window (m : ℕ) (a : ℕ →₀ ℕ) (h : ∀ i, m ≤ i → a i = 0) :
    binaryWeight a = binaryWindow a m := by
  unfold binaryWeight binaryWindow
  apply Finsupp.sum_of_support_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_of_not_ge fun hge => Finsupp.mem_support_iff.mp hi (h i hge))
  · simp

private lemma binary_repunit_card (k m : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :
    Nat.card (binaryPartitions k (repunit m)) = 1 := by
  let ones : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range m) (fun i => if i < m then 1 else 0)
    (by
      intro i hi
      apply Finset.mem_range.mpr
      by_contra hnot
      exact hi (ite_eq_right hnot))
  have hones (i : ℕ) : ones i = if i < m then 1 else 0 := rfl
  have hweight : binaryWeight ones = repunit m := by
    rw [weight_window m ones (fun i hi => by simp [hones, Nat.not_lt_of_ge hi]), ← ones_window]
    apply Finset.sum_congr rfl
    intro i hi
    simp [hones, Finset.mem_range.mp hi]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨ones, fun i => by rw [hones]; split_ifs <;> omega, hweight⟩, ?_⟩
  intro ⟨a, hab, ha⟩
  have hfar := nonsupport_of_large_index a ha
  have hw : binaryWindow a m = repunit m := (weight_window m a hfar).symm.trans ha
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  by_cases hi : i < m
  · simpa [hones, hi] using repunit_digits m a (fun j => (hab j).trans hk₂) hw i hi
  · simp [hones, hi, hfar i (Nat.le_of_not_gt hi)]

private noncomputable def readout (k n : ℕ) : EReal :=
  (Real.log (Nat.card (binaryPartitions k n)) / Real.log n : ℝ)

private lemma readout_nonneg (k n : ℕ) : 0 ≤ readout k n := by
  have hlog (j : ℕ) : 0 ≤ Real.log (j : ℝ) := by
    cases j with
    | zero => simp
    | succ j => apply Real.log_nonneg; exact_mod_cast (Nat.succ_pos j)
  change (0 : EReal) ≤ ((Real.log (Nat.card (binaryPartitions k n)) / Real.log n : ℝ) : EReal)
  exact_mod_cast (div_nonneg (hlog (Nat.card (binaryPartitions k n))) (hlog n))

private lemma tail_inf_zero (k N : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :
    (⨅ (n : ℕ) (_ : N ≤ n), readout k n) = 0 := by
  have hrep : N ≤ repunit N := by
    have hlt : N < (2 : ℕ) ^ N := Nat.lt_pow_self (by decide)
    unfold repunit
    omega
  apply le_antisymm
  · refine (iInf_le_of_le (repunit N) (iInf_le_of_le hrep ?_))
    simp [readout, binary_repunit_card k N hk₁ hk₂]
  · exact le_iInf fun n => le_iInf fun _ => readout_nonneg k n

private lemma lower_exponent_zero (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2) :
    (⨆ (N : ℕ) (_ : 2 ≤ N), ⨅ (n : ℕ) (_ : N ≤ n), readout k n) = 0 := by
  apply le_antisymm
  · exact iSup_le fun N => iSup_le fun _ => (tail_inf_zero k N hk₁ hk₂).le
  · exact le_iSup_of_le 2 (le_iSup_of_le le_rfl (tail_inf_zero k 2 hk₁ hk₂).ge)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hs := h 2 (by decide) 1 (by decide)
  change (⨆ (N : ℕ) (_ : 2 ≤ N), ⨅ (n : ℕ) (_ : N ≤ n), readout 1 n) <
    (⨆ (N : ℕ) (_ : 2 ≤ N), ⨅ (n : ℕ) (_ : N ≤ n), readout 2 n) at hs
  rw [lower_exponent_zero 1 (by decide) (by decide), lower_exponent_zero 2 (by decide) (by decide)] at hs
  exact (lt_irrefl _ hs)
