import Mathlib
import Target

lemma eval_sum_fin {N : ℕ} (p : Polynomial ℝ) (hp : p.degree < N) (t : ℝ) :
    p.eval t = ∑ r : Fin N, p.coeff r.val * t ^ r.val := by
  classical
  have key : ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k = ∑ k ∈ Finset.range N, p.coeff k * t ^ k := by
    by_cases h0 : p = 0
    · subst h0; simp
    · have hlt : p.natDegree < N := (Polynomial.natDegree_lt_iff_degree_lt h0).2 hp
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_range] at *
        omega
      · intro k hk hk'
        simp only [Finset.mem_range] at hk hk'
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [Polynomial.eval_eq_sum_range, key, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  simp [hk]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro N n hN hn isTypeIV c m oldLevel newLevel hc hcdeg hm hmdeg hIV hold hnew a x y q ha hq hx hxy hmne hcoord
  dsimp only
  intro hQc
  set A : Polynomial ℝ := ∏ α, (Polynomial.X - Polynomial.C (a α)) with hA
  set Q : Polynomial ℝ := ∏ i, (Polynomial.X - Polynomial.C (q i)) with hQ
  set D : Polynomial ℝ := m * (Polynomial.C (-4) * A) with hD
  -- interlacing facts
  have hqa : ∀ (i : Fin N) (α : Fin (N + 1)), q i ≠ a α := by
    intro i α
    by_cases h : α.val ≤ i.val
    · have h1 : a α ≤ a i.castSucc := ha.monotone (by simp [Fin.le_def]; exact h)
      have h2 := (hq i).1
      intro e; linarith
    · have h1 : a i.succ ≤ a α := ha.monotone (by simp [Fin.le_def]; omega)
      have h2 := (hq i).2
      intro e; linarith
  have hqinj : Function.Injective q := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : a i.succ ≤ a j.castSucc := ha.monotone (by simp [Fin.le_def]; rw [Fin.lt_def] at h; omega)
      have := (hq i).2; have := (hq j).1; linarith
    · have h1 : a j.succ ≤ a i.castSucc := ha.monotone (by simp [Fin.le_def]; rw [Fin.lt_def] at h; omega)
      have := (hq j).2; have := (hq i).1; linarith
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hQdeg : Q.natDegree = N := by
    rw [hQ, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp
  have hQeval : ∀ i : Fin N, Q.eval (q i) = 0 := by
    intro i
    rw [hQ, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have hDne : ∀ i : Fin N, D.eval (q i) ≠ 0 := by
    intro i
    rw [hD, hA]
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    apply mul_ne_zero (hmne i)
    apply mul_ne_zero (by norm_num)
    rw [Finset.prod_ne_zero_iff]
    intro α _
    exact sub_ne_zero.2 (hqa i α)
  rw [hQc]
  set M : Matrix (Fin N) (Fin N) ℝ := fun r s => (D * Polynomial.X ^ s.val %ₘ Q).coeff r.val with hM
  set V : Matrix (Fin N) (Fin N) ℝ := Matrix.vandermonde q with hV
  have hQdeg' : Q.degree = N := by rw [Polynomial.degree_eq_natDegree hQm.ne_zero, hQdeg]
  have hrem : ∀ p : Polynomial ℝ, (p %ₘ Q).degree < N := by
    intro p; rw [← hQdeg']; exact Polynomial.degree_modByMonic_lt p hQm
  have hkey : V * M = Matrix.diagonal (fun i => D.eval (q i)) * V := by
    ext i s
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    have h1 : ∑ r, V i r * M r s = (D * Polynomial.X ^ s.val %ₘ Q).eval (q i) := by
      rw [eval_sum_fin _ (hrem _)]
      apply Finset.sum_congr rfl
      intro r _
      simp only [hV, hM, Matrix.vandermonde_apply]
      ring
    rw [h1]
    have h2 := congrArg (Polynomial.eval (q i)) (Polynomial.modByMonic_add_div (D * Polynomial.X ^ s.val) Q)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hQeval i, zero_mul, add_zero] at h2
    rw [h2]
    simp only [hV, Matrix.vandermonde_apply, Polynomial.eval_pow, Polynomial.eval_X]
  have hVd : V.det ≠ 0 := by
    rw [hV, Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.2 (fun e => absurd (hqinj e) (ne_of_gt hj))
  have hdet : M.det = ∏ i, D.eval (q i) := by
    have := congrArg Matrix.det hkey
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at this
    have : V.det * M.det = V.det * ∏ i, D.eval (q i) := by rw [this]; ring
    exact mul_left_cancel₀ hVd this
  have hMdet : M.det ≠ 0 := by
    rw [hdet, Finset.prod_ne_zero_iff]
    intro i _; exact hDne i
  -- conjunct 2
  set K : Polynomial ℝ := ∑ α, ∑ β with α < β,
      Polynomial.C ((x α * y β - x β * y α) ^ 2 / 2) * ((Finset.univ.erase α).erase β).prod hcoord with hK
  have hprodcoeff : ∀ α β : Fin (N + 1), α < β →
      (((Finset.univ.erase α).erase β).prod hcoord).coeff (N - 1) = 1 := by
    intro α β hαβ
    have hne : β ≠ α := ne_of_gt hαβ
    have hcard : ((Finset.univ.erase α).erase β).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    have hmon : (((Finset.univ.erase α).erase β).prod hcoord).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun γ _ => Polynomial.monic_X_sub_C _)
    have hdeg : (((Finset.univ.erase α).erase β).prod hcoord).natDegree = N - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun γ _ => Polynomial.monic_X_sub_C _)]
      simp [hcard]
    have := hmon.coeff_natDegree
    rwa [hdeg] at this
  have hKcoeff : K.coeff (N - 1) = ∑ α, ∑ β with α < β, (x α * y β - x β * y α) ^ 2 / 2 := by
    rw [hK]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β hβ
    rw [Finset.mem_filter] at hβ
    rw [hprodcoeff α β hβ.2, mul_one]
  -- Lagrange identity
  have hlag : ∑ α, ∑ β, (x α * y β - x β * y α) ^ 2 =
      2 * ((∑ α, x α ^ 2) * (∑ β, y β ^ 2) - (∑ α, x α * y α) ^ 2) := by
    have e1 : ∑ α, ∑ β, (x α * y β - x β * y α) ^ 2 =
        ∑ α, ∑ β, (x α ^ 2 * y β ^ 2 - 2 * (x α * y α) * (x β * y β) + y α ^ 2 * x β ^ 2) := by
      apply Finset.sum_congr rfl; intro α _
      apply Finset.sum_congr rfl; intro β _
      ring
    rw [e1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s1 : ∑ α, ∑ β, x α ^ 2 * y β ^ 2 = (∑ α, x α ^ 2) * (∑ β, y β ^ 2) := (Finset.sum_mul_sum _ _ _ _).symm
    have s3 : ∑ α, ∑ β, y α ^ 2 * x β ^ 2 = (∑ α, y α ^ 2) * (∑ β, x β ^ 2) := (Finset.sum_mul_sum _ _ _ _).symm
    have s2 : ∑ α, ∑ β, 2 * (x α * y α) * (x β * y β) = 2 * ((∑ α, x α * y α) * (∑ β, x β * y β)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro β _
      ring
    rw [s1, s2, s3]
    ring
  -- symmetrize the triangular sum
  have htri : 2 * ∑ α, ∑ β with α < β, (x α * y β - x β * y α) ^ 2 = ∑ α, ∑ β, (x α * y β - x β * y α) ^ 2 := by
    simp only [Finset.sum_filter]
    have hsplit : ∀ α β : Fin (N + 1), (x α * y β - x β * y α) ^ 2 =
        (if α < β then (x α * y β - x β * y α) ^ 2 else 0) + (if β < α then (x α * y β - x β * y α) ^ 2 else 0) := by
      intro α β
      rcases lt_trichotomy α β with h | h | h
      · simp [h, not_lt.2 h.le]
      · subst h; simp
      · simp [h, not_lt.2 h.le]
    have hswap : ∑ α, ∑ β, (if β < α then (x α * y β - x β * y α) ^ 2 else 0) =
        ∑ α, ∑ β, (if α < β then (x α * y β - x β * y α) ^ 2 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro α _
      apply Finset.sum_congr rfl; intro β _
      split_ifs <;> ring
    symm
    calc ∑ α, ∑ β, (x α * y β - x β * y α) ^ 2
        = ∑ α, ∑ β, ((if α < β then (x α * y β - x β * y α) ^ 2 else 0) + (if β < α then (x α * y β - x β * y α) ^ 2 else 0)) := by
          apply Finset.sum_congr rfl; intro α _
          apply Finset.sum_congr rfl; intro β _
          exact hsplit α β
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          rw [hswap]; ring
  have hK2 : K.coeff (N - 1) = (∑ α, y α ^ 2) / 2 := by
    rw [hKcoeff]
    have hhalf : ∑ α, ∑ β with α < β, (x α * y β - x β * y α) ^ 2 / 2 =
        (∑ α, ∑ β with α < β, (x α * y β - x β * y α) ^ 2) / 2 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [hhalf]
    have := htri
    rw [hx, hxy] at hlag
    linarith
  -- conjunct 3
  set Nu : Polynomial ℝ := c - m * oldLevel + D * newLevel with hNu
  set U : Polynomial ℝ := ∑ k : Fin N, Polynomial.C
      ((Matrix.det fun r s => if s.val = k.val then (Nu %ₘ Q).coeff r.val else M r s) / M.det) *
      Polynomial.X ^ k.val with hU
  set L : Polynomial ℝ := ∑ i, Polynomial.C
      ((Polynomial.eval (q i) (Polynomial.C (-4) * A) * ((∑ α, x α * y α / (q i - a α)) / 2) ^ 2 / 2 +
          Nu.eval (q i) / D.eval (q i)) / ∏ j ∈ Finset.univ.erase i, (q i - q j)) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (q j)) with hL
  have hMd : M.det ≠ 0 := hMdet
  -- potential coefficients
  have hUcoeff : ∀ j : Fin N, U.coeff (N - 1 - j.val) =
      (Matrix.det fun r s => if s.val = N - 1 - j.val then (Nu %ₘ Q).coeff r.val else M r s) / M.det := by
    intro j
    have hidx : N - 1 - j.val < N := by have := j.isLt; omega
    rw [hU]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (⟨N - 1 - j.val, hidx⟩ : Fin N)]
    · simp
    · intro k _ hk
      have : k.val ≠ N - 1 - j.val := fun e => hk (Fin.ext e)
      simp [Ne.symm this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Cramer
  set u : Fin N → ℝ := fun k => (M.cramer (fun r => (Nu %ₘ Q).coeff r.val)) k / M.det with hu
  have hMu : M.mulVec u = fun r => (Nu %ₘ Q).coeff r.val := by
    have h1 : u = (M.det)⁻¹ • M.cramer (fun r => (Nu %ₘ Q).coeff r.val) := by
      funext k; simp [hu, div_eq_inv_mul]
    rw [h1, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hMd, one_smul]
  have hUc : ∀ k : Fin N, (M.cramer (fun r => (Nu %ₘ Q).coeff r.val)) k / M.det =
      (Matrix.det fun r s => if s.val = k.val then (Nu %ₘ Q).coeff r.val else M r s) / M.det := by
    intro k
    congr 1
    rw [Matrix.cramer_apply]
    congr 1
    ext r s
    rw [Matrix.updateCol_apply]
    by_cases h : s = k
    · subst h; simp
    · have : s.val ≠ k.val := fun e => h (Fin.ext e)
      simp [h, this]
  have hUpot : ∀ i : Fin N, U.eval (q i) = Nu.eval (q i) / D.eval (q i) := by
    intro i
    have hUeval : U.eval (q i) = ∑ k : Fin N, u k * q i ^ k.val := by
      rw [hU, Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl; intro k _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hu]
      simp only [hUc k]
    -- left multiply by V
    have hlhs : (V.mulVec (M.mulVec u)) i = D.eval (q i) * ∑ k : Fin N, u k * q i ^ k.val := by
      rw [Matrix.mulVec_mulVec, hkey]
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, hV, Matrix.vandermonde_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      ring
    have hrhs : (V.mulVec (fun r => (Nu %ₘ Q).coeff r.val)) i = Nu.eval (q i) := by
      have := Polynomial.modByMonic_add_div Nu Q
      have h2 := congrArg (Polynomial.eval (q i)) this
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hQeval i, zero_mul, add_zero] at h2
      rw [← h2, eval_sum_fin _ (hrem _)]
      simp only [Matrix.mulVec, dotProduct, hV, Matrix.vandermonde_apply]
      apply Finset.sum_congr rfl; intro r _
      ring
    rw [hMu] at hlhs
    rw [hlhs] at hrhs
    rw [hUeval]
    field_simp [hDne i]
    linear_combination hrhs
  -- interpolation nodes
  have hbasis : ∀ i l : Fin N, (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (q j))).eval (q l) =
      if l = i then ∏ j ∈ Finset.univ.erase i, (q i - q j) else 0 := by
    intro i l
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases h : l = i
    · subst h; simp
    · rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩) (by ring)
  have hden : ∀ i : Fin N, ∏ j ∈ Finset.univ.erase i, (q i - q j) ≠ 0 := by
    intro i
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_erase] at hj
    exact sub_ne_zero.2 (fun e => hj.1 (hqinj e).symm)
  have hLeval : ∀ i : Fin N, L.eval (q i) =
      Polynomial.eval (q i) (Polynomial.C (-4) * A) * ((∑ α, x α * y α / (q i - a α)) / 2) ^ 2 / 2 +
        Nu.eval (q i) / D.eval (q i) := by
    intro i
    rw [hL, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single i]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [hbasis i i, ite_eq_left rfl]
      exact div_mul_cancel₀ _ (hden i)
    · intro l _ hl
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [hbasis l i, ite_eq_right (Ne.symm hl), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- degree bounds
  have hdegprod : ∀ (s : Finset (Fin (N + 1))), s.card ≤ N - 1 → (s.prod hcoord).degree < N := by
    intro s hs
    have hm : (s.prod hcoord).Monic := Polynomial.monic_prod_of_monic _ _ (fun γ _ => Polynomial.monic_X_sub_C _)
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.natDegree_prod_of_monic _ _ (fun γ _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact_mod_cast (by omega : s.card < N)
  have hsumlt : ∀ {ι : Type} (S : Finset ι) (f : ι → Polynomial ℝ),
      (∀ i ∈ S, (f i).degree < N) → (∑ i ∈ S, f i).degree < N := by
    intro ι S f hf
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 hf
  have hKdeg : K.degree < N := by
    rw [hK]
    apply hsumlt; intro α _
    apply hsumlt; intro β hβ
    rw [Finset.mem_filter] at hβ
    apply lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
    apply lt_of_le_of_lt (add_le_add (Polynomial.degree_C_le) (le_refl _))
    rw [zero_add]
    apply hdegprod
    have hne : β ≠ α := ne_of_gt hβ.2
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hUdeg : U.degree < N := by
    rw [hU]
    apply hsumlt; intro k _
    apply lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
    apply lt_of_le_of_lt (add_le_add (Polynomial.degree_C_le) (Polynomial.degree_X_pow_le _))
    rw [zero_add]
    exact_mod_cast k.isLt
  have hLdeg : L.degree < N := by
    rw [hL]
    apply hsumlt; intro i _
    apply lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
    apply lt_of_le_of_lt (add_le_add (Polynomial.degree_C_le) (le_refl _))
    rw [zero_add]
    have hm : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (q j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun γ _ => Polynomial.monic_X_sub_C _)
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ (fun γ _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (by omega : N - 1 < N)
  -- kinetic polynomial evaluation
  have hKe : ∀ i : Fin N, K.eval (q i) =
      Polynomial.eval (q i) (Polynomial.C (-4) * A) * ((∑ α, x α * y α / (q i - a α)) / 2) ^ 2 / 2 := by
    intro i
    set P : ℝ := ∏ α, (q i - a α) with hP
    have hPne : P ≠ 0 := by
      rw [hP, Finset.prod_ne_zero_iff]; intro α _; exact sub_ne_zero.2 (hqa i α)
    have hAeval : A.eval (q i) = P := by rw [hA, hP, Polynomial.eval_prod]; simp
    have hfac : ∀ α, q i - a α ≠ 0 := fun α => sub_ne_zero.2 (hqa i α)
    have herase1 : ∀ α, ∏ γ ∈ Finset.univ.erase α, (q i - a γ) = P / (q i - a α) := by
      intro α
      rw [eq_div_iff (hfac α), hP]
      exact Finset.prod_erase_mul _ _ (Finset.mem_univ α)
    have herase2 : ∀ α β, α ≠ β →
        ∏ γ ∈ (Finset.univ.erase α).erase β, (q i - a γ) = P / ((q i - a α) * (q i - a β)) := by
      intro α β hαβ
      have hb : β ∈ Finset.univ.erase α := Finset.mem_erase.2 ⟨hαβ.symm, Finset.mem_univ _⟩
      have := Finset.prod_erase_mul (Finset.univ.erase α) (fun γ => q i - a γ) hb
      rw [eq_div_iff (mul_ne_zero (hfac α) (hfac β))]
      have h1 := herase1 α
      rw [eq_div_iff (hfac α)] at h1
      linear_combination (q i - a α) * this + h1
    -- the sphere relation
    have hsph : ∑ α, x α ^ 2 / (q i - a α) = 0 := by
      have h0 : Q.eval (q i) = 0 := hQeval i
      rw [← hQc, Polynomial.eval_finsetSum] at h0
      have h1 : ∑ α, x α ^ 2 * (P / (q i - a α)) = 0 := by
        rw [← h0]
        apply Finset.sum_congr rfl; intro α _
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        dsimp only [hcoord]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [herase1 α]
      have h2 : ∑ α, x α ^ 2 * (P / (q i - a α)) = P * ∑ α, x α ^ 2 / (q i - a α) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro α _
        ring
      rw [h2] at h1
      exact (mul_eq_zero.1 h1).resolve_left hPne
    rw [hK, Polynomial.eval_finsetSum]
    have hstep1 : ∑ α, Polynomial.eval (q i) (∑ β with α < β,
        Polynomial.C ((x α * y β - x β * y α) ^ 2 / 2) * ((Finset.univ.erase α).erase β).prod hcoord) =
        ∑ α, ∑ β with α < β, (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) := by
      apply Finset.sum_congr rfl; intro α _
      rw [Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl; intro β hβ
      rw [Finset.mem_filter] at hβ
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      dsimp only [hcoord]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [herase2 α β (ne_of_lt hβ.2)]
    rw [hstep1]
    -- full symmetric sum
    have hsym : 2 * ∑ α, ∑ β with α < β, (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) =
        ∑ α, ∑ β, (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) := by
      simp only [Finset.sum_filter]
      have hzero : ∀ α, (x α * y α - x α * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a α))) = 0 := by
        intro α; ring
      have hsplit : ∀ α β : Fin (N + 1),
          (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) =
          (if α < β then (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) else 0) +
          (if β < α then (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) else 0) := by
        intro α β
        rcases lt_trichotomy α β with h | h | h
        · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), add_zero]
        · subst h
          rw [ite_eq_right (lt_irrefl _), add_zero, hzero]
        · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), zero_add]
      have hswap : ∑ α, ∑ β, (if β < α then (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) else 0) =
          ∑ α, ∑ β, (if α < β then (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro α _
        apply Finset.sum_congr rfl; intro β _
        split_ifs <;> ring
      have hite : ∀ α β : Fin (N + 1), (if α < β then
            (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) else 0) =
          if α < β then (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) else 0 := fun _ _ => rfl
      symm
      calc ∑ α, ∑ β, (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β)))
          = ∑ α, ∑ β, ((if α < β then (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) else 0) +
            (if β < α then (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) else 0)) := by
            apply Finset.sum_congr rfl; intro α _
            apply Finset.sum_congr rfl; intro β _
            exact hsplit α β
        _ = _ := by
            simp only [Finset.sum_add_distrib]
            rw [hswap]; ring
    -- Lagrange expansion of the full sum
    have hlag2 : ∑ α, ∑ β, (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) =
        P * ((∑ α, x α ^ 2 / (q i - a α)) * (∑ β, y β ^ 2 / (q i - a β)) -
          (∑ α, x α * y α / (q i - a α)) ^ 2) := by
      have e1 : ∑ α, ∑ β, (x α * y β - x β * y α) ^ 2 / 2 * (P / ((q i - a α) * (q i - a β))) =
          ∑ α, ∑ β, P * (x α ^ 2 / (q i - a α) * (y β ^ 2 / (q i - a β)) / 2 -
            x α * y α / (q i - a α) * (x β * y β / (q i - a β)) +
            y α ^ 2 / (q i - a α) * (x β ^ 2 / (q i - a β)) / 2) := by
        apply Finset.sum_congr rfl; intro α _
        apply Finset.sum_congr rfl; intro β _
        have := hfac α; have := hfac β
        field_simp
        ring
      rw [e1]
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∑ α, ∑ β, x α ^ 2 / (q i - a α) * (y β ^ 2 / (q i - a β)) / 2 =
          (∑ α, x α ^ 2 / (q i - a α)) * (∑ β, y β ^ 2 / (q i - a β)) / 2 := by
        rw [Finset.sum_mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro α _
        rw [Finset.sum_div]
      have s3 : ∑ α, ∑ β, y α ^ 2 / (q i - a α) * (x β ^ 2 / (q i - a β)) / 2 =
          (∑ α, y α ^ 2 / (q i - a α)) * (∑ β, x β ^ 2 / (q i - a β)) / 2 := by
        rw [Finset.sum_mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro α _
        rw [Finset.sum_div]
      have s2 : ∑ α, ∑ β, x α * y α / (q i - a α) * (x β * y β / (q i - a β)) =
          (∑ α, x α * y α / (q i - a α)) * (∑ β, x β * y β / (q i - a β)) := (Finset.sum_mul_sum _ _ _ _).symm
      simp only [div_eq_mul_inv] at s1 s3 ⊢
      rw [s1, s3]
      have hsq : (∑ α, x α * y α / (q i - a α)) ^ 2 =
          (∑ α, x α * y α / (q i - a α)) * (∑ α, x α * y α / (q i - a α)) := sq _
      simp only [div_eq_mul_inv] at hsq
      rw [hsq]
      have e : ∀ A B C : ℝ, P * (A * 2⁻¹ - B + C * 2⁻¹) = P * ((A + C) * 2⁻¹ - B) := by intro A B C; ring
      rw [e]
      have e2 : ∀ A C : ℝ, (A + C) * 2⁻¹ = (A + C) / 2 := by intro A C; ring
      ring_nf
      rw [hsq]
      congr 1
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [hsph, zero_mul, zero_sub] at hlag2
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hAeval]
    linear_combination (1 / 2) * hsym + (1 / 2) * hlag2
  refine ⟨hMdet, hK2, ?_⟩
  -- polynomial equality by interpolation
  have hLU : L = K + U := by
    have hcard : (Finset.univ.image q).card = N := by
      rw [Finset.card_image_of_injective _ hqinj, Finset.card_univ, Fintype.card_fin]
    apply Polynomial.eq_of_degrees_lt_of_eval_finset_eq (Finset.univ.image q)
    · rw [hcard]; exact_mod_cast hLdeg
    · rw [hcard]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact_mod_cast hKdeg
      · exact_mod_cast hUdeg
    · intro t ht
      rw [Finset.mem_image] at ht
      obtain ⟨i, _, rfl⟩ := ht
      rw [Polynomial.eval_add, hLeval i, hKe i, hUpot i]
  intro j
  show L.coeff (N - 1 - j.val) = K.coeff (N - 1 - j.val) + _
  rw [hLU, Polynomial.coeff_add, hUcoeff j]





