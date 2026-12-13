-- trureturing-ref: 30ed6f0260a7deec581efbbcf75e0988a8a6b774
import Target
import D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots

open D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots
open Filter Topology

private theorem SquareLimits.graph (n : ℕ) :
    squareFriendshipGraph n = squareFriendship n := by
  ext u v
  rcases u with _ | ⟨i, a⟩ <;> rcases v with _ | ⟨j, b⟩ <;> try rfl
  change (i = j ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val)) ↔
    (i = j ∧ ((a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1)))
  fin_cases a <;> fin_cases b <;> simp

private theorem SquareLimits.eval (n : ℕ) (z : ℂ) :
    squareFriendshipDominationEval n z =
      (dominationPolynomial (squareFriendship n)).eval z := by
  classical
  unfold squareFriendshipDominationEval dominationPolynomial dominatingSets
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, Finset.mem_univ,
    true_and, Dominates, SquareLimits.graph]
  constructor
  · intro h v
    by_cases hv : v ∈ S
    · exact ⟨v, hv, Or.inl rfl⟩
    · obtain ⟨w, hw, hadj⟩ := h v hv
      exact ⟨w, hw, Or.inr hadj⟩
  · intro h v hv
    obtain ⟨w, hw, rfl | hadj⟩ := h v
    · exact False.elim (hv hw)
    · exact ⟨w, hw, hadj⟩

private theorem SquareLimits.formula (n : ℕ) (z : ℂ) :
    squareFriendshipDominationEval n z =
      z ^ n * (z * (A z) ^ n + (A z - 2) ^ n - 1) := by
  rw [SquareLimits.eval, squareFriendship_polynomial]
  simp [A]

private theorem SquareLimits.largeRoot (n : ℕ) (z : ℂ) (hz : z ≠ 0)
    (hsmall : ‖z‖ < 1 / 8) (hn : 8 * (3 / 4 : ℝ) ^ n < 1) :
    squareFriendshipDominationEval n z ≠ 0 := by
  have herr : ‖z ^ 2 + 3 * z‖ ≤ 1 / 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_pow, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1 / 8)]
  have hA : 2 ≤ ‖A z‖ := by
    have h := norm_sub_le (A z) (z ^ 2 + 3 * z)
    rw [show A z - (z ^ 2 + 3 * z) = 3 by unfold A; ring,
      show ‖(3 : ℂ)‖ = 3 by norm_num] at h
    linarith
  have hB : ‖A z - 2‖ ≤ 3 / 2 := by
    rw [show A z - 2 = (z ^ 2 + 3 * z) + 1 by unfold A; ring]
    have h := norm_add_le (z ^ 2 + 3 * z) (1 : ℂ)
    rw [norm_one] at h
    linarith
  have hC : ‖z + 3‖ ≤ 4 := by
    have h := norm_add_le z (3 : ℂ)
    rw [show ‖(3 : ℂ)‖ = 3 by norm_num] at h
    linarith
  intro hroot
  rw [SquareLimits.formula] at hroot
  have hbracket := (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero _ hz)
  let s : ℂ := ∑ k ∈ Finset.range n, (A z - 2) ^ k
  have hgeom : (A z - 2) ^ n - 1 = s * ((A z - 2) - 1) :=
    (geom_sum_mul (A z - 2) n).symm
  have hcancel : (A z) ^ n = -(s * (z + 3)) := by
    apply mul_left_cancel₀ hz
    have hh : z * (A z) ^ n + ((A z - 2) ^ n - 1) = 0 := by linear_combination hbracket
    rw [hgeom, show A z - 2 - 1 = z * (z + 3) by unfold A; ring] at hh
    linear_combination hh
  have hs : ‖s‖ ≤ 2 * (3 / 2 : ℝ) ^ n := by
    calc
      ‖s‖ ≤ ∑ k ∈ Finset.range n, ‖(A z - 2) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, (3 / 2 : ℝ) ^ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_pow]
        gcongr
      _ ≤ 2 * (3 / 2 : ℝ) ^ n := by
        have h := geom_sum_mul (3 / 2 : ℝ) n
        linarith
  have heq := congrArg (fun w : ℂ => ‖w‖) hcancel
  rw [norm_pow, norm_neg, norm_mul] at heq
  have hlower : (2 : ℝ) ^ n ≤ ‖A z‖ ^ n := by gcongr
  have hupper : ‖s‖ * ‖z + 3‖ ≤ 8 * (3 / 2 : ℝ) ^ n := by
    calc
      _ ≤ (2 * (3 / 2 : ℝ) ^ n) * 4 := by gcongr
      _ = _ := by ring
  have hstrict : 8 * (3 / 2 : ℝ) ^ n < (2 : ℝ) ^ n := by
    have h := mul_lt_mul_of_pos_right hn (by positivity : 0 < (2 : ℝ) ^ n)
    rwa [mul_assoc, ← mul_pow, show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num, one_mul] at h
  linarith

private theorem SquareLimits.rootsFinite (n : ℕ) :
    {z : ℂ | squareFriendshipDominationEval n z = 0}.Finite := by
  let p : Polynomial ℂ := dominationPolynomial (squareFriendship n)
  have hp : p ≠ 0 := by
    intro h
    have h1 : squareFriendshipDominationEval n 1 = 0 := by
      rw [SquareLimits.eval]
      change p.eval 1 = 0
      simp [h]
    rw [SquareLimits.formula] at h1
    have hc : (7 : ℝ) ^ n + 5 ^ n - 1 ≠ 0 := by
      have h7 : (1 : ℝ) ≤ 7 ^ n := one_le_pow₀ (by norm_num)
      have h5 : (0 : ℝ) < 5 ^ n := by positivity
      linarith
    have hcomplex : ((7 : ℂ) ^ n + 5 ^ n - 1) = 0 := by
      simpa [show A (1 : ℂ) = 7 by norm_num [A], show (7 : ℂ) - 2 = 5 by norm_num] using h1
    exact hc (by exact_mod_cast hcomplex)
  apply (p.rootSet_finite ℂ).subset
  intro z hz
  rw [Polynomial.mem_rootSet_of_ne hp]
  change p.eval z = 0
  exact (SquareLimits.eval n z).symm.trans hz

private theorem SquareLimits.rootGap :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      ∀ n : ℕ, squareFriendshipDominationEval n z ≠ 0 := by
  have ht : Tendsto (fun n : ℕ => 8 * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).const_mul 8
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  let smallRoots := ⋃ n ∈ Set.Iio N, {z : ℂ | squareFriendshipDominationEval n z = 0}
  have hfinite : smallRoots.Finite :=
    (Set.finite_Iio N).biUnion (fun n _ => SquareLimits.rootsFinite n)
  have hopen : IsOpen (smallRoots \ {0})ᶜ := (hfinite.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hmem : (0 : ℂ) ∈ (smallRoots \ {0})ᶜ := by simp
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 hmem
  refine ⟨min δ (1 / 8), lt_min hδ (by norm_num), ?_⟩
  intro z hz hr n hroot
  by_cases h : n < N
  · have hsmall : z ∈ smallRoots := Set.mem_iUnion₂.2 ⟨n, h, hroot⟩
    have hzball : z ∈ Metric.ball (0 : ℂ) δ := by simpa using (lt_min_iff.1 hr).1
    exact hball hzball ⟨hsmall, by simpa using hz⟩
  · exact SquareLimits.largeRoot n z hz (lt_min_iff.1 hr).2 (hN n (by omega)) hroot

private theorem SquareLimits.limitGap :
    squareFriendshipRootLimit 0 ∧ ∃ r : ℝ, 0 < r ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → ¬ squareFriendshipRootLimit z := by
  constructor
  · left
    refine ⟨1, fun n hn _ => ?_⟩
    rw [SquareLimits.formula, zero_pow (by omega), zero_mul]
  · obtain ⟨r, hr, hgap⟩ := SquareLimits.rootGap
    refine ⟨r, hr, fun z hz hsmall hlim => ?_⟩
    rcases hlim with ⟨N, hN⟩ | hacc
    · exact hgap z hz hsmall (max N 1) (hN _ (le_max_right _ _) (le_max_left _ _))
    · let ε := min (r - ‖z‖) ‖z‖
      have hε : 0 < ε := lt_min (sub_pos.mpr hsmall) (norm_pos_iff.mpr hz)
      obtain ⟨w, _, hdist, n, _, hw⟩ := hacc ε hε
      have hdist' : ‖w - z‖ < ε := by rwa [dist_eq_norm] at hdist
      have hw0 : w ≠ 0 := by
        rintro rfl
        simp only [zero_sub, norm_neg] at hdist'
        exact (not_lt_of_ge (min_le_right _ _)) hdist'
      have hwr : ‖w‖ < r := by
        calc
          ‖w‖ = ‖w - z + z‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ < r := by linarith [(lt_min_iff.1 hdist').1]
      exact hgap w hw0 hwr n hw

private theorem SquareLimits.hyperbolaNearZero (center rotation : ℂ) (a b r : ℝ)
    (hrot : rotation ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hr : 0 < r)
    (hzero : ((rotation * (0 - center)).re / a) ^ 2 -
      ((rotation * (0 - center)).im / b) ^ 2 = 1) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < r ∧
      ((rotation * (z - center)).re / a) ^ 2 -
        ((rotation * (z - center)).im / b) ^ 2 = 1 := by
  let w₀ := rotation * (0 - center)
  let x := w₀.re / a
  let y := w₀.im / b
  let u := x + y
  change x ^ 2 - y ^ 2 = 1 at hzero
  have hprod : u * (x - y) = 1 := by dsimp [u]; nlinarith
  have hu : u ≠ 0 := by
    intro h
    rw [h, zero_mul] at hprod
    norm_num at hprod
  have hinv : u⁻¹ = x - y := by
    apply mul_left_cancel₀ hu
    rw [mul_inv_cancel₀ hu, hprod]
  let point (t : ℝ) : ℂ := ⟨a * (t + t⁻¹) / 2, b * (t - t⁻¹) / 2⟩
  let preimage (t : ℝ) : ℂ := center + (point t) / rotation
  have hpoint : point u = w₀ := by
    apply Complex.ext
    · change a * (u + u⁻¹) / 2 = w₀.re
      rw [hinv]
      dsimp [u, x, y]
      field_simp
      <;> ring
    · change b * (u - u⁻¹) / 2 = w₀.im
      rw [hinv]
      dsimp [u, x, y]
      field_simp
      <;> ring
  have htransform (t : ℝ) : rotation * (preimage t - center) = point t := by
    change rotation * (center + point t / rotation - center) = point t
    rw [add_sub_cancel_left, mul_comm, div_mul_cancel₀ _ hrot]
  have hpreimage : preimage u = 0 := by
    have h := htransform u
    change rotation * (preimage u - center) = point u at h
    rw [hpoint] at h
    change rotation * (preimage u - center) = rotation * (0 - center) at h
    exact sub_left_inj.mp (mul_left_cancel₀ hrot h)
  have hcontinuous : ContinuousAt preimage u := by
    unfold preimage point
    apply continuousAt_const.add
    apply ContinuousAt.div_const
    have hinvCont : ContinuousAt (fun t : ℝ => t⁻¹) u := continuousAt_inv₀ hu
    have hre : ContinuousAt (fun t : ℝ => a * (t + t⁻¹) / 2) u :=
      (continuousAt_const.mul (continuousAt_id.add hinvCont)).div_const _
    have him : ContinuousAt (fun t : ℝ => b * (t - t⁻¹) / 2) u :=
      (continuousAt_const.mul (continuousAt_id.sub hinvCont)).div_const _
    convert (Complex.continuous_ofReal.continuousAt.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.comp him).mul
        (continuousAt_const : ContinuousAt (fun _ : ℝ => Complex.I) u)) using 1
    funext t
    apply Complex.ext <;> simp
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.1 hcontinuous r hr
  let d := min δ |u| / 2
  have hd : 0 < d := half_pos (lt_min hδ (abs_pos.2 hu))
  have hdmin : d < min δ |u| := half_lt_self (lt_min hδ (abs_pos.2 hu))
  have hdδ : d < δ := hdmin.trans_le (min_le_left _ _)
  have hdu : d < |u| := hdmin.trans_le (min_le_right _ _)
  let t := u + d
  have ht : t ≠ 0 := by
    intro ht
    have heq : u = -d := by dsimp [t] at ht; linarith
    have h := hdu
    rw [heq, abs_neg, abs_of_pos hd] at h
    exact (lt_irrefl _ h)
  have hdist : dist t u < δ := by
    simpa [Real.dist_eq, t, abs_of_pos hd] using hdδ
  refine ⟨preimage t, ?_, ?_, ?_⟩
  · intro hz
    have hsame : point t = point u := by
      rw [← htransform t, hz, hpoint]
    have hre := congrArg Complex.re hsame
    have him := congrArg Complex.im hsame
    change a * (t + t⁻¹) / 2 = a * (u + u⁻¹) / 2 at hre
    change b * (t - t⁻¹) / 2 = b * (u - u⁻¹) / 2 at him
    have h₁ : t + t⁻¹ = u + u⁻¹ := mul_left_cancel₀ ha (by linarith)
    have h₂ : t - t⁻¹ = u - u⁻¹ := mul_left_cancel₀ hb (by linarith)
    dsimp [t] at h₁ h₂
    linarith
  · simpa [hpreimage] using hnear hdist
  · rw [htransform]
    change (a * (t + t⁻¹) / 2 / a) ^ 2 - (b * (t - t⁻¹) / 2 / b) ^ 2 = 1
    have hinv' := mul_inv_cancel₀ ht
    field_simp [ha, hb] <;> nlinarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨center, rotation, a, b, hnorm, ha, hb, hall⟩
  obtain ⟨hzero, r, hr, hgap⟩ := SquareLimits.limitGap
  have hrot : rotation ≠ 0 := by
    intro h
    simp [h] at hnorm
  obtain ⟨z, hz, hsmall, hcurve⟩ :=
    SquareLimits.hyperbolaNearZero center rotation a b r hrot ha.ne' hb.ne' hr ((hall 0).1 hzero)
  exact hgap z hz hsmall ((hall z).2 hcurve)
