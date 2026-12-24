import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.GeomDistortion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Chart
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.Reflection

open Set Metric Filter
open scoped Topology
open D12Complex (finiteCoordinate sphere_eq_infty_or_finite sphere_eq_finiteCoordinate_of_ne_infty)
open D12Complex.Chordal
open D12Complex.SphericalDerivative
open D12Complex.Mobius
open YeChenII.GeomDistortionSpec

noncomputable section

namespace YeChenII

open private sphericalDist_triangle sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

private theorem rotate_omitted (p : S) :
    ∃ T : S → S, Function.Bijective T ∧ T p = sphereInfty ∧
      (∀ x y, sphericalDist (T x) (T y) = sphericalDist x y) ∧
      ∀ (f : ℂ → S) z, D12Complex.PlaneSphereHolomorphicAt f z →
        D12Complex.PlaneSphereHolomorphicAt (T ∘ f) z ∧
          planeSphericalDeriv (T ∘ f) z = planeSphericalDeriv f z := by
  rcases sphere_eq_infty_or_finite p with rfl | ⟨b, rfl⟩
  · exact ⟨id, Function.bijective_id, rfl, fun _ _ => rfl, fun _ _ h => ⟨h, rfl⟩⟩
  let T := reciprocal ∘ chartRotation b
  have hreg : Regular (!![1, -b; star b, 1] : Coefficients) := by
    intro h
    have he := congrArg Complex.re h
    simp [Matrix.det_fin_two, Complex.mul_re] at he
    nlinarith [sq_nonneg b.re, sq_nonneg b.im]
  have hrec : Regular (!![0, 1; 1, 0] : Coefficients) := by
    simp [Regular, Matrix.det_fin_two]
  refine ⟨T, reciprocal_bijective.comp (chartRotation_bijective b), ?_, ?_, ?_⟩
  · change reciprocal (chartRotation b (D12Complex.sphereFinite b)) = _
    rw [← spherePair_self b, chartRotation_pair _ _ _ (Or.inr one_ne_zero)]
    rw [reciprocal, mobiusMap_pair _ _ _ (rotation_pair_nonzero b b 1 (Or.inr one_ne_zero))]
    simp [spherePair]
  · intro x y
    change Real.arcsin (chordal (reciprocal (chartRotation b x))
      (reciprocal (chartRotation b y))) = Real.arcsin (chordal x y)
    rw [reciprocal_chordal, chartRotation_chordal]
  · intro f z hf
    change D12Complex.PlaneSphereHolomorphicAt (reciprocal ∘ (chartRotation b ∘ f)) z ∧ _
    have hg : D12Complex.PlaneSphereHolomorphicAt (chartRotation b ∘ f) z :=
      D12Complex.Reflection.planeSphereHolomorphicAt_comp
        ((mobiusMap_holomorphic _ hreg).2 _ (mem_univ _)) hf
    refine ⟨D12Complex.Reflection.planeSphereHolomorphicAt_comp
      ((mobiusMap_holomorphic _ hrec).2 _ (mem_univ _)) hg, ?_⟩
    change sphericalDeriv (reciprocal ∘ (chartRotation b ∘ f)) z = sphericalDeriv f z
    rw [sphericalDeriv_reciprocal _ _ hg, sphericalDeriv_chartRotation _ _ _ hf]

private theorem norm_le_of_separation {v : ℂ} {σ : ℝ} (hσ : 0 < σ)
    (h : σ / 2 ≤ sphericalDist (sphereFinite v) sphereInfty) :
    ‖v‖ ≤ Real.pi / σ := by
  have hp := (sphericalChordalBounds (sphereFinite v) sphereInfty).2.1
  rw [(chordal_infty.2 v).1] at hp
  have ht : σ / Real.pi ≤ 1 / Real.sqrt (1 + ‖v‖ ^ 2) := by
    calc
      _ = (2 / Real.pi) * (σ / 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans hp
  have hs : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hm : Real.sqrt (1 + ‖v‖ ^ 2) ≤ Real.pi / σ := by
    apply (le_div_iff₀ hσ).2
    have hh := (le_div_iff₀ hs).1 ht
    have hh' := (div_le_iff₀ Real.pi_pos).1 (show σ * Real.sqrt (1 + ‖v‖ ^ 2) / Real.pi ≤ 1 by
      simpa only [div_mul_eq_mul_div] using hh)
    linarith
  exact (Real.le_sqrt_of_sq_le (by linarith)).trans hm

/-- Rotate the farther omitted point from the central image to infinity. The other
omitted point and the central image then have bounded finite coordinates. -/
private theorem normalized_chart {a : ℂ} {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {f : ℂ → S} (hf : f ∈ family (disk a R) σ) :
    ∃ (T : S → S) (F : ℂ → ℂ),
      Function.Bijective T ∧ (∀ x y, sphericalDist (T x) (T y) = sphericalDist x y) ∧
      UnivalentOn (disk a R) F ∧
      EqOn (T ∘ f) (sphereFinite ∘ F) (disk a R) ∧
      (∀ z ∈ disk a R, planeSphericalDeriv f z = ‖deriv F z‖ / (1 + ‖F z‖ ^ 2)) ∧
      ‖F a‖ ≤ Real.pi / σ ∧ ‖deriv F a‖ ≤ 8 * (Real.pi / σ) / R := by
  obtain ⟨hf, p, q, hp, hq, hsep⟩ := hf
  have farther : ∃ p q : S, p ∉ f '' disk a R ∧ q ∉ f '' disk a R ∧
      σ ≤ sphericalDist p q ∧ σ / 2 ≤ sphericalDist (f a) p := by
    by_cases h : σ / 2 ≤ sphericalDist (f a) p
    · exact ⟨p, q, hp, hq, hsep, h⟩
    · have ht := sphericalDist_triangle p (f a) q
      rw [sphericalDist_comm p (f a)] at ht
      exact ⟨q, p, hq, hp, by simpa only [sphericalDist_comm q p] using hsep, by linarith⟩
  obtain ⟨p, q, hp, hq, hsep, hfar⟩ := farther
  obtain ⟨T, hT, hTp, hiso, hholT⟩ := rotate_omitted p
  let F := finiteCoordinate ∘ T ∘ f
  have hfin : ∀ z ∈ disk a R, T (f z) ≠ sphereInfty := by
    intro z hz he
    exact hp ⟨z, hz, hT.1 (he.trans hTp.symm)⟩
  have heq : EqOn (T ∘ f) (sphereFinite ∘ F) (disk a R) :=
    fun z hz => sphere_eq_finiteCoordinate_of_ne_infty (hfin z hz)
  have hF : UnivalentOn (disk a R) F := by
    refine ⟨⟨hf.1.1, fun z hz => ?_⟩, ?_⟩
    · exact ((D12Complex.planeSphereHolomorphicAt_iff_chart (T ∘ f) z .finite
        (hfin z hz)).1 (hholT f z (hf.1.2 z hz)).1).2.differentiableAt
    · intro z hz w hw h
      exact hf.2 hz hw (hT.1 ((heq hz).trans ((congrArg sphereFinite h).trans (heq hw).symm)))
  have ha : a ∈ disk a R := mem_ball_self hR
  have hFa : ‖F a‖ ≤ Real.pi / σ := by
    apply norm_le_of_separation hσ
    have he := heq ha
    change T (f a) = sphereFinite (F a) at he
    rwa [← hTp, ← he, hiso]
  have hqfin : T q ≠ sphereInfty := by
    intro he
    have he' := hT.1 (he.trans hTp.symm)
    have : sphericalDist p p = 0 := by simp [sphericalDist, DiskSpec.sphericalDist, chordal_self]
    rw [he', this] at hsep
    linarith
  let v := finiteCoordinate (T q)
  have hv : sphereFinite v = T q := (sphere_eq_finiteCoordinate_of_ne_infty hqfin).symm
  have hnv : ‖v‖ ≤ Real.pi / σ := by
    apply norm_le_of_separation hσ
    rw [hv, ← hTp, hiso]
    have hcomm : sphericalDist q p = sphericalDist p q := sphericalDist_comm q p
    rw [hcomm]
    linarith
  have hvout : v ∉ F '' disk a R := by
    rintro ⟨z, hz, he⟩
    exact hq ⟨z, hz, hT.1 ((heq hz).trans ((congrArg sphereFinite he).trans hv))⟩
  have hquarter : R * ‖deriv F a‖ / 4 ≤ dist v (F a) :=
    le_of_not_gt (fun h => hvout (quarter F a R hR hF h))
  have hd : ‖deriv F a‖ ≤ 8 * (Real.pi / σ) / R := by
    apply (le_div_iff₀ hR).2
    have hb := norm_sub_le v (F a)
    rw [dist_eq_norm] at hquarter
    linarith
  refine ⟨T, F, hT, hiso, hF, heq, ?_, hFa, hd⟩
  intro z hz
  exact ((hholT f z (hf.1.2 z hz)).2).symm.trans
    (sphericalDeriv_finite (T ∘ f) z (hfin z hz))

private theorem exists_concentric_subdisk {a : ℂ} {R : ℝ} (hR : 0 < R)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ disk a R) :
    ∃ s : ℝ, 0 ≤ s ∧ s < R ∧ K ⊆ closedBall a s := by
  by_cases h : K.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn h (continuous_id.dist continuous_const).continuousOn
    exact ⟨dist z a, dist_nonneg, hKU hz, fun w hw => hmax hw⟩
  · exact ⟨0, le_rfl, hR, fun z hz => (h ⟨z, hz⟩).elim⟩

private theorem twoPoint_subdisk {a : ℂ} {R s : ℝ} (hR : 0 < R)
    (hs : 0 ≤ s) (hsR : s < R) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ F : ℂ → ℂ, UnivalentOn (disk a R) F →
      ∀ z ∈ closedBall a s, ∀ w ∈ closedBall a s,
        ‖deriv F z‖ ≤ M * ‖deriv F w‖ ∧
        ‖F z - F w‖ ≤ M * ‖deriv F w‖ * dist z w := by
  obtain ⟨M, hM, hbound⟩ := koebeTwoPoint (s / R) (div_nonneg hs hR.le)
    ((div_lt_one hR).2 hsR)
  have he : s / R * R = s := div_mul_cancel₀ s hR.ne'
  refine ⟨M, hM, fun F hF z hz w hw => ?_⟩
  rw [← he] at hz hw
  exact ⟨(hbound F a R hR hF z hz w hw).2.1,
    by simpa only [dist_eq_norm] using (hbound F a R hR hF z hz w hw).2.2.2⟩

private theorem chart_bounds {a : ℂ} {R s σ M : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    (hσ : 0 < σ) (hM : 1 ≤ M)
    (hbound : ∀ F : ℂ → ℂ, UnivalentOn (disk a R) F →
      ∀ z ∈ closedBall a s, ∀ w ∈ closedBall a s,
        ‖deriv F z‖ ≤ M * ‖deriv F w‖ ∧
        ‖F z - F w‖ ≤ M * ‖deriv F w‖ * dist z w) :
    ∃ B L : ℝ, 0 < B ∧ 0 < L ∧
      ∀ F : ℂ → ℂ, UnivalentOn (disk a R) F →
        ‖F a‖ ≤ Real.pi / σ → ‖deriv F a‖ ≤ 8 * (Real.pi / σ) / R →
        (∀ z ∈ closedBall a s, ‖deriv F z‖ ≤ B ∧ ‖F z‖ ≤ L) ∧
        (∀ z ∈ closedBall a s, ∀ w ∈ closedBall a s, ‖F z - F w‖ ≤ M * B * dist z w) := by
  let B := M * (8 * (Real.pi / σ) / R)
  have hB : 0 < B := by dsimp [B]; positivity
  let L := B * s + Real.pi / σ
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨B, L, hB, hL, fun F hF hFa hd => ?_⟩
  have ha : a ∈ closedBall a s := mem_closedBall_self hs
  have h₁ : ∀ z ∈ closedBall a s, ‖deriv F z‖ ≤ B ∧ ‖F z‖ ≤ L := by
    intro z hz
    have hp := hbound F hF z hz a ha
    refine ⟨hp.1.trans (mul_le_mul_of_nonneg_left hd (by positivity)), ?_⟩
    calc
      ‖F z‖ ≤ ‖F z - F a‖ + ‖F a‖ := norm_le_norm_sub_add _ _
      _ ≤ B * dist z a + Real.pi / σ := add_le_add
        (hp.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) dist_nonneg)) hFa
      _ ≤ L := add_le_add (mul_le_mul_of_nonneg_left hz hB.le) le_rfl
  exact ⟨h₁, fun z hz w hw => (hbound F hF z hz w hw).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁ w hw).1 (by positivity)) dist_nonneg)⟩

theorem sphericalDistortionNormal : sphericalDistortionNormal_type := by
  intro a R σ hR hσ
  apply (normalOn_iff_locallyBoundedSphericalDerivatives
    (M := GermSpec.Model.plane) isOpen_ball (fun _ hf => hf.1.1)).2
  intro K hK hKU
  obtain ⟨s, hs, hsR, hKs⟩ := exists_concentric_subdisk hR hK hKU
  obtain ⟨M, hM, hbound⟩ := twoPoint_subdisk hR hs hsR
  obtain ⟨B, L, hB, hL, hb⟩ := chart_bounds hR hs hσ hM hbound
  refine ⟨B, fun f hf z hz => ?_⟩
  obtain ⟨T, F, hT, hdist, hF, heq, hder, ha, hd⟩ := normalized_chart hR hσ hf
  change planeSphericalDeriv f z ≤ B
  rw [hder z (hKU hz)]
  exact (div_le_self (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans ((hb F hF ha hd).1 z (hKs hz)).1

private theorem close_derivative_ratio {F : ℂ → ℂ} {w z : ℂ} {η H : ℝ}
    (hq : ‖deriv F z / deriv F w - 1‖ ≤ H * (‖z - w‖ / η)) :
    |‖deriv F z‖ / ‖deriv F w‖ - 1| ≤ (H / η) * dist z w := by
  calc
    _ = |‖deriv F z / deriv F w‖ - ‖(1 : ℂ)‖| := by rw [norm_div, norm_one]
    _ ≤ _ := abs_norm_sub_norm_le _ _
    _ ≤ H * (‖z - w‖ / η) := hq
    _ = _ := by rw [dist_eq_norm]; ring

private theorem close_weight_ratio {v u : ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hu : ‖u‖ ≤ L) (hv : ‖v‖ ≤ L) :
    |(1 + ‖v‖ ^ 2) / (1 + ‖u‖ ^ 2) - 1| ≤ 2 * L * ‖u - v‖ := by
  have hpos : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have he : (1 + ‖v‖ ^ 2) / (1 + ‖u‖ ^ 2) - 1 =
      ((‖v‖ - ‖u‖) * (‖v‖ + ‖u‖)) / (1 + ‖u‖ ^ 2) := by
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg v) (norm_nonneg u)),
    abs_of_pos hpos]
  apply (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _))).trans
  rw [← abs_sub_comm ‖u‖ ‖v‖, mul_comm]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le u v) (abs_nonneg _) (by positivity)

private theorem multiply_ratios {A D m e₁ e₂ : ℝ} (hA : 0 ≤ A) (hAm : A ≤ m)
    (h₁ : |A - 1| ≤ e₁) (h₂ : |D - 1| ≤ e₂) :
    |A * D - 1| ≤ m * e₂ + e₁ := by
  rw [show A * D - 1 = A * (D - 1) + (A - 1) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul, abs_of_nonneg hA]; exact mul_le_mul hAm h₂ (abs_nonneg _) (hA.trans hAm)) h₁)

theorem sphericalDistortionDerivatives : sphericalDistortionDerivatives_type := by
  intro a b R ρ σ hR hρ hσ hK
  obtain ⟨s, hs, hsR, hKs⟩ := exists_concentric_subdisk hR (isCompact_closedBall b ρ) hK
  obtain ⟨M, hM, hbound⟩ := twoPoint_subdisk hR hs hsR
  obtain ⟨B, L, hB, hL, hb⟩ := chart_bounds hR hs hσ hM hbound
  have ratio {F : ℂ → ℂ} (hF : UnivalentOn (disk a R) F) {z w : ℂ}
      (hz : z ∈ closedBall a s) (hw : w ∈ closedBall a s) :
      ‖deriv F z‖ / ‖deriv F w‖ ≤ M :=
    (div_le_iff₀ (norm_pos_iff.mpr (univalent_deriv_ne hR hF
      (closedBall_subset_ball hsR hw)))).2 (hbound F hF z hz w hw).1
  refine ⟨⟨B, M * (1 + L ^ 2), hB, ?_, ?_⟩, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le hM (le_add_of_nonneg_right (sq_nonneg _))
  · intro f hf z hz
    obtain ⟨T, F, hT, hiso, hF, he, hder, ha, hd⟩ := normalized_chart hR hσ hf
    change 0 < planeSphericalDeriv f z ∧ planeSphericalDeriv f z ≤ B ∧
      ∀ w ∈ closedBall b ρ, planeSphericalDeriv f z / planeSphericalDeriv f w ≤ M * (1 + L ^ 2)
    rw [hder z (hK hz)]
    refine ⟨div_pos (norm_pos_iff.mpr (univalent_deriv_ne hR hF (hK hz))) (by positivity),
      (div_le_self (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans ((hb F hF ha hd).1 z (hKs hz)).1, ?_⟩
    intro w hw
    rw [hder w (hK hw), div_div_div_comm, div_eq_mul_inv (_ / _) (_ / _), inv_div]
    apply mul_le_mul (ratio hF (hKs hz) (hKs hw)) _ (by positivity) (by linarith)
    have hn := ((hb F hF ha hd).1 w (hKs hw)).2
    exact (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg ‖F z‖))).trans
      (add_le_add_right ((sq_le_sq₀ (norm_nonneg _) hL.le).2 hn) 1)
  · intro ε hε
    obtain ⟨H, hH, hhalf⟩ := koebeHalfDiskQuotients
    let η := R - s
    have hη : 0 < η := sub_pos.mpr hsR
    let P := M * (2 * L * (M * B)) + H / η
    have hP : 0 < P := by positivity
    refine ⟨min (η / 2) (ε / P), lt_min (half_pos hη) (div_pos hε hP), ?_⟩
    intro f hf z hz w hw hzw
    obtain ⟨T, F, hT, hiso, hF, he, hder, ha, hd⟩ := normalized_chart hR hσ hf
    have hsub : disk w η ⊆ disk a R := by
      intro v hv
      have hwa : dist w a ≤ s := hKs hw
      have hva := dist_triangle v w a
      change dist v w < η at hv
      change dist v a < R
      dsimp [η] at hv
      linarith
    have hsmall : UnivalentOn (disk w η) F :=
      ⟨⟨isOpen_ball, fun v hv => hF.1.2 v (hsub hv)⟩, hF.2.mono hsub⟩
    have hzd : z ∈ closedBall w (η / 2) :=
      (lt_min_iff.mp hzw).1.le
    have hwd : w ∈ closedBall w (η / 2) := mem_closedBall_self (half_pos hη).le
    have h₁ := close_derivative_ratio (hhalf F w η hη hsmall z hzd w hwd).1
    have h₂ := (close_weight_ratio hL.le ((hb F hF ha hd).1 z (hKs hz)).2
      ((hb F hF ha hd).1 w (hKs hw)).2).trans
      (mul_le_mul_of_nonneg_left ((hb F hF ha hd).2 z (hKs hz) w (hKs hw)) (by positivity))
    change |planeSphericalDeriv f z / planeSphericalDeriv f w - 1| < ε
    rw [hder z (hK hz), hder w (hK hw), div_div_div_comm, div_eq_mul_inv (_ / _) (_ / _), inv_div]
    refine (multiply_ratios (by positivity) (ratio hF (hKs hz) (hKs hw)) h₁ h₂).trans_lt ?_
    calc
      _ = dist z w * P := by dsimp [P]; ring
      _ < ε := (lt_div_iff₀ hP).mp (lt_min_iff.mp hzw).2

private theorem sphericalDist_finite_le (u v : ℂ) :
    sphericalDist (sphereFinite u) (sphereFinite v) ≤ (Real.pi / 2) * ‖u - v‖ := by
  have h := (sphericalChordalBounds (sphereFinite u) (sphereFinite v)).2.1
  change (2 / Real.pi) * sphericalDist (sphereFinite u) (sphereFinite v) ≤ _ at h
  have hu : 1 ≤ Real.sqrt (1 + ‖u‖ ^ 2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖u‖ ^ 2 from le_add_of_nonneg_right (sq_nonneg _))
  have hv : 1 ≤ Real.sqrt (1 + ‖v‖ ^ 2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖v‖ ^ 2 from le_add_of_nonneg_right (sq_nonneg _))
  rw [chordal_finite] at h
  have hh := h.trans (div_le_self (norm_nonneg _)
    (one_le_mul_of_one_le_of_one_le hu hv))
  have h' := (div_le_iff₀ Real.pi_pos).1
    (show 2 * sphericalDist (sphereFinite u) (sphereFinite v) / Real.pi ≤ ‖u - v‖ by
      simpa only [div_mul_eq_mul_div] using hh)
  linarith

private theorem chordal_triangle_local (x y z : S) :
    chordal x z ≤ chordal x y + chordal y z := by
  simp only [chordal_half_chord]
  linarith [dist_triangle (stereographic x) (stereographic y) (stereographic z)]

/-- A small spherical ball about a bounded coordinate stays finite. The two
chordal weights then convert its radius to a Euclidean quarter radius. -/
private theorem finite_quarter_of_spherical {u : ℂ} {y : S} {L t : ℝ}
    (hL : 0 < L) (hu : ‖u‖ ≤ L)
    (hy : sphericalDist (sphereFinite u) y < 1 / (2 * (1 + L)))
    (hyt : sphericalDist (sphereFinite u) y < t / (8 * (1 + L) ^ 2)) :
    ∃ v : ℂ, sphereFinite v = y ∧ v ∈ disk u (t / 4) := by
  have hx : Real.sqrt (1 + ‖u‖ ^ 2) ≤ 1 + L := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith [norm_nonneg u]⟩
  have hcut : 0 < 1 / (2 * (1 + L)) := by positivity
  have hlo : 1 / (1 + L) ≤ chordal (sphereFinite u) sphereInfty := by
    rw [(chordal_infty.2 u).1]
    exact one_div_le_one_div_of_le (by positivity) hx
  have hnear := (sphericalChordalBounds (sphereFinite u) y).2.2.trans_lt hy
  have htri := chordal_triangle_local (sphereFinite u) y sphereInfty
  have hfar : 1 / (2 * (1 + L)) < chordal y sphereInfty := by
    have he : 1 / (1 + L) = 2 * (1 / (2 * (1 + L))) := by
      field_simp
    linarith
  rcases sphere_eq_infty_or_finite y with rfl | ⟨v, rfl⟩
  · rw [chordal_self] at hfar
    linarith
  rw [(chordal_infty.2 v).1] at hfar
  have hv : Real.sqrt (1 + ‖v‖ ^ 2) < 2 * (1 + L) :=
    (one_div_lt_one_div (show 0 < 2 * (1 + L) by positivity) (by positivity)).1 hfar
  refine ⟨v, rfl, ?_⟩
  have hch := (sphericalChordalBounds (sphereFinite u) (sphereFinite v)).2.2
  rw [chordal_finite] at hch
  have h₁ := (div_lt_iff₀ (show 0 < Real.sqrt (1 + ‖u‖ ^ 2) *
      Real.sqrt (1 + ‖v‖ ^ 2) by positivity)).1 (hch.trans_lt hyt)
  have ht : 0 ≤ t / (8 * (1 + L) ^ 2) :=
    (chordal_nonneg (sphereFinite u) (sphereFinite v)).trans (by
      rw [chordal_finite]
      exact (hch.trans_lt hyt).le)
  have h₂ : Real.sqrt (1 + ‖u‖ ^ 2) * Real.sqrt (1 + ‖v‖ ^ 2) ≤ 2 * (1 + L) ^ 2 := by
    calc
      _ ≤ (1 + L) * (2 * (1 + L)) := mul_le_mul hx hv.le (by positivity) (by positivity)
      _ = _ := by ring
  change dist v u < t / 4
  rw [dist_comm, dist_eq_norm]
  refine h₁.trans_le ((mul_le_mul_of_nonneg_left h₂ ht).trans_eq ?_)
  field_simp
  ring

theorem sphericalDistortionDisks : sphericalDistortionDisks_type := by
  intro a b R ρ σ hR hρ hσ hK
  obtain ⟨s, hs, hsR, hKs⟩ := exists_concentric_subdisk hR (isCompact_closedBall b ρ) hK
  let S₀ := (s + R) / 2
  let η := S₀ - s
  have hS₀ : 0 ≤ S₀ := by dsimp [S₀]; positivity
  have hS₀R : S₀ < R := by dsimp [S₀]; linarith
  have hη : 0 < η := by dsimp [η, S₀]; linarith
  obtain ⟨M, hM, hbound⟩ := twoPoint_subdisk hR hS₀ hS₀R
  obtain ⟨B, L, hB, hL, hb⟩ := chart_bounds hR hS₀ hσ hM hbound
  let c := 1 / (8 * (1 + L) ^ 2)
  let C := Real.pi / 2 * M * (1 + L ^ 2)
  let d₀ := 1 / (2 * (1 + L))
  have hc : 0 < c := by positivity
  have hC : 0 < C := by positivity
  have hd₀ : 0 < d₀ := by positivity
  refine ⟨c, C, min η (d₀ / (c * B)), hc, hC,
    lt_min hη (div_pos hd₀ (mul_pos hc hB)), ?_⟩
  intro f hf z hz r hr hr₀
  obtain ⟨T, F, hT, hiso, hF, he, hder, ha, hd⟩ := normalized_chart hR hσ hf
  have hzs : z ∈ closedBall a S₀ := (hKs hz).trans (show s ≤ S₀ by dsimp [S₀]; linarith)
  have hball : disk z r ⊆ closedBall a S₀ := by
    intro w hw
    have hwz : dist w z < r := hw
    have hza : dist z a ≤ s := hKs hz
    have ht := dist_triangle w z a
    have hrη := (lt_min_iff.mp hr₀).1
    change dist w a ≤ S₀
    dsimp [η] at hrη
    linarith
  have hsub : disk z r ⊆ disk a R := hball.trans (closedBall_subset_ball hS₀R)
  have hsmall : UnivalentOn (disk z r) F :=
    ⟨⟨isOpen_ball, fun w hw => hF.1.2 w (hsub hw)⟩, hF.2.mono hsub⟩
  have hzU : z ∈ disk a R := hK hz
  have hzT : T (f z) = sphereFinite (F z) := he hzU
  have hBz := ((hb F hF ha hd).1 z hzs).1
  have hLz := ((hb F hF ha hd).1 z hzs).2
  have hW : 1 + ‖F z‖ ^ 2 ≤ 1 + L ^ 2 := by nlinarith [norm_nonneg (F z)]
  have hdpos : 0 < ‖deriv F z‖ := norm_pos_iff.mpr (univalent_deriv_ne hR hF hzU)
  have hsd : planeSphericalDeriv f z ≤ ‖deriv F z‖ := by
    rw [hder z hzU]
    exact div_le_self hdpos.le (le_add_of_nonneg_right (sq_nonneg _))
  have hscale : ‖deriv F z‖ ≤ (1 + L ^ 2) * planeSphericalDeriv f z := by
    rw [hder z hzU]
    have hpos : 0 < 1 + ‖F z‖ ^ 2 := by positivity
    rw [mul_div_assoc' _ _ _, le_div_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left hW hdpos.le |>.trans_eq (mul_comm _ _)
  constructor
  · intro y hy
    have hy' : sphericalDist (sphereFinite (F z)) (T y) < c * r * planeSphericalDeriv f z := by
      rw [← hzT, hiso]
      exact hy
    have hrB := (lt_div_iff₀ (mul_pos hc hB)).1 (lt_min_iff.mp hr₀).2
    have hcut : sphericalDist (sphereFinite (F z)) (T y) < d₀ := hy'.trans
      ((mul_le_mul_of_nonneg_left (hsd.trans hBz) (mul_nonneg hc.le hr.le)).trans_lt
        (by convert hrB using 1; ring))
    have hyt : sphericalDist (sphereFinite (F z)) (T y) <
        (r * ‖deriv F z‖) / (8 * (1 + L) ^ 2) := by
      refine hy'.trans_le ((mul_le_mul_of_nonneg_left hsd (mul_nonneg hc.le hr.le)).trans_eq ?_)
      dsimp [c]
      ring
    obtain ⟨v, hv, hvr⟩ := finite_quarter_of_spherical hL hLz hcut hyt
    obtain ⟨w, hw, hwv⟩ := quarter F z r hr hsmall hvr
    refine ⟨w, hw, hT.1 ?_⟩
    have hwT : T (f w) = sphereFinite (F w) := he (hsub hw)
    rw [hwT, hwv, hv]
  · rintro y ⟨w, hw, rfl⟩
    have hwT : T (f w) = sphereFinite (F w) := he (hsub hw)
    change sphericalDist (f z) (f w) < C * r * planeSphericalDeriv f z
    have hcomm : sphericalDist (sphereFinite (F z)) (sphereFinite (F w)) =
        sphericalDist (sphereFinite (F w)) (sphereFinite (F z)) := sphericalDist_comm _ _
    rw [← hiso (f z) (f w), hzT, hwT, hcomm]
    have hwr : dist w z < r := hw
    calc
      _ ≤ (Real.pi / 2) * ‖F w - F z‖ := sphericalDist_finite_le _ _
      _ ≤ (Real.pi / 2) * (M * ‖deriv F z‖ * dist w z) :=
        mul_le_mul_of_nonneg_left (hbound F hF w (hball hw) z hzs).2 (by positivity)
      _ < (Real.pi / 2) * (M * ‖deriv F z‖ * r) := by gcongr
      _ ≤ (Real.pi / 2) * (M * ((1 + L ^ 2) * planeSphericalDeriv f z) * r) := by gcongr
      _ = _ := by dsimp [C]; ring

end YeChenII
