import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PoleDistanceSum
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0501
import MathGenome.Internal.RiemannianGeometry01.Geo0701.DeletePoles
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakGradient
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakStrictMinimum

set_option autoImplicit false

noncomputable section

namespace Geo0701.PoleDistanceSum

open Set TopologicalSpace MeasureTheory
open SmoothManifolds.AtlasData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
open P202.CompletenessData P202.CompleteExponentialData P202.ScalarData
open P202.Geometry.CompleteExponentialMinimizers
open Geo0701.WeakLaplacianSpec
open Specs.Geo0701.C0501
open scoped ENNReal

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem distance_difference_le (g : RiemannianMetric S) (p x y : M) :
    |lengthDistance g p x - lengthDistance g p y| ≤ lengthDistance g x y := by
  have h₁ := lengthDistance_triangle g p y x
  have h₂ := lengthDistance_triangle g p x y
  rw [lengthDistance_comm g y x] at h₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem distance_locallyLipschitz (g : RiemannianMetric S) (U : Opens M) (p : M) :
    locallyLipschitz g U (lengthDistance g p) := by
  intro x hx
  refine ⟨U, hx, le_rfl, 1, fun y _ z _ => ?_⟩
  simpa using distance_difference_le g p y z

private theorem sum_sub_const_locallyLipschitz (g : RiemannianMetric S)
    (U : Opens M) (p q : M) (b : ℝ) :
    locallyLipschitz g U (fun x => lengthDistance g p x + lengthDistance g q x - b) := by
  intro x hx
  refine ⟨U, hx, le_rfl, 2, fun y _ z _ => ?_⟩
  have h := abs_add_le (lengthDistance g p y - lengthDistance g p z)
    (lengthDistance g q y - lengthDistance g q z)
  have h₁ := distance_difference_le g p y z
  have h₂ := distance_difference_le g q y z
  have he : lengthDistance g p y + lengthDistance g q y - b -
      (lengthDistance g p z + lengthDistance g q z - b) =
      (lengthDistance g p y - lengthDistance g p z) +
      (lengthDistance g q y - lengthDistance g q z) := by ring
  rw [he, NNReal.coe_ofNat]
  linarith

/-- A minimizing curve splits the distance at a crossing of any intermediate radius. -/
private theorem exists_distance_split (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hc : LengthMetricComplete g) (p q : M) {r : ℝ}
    (hr : 0 ≤ r) (hrd : r ≤ lengthDistance g p q) :
    ∃ y, lengthDistance g p y = r ∧
      lengthDistance g p y + lengthDistance g q y = lengthDistance g p q := by
  obtain ⟨F, _, hF⟩ := (Geo0701.C0301.hopfRinow S g C hC).2.2.1 hc
  obtain ⟨v, γ, h0, h1, _, _, _, _, _, hL, _, _⟩ := hF p q
  have hcont : ContinuousOn (fun t => lengthDistance g p (γ t)) (Icc 0 1) :=
    (lengthDistance_continuous g).comp_continuousOn
      (continuousOn_const.prodMk γ.continuousOn)
  have hrange : r ∈ Icc (lengthDistance g p (γ 0)) (lengthDistance g p (γ 1)) := by
    rw [h0, h1, lengthDistance_self]
    exact ⟨hr, hrd⟩
  obtain ⟨t, ht, htval⟩ := intermediate_value_Icc γ.ordered hcont hrange
  let left := P202.Geometry.PiecewiseCurves.restrict γ 0 t le_rfl ht.1 ht.2
  let right := P202.Geometry.PiecewiseCurves.restrict γ t 1 ht.1 ht.2 le_rfl
  have hleft := lengthDistance_le_length g left
  have hright := lengthDistance_le_length g right
  change lengthDistance g (γ 0) (γ t) ≤ ∫ u in (0 : ℝ)..t, speed g γ u at hleft
  change lengthDistance g (γ t) (γ 1) ≤ ∫ u in t..(1 : ℝ), speed g γ u at hright
  rw [h0] at hleft
  rw [h1, lengthDistance_comm g (γ t) q] at hright
  have hi := P202.Geometry.PiecewiseCurves.speed_integrable g γ
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le γ.ordered]
      exact Icc_subset_Icc_right ht.2))
    (hi.mono_set (by
      rw [uIcc_of_le ht.2, uIcc_of_le γ.ordered]
      exact Icc_subset_Icc_left ht.1))
  change (∫ u in (0 : ℝ)..(1 : ℝ), speed g γ u) = lengthDistance g p q at hL
  refine ⟨γ t, htval, le_antisymm (by linarith) ?_⟩
  simpa only [lengthDistance_comm g (γ t) q] using lengthDistance_triangle g p (γ t) q

private theorem weakLaplacian_sum_sub_const (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C) (hn : 1 ≤ n)
    (U : Opens M) (f₁ f₂ h₁ h₂ : M → ℝ) (b : ℝ)
    (hf₁ : locallyLipschitz g U f₁) (hf₂ : locallyLipschitz g U f₂)
    (hf : locallyLipschitz g U (fun x => f₁ x + f₂ x - b))
    (hw₁ : weakLaplacianLE g U f₁ h₁) (hw₂ : weakLaplacianLE g U f₂ h₂)
    (hle : ∀ x ∈ U, h₁ x + h₂ x ≤ 0) :
    weakLaplacianLE g U (fun x => f₁ x + f₂ x - b) 0 := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := P202.CutNullData.volume g
  have hb : locallyLipschitz g U (fun _ => b) := by
    intro x hx
    exact ⟨U, hx, le_rfl, 0, fun _ _ _ _ => by simp⟩
  have htest₁ := ((WeakGradient.le_iff_test_laplacian g C U f₁ h₁ hC hn hf₁).mp hw₁).2
  have htest₂ := ((WeakGradient.le_iff_test_laplacian g C U f₂ h₂ hC hn hf₂).mp hw₂).2
  have htestb := ((WeakGradient.eq_iff_test_laplacian g C U (fun _ => b) 0 hC hn hb).mp
    (WeakGradient.constants g U b).2).2
  apply (WeakGradient.le_iff_test_laplacian g C U _ 0 hC hn hf).mpr
  refine ⟨locallyIntegrableOn_zero, ?_⟩
  intro φ hφ hφ₀
  obtain ⟨hf₁φ, hh₁φ, hineq₁⟩ := htest₁ φ hφ hφ₀
  obtain ⟨hf₂φ, hh₂φ, hineq₂⟩ := htest₂ φ hφ hφ₀
  obtain ⟨hbφ, _, heqb⟩ := htestb φ hφ
  let A := fun x => f₁ x * laplacian g C φ x
  let B := fun x => f₂ x * laplacian g C φ x
  let D := fun x => b * laplacian g C φ x
  have hmul : (fun x => (f₁ x + f₂ x - b) * laplacian g C φ x) = A + B - D := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, A, B, D]
    ring
  refine ⟨hmul ▸ (show IntegrableOn (A + B - D) U μ from (hf₁φ.add hf₂φ).sub hbφ), ?_, ?_⟩
  · simp
  · simp only [Pi.zero_apply, zero_mul, integral_zero] at heqb ⊢
    rw [hmul]
    change (∫ x in (U : Set M), (A + B) x - D x ∂μ) ≤ 0
    rw [integral_sub (hf₁φ.add hf₂φ) hbφ]
    change (∫ x in (U : Set M), A x + B x ∂μ) - _ ≤ 0
    rw [integral_add hf₁φ hf₂φ, heqb, sub_zero]
    have hsum : (∫ x in (U : Set M), h₁ x * φ.val x ∂μ) +
        (∫ x in (U : Set M), h₂ x * φ.val x ∂μ) ≤ 0 := by
      rw [← integral_add hh₁φ hh₂φ]
      apply setIntegral_nonpos U.isOpen.measurableSet
      intro x hx
      rw [← add_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (hle x hx) (hφ₀ x hx)
    exact (add_le_add hineq₁ hineq₂).trans hsum

theorem distanceSum : Specs.Geo0701.PoleDistanceSum.distanceSumType.{u} := by
  intro n M _ _ S g hn hc C hC R hR k hk hRic p q hpq
  let b := (Specs.Geo0701.ModelFunctions.bValue k).toReal
  have hreal : Specs.Geo0701.ModelFunctions.bValue k =
      ENNReal.ofReal (Real.pi / Real.sqrt k) := by
    simp [Specs.Geo0701.ModelFunctions.bValue, P202.PolarIntegrationData.rho, hk]
  have hbval : b = Real.pi / Real.sqrt k := by
    dsimp only [b]
    rw [hreal, ENNReal.toReal_ofReal (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg k))]
  have hb : 0 < b := hbval ▸ div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  change lengthDistance g p q = b at hpq
  have hpne : p ≠ q := by
    intro he
    rw [he, lengthDistance_self] at hpq
    linarith
  let U := comparisonBall g p k ⊓ comparisonBall g q k
  let f := fun x => lengthDistance g p x + lengthDistance g q x - b
  have hU (x : M) : x ∈ U ↔ lengthDistance g p x < b ∧ lengthDistance g q x < b := by
    change ENNReal.ofReal (lengthDistance g p x) < Specs.Geo0701.ModelFunctions.bValue k ∧
      ENNReal.ofReal (lengthDistance g q x) < Specs.Geo0701.ModelFunctions.bValue k ↔ _
    rw [hreal, ← hbval]
    simp only [ENNReal.ofReal_lt_ofReal_iff hb]
  have hf₀ (x : M) : 0 ≤ f x := by
    have ht := lengthDistance_triangle g p x q
    rw [hpq, lengthDistance_comm g x q] at ht
    exact sub_nonneg.mpr ht
  have hpos (a x : M) (hax : x ≠ a) : 0 < lengthDistance g a x :=
    lt_of_le_of_ne (lengthDistance_nonneg g a x)
      (fun he => hax ((lengthDistance_eq_zero_iff g a x).mp he.symm).symm)
  let ct := Specs.Geo0701.ModelFunctions.comparisonCotangentValue k
  let m : ℝ := (n - 1 : ℕ)
  let h₁ := fun x => m * ct (lengthDistance g p x)
  let h₂ := fun x => m * ct (lengthDistance g q x)
  have hbound (x : M) (hx : x ∈ U) : h₁ x + h₂ x ≤ 0 := by
    obtain ⟨hxp, hxq⟩ := (hU x).mp hx
    have hp₀ : 0 < lengthDistance g p x := hpos p x (by
      intro he
      rw [he, lengthDistance_comm g q p, hpq] at hxq
      exact (lt_irrefl _) hxq)
    have hq₀ : 0 < lengthDistance g q x := hpos q x (by
      intro he
      rw [he, hpq] at hxp
      exact (lt_irrefl _) hxp)
    have hpI : lengthDistance g p x ∈ P202.PolarComparisonData.comparisonInterval k :=
      ⟨hp₀, fun _ => hbval ▸ hxp⟩
    have hqI : lengthDistance g q x ∈ P202.PolarComparisonData.comparisonInterval k :=
      ⟨hq₀, fun _ => hbval ▸ hxq⟩
    have hreflI : b - lengthDistance g p x ∈ P202.PolarComparisonData.comparisonInterval k :=
      ⟨sub_pos.mpr hxp, fun _ => hbval ▸ sub_lt_self b hp₀⟩
    have hrq : b - lengthDistance g p x ≤ lengthDistance g q x := by
      have hh := hf₀ x
      dsimp only [f] at hh
      linarith
    have hct : ct (lengthDistance g q x) ≤ ct (b - lengthDistance g p x) :=
      (ModelIdentities.strictAntiOn_comparisonCotangent k).antitoneOn hreflI hqI hrq
    have he : ct (b - lengthDistance g p x) = -ct (lengthDistance g p x) :=
      ModelIdentities.comparisonCotangent_reflect hk hpI
    rw [he] at hct
    change m * ct (lengthDistance g p x) + m * ct (lengthDistance g q x) ≤ 0
    rw [← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
  have hn₁ : 1 ≤ n := by omega
  have hcomp (a : M) (ha : U ≤ comparisonBall g a k) :
      weakLaplacianLE g U (lengthDistance g a) (fun x => m * ct (lengthDistance g a x)) :=
    (WeakGradient.laplacian_restrict g (comparisonBall g a k) U _ _ hn₁
      (distance_locallyLipschitz g _ a) ha).1
      (Geo0701.C0501.distributional_comparison S g hn hc C hC R hR k hRic a).2.1
  have hf := sum_sub_const_locallyLipschitz g U p q b
  have hw : weakLaplacianLE g U f 0 :=
    weakLaplacian_sum_sub_const g C hC hn₁ U _ _ h₁ h₂ b
      (distance_locallyLipschitz g U p) (distance_locallyLipschitz g U q) hf
      (hcomp p inf_le_left) (hcomp q inf_le_right) hbound
  have hopen := (WeakStrictMinimum.zeroSet g U f hf hw fun x _ => hf₀ x).1
  let K : Set M := {p, q}ᶜ
  let : ConnectedSpace K :=
    isConnected_iff_connectedSpace.mp (isConnected_compl_pair_smoothManifold S hn hpne)
  have hmem (x : K) : (x : M) ∈ U ∧ f x = 0 ↔ f x = 0 := by
    refine ⟨And.right, fun h => ⟨(hU x).mpr ?_, h⟩⟩
    have hx : (x : M) ≠ p ∧ (x : M) ≠ q := by
      have hx : (x : M) ∉ ({p, q} : Set M) := x.property
      simpa only [mem_insert_iff, mem_singleton_iff, not_or] using hx
    have hp₀ := hpos p x hx.1
    have hq₀ := hpos q x hx.2
    dsimp only [f] at h
    exact ⟨by linarith, by linarith⟩
  let Z : Set K := {x | f x = 0}
  have hZopen : IsOpen Z := by
    convert hopen.preimage continuous_subtype_val using 1
    ext x
    exact (hmem x).symm
  have hZclosed : IsClosed Z := by
    have hfcont : Continuous f :=
      (((lengthDistance_continuous g).comp (continuous_const.prodMk continuous_id)).add
        ((lengthDistance_continuous g).comp (continuous_const.prodMk continuous_id))).sub
        continuous_const
    exact isClosed_eq (hfcont.comp continuous_subtype_val) continuous_const
  obtain ⟨z, hz, hsplit⟩ :=
    exists_distance_split g C hC hc p q (r := b / 2) (by linarith) (by rw [hpq]; linarith)
  have hzK : z ∈ K := by
    have hzp : z ≠ p := by
      intro he
      rw [he, lengthDistance_self] at hz
      linarith
    have hzq : z ≠ q := by
      intro he
      rw [he, hpq] at hz
      linarith
    simpa [K] using And.intro hzp hzq
  have hne : Z.Nonempty := ⟨⟨z, hzK⟩, sub_eq_zero.mpr (hsplit.trans hpq)⟩
  have hZ : Z = univ :=
    (isClopen_iff.mp ⟨hZclosed, hZopen⟩).resolve_left hne.ne_empty
  intro x
  by_cases hx : x ∈ K
  · have hzero : (⟨x, hx⟩ : K) ∈ Z := hZ.symm ▸ mem_univ _
    exact sub_eq_zero.mp hzero
  · have he : x = p ∨ x = q := by
      change x ∉ ({p, q}ᶜ : Set M) at hx
      simpa only [mem_compl_iff, not_not, mem_insert_iff, mem_singleton_iff] using hx
    rcases he with hx | hx
    · rw [hx, lengthDistance_self, zero_add, lengthDistance_comm g q p, hpq]
    · rw [hx, lengthDistance_self, add_zero, hpq]

end Geo0701.PoleDistanceSum
