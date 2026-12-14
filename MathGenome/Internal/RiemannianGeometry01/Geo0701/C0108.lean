import MathGenome.Internal.RiemannianGeometry01.Geo0701.SpaceArcLength
import MathGenome.Internal.RiemannianGeometry01.Geo0701.FrenetEquations
import MathGenome.Internal.RiemannianGeometry01.Geo0701.FrenetReconstruction
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0108
import Batteries.Tactic.OpenPrivate

open Set Matrix
open scoped ContDiff Matrix Topology

namespace Geo0701.C0108

open SpaceCurveData
open private speed_continuousOn from MathGenome.Internal.RiemannianGeometry01.Geo0701.SpaceArcLength

private theorem frame_mul {U F : Mat3}
    (hU : IsPositiveOrthonormalFrame U) (hF : IsPositiveOrthonormalFrame F) :
    IsPositiveOrthonormalFrame (U * F) := by
  refine ⟨?_, by rw [det_mul, hU.2, hF.2, mul_one]⟩
  rw [transpose_mul, ← mul_assoc, mul_assoc Fᵀ, hU.1, mul_one, hF.1]

private theorem frame_transpose {F : Mat3} (hF : IsPositiveOrthonormalFrame F) :
    IsPositiveOrthonormalFrame Fᵀ :=
  ⟨by simpa only [transpose_transpose] using mul_eq_one_comm.mp hF.1,
    (det_transpose F).trans hF.2⟩

private theorem dot_rotated {U : Mat3} (hU : IsPositiveOrthonormalFrame U) (v w : Vec3) :
    (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = v ⬝ᵥ w := by
  rw [← dotProduct_transpose_mulVec U w (U *ᵥ v), mulVec_mulVec, hU.1, one_mulVec,
    dotProduct_comm]

private theorem length_rotated {U : Mat3} (hU : IsPositiveOrthonormalFrame U) (v : Vec3) :
    euclideanLength (U *ᵥ v) = euclideanLength v :=
  congrArg Real.sqrt (dot_rotated hU v v)

private theorem derivWithin_rotated {I : Set ℝ} {v : ℝ → Vec3} {t : ℝ}
    (hI : IsDifferentiationInterval I) (hv : SmoothOn I v) (ht : t ∈ I)
    (U : Mat3) (a : Vec3) :
    derivWithin (directMotion U a ∘ v) I t = U *ᵥ derivWithin v I t := by
  have hv' := (hv.differentiableOn (by simp) t ht).hasDerivWithinAt
  exact ((U.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hv').add_const
    a).derivWithin (uniqueDiffOn hI t ht)

private theorem direct_motion_invariance : Specs.Geo0701.C0108.DirectMotionInvariance := by
  intro I γ f hI hγ hs hpos hf
  obtain ⟨U, a, hU, rfl⟩ := hf
  let δ := directMotion U a ∘ γ
  let R : Vec3 →L[ℝ] Vec3 := U.mulVecLin.toContinuousLinearMap
  have hδ : SmoothOn I δ := (R.contDiff.comp_contDiffOn hγ).add contDiffOn_const
  have rotate_deriv {v w : ℝ → Vec3} (hv : SmoothOn I v)
      (hw : EqOn w (fun t => U *ᵥ v t) I) (t : ℝ) (ht : t ∈ I) :
      derivWithin w I t = U *ᵥ derivWithin v I t := by
    have he : EqOn w (directMotion U 0 ∘ v) I := by
      intro x hx
      change w x = U *ᵥ v x + 0
      rw [add_zero, hw hx]
    exact (derivWithin_congr he (he ht)).trans (derivWithin_rotated hI hv ht U 0)
  have hT : EqOn (tangent I δ) (fun t => U *ᵥ tangent I γ t) I :=
    fun _ ht => derivWithin_rotated hI hγ ht U a
  have hTsmooth : SmoothOn I (tangent I γ) :=
    ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn hI)).mp hγ).2
  have hT' := rotate_deriv hTsmooth hT
  have hκ : EqOn (curvature I δ) (curvature I γ) I := by
    intro t ht
    change euclideanLength (derivWithin (tangent I δ) I t) = _
    exact (congrArg euclideanLength (hT' t ht)).trans (length_rotated hU _)
  have hN : EqOn (normal I δ) (fun t => U *ᵥ normal I γ t) I := by
    intro t ht
    change (curvature I δ t)⁻¹ • derivWithin (tangent I δ) I t =
      U *ᵥ ((curvature I γ t)⁻¹ • derivWithin (tangent I γ) I t)
    rw [hκ ht, hT' t ht, mulVec_smul]
  have hB : EqOn (binormal I δ) (fun t => U *ᵥ binormal I γ t) I := by
    intro t ht
    have hF := FrenetEquations.frenetFrame_positiveOrthonormal hI hγ hs hpos t ht
    have hcross := FrenetEquations.thirdColumn_eq_crossProduct (frame_mul hU hF)
    change U *ᵥ binormal I γ t =
      crossProduct (U *ᵥ tangent I γ t) (U *ᵥ normal I γ t) at hcross
    change crossProduct (tangent I δ t) (normal I δ t) = _
    rw [hT ht, hN ht, ← hcross]
  have hNsmooth := (FrenetEquations.frenetData_smooth hI hγ hpos).2.1
  refine ⟨hδ, ?_, hκ, ?_⟩
  · intro t ht
    change euclideanLength (tangent I δ t) = 1
    rw [hT ht, length_rotated hU]
    exact hs t ht
  · intro t ht
    change derivWithin (normal I δ) I t ⬝ᵥ binormal I δ t =
      derivWithin (normal I γ) I t ⬝ᵥ binormal I γ t
    rw [rotate_deriv hNsmooth hN t ht, hB ht, dot_rotated hU]

private theorem point_arc_length : Specs.Geo0701.C0108.PointArcLengthParametrization := by
  intro t g hreg
  obtain ⟨_, hJ, u, hmono, _, hmap, hleft, _, _, hsmooth, hunit, _⟩ :=
    SpaceArcLength.arcLengthParametrization g.isInterval g.smooth hreg g.mem_domain
  have hzero : arcCoordinate g.domain g.curve t t = 0 := intervalIntegral.integral_same
  refine ⟨hJ, ?_, u, hmono, hleft, hmap, ?_, hsmooth, hunit⟩
  · rw [image_singleton]
    exact congrArg (fun x : ℝ => ({x} : Set ℝ)) hzero
  · exact hzero ▸ hleft g.mem_domain

private theorem point_frenet_equations : Specs.Geo0701.C0108.PointFrenetEquations := by
  intro t g hs hpos
  let I := g.domain
  let γ := g.curve
  have hI : IsDifferentiationInterval I := g.isInterval
  have ht : t ∈ I := g.mem_domain
  have hTsmooth : SmoothOn I (tangent I γ) :=
    ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn hI)).mp g.smooth).2
  have hc : ContinuousOn (curvature I γ) I := speed_continuousOn hI hTsmooth
  have hnear : ∀ᶠ x in 𝓝[I] t, 0 < curvature I γ x :=
    (hc t ht).eventually_const_lt hpos
  obtain ⟨r, hr, hrpos⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnear)
  let S := Metric.ball t r
  let K := I ∩ S
  have htS : t ∈ S := Metric.mem_ball_self hr
  have htK : t ∈ K := ⟨ht, htS⟩
  have hconv : Convex ℝ I := convex_iff_ordConnected.mpr hI.1
  have htcl : t ∈ closure (interior I) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hI.2]
    exact subset_closure ht
  have hK : IsDifferentiationInterval K := by
    refine ⟨convex_iff_ordConnected.mp (hconv.inter (convex_ball t r)), ?_⟩
    rw [interior_inter, Metric.isOpen_ball.interior_eq, inter_comm]
    exact mem_closure_iff_nhds.mp htcl S (Metric.isOpen_ball.mem_nhds htS)
  have hsub : K ⊆ I := inter_subset_left
  have restrict_deriv {v w : ℝ → Vec3} (he : EqOn v w K) {x : ℝ} (hx : x ∈ K) :
      derivWithin v K x = derivWithin w I x :=
    (derivWithin_congr he (he hx)).trans
      (derivWithin_inter (Metric.isOpen_ball.mem_nhds hx.2))
  have hT : EqOn (tangent K γ) (tangent I γ) K :=
    fun _ hx => derivWithin_inter (Metric.isOpen_ball.mem_nhds hx.2)
  have hT' : EqOn (derivWithin (tangent K γ) K) (derivWithin (tangent I γ) I) K :=
    fun _ hx => restrict_deriv hT hx
  have hκ : EqOn (curvature K γ) (curvature I γ) K :=
    fun _ hx => congrArg euclideanLength (hT' hx)
  have hN : EqOn (normal K γ) (normal I γ) K := by
    intro x hx
    change (curvature K γ x)⁻¹ • derivWithin (tangent K γ) K x =
      (curvature I γ x)⁻¹ • derivWithin (tangent I γ) I x
    rw [hκ hx, hT' hx]
  have hB : EqOn (binormal K γ) (binormal I γ) K :=
    fun _ hx => congrArg₂ (fun v w => crossProduct v w) (hT hx) (hN hx)
  have hN' := restrict_deriv hN htK
  have hB' := restrict_deriv hB htK
  have hτ : torsion K γ t = torsion I γ t :=
    congrArg₂ dotProduct hN' (hB htK)
  have hsm : SmoothOn K γ := g.smooth.mono hsub
  have hunit : IsUnitSpeedOn K γ := by
    intro x hx
    change euclideanLength (tangent K γ x) = 1
    rw [hT hx]
    exact hs x hx.1
  have hposK : ∀ x ∈ K, 0 < curvature K γ x := by
    intro x hx
    rw [hκ hx]
    exact hrpos hx.2 hx.1
  have hframe : frenetFrame K γ t = frenetFrame I γ t := by
    change frameOfColumns (tangent K γ t) (normal K γ t) (binormal K γ t) =
      frameOfColumns (tangent I γ t) (normal I γ t) (binormal I γ t)
    rw [hT htK, hN htK, hB htK]
  have horth := FrenetEquations.frenetFrame_positiveOrthonormal hK hsm hunit hposK t htK
  have he := FrenetEquations.frenetEquationsOn hK hsm hunit hposK t htK
  change IsPositiveOrthonormalFrame (frenetFrame I γ t) ∧
    derivWithin (tangent I γ) I t = curvature I γ t • normal I γ t ∧
    derivWithin (normal I γ) I t =
      (-curvature I γ t) • tangent I γ t + torsion I γ t • binormal I γ t ∧
    derivWithin (binormal I γ) I t = (-torsion I γ t) • normal I γ t
  rw [hframe] at horth
  rw [hT' htK, hN', hB', hκ htK, hT htK, hN htK, hB htK, hτ] at he
  exact ⟨horth, he⟩

private theorem point_reconstruction : Specs.Geo0701.C0108.PointReconstruction := by
  intro t κ τ p F₀ hκ hF
  have hI : IsDifferentiationInterval (univ : Set ℝ) :=
    ⟨inferInstance, by simp⟩
  obtain ⟨γ, hsmooth, hunit, hp, hframe, hcurv, htor⟩ :=
    FrenetReconstruction.reconstruct (κ := fun _ => κ) (τ := fun _ => τ)
      hI contDiffOn_const contDiffOn_const (fun _ _ => hκ) (mem_univ t) hF
  exact ⟨⟨univ, γ, hI, mem_univ t, hsmooth⟩, hunit, hp, hframe, hcurv, htor⟩

private theorem point_uniqueness : Specs.Geo0701.C0108.PointUniqueness := by
  intro t g₁ g₂ hs₁ hs₂ hk₁ hk₂ _ _
  let F₁ := frenetFrame g₁.domain g₁.curve t
  let F₂ := frenetFrame g₂.domain g₂.curve t
  have h₁ : IsPositiveOrthonormalFrame F₁ :=
    (point_frenet_equations g₁ hs₁ hk₁).1
  have h₂ : IsPositiveOrthonormalFrame F₂ :=
    (point_frenet_equations g₂ hs₂ hk₂).1
  let U := F₂ * F₁ᵀ
  let a := g₂.curve t - U *ᵥ g₁.curve t
  refine ⟨U, a, frame_mul h₂ (frame_transpose h₁), ?_, ?_⟩
  · change (F₂ * F₁ᵀ) * F₁ = F₂
    rw [mul_assoc, h₁.1, mul_one]
  · intro x hx
    have hxt : x = t := mem_singleton_iff.mp hx
    subst x
    change g₂.curve t = U *ᵥ g₁.curve t + (g₂.curve t - U *ᵥ g₁.curve t)
    abel

private theorem parameter_interval_cases : Specs.Geo0701.C0108.ParameterIntervalCases := by
  intro I t hI ht
  rcases eq_singleton_or_nontrivial ht with he | hn
  · exact Or.inr he
  · exact Or.inl ⟨hI, (convex_iff_ordConnected.mpr hI).nontrivial_iff_nonempty_interior.mp hn⟩

theorem arc_length_and_frenet_reconstruction :
    Specs.Geo0701.C0108.ArcLengthAndFrenetReconstruction :=
  ⟨SpaceArcLength.arcCoordinateDerivative, SpaceArcLength.arcLengthParametrization,
    SpaceArcLength.arcLengthEqCoordinateSub, SpaceArcLength.arcLengthReparametrization,
    FrenetEquations.frenetData_smooth, FrenetEquations.frenetFrame_positiveOrthonormal,
    FrenetEquations.frenetEquationsOn, FrenetReconstruction.reconstruct,
    FrenetReconstruction.unique_up_to_direct_motion, direct_motion_invariance, point_arc_length,
    point_frenet_equations, point_reconstruction, point_uniqueness, parameter_interval_cases⟩

end Geo0701.C0108
