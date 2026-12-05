import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DistributionInvolutivity
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.DistributionTests

/-! Local and global criteria for involutivity (GEO-06 C06.08). -/

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo06.DistributionInvolutivity

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.FiniteRegularityData SmoothManifolds.DistributionData
open Specs.Geo06.DistributionInvolutivity
open Filter Set
open scoped Topology

universe u v

abbrev IsIntegralImmersion : IsIntegralImmersionType.{u,v} :=
  @Specs.Geo06.DistributionInvolutivity.IsIntegralImmersion
abbrev HasIntegralImmersionThrough : HasIntegralImmersionThroughType.{u} :=
  @HasIntegralImmersionThroughValue.{u,v}

abbrev SmoothDistribution : SmoothDistributionType.{u} := @SmoothDistributionValue.{u}
abbrev IsInvolutive : IsInvolutiveType.{u} := @IsInvolutiveValue.{u}
abbrev IsLocalField : IsLocalFieldType.{u} := @IsLocalFieldValue.{u}
abbrev IsLocalSection : IsLocalSectionType.{u} := @IsLocalSectionValue.{u}
abbrev vanishingIdeal : vanishingIdealType.{u} := @vanishingIdealValue.{u}
abbrev VanishesOn : VanishesOnType.{u} := @VanishesOnValue.{u}
abbrev GlobalIdealStable : GlobalIdealStableType.{u} := @GlobalIdealStableValue.{u}
abbrev annihilator : annihilatorType.{u} := @annihilatorValue.{u}

theorem local_bracket_exists : local_bracket_existsType.{u} :=
  SmoothManifolds.DistributionTests.local_bracket_exists

theorem local_derivative_exists : local_derivative_existsType.{u} :=
  SmoothManifolds.DistributionTests.local_derivative_exists

theorem local_frame_exists : local_frame_existsType.{u} :=
  SmoothManifolds.DistributionTests.distribution_frame_exists

theorem annihilator_subbundle : annihilator_subbundleType.{u} :=
  SmoothManifolds.DistributionTests.annihilator_subbundle

theorem annihilator_separates : annihilator_separatesType.{u} :=
  SmoothManifolds.DistributionTests.annihilator_separates

theorem annihilator_test : annihilator_testType.{u} :=
  SmoothManifolds.DistributionTests.annihilator_test

theorem frame_test : frame_testType.{u} :=
  SmoothManifolds.DistributionTests.frame_test

theorem ideal_test : ideal_testType.{u} :=
  SmoothManifolds.DistributionTests.ideal_test

theorem vanishing_linear : vanishing_linearType.{u} :=
  SmoothManifolds.DistributionTests.vanishing_linear

theorem vanishing_wedge : vanishing_wedgeType.{u} :=
  SmoothManifolds.DistributionTests.vanishing_wedge

theorem extreme_ranks : extreme_ranksType.{u} :=
  SmoothManifolds.DistributionTests.extreme_ranks

theorem ideal_localization : ideal_localizationType.{u} :=
  SmoothManifolds.DistributionTests.globalIdealStable_local

private theorem atlas_of_le {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {A : Set (ModelChart n a M)} {r s : ℕ∞}
    (hA : IsContDiffAtlas r A) (hs : s ≤ r) : IsContDiffAtlas s A := by
  refine ⟨hA.1, fun e he d hd => ?_⟩
  obtain ⟨h, h'⟩ := hA.2 e he d hd
  constructor
  · intro x hx
    obtain ⟨U, hU, hxU, F, hF, heq⟩ := h x hx
    exact ⟨U, hU, hxU, F, hF.of_le (by exact_mod_cast hs), heq⟩
  · intro x hx
    obtain ⟨U, hU, hxU, F, hF, heq⟩ := h' x hx
    exact ⟨U, hU, hxU, F, hF.of_le (by exact_mod_cast hs), heq⟩

theorem smooth_image_comparison : smooth_image_comparisonType.{u} := by
  intro n k M N _ _ S a T A hA hAT f hf x F G E hE
  letI := F.group
  letI := F.module
  letI := G.group
  letI := G.module
  have hA' : IsContDiffAtlas (⊤ : ℕ∞) A :=
    ⟨hA, fun e he d hd => T.smoothStructure.property.1.2 e (hAT he) d (hAT hd)⟩
  have hB := S.smoothStructure.property.1
  obtain ⟨K, L, _, hL, heq⟩ := Geo06.ManifoldMapClasses.smooth_differential_comparison T S
    (atlas_of_le hA' le_top : IsContDiffAtlas 1 A)
    (atlas_of_le hB le_top : IsContDiffAtlas 1 S.smoothStructure.val)
    hAT Subset.rfl f hf x F G
  obtain ⟨J, _, hJ⟩ := Geo06.FiniteRegularityTangent.smoothFiberComparison_exists
    S hB.1 Subset.rfl (f x) G
  have hEL := (hJ E hE).trans (hJ L hL).symm
  subst L
  ext y
  change (∃ z, E (Specs.Geo06.FiniteRegularityTangent.coordinateDifferentialValue
      hA hB.1 f x F G z) = y) ↔
    ∃ w, Specs.Geo06.TangentDifferential.differentialValue T S f hf x w = y
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨K z, (heq z).symm.trans hz⟩
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := K.surjective w
    exact ⟨z, (heq z).trans hw⟩

theorem smooth_integral_immersion_iff : smooth_integral_immersion_iffType.{u} := by
  intro n k M N _ _ S C a T D f hf
  let A := T.smoothStructure.val
  let B := S.smoothStructure.val
  have hA : IsContDiffAtlas (⊤ : ℕ∞) A := T.smoothStructure.property.1
  have hB : IsContDiffAtlas (⊤ : ℕ∞) B := S.smoothStructure.property.1
  have himm (x : N) :=
    (Geo06.ManifoldMapClasses.smooth_tangent_invariants T S f hf x).2.1
  constructor
  · rintro ⟨_, _, _, _, hA', _, hi, hr⟩ x
    obtain ⟨F, G, hr⟩ := hr x
    letI := F.group
    letI := F.module
    letI := G.group
    letI := G.module
    obtain ⟨E, hE, heq⟩ := hr
    exact ⟨(himm x).mp (hi x),
      (smooth_image_comparison T hA'.1 Subset.rfl f hf x F G E hE).symm.trans heq⟩
  · intro h
    have hcd : ManifoldContDiff 1 A B f := by
      intro x
      refine ⟨(hf x).1, fun e he d hd hxe hxd => ?_⟩
      obtain ⟨U, hU, hxU, F, hF, heq⟩ := (hf x).2 e he d hd hxe hxd
      exact ⟨U, hU, hxU, F, hF.of_le (by simp), heq⟩
    refine ⟨T.topologicalManifold.hausdorff, T.topologicalManifold.secondCountable,
      ⊤, le_top, hA, hcd, fun x => (himm x).mpr (h x).1, ?_⟩
    intro x
    obtain ⟨F⟩ := Geo06.FiniteRegularityTangent.fiberModel_exists ⊤ le_top A hA x
    obtain ⟨G⟩ := Geo06.FiniteRegularityTangent.fiberModel_exists ⊤ le_top B hB (f x)
    letI := F.group
    letI := F.module
    letI := G.group
    letI := G.module
    obtain ⟨E, hE, _⟩ := Geo06.FiniteRegularityTangent.smoothFiberComparison_exists
      S hB.1 Subset.rfl (f x) G
    exact ⟨F, G, E, hE,
      (smooth_image_comparison T hA.1 Subset.rfl f hf x F G E hE).trans (h x).2⟩

open private euclidean_inverse from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction

section Euclidean

open ContinuousLinearMap

variable {k n : ℕ}

private theorem normalized_frame (U : Euclidean n → Euclidean k →L[ℝ] Euclidean n)
    (z : Euclidean n) (hU : ContDiffAt ℝ 1 U z) (hi : Function.Injective (U z)) :
    ∃ (P : Euclidean n →L[ℝ] Euclidean k) (L : Euclidean n → Euclidean k →L[ℝ] Euclidean n),
      ContDiffAt ℝ 1 L z ∧
      (∀ w, L z w ∈ (U z).range) ∧
      (∀ᶠ y in 𝓝 z, ∀ w ∈ (U y).range, L y (P w) = w) := by
  obtain ⟨P, hP⟩ := HasLeftInverse.of_injective_of_finiteDimensional hi
  let Q := fun y => P.comp (U y)
  have hQ : ContDiffAt ℝ 1 Q z := contDiffAt_const.clm_comp hU
  have hQz : Q z = ContinuousLinearMap.id ℝ (Euclidean k) := by
    ext1 w
    exact hP w
  have hQi : (Q z).IsInvertible := by
    rw [hQz]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  let L := fun y => (U y).comp ((Q y).inverse)
  refine ⟨P, L, hU.clm_comp (hQi.contDiffAt_map_inverse.comp z hQ), ?_, ?_⟩
  · intro w
    exact ⟨(Q z).inverse w, rfl⟩
  · filter_upwards [hQ.continuousAt.eventually hQi.eventually_nhds] with y hy
    rintro w ⟨w', rfl⟩
    exact congrArg (U y) (hy.inverse_apply_self w')

/-- The local graph of a C¹ integral immersion is C². This is the amount of
regularity needed for the bracket calculation. -/
private theorem euclidean_bracket_mem
    (F : Euclidean k → Euclidean n) (U : Euclidean n → Euclidean k →L[ℝ] Euclidean n)
    (X Y : Euclidean n → Euclidean n) (x : Euclidean k)
    (hF : ContDiffAt ℝ 1 F x) (hU : ContDiffAt ℝ 1 U (F x))
    (hX : ContDiffAt ℝ 1 X (F x)) (hY : ContDiffAt ℝ 1 Y (F x))
    (hiF : Function.Injective (fderiv ℝ F x)) (hiU : Function.Injective (U (F x)))
    (hr : ∀ᶠ y in 𝓝 x, (fderiv ℝ F y).range = (U (F y)).range ∧
      X (F y) ∈ (U (F y)).range ∧ Y (F y) ∈ (U (F y)).range) :
    VectorField.lieBracket ℝ X Y (F x) ∈ (U (F x)).range := by
  obtain ⟨P, L, hL, hLrange, hLP⟩ := normalized_frame U (F x) hU hiU
  have hLPF := hF.continuousAt.eventually hLP
  have hrx := hr.self_of_nhds
  have hbij : Function.Bijective (P.comp (fderiv ℝ F x)) := by
    have hinj : Function.Injective (P.comp (fderiv ℝ F x)) := by
      intro a b hab
      apply hiF
      have ha : fderiv ℝ F x a ∈ (U (F x)).range := hrx.1 ▸ ⟨a, rfl⟩
      have hb : fderiv ℝ F x b ∈ (U (F x)).range := hrx.1 ▸ ⟨b, rfl⟩
      rw [← hLPF.self_of_nhds _ ha, ← hLPF.self_of_nhds _ hb]
      exact congrArg (L (F x)) hab
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      rfl (f := (P.comp (fderiv ℝ F x)).toLinearMap)).mp hinj⟩
  let H := fun y => P (F y)
  have hH : ContDiffAt ℝ 1 H x := P.contDiff.contDiffAt.comp x hF
  obtain ⟨W, hW, hxW, hHW⟩ := hH.contDiffOn' le_rfl (by simp)
  have hDH : HasFDerivAt H (P.comp (fderiv ℝ F x)) x :=
    P.hasFDerivAt.comp x (hF.differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨j, hxj, hj, hj'⟩ := euclidean_inverse 1 le_rfl H W hW (by simpa using hHW) x hxW _ hDH hbij
  let u := j x
  have hu : u ∈ j.target := j.map_source hxj
  have hux : j.symm u = x := j.left_inv hxj
  let g := F ∘ j.symm
  have hgu : g u = F x := congrArg F hux
  have hjAt := hj'.contDiffAt (j.open_target.mem_nhds hu)
  have hg : ContDiffAt ℝ 1 g u :=
    (show ContDiffAt ℝ 1 F (j.symm u) by rw [hux]; exact hF).comp u hjAt
  have hnear : ∀ᶠ w in 𝓝 u,
      (fderiv ℝ F (j.symm w)).range = (U (g w)).range ∧
      X (g w) ∈ (U (g w)).range ∧ Y (g w) ∈ (U (g w)).range ∧
      (∀ v ∈ (U (g w)).range, L (g w) (P v) = v) := by
    have ht : Tendsto j.symm (𝓝 u) (𝓝 x) := by
      rw [← hux]
      exact j.symm.continuousAt hu
    filter_upwards [ht.eventually hr, ht.eventually hLPF] with w hw hw'
    exact ⟨hw.1, hw.2.1, hw.2.2, hw'⟩
  have hPg : (fun w => P (g w)) =ᶠ[𝓝 u] id := by
    filter_upwards [j.open_target.mem_nhds hu] with w hw
    exact (congrFun hj (j.symm w)).symm.trans (j.right_inv hw)
  have hderiv : ∀ᶠ w in 𝓝 u, HasFDerivAt g (L (g w)) w := by
    have hFd := (hF.eventually (by simp)).mono (fun y hy => hy.differentiableAt one_ne_zero)
    have ht : Tendsto j.symm (𝓝 u) (𝓝 x) := by
      rw [← hux]
      exact j.symm.continuousAt hu
    have hev : ∀ᶠ w in 𝓝 u, (fun z => P (g z)) =ᶠ[𝓝 w] id :=
      eventually_eventually_nhds.mpr hPg
    filter_upwards [hnear, ht.eventually hFd, hjAt.eventually (by simp), hev] with w hw hf hjw hPw
    have hdg := hf.hasFDerivAt.comp w (hjw.differentiableAt one_ne_zero).hasFDerivAt
    have hp := (P.hasFDerivAt.comp w hdg).congr_of_eventuallyEq hPw.symm
    have hPdg : P.comp (fderiv ℝ g w) = ContinuousLinearMap.id ℝ (Euclidean k) := by
      rw [hdg.fderiv]
      exact hp.unique (hasFDerivAt_id _)
    convert hdg using 1
    rw [← hdg.fderiv]
    ext1 v
    have hm : fderiv ℝ g w v ∈ (U (g w)).range := by
      rw [← hw.1, hdg.fderiv]
      exact ⟨_, rfl⟩
    have he := hw.2.2.2 _ hm
    rwa [show P (fderiv ℝ g w v) = v from congrFun (congrArg DFunLike.coe hPdg) v] at he
  have hg₂ : ContDiffAt ℝ 2 g u :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨fun w => L (g w), ⟨_, hderiv, fun _ hw => hw⟩,
        (show ContDiffAt ℝ 1 L (g u) by rw [hgu]; exact hL).comp u hg⟩
  let X' := fun w => P (X (g w))
  let Y' := fun w => P (Y (g w))
  have hXu : ContDiffAt ℝ 1 X (g u) := by rw [hgu]; exact hX
  have hYu : ContDiffAt ℝ 1 Y (g u) := by rw [hgu]; exact hY
  have hX' : DifferentiableAt ℝ X' u :=
    (P.contDiff.contDiffAt.comp u (hXu.comp u hg)).differentiableAt one_ne_zero
  have hY' : DifferentiableAt ℝ Y' u :=
    (P.contDiff.contDiffAt.comp u (hYu.comp u hg)).differentiableAt one_ne_zero
  have hrel : ∀ᶠ w in 𝓝 u, fderiv ℝ g w (X' w) = X (g w) ∧
      fderiv ℝ g w (Y' w) = Y (g w) := by
    filter_upwards [hderiv, hnear] with w hd hw
    rw [hd.fderiv]
    exact ⟨hw.2.2.2 _ hw.2.1, hw.2.2.2 _ hw.2.2.1⟩
  have hrelX : (fun w => fderiv ℝ g w (X' w)) =ᶠ[𝓝 u] X ∘ g :=
    hrel.mono fun _ hw => hw.1
  have hrelY : (fun w => fderiv ℝ g w (Y' w)) =ᶠ[𝓝 u] Y ∘ g :=
    hrel.mono fun _ hw => hw.2
  have hbr := VectorField.fderiv_apply_lieBracket_of_isSymmSndFDerivAt
    hg₂ (hg₂.isSymmSndFDerivAt (by simp)) hY' hX'
  rw [hrelX.fderiv_eq, hrelY.fderiv_eq,
    fderiv_comp u (hXu.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero),
    fderiv_comp u (hYu.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)] at hbr
  simp only [comp_apply, hrelX.eq_of_nhds, hrelY.eq_of_nhds, Function.comp_apply] at hbr
  change fderiv ℝ g u (VectorField.lieBracket ℝ X' Y' u) =
    VectorField.lieBracket ℝ X Y (g u) at hbr
  rw [← hgu, ← hbr, (hderiv.self_of_nhds).fderiv]
  simpa only [hgu] using hLrange (VectorField.lieBracket ℝ X' Y' u)

/-- Continuity of the bracket and of the transverse projection extends the
interior calculation to a point in the closure of the interior. -/
private theorem euclidean_bracket_mem_on
    (F : Euclidean k → Euclidean n) (U : Euclidean n → Euclidean k →L[ℝ] Euclidean n)
    (X Y : Euclidean n → Euclidean n) (x : Euclidean k) (s : Set (Euclidean k))
    (hx : x ∈ closure (interior s))
    (hF : ContDiffAt ℝ 1 F x) (hU : ContDiffAt ℝ 1 U (F x))
    (hX : ContDiffAt ℝ 1 X (F x)) (hY : ContDiffAt ℝ 1 Y (F x))
    (hr : ∀ᶠ y in 𝓝 x, y ∈ s → Function.Injective (fderiv ℝ F y) ∧
      Function.Injective (U (F y)) ∧ (fderiv ℝ F y).range = (U (F y)).range ∧
      X (F y) ∈ (U (F y)).range ∧ Y (F y) ∈ (U (F y)).range)
    (hiU : Function.Injective (U (F x))) :
    VectorField.lieBracket ℝ X Y (F x) ∈ (U (F x)).range := by
  obtain ⟨P, L, hL, hLrange, hLP⟩ := normalized_frame U (F x) hU hiU
  let B := VectorField.lieBracket ℝ X Y
  have hB : ContinuousAt B (F x) := (hX.lieBracket_vectorField hY (m := 0) (by simp)).continuousAt
  have ht : ∀ᶠ y in 𝓝[interior s] x, B (F y) ∈ (U (F y)).range := by
    have hev : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, z ∈ s →
        Function.Injective (fderiv ℝ F z) ∧ Function.Injective (U (F z)) ∧
        (fderiv ℝ F z).range = (U (F z)).range ∧
        X (F z) ∈ (U (F z)).range ∧ Y (F z) ∈ (U (F z)).range :=
      eventually_eventually_nhds.mpr hr
    have hF' : Tendsto F (𝓝[interior s] x) (𝓝 (F x)) :=
      hF.continuousAt.continuousWithinAt
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (hF.eventually (by simp)).filter_mono nhdsWithin_le_nhds,
      hF'.eventually (hU.eventually (by simp)), hF'.eventually (hX.eventually (by simp)),
      hF'.eventually (hY.eventually (by simp))] with y hy hys hf hu hx' hy'
    have hs' : s ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hys
    have hinj := hy.self_of_nhds (interior_subset hys)
    apply euclidean_bracket_mem F U X Y y hf hu hx' hy' hinj.1 hinj.2.1
    filter_upwards [hy, hs'] with z hz hzs
    exact (hz hzs).2.2
  let Q := fun y => L (F y) (P (B (F y))) - B (F y)
  have hQ : ContinuousAt Q x :=
    ((hL.continuousAt.comp hF.continuousAt).clm_apply
      (P.continuous.continuousAt.comp (hB.comp hF.continuousAt))).sub
      (hB.comp hF.continuousAt)
  have hzero : ∀ᶠ y in 𝓝[interior s] x, Q y ∈ ({0} : Set (Euclidean n)) := by
    filter_upwards [ht, hF.continuousAt.continuousWithinAt.eventually hLP] with y hy hy'
    exact mem_singleton_iff.mpr (sub_eq_zero.mpr (hy' _ hy))
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  have heq := sub_eq_zero.mp (mem_singleton_iff.mp
    (isClosed_singleton.mem_of_tendsto hQ.continuousWithinAt hzero))
  change B (F x) ∈ _
  rw [← heq]
  exact hLrange _

end Euclidean

section Charts

open SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.LieBracketData SmoothManifolds.VectorFieldData
open SmoothManifolds.DistributionTests
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferentialValue)

variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}

private theorem integral_chart_range {N : Type v} [TopologicalSpace N] {a : ModelKind}
    {A : Set (ModelChart k a N)} {f : N → M} (D : SmoothDistribution C k)
    (hf : IsIntegralImmersion D A f)
    (e : ModelChart k a N) (he : e ∈ A)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (x : N) (hx : x ∈ e.source) (hfx : f x ∈ d.source) :
    Function.Injective (chartDerivative e d f x) ∧
    (chartDerivative e d f x).range =
      (D.fiber (f x)).map (C.tangent.fiberCoordinates.equiv d hd (f x) hfx).toLinearMap := by
  obtain ⟨_, _, s, hs, hA, hcd, himm, hr⟩ := hf
  let B := S.smoothStructure.val
  have hA' : IsContDiffAtlas 1 A := atlas_of_le hA hs
  have hB' : IsContDiffAtlas 1 B := atlas_of_le S.smoothStructure.property.1 le_top
  have hi := (Geo06.ManifoldMapClasses.chart_invariants hA' hB' f x (hcd x)
    e d he hd hx hfx).2.1.mp (himm x)
  obtain ⟨F, G, hr⟩ := hr x
  letI := F.group
  letI := F.module
  letI := G.group
  letI := G.module
  obtain ⟨E, hE, hrange⟩ := hr
  let K := C.tangent.fiberCoordinates.equiv d hd (f x) hfx
  let J := coordinateDifferentialValue hA.1 hB'.1 f x F G
  have hJ := (Geo06.FiniteRegularityTangent.coordinateDifferential_spec hA' hB' f x
    (hcd x) F G).1 e d he hd hx hfx
  have hKE z : K (E (J z)) = chartDerivative e d f x (F.coordinates e he hx z) :=
    (hE d hd hfx K (C.tangent.fiberCoordinates.isCoordinates d hd (f x) hfx) (J z)).trans
      (hJ z)
  refine ⟨hi, ?_⟩
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨z, rfl⟩ := (F.coordinates e he hx).surjective v
    exact ⟨E (J z), hrange ▸ ⟨z, rfl⟩, hKE z⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ LinearMap.range (E.toLinearMap.comp J) := hrange.symm ▸ hv
    obtain ⟨z, hz⟩ := hv'
    change E (J z) = v at hz
    exact ⟨F.coordinates e he hx z, (hKE z).symm.trans (congrArg K hz)⟩

private theorem local_coefficients
    (W : Set M) (hW : IsOpen W) (X : Section S)
    (hX : IsLocalField C.tangent W X)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (p : M) (hp : p ∈ W) (hpd : p ∈ d.source) :
    ∃ X₀ : Euclidean n → Euclidean n, ContDiffAt ℝ 1 X₀ (d p).val ∧
      (fun q => X₀ (d q).val) =ᶠ[𝓝 p] coefficients C.tangent X d hd := by
  obtain ⟨Y, heY⟩ := localField_extension W hW X hX p hp
  obtain ⟨V, hV, hpV, X₀, hX₀, he₀⟩ :=
    SmoothManifolds.LieBrackets.smooth_field_regular Y d hd p hpd
  exact ⟨X₀, (hX₀.contDiffAt (hV.mem_nhds hpV)).of_le (by simp),
    he₀.trans (field_coefficients_germ d hd Y.val X p heY)⟩

/-- In ambient coordinates a smooth frame gives a differentiable family of
linear injections with precisely the given distribution as their ranges. -/
private theorem chart_frame (D : SmoothDistribution C k)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (p : M) (hpd : p ∈ d.source) :
    ∃ U : Euclidean n → Euclidean k →L[ℝ] Euclidean n,
      ContDiffAt ℝ 1 U (d p).val ∧
      ∀ᶠ q in 𝓝 p, ∃ hqd : q ∈ d.source,
        Function.Injective (U (d q).val) ∧
        (U (d q).val).range =
          (D.fiber q).map (C.tangent.fiberCoordinates.equiv d hd q hqd).toLinearMap := by
  obtain ⟨W, hW, hpW, ⟨b⟩⟩ := distribution_frame_exists D p
  choose H hH heH using fun i => local_coefficients W hW (frameSection b i)
    (frameSection_isLocal b i) d hd p hpW hpd
  let U (z : Euclidean n) : Euclidean k →L[ℝ] Euclidean n :=
    ∑ i : Fin k, ContinuousLinearMap.smulRightL ℝ (Euclidean k) (Euclidean n)
      (ContinuousLinearMap.proj i) (H i z)
  refine ⟨U, ContDiffAt.sum (fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ (Euclidean k) (Euclidean n)
      (ContinuousLinearMap.proj i)).contDiff.contDiffAt.comp _ (hH i)), ?_⟩
  filter_upwards [eventually_all.mpr heH, hW.mem_nhds hpW, d.open_source.mem_nhds hpd]
    with q hq hqw hqd
  let K := C.tangent.fiberCoordinates.equiv d hd q hqd
  let β := b.basis ⟨q, hqw⟩
  have hrep (v : Euclidean k) : U (d q).val v = K (β.equivFun.symm v).val := by
    rw [β.equivFun_symm_apply]
    simp only [U, sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, hq,
      SmoothManifolds.LieBrackets.coefficients_eq _ _ _ _ hqd, frameSection, dite_eq_left hqw,
      Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
    rfl
  refine ⟨hqd, ?_, ?_⟩
  · intro v w hvw
    rw [hrep, hrep] at hvw
    exact β.equivFun.symm.injective (Subtype.ext (K.injective hvw))
  · ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, (β.equivFun.symm v).property, (hrep v).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨a, ha⟩ := β.equivFun.symm.surjective ⟨v, hv⟩
      refine ⟨a, ?_⟩
      change U (d q).val a = K v
      rw [hrep, ha]

private theorem model_mem_closure_interior {n : ℕ} {a : ModelKind}
    (z : ModelSpace n a) : z.val ∈ closure (interior (modelSet n a)) := by
  have hn : (interior (modelSet n a)).Nonempty := by
    cases a with
    | euclidean => simp [modelSet]
    | halfSpace =>
      cases n with
      | zero => simp [modelSet, halfSpaceSet]
      | succ n =>
        have hsubset : {w : Euclidean (n + 1) | 0 < w (Fin.last n)} ⊆
            interior (modelSet (n+1) .halfSpace) :=
          interior_maximal (fun w hw => by
            change (0 : ℝ) ≤ w (Fin.last n)
            exact le_of_lt (show (0 : ℝ) < w (Fin.last n) from hw))
            (isOpen_lt continuous_const (continuous_apply _))
        exact ⟨fun _ => 1, hsubset (show (0 : ℝ) < 1 by norm_num)⟩
  rw [(SmoothManifolds.convex_modelSet n a).closure_interior_eq_closure_of_nonempty_interior hn]
  exact subset_closure z.property

private theorem integral_bracket_at {N : Type v} [TopologicalSpace N] {a : ModelKind}
    {A : Set (ModelChart k a N)} {f : N → M} (D : SmoothDistribution C k)
    (hf : IsIntegralImmersion D A f) (x : N)
    (W : Set M) (hW : IsOpen W) (hxW : f x ∈ W) (X Y Z : Section S)
    (hX : IsLocalField C.tangent W X) (hY : IsLocalField C.tangent W Y)
    (hZ : HasLocalBracket C.tangent W X Y Z)
    (hXD : ValuesIn D W X) (hYD : ValuesIn D W Y) :
    Z (f x) ∈ D.fiber (f x) := by
  classical
  let p := f x
  have hfData := hf
  obtain ⟨_, _, s, hs, hA, hcd, _, _⟩ := hfData
  obtain ⟨e, he, hx⟩ := hA.1 x
  obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨V, hV, hxV, F, hFV, hFe⟩ := (hcd x).2 e he d hd hx hp
  obtain ⟨X₀, hX₀, hXe⟩ := local_coefficients W hW X hX d hd p hxW hp
  obtain ⟨Y₀, hY₀, hYe⟩ := local_coefficients W hW Y hY d hd p hxW hp
  obtain ⟨U, hU, hUr⟩ := chart_frame D d hd p hp
  have hFe0 : F (e x).val = (d p).val := hFe.eq_of_nhds
  have hUr0 := hUr.self_of_nhds
  obtain ⟨_, hiU, _⟩ := hUr0
  have hr₀ : ∀ᶠ q in 𝓝 p, ∃ hqd : q ∈ d.source,
      Function.Injective (U (d q).val) ∧
      (U (d q).val).range =
        (D.fiber q).map (C.tangent.fiberCoordinates.equiv d hd q hqd).toLinearMap ∧
      X₀ (d q).val ∈ (U (d q).val).range ∧ Y₀ (d q).val ∈ (U (d q).val).range := by
    filter_upwards [hUr, hXe, hYe, hW.mem_nhds hxW] with q hq hXq hYq hqw
    obtain ⟨hqd, hinj, hr⟩ := hq
    refine ⟨hqd, hinj, hr, ?_, ?_⟩
    · rw [hXq, hr, SmoothManifolds.LieBrackets.coefficients_eq _ _ _ _ hqd]
      exact ⟨X q, hXD q hqw, rfl⟩
    · rw [hYq, hr, SmoothManifolds.LieBrackets.coefficients_eq _ _ _ _ hqd]
      exact ⟨Y q, hYD q hqw, rfl⟩
  have hV' : ∀ᶠ q in 𝓝 x, (e q).val ∈ V :=
    (continuous_subtype_val.continuousAt.comp (e.continuousAt hx)).eventually (hV.mem_nhds hxV)
  have hFe' : ∀ᶠ q in 𝓝 x,
      (fun y => F (e y).val) =ᶠ[𝓝 q] (fun y => (d (f y)).val) :=
    eventually_eventually_nhds.mpr hFe
  have hr₁ : ∀ᶠ q in 𝓝 x, q ∈ e.source ∧
      Function.Injective (fderiv ℝ F (e q).val) ∧
      Function.Injective (U (F (e q).val)) ∧
      (fderiv ℝ F (e q).val).range = (U (F (e q).val)).range ∧
      X₀ (F (e q).val) ∈ (U (F (e q).val)).range ∧
      Y₀ (F (e q).val) ∈ (U (F (e q).val)).range := by
    filter_upwards [e.open_source.mem_nhds hx, hV', hFe',
      (hcd x).1.eventually hr₀] with q hqe hqV hqF hq
    obtain ⟨hqd, hinj, hr, hXq, hYq⟩ := hq
    have hdF : HasCoordinateDerivative e (fun y => (d (f y)).val) q
        (fderiv ℝ F (e q).val) :=
      ⟨F, ((hFV.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simp)).hasFDerivAt, hqF⟩
    have hde : chartDerivative e d f q = fderiv ℝ F (e q).val :=
      SmoothManifolds.FiniteRegularity.coordinateDerivative_eq e _ q hqe _ hdF
    obtain ⟨hi, heq⟩ := integral_chart_range D hf e he d hd q hqe hqd
    rw [hde] at hi heq
    rw [hqF.eq_of_nhds]
    exact ⟨hqe, hi, hinj, heq.trans hr.symm, hXq, hYq⟩
  obtain ⟨J, hJsub, hJ, hxJ⟩ := mem_nhds_iff.mp hr₁
  let R : Set (ModelSpace k a) := e.target ∩ e.symm ⁻¹' J
  have hR : IsOpen R := e.symm.isOpen_inter_preimage hJ
  obtain ⟨O, hO, hOR⟩ := hR.image_val
  have hxR : e x ∈ R := ⟨e.map_source hx, by
    change e.symm (e x) ∈ J
    rwa [e.left_inv hx]⟩
  have hxO : (e x).val ∈ O := (hOR ▸ mem_image_of_mem Subtype.val hxR).1
  have hr₂ : ∀ᶠ y in 𝓝 (e x).val, y ∈ modelSet k a →
      Function.Injective (fderiv ℝ F y) ∧ Function.Injective (U (F y)) ∧
      (fderiv ℝ F y).range = (U (F y)).range ∧
      X₀ (F y) ∈ (U (F y)).range ∧ Y₀ (F y) ∈ (U (F y)).range := by
    filter_upwards [hO.mem_nhds hxO] with y hy hys
    obtain ⟨z, hz, rfl⟩ : y ∈ Subtype.val '' R := hOR.symm ▸ ⟨hy, hys⟩
    have hh := (hJsub hz.2).2
    simpa only [e.right_inv hz.1] using hh
  have hz := euclidean_bracket_mem_on F U X₀ Y₀ (e x).val (modelSet k a)
    (model_mem_closure_interior (e x)) (by simpa using hFV.contDiffAt (hV.mem_nhds hxV))
    (hFe0 ▸ hU) (hFe0 ▸ hX₀) (hFe0 ▸ hY₀) hr₂ (hFe0 ▸ hiU)
  rw [hFe0] at hz
  let K := C.tangent.fiberCoordinates.equiv d hd p hp
  let LX := fderiv ℝ X₀ (d p).val
  let LY := fderiv ℝ Y₀ (d p).val
  have hdX : HasCoordinateDerivative d (coefficients C.tangent X d hd) p LX :=
    ⟨X₀, (hX₀.differentiableAt one_ne_zero).hasFDerivAt, hXe⟩
  have hdY : HasCoordinateDerivative d (coefficients C.tangent Y d hd) p LY :=
    ⟨Y₀, (hY₀.differentiableAt one_ne_zero).hasFDerivAt, hYe⟩
  have hKZ : K (Z p) = VectorField.lieBracket ℝ X₀ Y₀ (d p).val := by
    funext j
    rw [← SmoothManifolds.LieBrackets.coefficients_eq _ _ _ _ hp]
    rw [hZ.2 d hd p hxW hp LX LY hdX hdY j, VectorField.lieBracket_eq]
    change _ = (LY (X₀ (d p).val) - LX (Y₀ (d p).val)) j
    have hx₀ : X₀ (d p).val = coefficients C.tangent X d hd p := hXe.eq_of_nhds
    have hy₀ : Y₀ (d p).val = coefficients C.tangent Y d hd p := hYe.eq_of_nhds
    rw [SmoothManifolds.LieBrackets.coordinate_commutator_sum LX LY, hx₀, hy₀]
  obtain ⟨_, _, hrange⟩ := hUr.self_of_nhds
  rw [hrange, ← hKZ] at hz
  obtain ⟨z, hz, heq⟩ := hz
  exact (K.injective heq) ▸ hz

theorem integral_immersions_involutive : integral_immersions_involutiveType.{u,v} := by
  intro n k M _ S C D hD W hW X Y Z hX hY hZ hXD hYD p hp
  obtain ⟨N, t, a, A, f, x, hf, rfl⟩ := hD p
  letI := t
  exact integral_bracket_at D hf x W hW hp X Y Z hX hY hZ hXD hYD

end Charts

end Geo06.DistributionInvolutivity
