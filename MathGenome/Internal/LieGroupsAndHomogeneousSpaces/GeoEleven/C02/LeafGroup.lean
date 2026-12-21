import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.SubalgebraLeaf
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AdExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LeafGroup
import Mathlib.Topology.LocallyConstant.Basic
import Batteries.Tactic.OpenPrivate

open Set Filter Function
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
open SmoothManifolds.BundleOperationsData SmoothManifolds.DistributionData
open SmoothManifolds.FrobeniusData SmoothManifolds.GlobalLeaves
open Specs.GeoEleven.LeafGroup

namespace GeoEleven.LeafGroup

open private modelLocalInverse smoothChart from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse

set_option linter.style.haveILetI false

private theorem localInverseOn {V F N : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    {f : V → N} {U : Set V} (hU : IsOpen U) {x : V} (hx : x ∈ U)
    (hf : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ f U)
    (hbij : Bijective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ f x := by
  let b := chartAt F (f x)
  let W := U ∩ f ⁻¹' b.source
  have hfx : f x ∈ b.source := mem_chart_source F (f x)
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU b.open_source
  have hxW : x ∈ W := ⟨hx, hfx⟩
  have hg : ContDiffOn ℝ ∞ (b ∘ f) W :=
    (contMDiffOn_chart.comp (hf.mono inter_subset_left) inter_subset_right).contDiffOn
  have hb : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ b (f x) :=
    contMDiffOn_chart.contMDiffAt (b.open_source.mem_nhds hfx)
  have hD : Bijective (fderiv ℝ (b ∘ f) x) := by
    have hfd : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) (b ∘ f) x : V → F) = fderiv ℝ (b ∘ f) x := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [← hfd, mfderiv_comp x (hb.mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
    apply Bijective.comp _ hbij
    have hi := isInvertible_mfderiv_extend (I := 𝓘(ℝ, F))
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, F)) (n := 1) (f x)) hfx
    exact hi.bijective
  obtain ⟨j, hjx, hjW, hjg, hji⟩ := modelLocalInverse hW hxW hg hD
  let jSmooth : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, F) V F ∞ :=
    { toPartialEquiv := j.toPartialEquiv
      open_source := j.open_source
      open_target := j.open_target
      contMDiffOn_toFun := by
        change ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ (j : V → F) j.source
        rw [hjg]
        exact (hg.mono hjW).contMDiffOn
      contMDiffOn_invFun := hji.contMDiffOn }
  refine ⟨jSmooth.trans (smoothChart (f x)).symm, ⟨hjx, ?_⟩, ?_⟩
  · change j x ∈ b.target
    rw [hjg]
    exact b.map_source hfx
  · intro y hy
    have hyb := (hjW hy.1).2
    change f y = b.symm (j y)
    rw [hjg]
    exact (b.left_inv hyb).symm

universe u v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Exponentiation gives an identity chart on the intrinsic Frobenius leaf,
which is a Lie group with the ambient multiplication and inversion. -/
theorem existsLeafGroup : existsLeafGroupType.{u,v} := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ I h V k J expH
  letI : LieRing (GroupLieAlgebra I G) :=
    Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ (GroupLieAlgebra I G) :=
    Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨n, a, S, hS, C, D, K, A, _, hA, hK, hP, L, B, h₁, hB, hrange, hleft, hcurves⟩ :=
    SubalgebraLeaf.existsSubalgebraLeaf (E := E) (G := G) h
  let H := leafSet A k (1 : G)
  letI := leafTopology A k (1 : G)
  letI := L.charts
  letI := L.smooth
  letI := L.connected
  letI := L.genome.topologicalManifold.hausdorff
  letI := L.genome.topologicalManifold.secondCountable
  let e : H := ⟨1, h₁⟩
  let incl : H → G := Subtype.val
  have inclSmooth : ContMDiff J I ∞ incl := L.inclusion.1
  have expMem (X : V) : expH X ∈ H := by
    obtain ⟨γ, _, hγ⟩ := hcurves (show h from X)
    exact (by simpa only [one_smul, expH] using hγ 1 : (γ 1).val = expH X) ▸ (γ 1).property
  let lift (X : V) : H := ⟨expH X, expMem X⟩
  have lift_zero : lift 0 = e := Subtype.ext (Exponential.exp_zero (E := E) (G := G))
  have hExp : ContMDiff 𝓘(ℝ, V) I ∞ expH :=
    (Exponential.contMDiff_exp (E := E) (G := G)).comp V.subtypeL.contMDiff
  obtain ⟨b, hb, hbe⟩ := hA.2.1 (1 : G)
  obtain ⟨hbS, hbAdapted, _⟩ := hA.2.2 b hb
  let z := transverseCoordinates k (b (1 : G)).val
  obtain ⟨hk, c, hc, hcSource, hcCoords⟩ :=
    FrobeniusLeaves.plaqueChart L b hb z
      (plaque_subset_leaf A (1 : G) b hb z 1 h₁ ⟨hbe, rfl⟩)
  have hpre : expH ⁻¹' b.source ∈ 𝓝 (0 : V) := by
    apply hExp.continuous.continuousAt
    exact b.open_source.mem_nhds (show expH 0 ∈ b.source by
      rw [show expH 0 = (1 : G) from Exponential.exp_zero (E := E) (G := G)]
      exact hbe)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let U := Metric.ball (0 : V) r
  have hU : IsOpen U := Metric.isOpen_ball
  have zeroU : (0 : V) ∈ U := Metric.mem_ball_self hr
  -- Along each radial curve the transverse coordinate is locally constant.
  -- The norm bound keeps the whole unit-time segment in the adapted chart.
  have hslice (X : V) (hX : X ∈ U) : expH X ∈ coordinateSlice b k z := by
    obtain ⟨γ, hγSmooth, hγ⟩ := hcurves (show h from X)
    let f := incl ∘ γ
    have hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f := inclSmooth.comp hγSmooth
    have ht (t : ℝ) :
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ) I f t).toLinearMap ≤
          (D.fiber (f t)).comap (K (f t)).toLinearMap := by
      rw [mfderiv_comp t (inclSmooth.mdifferentiable (by simp) _) (hγSmooth.mdifferentiable (by simp) t)]
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, hP]
      exact (Submodule.map_mono le_top).trans_eq
        ((Submodule.map_top _).trans (L.inclusion.2 (γ t)).2)
    have hft (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ∈ b.source := by
      have hm : ‖t • X‖ < r := by
        have hX' : ‖X‖ < r := by simpa [U, Metric.mem_ball, dist_zero_right] using hX
        have ht' : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans_lt hX'
      have hb' := hball (show t • X ∈ U by simpa [U, Metric.mem_ball, dist_zero_right] using hm)
      change expH (t • X) ∈ b.source at hb'
      change (γ t).val ∈ b.source
      rw [hγ]
      exact hb'
    let T := Icc (0 : ℝ) 1
    let zt (t : T) := transverseCoordinates k (b (f t.val)).val
    have hlocal : IsLocallyConstant zt := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      obtain ⟨W, hW, htW, hWf⟩ :=
        TangentFactorization.locallyInPlaque hS D K hK f hf ht b hbS hbAdapted t.val (hft t.val t.property)
      have hWt : ∀ᶠ s : T in 𝓝 t, s.val ∈ W :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (hW.mem_nhds htW)
      exact hWt.mono fun s hs => (hWf hs).2
    letI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have heq := hlocal.apply_eq_of_preconnectedSpace
      (⟨1, by simp [T]⟩ : T) (⟨0, by simp [T]⟩ : T)
    have hf1 : f 1 = expH X := by
      change (γ 1).val = expH X
      simpa only [one_smul, expH] using hγ 1
    have hf0 : f 0 = (1 : G) := by
      change (γ 0).val = (1 : G)
      simpa only [zero_smul, Exponential.exp_zero] using hγ 0
    refine ⟨hf1 ▸ hft 1 (by simp), ?_⟩
    change transverseCoordinates k (b (f 1)).val = transverseCoordinates k (b (f 0)).val at heq
    simpa only [hf1, hf0, z] using heq
  have hcLift (X : V) (hX : X ∈ U) : lift X ∈ c.source := by
    rw [hcSource]
    exact hslice X hX
  have hlift : ContMDiffOn 𝓘(ℝ, V) J ∞ lift U := by
    obtain ⟨d, hd, rfl⟩ := (show S.smoothStructure.val = _ from hS) ▸ hbS
    let M := (longitudinalLinear hk).comp a.toContinuousLinearMap
    let g : V → Euclidean k := M ∘ (d ∘ expH)
    have heq (X : V) (hX : X ∈ U) : g X = c (lift X) :=
      (hcCoords (lift X) (hcLift X hX)).symm
    intro X hX
    have hdX : expH X ∈ d.source := hball hX
    have hg : ContMDiffAt 𝓘(ℝ, V) J ∞ g X :=
      M.contMDiffAt.comp X ((contMDiffAt_of_mem_maximalAtlas hd hdX).comp X (hExp X))
    have ht : g X ∈ c.target := heq X hX ▸ c.map_source (hcLift X hX)
    apply ((contMDiffAt_symm_of_mem_maximalAtlas hc ht).comp X hg).contMDiffWithinAt.congr_of_mem _ hX
    intro Y hY
    change lift Y = c.symm (g Y)
    rw [heq Y hY, c.left_inv (hcLift Y hY)]
  have hcomp :
      (mfderiv J I incl e).comp (mfderiv 𝓘(ℝ, V) J lift 0) = V.subtypeL := by
    have hchain := mfderiv_comp (0 : V)
      (I := 𝓘(ℝ, V)) (I' := J) (I'' := I)
      (g := incl) (f := lift)
      (inclSmooth.mdifferentiable (by simp) (lift 0))
      ((hlift.contMDiffAt (hU.mem_nhds zeroU)).mdifferentiableAt (by simp))
    rw [show incl ∘ lift = expH from rfl, lift_zero] at hchain
    rw [← hchain]
    change mfderiv 𝓘(ℝ, V) I ((fun x : E => Exponential.exp (G := G) x) ∘ V.subtypeL) 0 = _
    rw [mfderiv_comp (0 : V) ((Exponential.contMDiff_exp (E := E) (G := G)).mdifferentiable
      (by simp) _) (V.subtypeL.contMDiff (n := ∞) |>.mdifferentiable (by simp) _)]
    rw [show V.subtypeL 0 = (0 : E) from rfl, ExpLocal.mfderiv_exp_zero (E := E) (G := G)]
    have hsD : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (V.subtypeL : V → E) 0 = V.subtypeL := by
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
    rw [hsD]
    rfl
  have hbij : Bijective (mfderiv 𝓘(ℝ, V) J lift 0) := by
    have hi := (L.inclusion.2 e).1
    have hv (x : V) : mfderiv J I incl e (mfderiv 𝓘(ℝ, V) J lift 0 x) = x.val :=
      DFunLike.congr_fun hcomp x
    refine ⟨fun x y hxy => Subtype.ext ((hv x).symm.trans ((congrArg _ hxy).trans (hv y))), ?_⟩
    intro y
    have hy : mfderiv J I incl e y ∈ V := by
      rw [show V = LinearMap.range (mfderiv J I incl e).toLinearMap from hrange.symm]
      exact LinearMap.mem_range_self _ y
    exact ⟨⟨_, hy⟩, hi (hv ⟨_, hy⟩)⟩
  obtain ⟨chart, zeroChart, chartEq⟩ := localInverseOn hU zeroU hlift hbij
  have hchart0 : chart 0 = e := (chartEq zeroChart).symm.trans lift_zero
  -- An identity neighborhood in the generated subgroup gives a neighborhood
  -- in each coset by the intrinsic left translations.
  have hgen (U' : Set V) (hU' : U' ∈ 𝓝 (0 : V)) :
      (Subgroup.closure (expH '' U') : Set G) = H := by
    let B' := Subgroup.closure (expH '' U')
    have hle : B' ≤ B := (Subgroup.closure_le B).2 (by
      rintro _ ⟨X, _, rfl⟩
      rw [show (B : Set G) = H from hB]
      exact expMem X)
    let W := {y : H | y.val ∈ B'}
    have hminor : W ∈ 𝓝 e := by
      have hnear : ∀ᶠ y in 𝓝 e, y ∈ chart.target ∧ chart.symm y ∈ U' := by
        have heTarget : e ∈ chart.target := hchart0 ▸ chart.map_source zeroChart
        have hi : ContinuousAt chart.symm e := chart.contMDiffOn_invFun.continuousOn.continuousAt
          (chart.open_target.mem_nhds heTarget)
        have hzero : chart.symm e = 0 := hchart0 ▸ chart.left_inv zeroChart
        exact Filter.Eventually.and (chart.open_target.mem_nhds heTarget)
          (hi.preimage_mem_nhds (hzero.symm ▸ hU'))
      filter_upwards [hnear] with y hy
      have hyEq := chartEq (chart.map_target hy.1)
      have hyInv := chart.right_inv hy.1
      refine Subgroup.subset_closure ⟨chart.symm y, hy.2, ?_⟩
      exact congrArg Subtype.val (hyEq.trans hyInv)
    have hlocal (x : H) : ∀ᶠ y in 𝓝 x, y ∈ W ↔ x ∈ W := by
      obtain ⟨f, hf⟩ := hleft x
      have hfe : f e = x := Subtype.ext (by simpa [e] using hf e)
      have hn : Filter.map f (𝓝 e) = 𝓝 x :=
        (f.toHomeomorph.map_nhds_eq e).trans (congrArg nhds hfe)
      rw [← hn]
      rw [eventually_map]
      filter_upwards [hminor] with y hy
      change (f y).val ∈ B' ↔ x.val ∈ B'
      rw [hf]
      exact ⟨fun hxy => by simpa using B'.mul_mem hxy (B'.inv_mem hy),
        fun hx => B'.mul_mem hx hy⟩
    have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun x hx =>
      (hlocal x).mono fun _ hxy => hxy.mpr hx
    have hco : IsOpen Wᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
      (hlocal x).mono fun _ hxy hy => hx (hxy.mp hy)
    have hall : W = univ := IsClopen.eq_univ
      ⟨by simpa only [compl_compl] using hco.isClosed_compl, ho⟩ ⟨e, B'.one_mem⟩
    apply le_antisymm
    · intro g hg
      change g ∈ leafSet A k (1 : G)
      rw [← hB]
      exact hle hg
    · intro g hg
      have : (⟨g, hg⟩ : H) ∈ W := hall.symm ▸ mem_univ _
      exact this
  let ad := GeoEleven.adjoint (E := E) (G := G)
  let good : Subgroup G :=
    { carrier := {g | V.map (ad g : E →L[ℝ] E).toLinearMap = V}
      one_mem' := by
        change V.map (ad 1 : E →L[ℝ] E).toLinearMap = V
        rw [map_one]
        exact Submodule.map_id V
      mul_mem' := by
        intro x y hx hy
        change V.map (ad x : E →L[ℝ] E).toLinearMap = V at hx
        change V.map (ad y : E →L[ℝ] E).toLinearMap = V at hy
        change V.map (ad (x * y) : E →L[ℝ] E).toLinearMap = V
        rw [map_mul]
        change V.map ((ad x : E →L[ℝ] E).toLinearMap.comp
          (ad y : E →L[ℝ] E).toLinearMap) = V
        rw [Submodule.map_comp, hy, hx]
      inv_mem' := by
        intro x hx
        change V.map (ad x : E →L[ℝ] E).toLinearMap = V at hx
        change V.map (ad x⁻¹ : E →L[ℝ] E).toLinearMap = V
        conv_lhs => rw [← hx, ← Submodule.map_comp]
        have heq : (ad x⁻¹ : E →L[ℝ] E).toLinearMap.comp
            (ad x : E →L[ℝ] E).toLinearMap = LinearMap.id := by
          change ((↑(ad x⁻¹ * ad x) : E →L[ℝ] E)).toLinearMap = LinearMap.id
          rw [← map_mul, inv_mul_cancel, map_one]
          rfl
        rw [heq, Submodule.map_id] }
  have hAd (x : H) : V.map (Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) x.val).toLinearMap = V := by
    have hg : Subgroup.closure (expH '' univ) ≤ good := (Subgroup.closure_le good).2 (by
      rintro _ ⟨X, _, rfl⟩
      change V.map (Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (expH X)).toLinearMap = V
      have hStable (y : E) (hy : y ∈ V) : adOperator (E := E) (G := G) X.val y ∈ V :=
        h.lie_mem (x := (show GroupLieAlgebra I G from X.val))
          (y := (show GroupLieAlgebra I G from y)) X.property hy
      simpa only [one_smul] using adjoint_exp_submodule (E := E) (G := G) X.val V hStable 1)
    apply hg
    change x.val ∈ (Subgroup.closure (expH '' univ) : Set G)
    rw [hgen univ univ_mem]
    exact x.property
  let BEquiv : H ≃ B :=
    Equiv.subtypeEquivRight (fun x => show x ∈ H ↔ x ∈ (B : Set G) from hB ▸ Iff.rfl)
  let grp : Group H := BEquiv.group
  letI := grp
  have oneH : (1 : H) = e := Subtype.ext rfl
  have hinvVal (x : H) : x⁻¹.val = x.val⁻¹ := rfl
  let P := SubalgebraLeaf.plane h.toSubmodule
  have inclRange (x : H) (v : TangentSpace J x) : mfderiv J I incl x v ∈ P x.val :=
    by
      have heq : LinearMap.range (mfderiv J I incl x).toLinearMap = P x.val :=
        (L.inclusion.2 x).2
      rw [← heq]
      exact LinearMap.mem_range_self _ v
  have dleft (a x : G) : MDifferentiableAt I I (a * ·) x :=
    (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have dright (b x : G) : MDifferentiableAt I I (· * b) x :=
    (contMDiff_mul_right (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have dinv (x : G) : MDifferentiableAt I I (fun y : G => y⁻¹) x :=
    (contMDiff_inv I ∞).mdifferentiableAt (by simp)
  let conj (a x : G) := a * x * a⁻¹
  have dconj (a x : G) : MDifferentiableAt I I (conj a) x :=
    (dright a⁻¹ (a * x)).comp x (dleft a x)
  have conjOne (a : G) : conj a 1 = 1 := by simp [conj]
  have conjPreserves (a : H) (v : E) (hv : v ∈ V) : mfderiv I I (conj a.val) 1 v ∈ V := by
    rw [← hAd a]
    exact ⟨v, hv, rfl⟩
  have leftPreserves (a x : G) (v : TangentSpace I x) (hv : v ∈ P x) :
      mfderiv I I (a * ·) x v ∈ P (a * x) := by
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨w, hw, ?_⟩
    have heq : (a * ·) ∘ (x * ·) = ((a * x) * ·) := funext fun t => (mul_assoc _ _ _).symm
    have hD := mfderiv_comp_apply_of_eq (1 : G) (dleft a x) (dleft x 1) (mul_one x) w
    rw [heq] at hD
    exact hD
  -- In left-translated coordinates, the differential of right translation
  -- acts by the adjoint of the inverse.
  have rightPreserves (b : H) (x : G) (v : TangentSpace I x) (hv : v ∈ P x) :
      mfderiv I I (· * b.val) x v ∈ P (x * b.val) := by
    obtain ⟨w, hw, rfl⟩ := hv
    let z := mfderiv I I (conj (b⁻¹ : H).val) 1 w
    refine ⟨z, conjPreserves b⁻¹ w hw, ?_⟩
    have heq : (· * b.val) ∘ (x * ·) = ((x * b.val) * ·) ∘ conj (b⁻¹ : H).val := by
      funext t
      simp [conj, hinvVal, mul_assoc]
    have h₁' := mfderiv_comp_apply_of_eq (1 : G) (dright b.val x) (dleft x 1) (mul_one x) w
    have h₂' := mfderiv_comp_apply_of_eq (1 : G) (dleft (x * b.val) 1)
      (dconj (b⁻¹ : H).val 1) (conjOne (b⁻¹ : H).val) w
    rw [heq] at h₁'
    exact h₂'.symm.trans h₁'
  have invPreserves (a : H) (v : TangentSpace I a.val) (hv : v ∈ P a.val) :
      mfderiv I I (fun y : G => y⁻¹) a.val v ∈ P a.val⁻¹ := by
    obtain ⟨w, hw, rfl⟩ := hv
    let z := mfderiv I I (conj a.val) 1 (-w)
    refine ⟨z, conjPreserves a (-w) (V.neg_mem hw), ?_⟩
    have heq : (fun y : G => y⁻¹) ∘ (a.val * ·) =
        (a.val⁻¹ * ·) ∘ (conj a.val ∘ (fun y : G => y⁻¹)) := by
      funext t
      simp [conj, mul_assoc]
    have h₁' := mfderiv_comp_apply_of_eq (1 : G) (dinv a.val) (dleft a.val 1) (mul_one a.val) w
    have h₂' := mfderiv_comp_apply_of_eq (1 : G) (dconj a.val 1) (dinv 1)
      (inv_one : (1 : G)⁻¹ = 1) w
    have h₃' := mfderiv_comp_apply_of_eq (1 : G) (dleft a.val⁻¹ 1)
      ((dconj a.val (1 : G)⁻¹).comp 1 (dinv 1))
      (show (conj a.val ∘ (fun y : G => y⁻¹)) 1 = 1 by simp [conjOne]) w
    rw [show mfderiv I I (fun y : G => y⁻¹) 1 w = -w from by
      rw [mfderiv_inv_one (E := E) (G := G)]
      rfl] at h₂'
    rw [heq, h₃', h₂'] at h₁'
    exact h₁'
  let P' (g : G) := (D.fiber g).comap (K g).toLinearMap
  have hPP : P' = P := funext hP
  let L' : FrobeniusLeaves.Leaf P' A k (1 : G) :=
    { L with
      inclusion := by rw [hPP]; exact L.inclusion
      factor := by rw [hPP]; exact L.factor }
  have fact {F : Type} {N : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [ConnectedSpace N]
      (g : N → H) (hg : ContMDiff 𝓘(ℝ, F) I ∞ (incl ∘ g))
      (ht : ∀ y, LinearMap.range (mfderiv 𝓘(ℝ, F) I (incl ∘ g) y).toLinearMap ≤ P (incl (g y)))
      (y : N) : ContMDiff 𝓘(ℝ, F) J ∞ g := by
    have ht' (y : N) : LinearMap.range (mfderiv 𝓘(ℝ, F) I (incl ∘ g) y).toLinearMap ≤ P' (incl (g y)) :=
      by rw [hPP]; exact ht y
    obtain ⟨f, ⟨hf, hfs⟩⟩ :=
      (TangentFactorization.tangentFactorization hS D K hK A hA L' (incl ∘ g) hg ht' y (g y).property).exists
    have hg' : f = g := funext fun x => Subtype.ext (hf x)
    rw [hg'] at hfs
    exact hfs
  have mulSmooth : ContMDiff (J.prod J) J ∞ (fun p : H × H => p.1 * p.2) := by
    let f (p : H × H) := (incl p.1, incl p.2)
    let m (p : G × G) := p.1 * p.2
    have hf : ContMDiff (J.prod J) (I.prod I) ∞ f :=
      (inclSmooth.comp contMDiff_fst).prodMk (inclSmooth.comp contMDiff_snd)
    have hm : ContMDiff (I.prod I) I ∞ m := contMDiff_mul I ∞
    let F := Euclidean k × Euclidean k
    letI : ChartedSpace F (H × H) := prodChartedSpace (Euclidean k) H (Euclidean k) H
    have hmodel : 𝓘(ℝ, F) = J.prod J := modelWithCornersSelf_prod
    letI : IsManifold 𝓘(ℝ, F) ∞ (H × H) := by
      rw [hmodel]
      exact IsManifold.prod H H
    rw [← hmodel]
    refine fact (F := F) (fun p : H × H => p.1 * p.2) ?_ ?_ (e, e)
    · rw [hmodel]
      exact hm.comp hf
    intro p
    rw [hmodel]
    intro v hv
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    change mfderiv (J.prod J) I (m ∘ f) p w ∈ P (m (f p))
    rw [mfderiv_comp_apply p (hm.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)]
    have hd : mfderiv (J.prod J) (I.prod I) f p w =
        (mfderiv J I incl p.1 w.1, mfderiv J I incl p.2 w.2) := by
      change mfderiv (J.prod J) (I.prod I)
        (fun q : H × H => ((incl ∘ Prod.fst) q, (incl ∘ Prod.snd) q)) p w = _
      rw [mfderiv_prodMk ((inclSmooth.comp contMDiff_fst).mdifferentiable (by simp) p)
        ((inclSmooth.comp contMDiff_snd).mdifferentiable (by simp) p)]
      change (mfderiv (J.prod J) I (incl ∘ Prod.fst) p w,
        mfderiv (J.prod J) I (incl ∘ Prod.snd) p w) = _
      rw [mfderiv_comp_apply p (inclSmooth.mdifferentiable (by simp) _) mdifferentiableAt_fst,
        mfderiv_comp_apply p (inclSmooth.mdifferentiable (by simp) _) mdifferentiableAt_snd,
        mfderiv_fst, mfderiv_snd]
      rfl
    rw [hd, mfderiv_mul_apply (E := E)]
    exact (P _).add_mem (rightPreserves p.2 p.1.val _ (inclRange p.1 w.1))
      (leftPreserves p.1.val p.2.val _ (inclRange p.2 w.2))
  have invSmooth : ContMDiff J J ∞ (fun x : H => x⁻¹) := by
    refine fact (fun x : H => x⁻¹) inclSmooth.inv ?_ e
    intro x v hv
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    change mfderiv J I ((fun y : G => y⁻¹) ∘ incl) x w ∈ P (incl x)⁻¹
    rw [mfderiv_comp_apply x (dinv _) (inclSmooth.mdifferentiable (by simp) x)]
    exact invPreserves x _ (inclRange x w)
  let lg : LieGroup J ∞ H :=
    { toContMDiffMul := ⟨mulSmooth⟩
      contMDiff_inv := invSmooth }
  letI := lg
  let inclHom : H →* G :=
    { toFun := incl
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let inclGroup : Specs.GeoEleven.ImmersedSubgroup.Inclusion (Euclidean k) H E G :=
    ⟨inclHom, Subtype.val_injective, inclSmooth, fun x => (L.inclusion.2 x).1⟩
  refine ⟨n, A, L, grp, lg, inclGroup, fun _ => rfl, ?_, ?_, hgen, hAd⟩
  · exact hrange
  · exact ⟨chart, zeroChart, hchart0.trans oneH.symm,
      fun X hX => congrArg Subtype.val (chartEq hX).symm⟩

end GeoEleven.LeafGroup
