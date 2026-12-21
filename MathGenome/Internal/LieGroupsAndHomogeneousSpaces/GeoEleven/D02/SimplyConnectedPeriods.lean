import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SimplyConnectedPeriods
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.HighestExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.IntegrateModule
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DatumSimpleBases
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SemisimpleAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.ContinuousInverse

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactSimpleRoots
open scoped Classical ContDiff Manifold TensorProduct Topology

namespace GeoEleven.D02.SimplyConnectedPeriods

open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs
open _root_.Specs.GeoEleven
open _root_.Specs.GeoEleven.D02.CompactSimpleRoots
open _root_.Specs.GeoEleven.D02.SimplyConnectedPeriods
open _root_.Specs.GeoEleven.PeriodNormalization (periodLatticeValue)
open _root_.Specs.GeoEleven.C05
open Complexification (space)
open AdjointWeights (complexSubalgebra)
open RealRootComparison (cartanPoint)
open _root_.Specs.LieAlgebrasAndRepresentations.VermaModules (Direction)

local notation "κ" => (2 * (Real.pi : ℂ) * Complex.I)

universe u v

/-- A curve continuous in the subgroup topology is smooth if its inclusion is
smooth and the subgroup inclusion has injective differential. -/
private theorem smooth_curve_of_embedding
    {E U M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace U N]
    (inclusion : N → M) (hi : GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, E) inclusion)
    (g : ℝ → N) (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (inclusion ∘ g)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, U) ∞ g := by
  intro t
  let a := chartAt U (g t)
  let b := chartAt E (inclusion (g t))
  let F := b ∘ inclusion ∘ a.symm
  let P : U →L[ℝ] E := mfderiv 𝓘(ℝ, U) 𝓘(ℝ, E) inclusion (g t)
  have hs : ContDiffAt ℝ ∞ F (a (g t)) := by
    have h := (contMDiffAt_iff.mp (hi.1.1 (g t))).2
    simpa [F, a, b, mfld_simps, contDiffWithinAt_univ] using h
  have hF : HasFDerivAt F P (a (g t)) := by
    have hP : P = fderiv ℝ F (a (g t)) := by
      dsimp [P]
      unfold mfderiv
      rw [ite_eq_left ((hi.1.1 (g t)).mdifferentiableAt (by simp))]
      simp [F, a, b, writtenInExtChartAt, mfld_simps]
      rfl
    rw [hP]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  have hPi : Function.Injective P := hi.1.2 (g t)
  obtain ⟨Q, hQ⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hPi
  change Function.LeftInverse Q P at hQ
  have hD : HasFDerivAt (Q ∘ F) (ContinuousLinearEquiv.refl ℝ U : U →L[ℝ] U) (a (g t)) := by
    have hEq : Q.comp P = (ContinuousLinearEquiv.refl ℝ U : U →L[ℝ] U) :=
      ContinuousLinearMap.ext hQ
    rw [← hEq]
    exact Q.hasFDerivAt.comp _ hF
  have hS := Q.contDiff.contDiffAt.comp (a (g t)) hs
  let inv := hS.localInverse hD (by simp)
  have hinv := hS.to_localInverse hD (by simp)
  have hbase : (Q ∘ F) (a (g t)) = Q (b (inclusion (g t))) := by
    simp [F, a, (chartAt U (g t)).left_inv (mem_chart_source U (g t))]
  rw [hbase] at hinv
  have hcont : ContinuousAt g t := hi.2.isInducing.continuousAt_iff.mpr (hg t).continuousAt
  have hw : ContDiffAt ℝ ∞ (b ∘ inclusion ∘ g) t := by
    have h := (contMDiffAt_iff_target.mp (hg t)).2
    exact contMDiffAt_iff_contDiffAt.mp h
  have hcomp : ContDiffAt ℝ ∞ (inv ∘ Q ∘ b ∘ inclusion ∘ g) t :=
    hinv.comp t (Q.contDiff.contDiffAt.comp t hw)
  have heq : (inv ∘ Q ∘ b ∘ inclusion ∘ g) =ᶠ[𝓝 t] a ∘ g := by
    let d := hS.toOpenPartialHomeomorph (Q ∘ F) hD (by simp)
    have hd := hS.mem_toOpenPartialHomeomorph_source hD (by simp)
    have ha : g t ∈ a.source := mem_chart_source U (g t)
    have hca := (a.continuousAt ha).comp hcont
    filter_upwards [hcont.preimage_mem_nhds (a.open_source.mem_nhds ha),
      hca.preimage_mem_nhds (d.open_source.mem_nhds hd)] with s hsa hsd
    change inv (Q (b (inclusion (g s)))) = a (g s)
    rw [show Q (b (inclusion (g s))) = (Q ∘ F) (a (g s)) by simp [F, a.left_inv hsa]]
    exact d.left_inv hsd
  exact contMDiffAt_iff_target.mpr
    ⟨hcont, contMDiffAt_iff_contDiffAt.mpr (hcomp.congr_of_eventuallyEq heq.symm)⟩

private theorem ambient_exp_eq_one
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] (T : Subgroup G) (U : Submodule ℝ E)
    [ChartedSpace U T]
    (hEmb : GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, E) (T.subtype : T → G))
    (x : U)
    (hX : LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype x ∈
      ClosedDirections.directionsValue T)
    (hx : Exponential.expValue (G := T) x = 1) :
    Exponential.expValue (E := E) (G := G)
      (LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype x) = 1 := by
  let X := LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype x
  let γ := Exponential.gammaValue (G := G) X
  obtain ⟨hs, hzero, hadd, hv⟩ := GeoEleven.Exponential.gamma_hasInitialVelocity (G := G) X
  -- The ambient one-parameter subgroup stays in the torus when its
  -- velocity is in the space of exponential directions.
  have hmem : ∀ t, γ t ∈ T := by
    intro t
    change GeoEleven.Exponential.gamma X t ∈ T
    rw [GeoEleven.Exponential.gamma_eq_exp_smul]
    exact hX t
  let δ : ℝ → T := fun t => ⟨γ t, hmem t⟩
  have hδs := smooth_curve_of_embedding (T.subtype : T → G) hEmb δ hs
  have hδ0 : δ 0 = 1 := Subtype.ext hzero
  have hδv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, U) δ 0 (1 : ℝ) = x := by
    apply hEmb.1.2 (1 : T)
    have h := mfderiv_comp_apply_of_eq (0 : ℝ)
      ((hEmb.1.1 (1 : T)).mdifferentiableAt (by simp))
      ((hδs 0).mdifferentiableAt (by simp)) hδ0 (1 : ℝ)
    exact h.symm.trans (hv.trans (GeoEleven.groupHomDifferential_apply (E := U) (F := E) T.subtype x))
  have hδ : OneParameter.HasInitialVelocity x δ :=
    ⟨hδs, hδ0, fun s t => Subtype.ext (hadd s t), hδv⟩
  have hε : OneParameter.HasInitialVelocity x (Exponential.gammaValue x) :=
    Classical.epsilon_spec ⟨δ, hδ⟩
  obtain ⟨hgs, hg0, hga, hgv⟩ := hε
  let f : T → G := T.subtype
  have hf : OneParameter.HasInitialVelocity X (f ∘ Exponential.gammaValue x) := by
    refine ⟨hEmb.1.1.comp hgs, congrArg f hg0, fun s t => congrArg f (hga s t), ?_⟩
    exact (mfderiv_comp_apply_of_eq (0 : ℝ)
      ((hEmb.1.1 (1 : T)).mdifferentiableAt (by simp))
      ((hgs 0).mdifferentiableAt (by simp)) hg0 (1 : ℝ)).trans
      ((congrArg _ hgv).trans (GeoEleven.groupHomDifferential_apply (E := U) (F := E) T.subtype x).symm)
  have h := congrFun (GeoEleven.Exponential.gamma_unique _ _ hf) 1
  exact h.symm.trans (congrArg f hx)


private theorem integer_of_exp_eq_one (s : ℝ) (h : Complex.exp (κ * (s : ℂ)) = 1) :
    ∃ n : ℤ, s = (n : ℝ) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hκ : κ ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero
  have hs : (s : ℂ) = (n : ℂ) := mul_left_cancel₀ hκ (by
    simpa [mul_comm, Complex.ofReal_mul] using hn)
  exact ⟨n, by simpa using congrArg Complex.re hs⟩

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem simplyConnectedPeriods_conditional (roots : compactSimpleRootsType.{u,v}) : simplyConnectedPeriodsType.{u,v} := by
  intro V G _ _ _ _ _ _ _ _ _ _ _ _ _ L D hL T hT
  let := TangentLie.tangentLieRingValue (E := V) (G := G)
  let := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
  let : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  have htop : D = ⊤ := by
    change ⁅(⊤ : LieIdeal ℝ L), ⊤⁆ = ⊤
    exact GeoEleven.D02.SemisimpleAlgebra.semisimple_perfect ℝ L hL
  let incl : D ≃ₗ⁅ℝ⁆ L := LieEquiv.ofBijective D.incl
    ⟨Subtype.val_injective, fun X => ⟨⟨X, by rw [htop]; trivial⟩, rfl⟩⟩
  let mark := incl.symm
  have mark_coe (X : L) : (mark X : L) = X := incl.apply_symm_apply X
  have hss := GeoEleven.C05.CompactLieStructure.exists_biInvariantMetric_with_derived_split
    (E := V) (G := G)
  obtain ⟨_, _, _, _, _, _, _, hrad⟩ := hss
  obtain ⟨B, hB, _, _, _, _, _, hCartan, _⟩ :=
    GeoEleven.C05.AdjointWeights.adjointWeights (E := V) (G := G) T hT
  obtain ⟨A, hA, atlas, grpT, hEmbedding, e, he, core, ρ, hρ,
    c, a, p, datum, r, q, hperiod, hc, hp, ha, hroots, hq, hcmp⟩ :=
    roots (V := V) (G := G) T hT
  refine ⟨A, hA, atlas, grpT, hEmbedding, e, he, core, ρ, hρ,
    c, a, p, datum, r, q, hperiod, hc, hp, ha, hroots, hq, hcmp, ?_⟩
  let := atlas
  let := grpT
  let C := A.comap D.incl
  let H := complexSubalgebra C
  let j := (cartanPoint C 1).comp q.toLinearMap
  have hAB : B = A := SetLike.coe_injective (hB.trans hA.symm)
  let : H.IsCartanSubalgebra := by simpa only [hAB] using hCartan
  obtain ⟨x, hx⟩ := exists_regular datum
  let xreg : {x // isRegularValue datum x} := ⟨x, hx⟩
  obtain ⟨y, hreg, hmatch⟩ := hcmp.2.2.1 xreg
  let φ : Direction H :=
    Complex.imLm.comp ((Module.Dual.eval ℂ H (j y)).restrictScalars ℝ)
  obtain ⟨_, _, b, hb, μ, hμ, _, hdominant⟩ := hcmp.2.2.2.2 xreg φ hmatch
  have hspan : ∀ z : IntegralRootDatum.Realification (periodLatticeValue _ T),
      z ∈ corootSpan datum.coroots := by
    intro z
    let w : C := ⟨mark (e (p z) : L), by
      change (mark (e (p z) : L) : L) ∈ A
      rw [mark_coe]
      exact (e (p z)).property⟩
    let t := q.symm w
    have ht := hq t
    change ((q t : C) : D).val = (e (p t.val) : L) at ht
    have hqt : q t = w := q.apply_symm_apply w
    rw [hqt] at ht
    change (mark (e (p z) : L) : L) = (e (p t.val) : L) at ht
    rw [mark_coe] at ht
    have hz : z = t.val := p.injective (e.injective (Subtype.ext ht))
    exact hz ▸ t.property
  apply top_unique
  intro X _
  let Y : corootSpan datum.coroots := ⟨toReal X, hspan (toReal X)⟩
  have hInt (i : Simple datum xreg) : ∃ n : ℤ, b.coord i Y = (n : ℝ) := by
    obtain ⟨W, wa, wm, wr, wl, wf, _, v, hv, hweight, _⟩ :=
      GeoEleven.D03.HighestExistence.exists_simple_highest_weight hrad H φ hreg (μ i) (hdominant i)
    let := wa
    let := wm
    let := wr
    let := wl
    let := wf
    obtain ⟨σ, _, _, hσ⟩ :=
      GeoEleven.D03.IntegrateModule.integrateModule (V := W) mark
    have hcart : (j Y : space D) = (1 : ℂ) ⊗ₜ[ℝ] (q Y : D) := rfl
    have hσv := hσ (q Y : D) v (μ i (j Y)) (hcart ▸ hweight (j Y))
    have hmark : mark.symm (q Y : D) = (e (X : _) : L) := by
      change ((q Y : C) : D).val = (e (X : _) : L)
      refine (hq Y).trans (congrArg (fun w => (e w : L)) ?_)
      exact (hp 1 X).trans (one_smul ℝ _)
    have hexp : Exponential.expValue (G := G) (mark.symm (q Y : D)) = 1 := by
      rw [hmark, he]
      refine ambient_exp_eq_one T _ hEmbedding X ?_ ((hperiod X).mp X.property)
      rw [← hA, ← he]
      exact (e X).property
    rw [hexp, map_one, Module.End.one_apply, hμ] at hσv
    apply integer_of_exp_eq_one
    exact (smul_left_injective ℂ hv) (hσv.symm.trans (one_smul ℂ v).symm)
  choose n hn using hInt
  let : Fintype (Simple datum xreg) :=
    (datum.roots_finite.subset (fun _ hi => hi.1.1)).fintype
  let z : periodLatticeValue _ T := ∑ i : Simple datum xreg, n i • (datum.pairing (simpleRoot datum i)).val
  have hz : toReal z = toReal X := by
    have hs := congrArg Subtype.val (b.sum_repr Y)
    change ((∑ i, b.coord i Y • b i : corootSpan datum.coroots) :
      IntegralRootDatum.Realification (periodLatticeValue _ T)) = toReal X at hs
    simpa only [z, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      hn, hb, corootVector, Int.cast_smul_eq_zsmul] using hs
  have heq : z = X := by
    apply Subtype.ext
    have hh := congrArg p hz
    simpa only [toReal, TensorProduct.mk_apply, hp, one_smul] using hh
  rw [← heq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (datum.pairing (simpleRoot datum i)).property)

end GeoEleven.D02.SimplyConnectedPeriods

universe v8_closure_f2f1d0cd43115493_u0 v8_closure_f2f1d0cd43115493_u1
theorem _root_.«GeoEleven».«D02».«SimplyConnectedPeriods».«simplyConnectedPeriods» : _root_.«Specs».«GeoEleven».«D02».«SimplyConnectedPeriods».«simplyConnectedPeriodsType».{v8_closure_f2f1d0cd43115493_u0, v8_closure_f2f1d0cd43115493_u1} :=
  @_root_.«GeoEleven».«D02».«SimplyConnectedPeriods».«simplyConnectedPeriods_conditional».{v8_closure_f2f1d0cd43115493_u0, v8_closure_f2f1d0cd43115493_u1} (@_root_.«GeoEleven».«D02».«CompactSimpleRoots».«compactSimpleRoots».{v8_closure_f2f1d0cd43115493_u0, v8_closure_f2f1d0cd43115493_u1})
