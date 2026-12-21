import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitVelocities
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SmoothActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

open MulOpposite
open scoped Manifold ContDiff

set_option linter.overlappingInstances false

namespace GeoEleven

open Specs.GeoEleven.OrbitVelocities
open Specs.GeoEleven.SmoothActions
open Specs.GeoEleven.Exponential

noncomputable section

private theorem bundlePoint_transport {B V U : Type*} {W : B → Type*}
    [TopologicalSpace U] [AddCommGroup U] [Module ℝ U]
    [∀ b, TopologicalSpace (W b)] [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)]
    {a b : B} (h : a = b) (L : U →L[ℝ] W a) (v : U) :
    (⟨a, L v⟩ : Bundle.TotalSpace V W) =
      ⟨b, (Eq.rec (motive := fun y _ => U →L[ℝ] W y) L h) v⟩ := by
  cases h
  rfl

private theorem leftOrbit_tangentMap
    {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction G M] (I : ModelWithCorners ℝ F H)
    (X : TangentSpace 𝓘(ℝ, E) (1 : G)) (x : M) :
    tangentMap 𝓘(ℝ, E) I (leftOrbitMapValue x) ⟨1, X⟩ =
      (⟨x, leftFundamentalFieldValue I X x⟩ : TangentBundle I M) := by
  unfold tangentMap leftFundamentalFieldValue leftOrbitDifferentialValue
  exact bundlePoint_transport (W := TangentSpace I)
    (one_smul G x) (mfderiv 𝓘(ℝ, E) I (leftOrbitMapValue x) (1 : G)) X

private theorem rightOrbit_tangentMap
    {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
    [MulAction Gᵐᵒᵖ M] (I : ModelWithCorners ℝ F H)
    (X : TangentSpace 𝓘(ℝ, E) (1 : G)) (x : M) :
    tangentMap 𝓘(ℝ, E) I (rightOrbitMapValue x) ⟨1, X⟩ =
      (⟨x, rightFundamentalFieldValue I X x⟩ : TangentBundle I M) := by
  unfold tangentMap rightFundamentalFieldValue rightOrbitDifferentialValue
  exact bundlePoint_transport (W := TangentSpace I)
    (one_smul Gᵐᵒᵖ x) (mfderiv 𝓘(ℝ, E) I (rightOrbitMapValue x) (1 : G)) X

theorem leftFundamentalField_linear : leftFundamentalField_linearType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ I x
  exact ⟨(leftOrbitDifferentialValue I x).map_add, (leftOrbitDifferentialValue I x).map_smul⟩

theorem rightFundamentalField_linear : rightFundamentalField_linearType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ I x
  exact ⟨(rightOrbitDifferentialValue I x).map_add, (rightOrbitDifferentialValue I x).map_smul⟩

section Smoothness

variable {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ F H} [IsManifold 𝓘(ℝ, E) ∞ G] [IsManifold I ∞ M]

local notation "GI" => 𝓘(ℝ, E)

omit [IsManifold I ∞ M] in
private theorem tangentFiber_contMDiff (g : G) :
    ContMDiff GI (GI).tangent ∞
      (fun v : E => (⟨g, v⟩ : TangentBundle GI G)) := by
  intro v
  apply Bundle.contMDiffAt_totalSpace.mpr
  let e := trivializationAt E (TangentSpace GI : G → Type _) g
  have hg : g ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ g
  refine ⟨contMDiffAt_const, ?_⟩
  change ContMDiffAt GI GI ∞ (fun z : E => (e ⟨g, z⟩).2) v
  let toFiber := (tangentSpaceCastModel GI g).symm
  let L := (e.continuousLinearMapAt ℝ g).comp toFiber.toContinuousLinearMap
  refine L.contMDiff.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  exact (e.continuousLinearMapAt_apply_of_mem (R := ℝ) hg (toFiber z)).symm

private theorem orbitTangents_contMDiff (A : M × G → M)
    (hA : ContMDiff (I.prod GI) I ∞ A) (g : G) :
    ContMDiff ((GI).prod I) I.tangent ∞ (fun p : E × M =>
      tangentMap GI I (fun y => A (p.2, y)) ⟨g, p.1⟩) := by
  let lift (p : E × M) : TangentBundle (I.prod GI) (M × G) :=
    (equivTangentBundleProd I M GI G).symm
      (Bundle.zeroSection F (TangentSpace I : M → Type _) p.2, ⟨g, p.1⟩)
  have hzero : ContMDiff I I.tangent ∞ (Bundle.zeroSection F (TangentSpace I : M → Type _)) :=
    Bundle.contMDiff_zeroSection ℝ _
  have hlift : ContMDiff ((GI).prod I) (I.prod GI).tangent ∞ lift :=
    contMDiff_equivTangentBundleProd_symm.comp
      ((hzero.comp contMDiff_snd).prodMk ((tangentFiber_contMDiff g).comp contMDiff_fst))
  have heq : (fun p : E × M => tangentMap GI I (fun y => A (p.2, y)) ⟨g, p.1⟩) =
      tangentMap (I.prod GI) I A ∘ lift := by
    funext p
    let slice : G → M × G := fun y => (p.2, y)
    have hslice : ContMDiff GI (I.prod GI) ∞ slice :=
      contMDiff_const.prodMk contMDiff_id
    change tangentMap GI I (A ∘ slice) ⟨g, p.1⟩ = tangentMap (I.prod GI) I A (lift p)
    rw [tangentMap_comp_at ⟨g, p.1⟩
      (hA.mdifferentiableAt (by simp)) (hslice.mdifferentiableAt (by simp))]
    congr 1
    exact tangentMap_prod_right
  rw [heq]
  exact (hA.contMDiff_tangentMap (by simp)).comp hlift

end Smoothness

theorem leftFundamentalField_contMDiff : leftFundamentalField_contMDiffType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ I _ _ h
  have hA : ContMDiff (I.prod 𝓘(ℝ, E)) I ∞ (fun p : M × G => p.2 • p.1) :=
    h.contMDiff_smul.comp (contMDiff_snd.prodMk contMDiff_fst)
  refine (orbitTangents_contMDiff _ hA (1 : G)).congr ?_
  intro p
  exact (leftOrbit_tangentMap (G := G) I p.1 p.2).symm

theorem rightFundamentalField_contMDiff : rightFundamentalField_contMDiffType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ I _ _ h
  refine (orbitTangents_contMDiff _ h (1 : G)).congr ?_
  intro p
  exact (rightOrbit_tangentMap (G := G) I p.1 p.2).symm

section Flow

variable {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ F H} [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "R" => 𝓘(ℝ, ℝ)
local notation "GI" => 𝓘(ℝ, E)

private theorem expCurve_velocity_zero (f : G → M) (hf : ContMDiff GI I ∞ f)
    (X : TangentSpace GI (1 : G)) :
    tangentMap R I (fun t : ℝ => f (expValue (G := G) (t • X))) ⟨0, (1 : ℝ)⟩ =
      tangentMap GI I f ⟨1, X⟩ := by
  have h := Exponential.gamma_hasInitialVelocity X
  simp_rw [← Exponential.gamma_eq_exp_smul]
  change tangentMap R I (f ∘ Exponential.gamma X) ⟨0, (1 : ℝ)⟩ = _
  rw [tangentMap_comp_at ⟨0, (1 : ℝ)⟩
    (hf.mdifferentiableAt (by simp)) (h.1.mdifferentiableAt (by simp))]
  congr 1
  change (⟨Exponential.gamma X 0, mfderiv R GI (Exponential.gamma X) 0 (1 : ℝ)⟩ :
    TangentBundle GI G) = ⟨1, X⟩
  exact congrArg₂ (fun g (v : E) => (⟨g, v⟩ : TangentBundle GI G)) h.2.1 h.2.2.2

end Flow

theorem leftOrbitCurve_velocity_zero : leftOrbitCurve_velocity_zeroType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ h X x
  exact (expCurve_velocity_zero (leftOrbitMapValue x)
    (leftOrbitMap_contMDiff (E := E) (G := G) I h x) X).trans (leftOrbit_tangentMap I X x)

theorem rightOrbitCurve_velocity_zero : rightOrbitCurve_velocity_zeroType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ h X x
  exact (expCurve_velocity_zero (rightOrbitMapValue x)
    (rightOrbitMap_contMDiff (E := E) (G := G) I h x) X).trans (rightOrbit_tangentMap I X x)

private theorem flow_integralCurve
    {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ F H}
    (Φ : ℝ → M → M) (v : ∀ x, TangentSpace I x)
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hzero : ∀ x, tangentMap 𝓘(ℝ, ℝ) I (fun t => Φ t x) ⟨0, (1 : ℝ)⟩ =
      (⟨x, v x⟩ : TangentBundle I M)) (x : M) :
    IsMIntegralCurve (I := I) (fun t => Φ t x) v := by
  let R := 𝓘(ℝ, ℝ)
  have hc (y : M) : MDifferentiable R I (fun t => Φ t y) :=
    (hsmooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
  intro t
  have hm : HasMFDerivAt R R (fun s : ℝ => s + t) 0 (1 : ℝ →L[ℝ] ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id (0 : ℝ)).add_const t)
  have hshift : tangentMap R R (fun s : ℝ => s + t) ⟨0, (1 : ℝ)⟩ = ⟨t, (1 : ℝ)⟩ := by
    change (⟨0 + t, mfderiv R R (fun s : ℝ => s + t) 0 (1 : ℝ)⟩ :
      TangentBundle R ℝ) = ⟨t, (1 : ℝ)⟩
    rw [hm.mfderiv]
    exact congrArg₂ (fun (a b : ℝ) => (⟨a, b⟩ : TangentBundle R ℝ)) (zero_add _) rfl
  have heq : ((fun s => Φ s x) ∘ (fun s : ℝ => s + t)) = fun s => Φ s (Φ t x) :=
    funext fun s => hadd s t x
  have hvel := tangentMap_comp_at (I := R) (I' := R) (I'' := I)
    ⟨0, (1 : ℝ)⟩ (hc x (0 + t)) hm.mdifferentiableAt
  rw [heq, hshift, hzero] at hvel
  have hv : mfderiv R I (fun s => Φ s x) t (1 : ℝ) = v (Φ t x) := by
    change (⟨Φ t x, v (Φ t x)⟩ : TangentBundle I M) =
      ⟨Φ t x, mfderiv R I (fun s => Φ s x) t (1 : ℝ)⟩ at hvel
    exact (congrArg (fun p : TangentBundle I M => (p.2 : F)) hvel).symm
  refine (hc x t).hasMFDerivAt.congr_mfderiv ?_
  apply ContinuousLinearMap.ext
  intro r
  let a : ℝ := r
  change mfderiv R I (fun s => Φ s x) t a = a • v (Φ t x)
  have ha : a • (1 : ℝ) = a := mul_one a
  calc
    _ = mfderiv R I (fun s => Φ s x) t (a • (1 : ℝ)) := congrArg _ ha.symm
    _ = _ := (map_smul (mfderiv R I (fun s => Φ s x) t) a (1 : ℝ)).trans (congrArg (a • ·) hv)

theorem leftOrbitFlow : leftOrbitFlowType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ h X
  let Φ (t : ℝ) (x : M) := Exponential.gamma X t • x
  have hexp (t : ℝ) : Exponential.gamma X t = expValue (t • X) :=
    Exponential.gamma_eq_exp_smul X t
  simp only [← hexp]
  have hg := Exponential.gamma_hasInitialVelocity X
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) :=
    h.contMDiff_smul.comp ((hg.1.comp contMDiff_fst).prodMk contMDiff_snd)
  have hzero (x : M) : Φ 0 x = x := by simp [Φ, hg.2.1]
  have hadd (s t : ℝ) (x : M) : Φ (s + t) x = Φ s (Φ t x) := by
    simp only [Φ, hg.2.2.1, mul_smul]
  refine ⟨hΦ, hzero, hadd, flow_integralCurve Φ _ hΦ hadd ?_⟩
  intro x
  simpa only [Φ, hexp] using leftOrbitCurve_velocity_zero (E := E) (G := G) I h X x

theorem rightOrbitFlow : rightOrbitFlowType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ h X
  let Φ (t : ℝ) (x : M) := op (Exponential.gamma X t) • x
  have hexp (t : ℝ) : Exponential.gamma X t = expValue (t • X) :=
    Exponential.gamma_eq_exp_smul X t
  simp only [← hexp]
  have hg := Exponential.gamma_hasInitialVelocity X
  have hA : ContMDiff (I.prod 𝓘(ℝ, E)) I ∞ (fun p : M × G => op p.2 • p.1) := h
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) :=
    hA.comp (contMDiff_snd.prodMk (hg.1.comp contMDiff_fst))
  have hzero (x : M) : Φ 0 x = x := by simp [Φ, hg.2.1]
  have hadd (s t : ℝ) (x : M) : Φ (s + t) x = Φ s (Φ t x) := by
    rw [add_comm s t]
    simp only [Φ, hg.2.2.1, op_mul, mul_smul]
  refine ⟨hΦ, hzero, hadd, flow_integralCurve Φ _ hΦ hadd ?_⟩
  intro x
  simpa only [Φ, hexp] using rightOrbitCurve_velocity_zero (E := E) (G := G) I h X x

theorem leftOrbitCurve_unique : leftOrbitCurve_uniqueType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ _ h X x γ hγ hγ0
  obtain ⟨_, hzero, _, horbit⟩ := leftOrbitFlow (E := E) (G := G) I h X
  let slice (y : M) : E × M := (X, y)
  have hslice : ContMDiff I (𝓘(ℝ, E).prod I) ∞ slice :=
    contMDiff_const.prodMk contMDiff_id
  have hv := (leftFundamentalField_contMDiff (E := E) (G := G) I h).comp hslice
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (hv.of_le (by simp)) hγ (horbit x)
    (hγ0.trans (hzero x).symm)

theorem rightOrbitCurve_unique : rightOrbitCurve_uniqueType := by
  intro E F H G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ _ h X x γ hγ hγ0
  obtain ⟨_, hzero, _, horbit⟩ := rightOrbitFlow (E := E) (G := G) I h X
  let slice (y : M) : E × M := (X, y)
  have hslice : ContMDiff I (𝓘(ℝ, E).prod I) ∞ slice :=
    contMDiff_const.prodMk contMDiff_id
  have hv := (rightFundamentalField_contMDiff (E := E) (G := G) I h).comp hslice
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (hv.of_le (by simp)) hγ (horbit x)
    (hγ0.trans (hzero x).symm)

end

end GeoEleven
