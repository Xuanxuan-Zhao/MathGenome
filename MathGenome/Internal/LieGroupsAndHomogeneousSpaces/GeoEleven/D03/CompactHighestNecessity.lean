import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CompactHighestNecessity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.SimpleHighestWeights
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ReductiveModules
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.DerivedRepresentation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.Unitarization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.HighestCharacters
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootSpaces

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.TorusDominance
open scoped ContDiff Manifold TensorProduct IsMulCommutative Specs.GeoEleven.MatrixGL

namespace GeoEleven.D03.CompactHighestNecessity

open Specs.GeoEleven
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map)
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.D03.TorusDominance
open Specs.GeoEleven.D03.CompactHighestNecessity
open Specs.GeoEleven.D03.ComplexActions (ContinuousRepresentation RepresentationEquiv)
open Specs.GeoEleven.D03.SimpleHighestWeights (HighestEquations)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value rootSpace_value)
open Specs.LieAlgebrasAndRepresentations.VermaModules (Direction Regular)
open Specs.LieAlgebrasAndRepresentations.IntegrableHighestWeightQuotient (IsDominant)
open RepresentationDifferential (IsSmooth realDifferential complexDifferential)
open private character_coe_smooth differential_injective mfderiv_linear_comp
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusWeightDecomposition
open private scalarExtension_injective lie_ofReal complexAdjoint_smooth complexAdjoint_differential
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

section Algebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem center_lie (z : LieAlgebra.center ℝ L) (x : L) : ⁅(z : L), x⁆ = 0 := by
  rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ L L z.val).mp z.prop x, neg_zero]

private def centerDerivedEquiv
    (h : IsCompl (LieAlgebra.center ℝ L) (LieAlgebra.derivedSeries ℝ L 1)) :
    L ≃ₗ⁅ℝ⁆ (LieAlgebra.center ℝ L × LieAlgebra.derivedSeries ℝ L 1) := by
  let Z := LieAlgebra.center ℝ L
  let D := LieAlgebra.derivedSeries ℝ L 1
  have hc : IsCompl Z.toSubmodule D.toSubmodule := by
    constructor
    · rw [disjoint_iff, ← LieSubmodule.inf_toSubmodule, h.inf_eq_bot, LieSubmodule.bot_toSubmodule]
    · rw [codisjoint_iff, ← LieSubmodule.sup_toSubmodule, h.sup_eq_top, LieSubmodule.top_toSubmodule]
  let e := Submodule.prodEquivOfIsCompl Z.toSubmodule D.toSubmodule hc
  refine (show (Z × D) ≃ₗ⁅ℝ⁆ L from { e with map_lie' := ?_ }).symm
  intro a b
  change ((⁅a.1, b.1⁆ : Z) : L) + ((⁅a.2, b.2⁆ : D) : L) =
    ⁅(a.1 : L) + (a.2 : L), (b.1 : L) + (b.2 : L)⁆
  change ⁅(a.1 : L), (b.1 : L)⁆ + ⁅(a.2 : L), (b.2 : L)⁆ = _
  have hz : ⁅(a.2 : L), (b.1 : L)⁆ = 0 := by rw [← lie_skew, center_lie, neg_zero]
  simp only [add_lie, lie_add, center_lie, hz, zero_add]

private theorem split_center
    (h : IsCompl (LieAlgebra.center ℝ L) (LieAlgebra.derivedSeries ℝ L 1))
    (z : space (LieAlgebra.center ℝ L)) :
    (ReductiveModules.split (centerDerivedEquiv h)).symm (z, 0) =
      map (LieAlgebra.center ℝ L).incl z := by
  let Z := LieAlgebra.center ℝ L
  let D := LieAlgebra.derivedSeries ℝ L 1
  refine TensorProduct.inductionOn (motive := fun z =>
    (ReductiveModules.split (centerDerivedEquiv h)).symm (z, 0) = map Z.incl z) z ?_ ?_
  · intro a z
    apply (ReductiveModules.split (centerDerivedEquiv h)).injective
    change (ReductiveModules.split (centerDerivedEquiv h)) _ =
      (ReductiveModules.split (centerDerivedEquiv h)) _
    rw [LieEquiv.apply_symm_apply]
    have hz : centerDerivedEquiv h (z : L) = (z, 0) := by
      apply (centerDerivedEquiv h).symm.injective
      change (centerDerivedEquiv h).symm _ = (centerDerivedEquiv h).symm _
      rw [LieEquiv.symm_apply_apply]
      change (z : L) = (z : L) + 0
      rw [add_zero]
    change (a ⊗ₜ[ℝ] z, 0) =
      Specs.GeoEleven.C05.ComplexLieBaseChange.prodEquiv Z D
        (a ⊗ₜ[ℝ] centerDerivedEquiv h (z : L))
    rw [hz]
    exact Prod.ext rfl (TensorProduct.tmul_zero _ _).symm
  · intro v w hv hw
    change (ReductiveModules.split (centerDerivedEquiv h)).symm ((v, 0) + (w, 0)) = _
    rw [map_add, map_add, hv, hw]

private theorem split_derived
    (h : IsCompl (LieAlgebra.center ℝ L) (LieAlgebra.derivedSeries ℝ L 1))
    (d : space (LieAlgebra.derivedSeries ℝ L 1)) :
    (ReductiveModules.split (centerDerivedEquiv h)).symm (0, d) =
      map (LieAlgebra.derivedSeries ℝ L 1).incl d := by
  let Z := LieAlgebra.center ℝ L
  let D := LieAlgebra.derivedSeries ℝ L 1
  refine TensorProduct.inductionOn (motive := fun d =>
    (ReductiveModules.split (centerDerivedEquiv h)).symm (0, d) = map D.incl d) d ?_ ?_
  · intro a d
    apply (ReductiveModules.split (centerDerivedEquiv h)).injective
    change (ReductiveModules.split (centerDerivedEquiv h)) _ =
      (ReductiveModules.split (centerDerivedEquiv h)) _
    rw [LieEquiv.apply_symm_apply]
    have hd : centerDerivedEquiv h (d : L) = (0, d) := by
      apply (centerDerivedEquiv h).symm.injective
      change (centerDerivedEquiv h).symm _ = (centerDerivedEquiv h).symm _
      rw [LieEquiv.symm_apply_apply]
      change (d : L) = 0 + (d : L)
      rw [zero_add]
    change (0, a ⊗ₜ[ℝ] d) =
      Specs.GeoEleven.C05.ComplexLieBaseChange.prodEquiv Z D
        (a ⊗ₜ[ℝ] centerDerivedEquiv h (d : L))
    rw [hd]
    exact Prod.ext (TensorProduct.tmul_zero _ _).symm rfl
  · intro v w hv hw
    change (ReductiveModules.split (centerDerivedEquiv h)).symm ((0, v) + (0, w)) = _
    rw [map_add, map_add, hv, hw]

open private bracket_mem_complexDerived from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootSpaces

private theorem bracket_mem_derived (x : L) (v : space L) :
    ⁅ofReal L x, v⁆ ∈ complexSubalgebra (LieAlgebra.derivedSeries ℝ L 1).toLieSubalgebra :=
  bracket_mem_complexDerived x v

end Algebra

section SmoothAction

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private theorem smooth_representation (ρ : ContinuousRepresentation G V) :
    IsSmooth (E := E) ρ.toRepresentation := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let R := V →L[ℂ] V
  let b := Module.finBasis ℂ V
  let P : (Fin (Module.finrank ℂ V) → V) →ₗ[ℂ] R :=
    { toFun := b.constrL
      map_add' := fun v w => ContinuousLinearMap.coe_injective
        (b.ext fun i => by simp)
      map_smul' := fun a w => ContinuousLinearMap.coe_injective
        (b.ext fun i => by simp) }
  let π := RepresentationDifferential.toGL ρ.toRepresentation
  have heq (g : G) : P (fun i => ρ g (b i)) = (π g : R) := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    exact b.constrL_basis _ _
  have hc : Continuous (fun g => (π g : R)) := by
    simp_rw [← heq]
    exact P.continuous_of_finiteDimensional.comp (continuous_pi fun i => ρ.continuous_orbit _)
  have hp : Continuous π := Units.continuous_iff.mpr
    ⟨hc, by
      have hi := hc.comp (continuous_inv : Continuous (fun g : G => g⁻¹))
      change Continuous (fun g : G => (π (g⁻¹) : R)) at hi
      simpa only [map_inv] using hi⟩
  obtain ⟨geometry, ⟨lie⟩, finite, t2, sc⟩ := MatrixGL.endGLGeometry ℂ V
  letI : LieGroup 𝓘(ℝ, R) ∞ Rˣ := lie
  letI : FiniteDimensional ℝ R := finite
  letI : T2Space Rˣ := t2
  letI : SecondCountableTopology Rˣ := sc
  exact continuousHomomorphism_smooth π hp

variable {U T : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [Group T] [TopologicalSpace T] [ChartedSpace U T]

private theorem orbit_smooth (ρ : Representation ℂ G V) (hs : IsSmooth (E := E) ρ)
    (f : T → G) (hf : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, E) ∞ f) (v : V) :
    ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, V) ∞ (fun t => ρ (f t) v) := by
  let R := V →L[ℂ] V
  let ev := (ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ
  obtain ⟨geometry, _, _, _, _⟩ := MatrixGL.endGLGeometry ℂ V
  exact ev.contDiff.contMDiff.comp (geometry.2.1.comp (hs.comp hf))

private theorem orbit_derivative (ρ : Representation ℂ G V) (hs : IsSmooth (E := E) ρ)
    (f : T →* G) (hf : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, E) ∞ f) (v : V)
    (X : TangentSpace 𝓘(ℝ, U) (1 : T)) :
    mfderiv 𝓘(ℝ, U) 𝓘(ℝ, V) (fun t => ρ (f t) v) 1 X =
      realDifferential (E := E) ρ (LieGroups.groupHomDifferentialValue (E := U) (F := E) f X) v := by
  let R := V →L[ℂ] V
  let ev := (ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ
  let p : G → R := fun g => (RepresentationDifferential.toGL ρ g : R)
  obtain ⟨geometry, _, _, _, _⟩ := MatrixGL.endGLGeometry ℂ V
  have hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, R) ∞ p := geometry.2.1.comp hs
  have he : mfderiv 𝓘(ℝ, U) 𝓘(ℝ, V) (fun t => ev ((p ∘ f) t)) 1 X =
      ev (mfderiv 𝓘(ℝ, U) 𝓘(ℝ, R) (p ∘ f) 1 X) := by
    have hEv : MDifferentiableAt 𝓘(ℝ, R) 𝓘(ℝ, V) ev ((p ∘ f) 1) :=
      ev.hasFDerivAt.differentiableAt.mdifferentiableAt
    have h := mvfderiv_comp_apply 1 hEv (((hp.comp hf) 1).mdifferentiableAt (by simp)) X
    rw [mvfderiv_eq_fderiv, ev.fderiv] at h
    exact h
  have hc := mfderiv_comp_apply_of_eq (1 : T) ((hp 1).mdifferentiableAt (by simp))
    ((hf 1).mdifferentiableAt (by simp)) f.map_one X
  refine he.trans ((congrArg ev hc).trans ?_)
  have hd := groupHomDifferential_apply (E := U) (F := E) f X
  exact congrArg (fun Y => realDifferential (E := E) ρ Y v) hd.symm

end SmoothAction


section Eigenbasis

variable {V I J : Type*} [AddCommGroup V] [Module ℂ V]

private theorem coord_eigenvector (b : Module.Basis I ℂ V)
    (f : J → Module.End ℂ V) (a : I → J → ℂ)
    (hb : ∀ i t, f t (b i) = a i t • b i) (i : I) (t : J) (v : V) :
    b.repr (f t v) i = a i t * b.repr v i := by
  have he : (b.coord i).comp (f t) = a i t • b.coord i := by
    classical
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, hb, map_smul, LinearMap.smul_apply]
    by_cases hj : j = i
    · subst j
      rfl
    · simp [Module.Basis.coord_apply, Module.Basis.repr_self, hj]
  exact LinearMap.congr_fun he v

end Eigenbasis

section Weights

open Specs.GeoEleven.D03.ComplexActions (restrictUnitary unitaryToRepresentation)

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {T : Subgroup G} [ChartedSpace U T] [LieGroup 𝓘(ℝ, U) ∞ T]
  [CompactSpace T] [ConnectedSpace T] [IsMulCommutative T]

local notation "𝔱" => TangentSpace 𝓘(ℝ, U) (1 : T)

set_option synthInstance.maxHeartbeats 100000 in
private theorem representation_weight_basis (ρ : ContinuousRepresentation G V)
    (emb : GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, E) (T.subtype : T → G)) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
      ∃ χ : Fin (Module.finrank ℂ V) → SmoothCharacterValue U T,
        ∀ i (t : T), ρ (t : G) (b i) = (characterHomValue (χ i) t : ℂ) • b i := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  letI : CommGroup T := { (inferInstance : Group T) with
    mul_comm := fun a b => isMulCommutative_iff.mp inferInstance a b }
  obtain ⟨_, _, _, e, σ, _, _, he, _, _⟩ := Unitarization.unitarization (E := E) ρ
  let inc : T →ₜ* G := ⟨T.subtype, continuous_subtype_val⟩
  let τ := restrictUnitary σ inc
  let σc := Specs.GeoEleven.D03.ComplexActions.unitaryToContinuous σ
  have hτ : ∀ v, ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, _) ∞ (fun t => τ t v) :=
    orbit_smooth σc.toRepresentation (smooth_representation σc) T.subtype emb.1.1
  letI : SecondCountableTopology T := emb.2.secondCountableTopology
  obtain ⟨b, χ, hb⟩ := GeoEleven.TorusWeightDecomposition.exists_weightBasis (E := U) τ hτ
  have heqn : Module.finrank ℂ (AN06.Groups.RepresentationSpace
      (Module.finrank ℂ V)) = Module.finrank ℂ V :=
    e.toLinearEquiv.finrank_eq.symm
  let b' := (b.toBasis.map e.symm.toLinearEquiv).reindex (finCongr heqn)
  refine ⟨b', fun i => χ ((finCongr heqn).symm i), ?_⟩
  intro i t
  apply e.injective
  have hbi : e (b' i) = b ((finCongr heqn).symm i) := by
    simp only [b', Module.Basis.reindex_apply, Module.Basis.map_apply,
      OrthonormalBasis.coe_toBasis]
    exact e.apply_symm_apply _
  simp only [he, map_smul, hbi]
  change τ t (b ((finCongr heqn).symm i)) = _
  exact (GeoEleven.mem_characterWeightSpace _ _ _).mp (hb ((finCongr heqn).symm i)) t

private theorem weight_eigenvector (ρ : Representation ℂ G V) (hs : IsSmooth (E := E) ρ)
    (hf : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, E) ∞ (T.subtype : T → G))
    (χ : SmoothCharacterValue U T) (v : V)
    (hw : v ∈ characterWeightSpaceValue (ρ.comp T.subtype) χ) (X : 𝔱) :
    realDifferential (E := E) ρ (LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype X) v =
      characterDifferentialValue χ X • v := by
  rw [← orbit_derivative ρ hs T.subtype hf]
  have he := funext ((GeoEleven.mem_characterWeightSpace _ _ _).mp hw)
  change (fun t : T => ρ (t : G) v) = _ at he
  refine (congrArg (fun g : T → V => (show U →L[ℝ] V from mfderiv 𝓘(ℝ, U) 𝓘(ℝ, V) g 1) X) he).trans ?_
  exact mfderiv_linear_comp
    ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).restrictScalars ℝ)
    ((character_coe_smooth χ 1).mdifferentiableAt (by simp)) X


private theorem representation_weight_iff
    [SecondCountableTopology T]
    (ρ : ContinuousRepresentation G V)
    (emb : GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, E) (T.subtype : T → G))
    (χ : SmoothCharacterValue U T) (v : V) :
    v ∈ characterWeightSpaceValue (ρ.toRepresentation.comp T.subtype) χ ↔
      ∀ X : 𝔱, realDifferential (E := E) ρ.toRepresentation
        (LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype X) v = characterDifferentialValue χ X • v := by
  have hs := smooth_representation (E := E) ρ
  refine ⟨fun hv => weight_eigenvector _ hs emb.1.1 χ v hv, ?_⟩
  intro hv
  obtain ⟨b, ψ, hb⟩ := representation_weight_basis ρ emb
  let P (X : 𝔱) := realDifferential (E := E) ρ.toRepresentation (LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype X)
  have hd (i : Fin (Module.finrank ℂ V)) (X : 𝔱) : P X (b i) =
      characterDifferentialValue (ψ i) X • b i :=
    weight_eigenvector _ hs emb.1.1 _ _ ((GeoEleven.mem_characterWeightSpace _ _ _).mpr (hb i)) X
  have hψ (i : Fin (Module.finrank ℂ V)) (hi : b.repr v i ≠ 0) : ψ i = χ := by
    apply differential_injective
    ext X
    apply mul_right_cancel₀ hi
    have h := coord_eigenvector b P (fun i X => characterDifferentialValue (ψ i) X) hd i X v
    rw [show P X v = _ from hv X, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    exact h.symm
  apply (GeoEleven.mem_characterWeightSpace _ _ _).mpr
  intro t
  change ρ (t : G) v = (characterHomValue χ t : ℂ) • v
  apply b.repr.injective
  ext i
  rw [coord_eigenvector b (fun t : T => ρ (t : G)) (fun i t => (characterHomValue (ψ i) t : ℂ))
    hb i t v, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hi : b.repr v i = 0
  · rw [hi, mul_zero, mul_zero]
  · rw [hψ i hi]

end Weights

section ComplexEigenvectors

variable {F W : Type*} [AddCommGroup F] [Module ℝ F]
  [AddCommGroup W] [Module ℂ W]

private theorem complex_eigenvector
    (P : space F →ₗ[ℂ] W) (lam : space F →ₗ[ℂ] ℂ) (v : W)
    (h : ∀ x : F, P ((1 : ℂ) ⊗ₜ[ℝ] x) = lam ((1 : ℂ) ⊗ₜ[ℝ] x) • v) :
    ∀ x : space F, P x = lam x • v := by
  have hl : P = (LinearMap.toSpanSingleton ℂ W v).comp lam := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    have he : a ⊗ₜ[ℝ] x = a • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
      change a ⊗ₜ[ℝ] x = a • ((1 : ℂ) ⊗ₜ[ℝ] x)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul]
    exact congrArg (a • ·) (h x)
  intro x
  exact LinearMap.congr_fun hl x

end ComplexEigenvectors

section RootComparison

open private complexAdjoint from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {T : Subgroup G} [IsMulCommutative T] [ChartedSpace U T] [LieGroup 𝓘(ℝ, U) ∞ T]
  [CompactSpace T] [ConnectedSpace T] [SecondCountableTopology T]

local notation "L" => GroupLieAlgebra 𝓘(ℝ, E) G
local instance : LieRing L := TangentLie.tangentLieRingValue
local instance : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue
local notation "𝔱" => TangentSpace 𝓘(ℝ, U) (1 : T)

private theorem adjoint_eigenvector_iff (core : InnerProductSpace.Core ℂ (space L))
    (ρ : letI := core.toNormedAddCommGroup
         letI := InnerProductSpace.ofCore core.toCore
         AN06.Groups.UnitaryRepresentation T (space L))
    (hρ : letI := core.toNormedAddCommGroup
          letI := InnerProductSpace.ofCore core.toCore
          ∀ (t : T) (a : ℂ) (x : L),
            ρ t (a ⊗ₜ[ℝ] x) = a ⊗ₜ[ℝ] Adjoint.adjointLinearValue (E := E) (t : G) x)
    (hf : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, E) ∞ (T.subtype : T → G))
    (α : SmoothCharacterValue U T) (v : space L) :
    v ∈ HighestCharacters.adjointWeightSpace (E := E) α ↔
      ∀ X : 𝔱, ⁅ofReal L (LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype X), v⁆ =
        characterDifferentialValue α X • v := by
  letI : InnerProductSpace.Core ℂ (ℂ ⊗[ℝ] E) := core
  letI := core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore core.toCore
  letI : CommGroup T := { (inferInstance : Group T) with
    mul_comm := isMulCommutative_iff.mp inferInstance }
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ E›
  letI : FiniteDimensional ℂ (space L) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] L))
  have heq (t : T) (w : space L) : ρ t w = complexAdjoint (E := E) (t : G) w := by
    apply LinearMap.congr_fun
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    exact hρ t a x
  have hs (w : space L) : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, space L) ∞ (fun t => ρ t w) := by
    simp_rw [heq]
    exact complexAdjoint_smooth T.subtype hf w
  have hder (X : 𝔱) : mfderiv 𝓘(ℝ, U) 𝓘(ℝ, space L) (fun t => ρ t v) 1 X =
      ⁅ofReal L (LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype X), v⁆ := by
    have eqOrbit : (fun t : T => ρ t v) = fun t : T => complexAdjoint (E := E) (t : G) v :=
      funext fun t => heq t v
    refine (congrArg (fun q : T → space L =>
      (show U →L[ℝ] space L from mfderiv 𝓘(ℝ, U) 𝓘(ℝ, space L) q 1) X) eqOrbit).trans ?_
    exact (complexAdjoint_differential T.subtype hf v X).trans (lie_ofReal _ _).symm
  rw [HighestCharacters.mem_adjointWeightSpace_iff]
  have h := GeoEleven.TorusWeightDecomposition.mem_weightSpace_iff_derived ρ hs α v
  rw [GeoEleven.mem_characterWeightSpace] at h
  simp_rw [hder] at h
  change (∀ t : T, ρ t v = _) ↔ _ at h
  change (∀ t : T, complexAdjoint (E := E) (t : G) v = _) ↔ _
  simpa only [heq] using h

end RootComparison


section SimpleRestriction

variable {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

local notation "L" => GroupLieAlgebra 𝓘(ℝ, E) G
local instance : LieRing L := TangentLie.tangentLieRingValue
local instance : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue
local notation "Z" => LieAlgebra.center ℝ L
local notation "D" => LieAlgebra.derivedSeries ℝ L 1

private theorem simple_restriction
    (split : IsCompl Z D) (ρ : Representation ℂ G V)
    (hs : IsSmooth (E := E) ρ) (hi : ρ.IsIrreducible) :
    let d := RepresentationDifferential.complexDifferentialLieHom ρ hs
    ReductiveModules.IsSimple d ∧
      ReductiveModules.IsSimple (ReductiveModules.restrict (centerDerivedEquiv split) d) ∧
      ∃ ζ : space Z →ₗ[ℂ] ℂ, ReductiveModules.HasCentralCharacter (centerDerivedEquiv split) d ζ := by
  try dsimp only
  let d := RepresentationDifferential.complexDifferentialLieHom ρ hs
  have h : ReductiveModules.IsSimple d := by
    letI := LieRingModule.compLieHom V d
    change IsSimpleOrder (LieSubmodule ℂ (space L) V)
    exact (DerivedRepresentation.irreducible_iff ρ hs fun _ _ => rfl).mp hi
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ E›
  obtain ⟨⟨ζ, hζ, _⟩, hs⟩ := ReductiveModules.simple_restriction (centerDerivedEquiv split) d h
  exact ⟨h, hs, ζ, hζ⟩

end SimpleRestriction

open private central_bracket from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ReductiveModules

universe uE uG uV uW

set_option maxHeartbeats 1600000 in
theorem compactHighestNecessity_conditional
    (dominance : torusDominanceType.{uE, uG}) :
    compactHighestNecessityType.{uE, uG, uV, uW} := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _
  try dsimp only
  intro T hT
  try dsimp only
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ E›
  let Z := LieAlgebra.center ℝ L
  let D := LieAlgebra.derivedSeries ℝ L 1
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  letI : IsMulCommutative T := ⟨⟨hT.1.2.2⟩⟩
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  obtain ⟨A, hA, hZ, atlas, grp, emb, e, he, j, hj, decomp, r, hr, c, hc, _, directions⟩ :=
    dominance (V := E) T hT
  let U : Submodule ℝ E := A.toSubmodule
  letI : ChartedSpace U T := atlas
  letI : LieGroup 𝓘(ℝ, U) ∞ T := grp
  letI : SecondCountableTopology T := emb.2.secondCountableTopology
  let F := TangentSpace 𝓘(ℝ, U) (1 : T)
  let H := complexSubalgebra (A.comap D.incl)
  let δ (χ : SmoothCharacterValue U T) := complexCharacterDifferentialValue χ
  let k := ((e.symm.toLinearMap).comp (centerInclusion A hZ)).baseChange ℂ
  let p := (map A.incl).toLinearMap.comp (e.toLinearMap.baseChange ℂ)
  have hpj (h : H) : p (j h) = map D.incl (h : space D) := hj h
  have hpk (z : space Z) : p (k z) = map Z.incl z := by
    suffices p.comp k = (map Z.incl).toLinearMap from LinearMap.congr_fun this z
    apply TensorProduct.AlgebraTensorModule.ext
    intro a z
    change a ⊗ₜ[ℝ] ((e (e.symm ⟨z.val, hZ z.prop⟩) : A) : L) = a ⊗ₜ[ℝ] (z : L)
    rw [e.apply_symm_apply]
  obtain ⟨_, _, _, _, split, _, _, hss⟩ :=
    C05.CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := E) (G := G)
  obtain ⟨A', hA', _, _, _, _, _, cartan, atlas', grp', _, _, _, _, _, _, core, _,
    adρ, hadρ, _, _, _, _, _, _⟩ := C05.AdjointWeights.adjointWeights (E := E) T hT
  have hAA : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  have hcart : H.IsCartanSubalgebra := by
    change (complexSubalgebra (A.comap D.incl)).IsCartanSubalgebra
    rw [← hAA]
    exact cartan
  letI := hcart
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1.2.2 }
  have heig (α : SmoothCharacterValue U T) (v : space L) :
      v ∈ HighestCharacters.adjointWeightSpace (E := E) α ↔
        ∀ X : F, ⁅p (((1 : ℂ) ⊗ₜ[ℝ] X)), v⁆ = δ α (((1 : ℂ) ⊗ₜ[ℝ] X)) • v := by
    rw [adjoint_eigenvector_iff core adρ hadρ emb.1.1]
    constructor <;> intro hv X <;>
      simpa only [show p (((1 : ℂ) ⊗ₜ[ℝ] X)) = ofReal L (e X : L) from rfl, he,
        show δ α (((1 : ℂ) ⊗ₜ[ℝ] X)) = characterDifferentialValue α X from
          by simpa only [one_mul] using GeoEleven.complexCharacterDifferential_tmul α 1 X] using hv X
  have hcomplex (α : SmoothCharacterValue U T) (v : space L) :
      v ∈ HighestCharacters.adjointWeightSpace (E := E) α ↔
        ∀ X : space F, ⁅p X, v⁆ = δ α X • v := by
    constructor
    · intro h X
      let P := -((LieAlgebra.ad ℂ (space L) v).comp p)
      have hP (a : space F) : P a = ⁅p a, v⁆ := lie_skew (p a) v
      exact (hP X).symm.trans
        (complex_eigenvector P (δ α) v (fun a => (hP _).trans ((heig α v).mp h a)) X)
    · exact fun h => (heig α v).mpr fun X => h (((1 : ℂ) ⊗ₜ[ℝ] X))
  have hcenter (z : space Z) (v : space L) : ⁅map Z.incl z, v⁆ = 0 := by
    rw [← split_center split]
    exact central_bracket (centerDerivedEquiv split) z v
  have hroot (α : HighestCharacters.roots (E := E) U T) :
      (rootSpace_value H (r α).val).map (map D.incl).toLinearMap =
        HighestCharacters.adjointWeightSpace (E := E) α.val := by
    have hk (z : space Z) : δ α.val (k z) = 0 := by
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp α.prop.2
      apply smul_left_injective ℂ hv0
      have hv' := (hcomplex α.val v).mp hv (k z)
      rw [hpk, hcenter] at hv'
      simpa using hv'.symm
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      apply (hcomplex α.val _).mpr
      intro X
      obtain ⟨⟨z, h⟩, hX, _⟩ := decomp X
      change X = k z + j h at hX
      have hw' := (LieAlgebrasAndRepresentations.mem_rootSpace H (r α).val w).mp hw h
      rw [hX, map_add, add_lie, hpk, hpj, hcenter, zero_add, map_add, hk, zero_add]
      calc
        ⁅map D.incl (h : space D), map D.incl w⁆ = map D.incl ⁅(h : space D), w⁆ :=
          ((map D.incl).map_lie _ _).symm
        _ = δ α.val (j h) • map D.incl w := by
          rw [hw', map_smul]
          exact congrArg (· • map D.incl w) (LinearMap.congr_fun (hr α) h)
    · intro hv
      have hnonzero : ∃ X : F, characterDifferentialValue α.val X ≠ 0 := by
        by_contra! h
        apply (r α).prop.1
        rw [hr]
        have hδ : δ α.val = 0 := by
          apply TensorProduct.AlgebraTensorModule.ext
          intro a X
          rw [GeoEleven.complexCharacterDifferential_tmul, h, mul_zero]
          rfl
        change (δ α.val).comp j = 0
        rw [hδ, LinearMap.zero_comp]
      obtain ⟨X, hX⟩ := hnonzero
      have hw := bracket_mem_derived (e X : L) v
      have hv' := (heig α.val v).mp hv X
      change ⁅ofReal L (e X : L), v⁆ = _ at hv'
      rw [GeoEleven.complexCharacterDifferential_tmul, one_mul] at hv'
      rw [hv'] at hw
      have hvD := (complexSubalgebra D.toLieSubalgebra).smul_mem
        (characterDifferentialValue α.val X)⁻¹ hw
      rw [smul_smul, inv_mul_cancel₀ hX, one_smul] at hvD
      obtain ⟨w, hw⟩ := hvD
      change map D.incl w = v at hw
      refine ⟨w, (LieAlgebrasAndRepresentations.mem_rootSpace H (r α).val w).mpr fun h => ?_, hw⟩
      apply scalarExtension_injective D.incl Subtype.val_injective
      calc
        map D.incl ⁅(h : space D), w⁆ = ⁅map D.incl (h : space D), map D.incl w⁆ :=
          (map D.incl).map_lie _ _
        _ = ⁅p (j h), v⁆ := congrArg₂ (fun a b : space L => ⁅a, b⁆) (hpj h).symm hw
        _ = δ α.val (j h) • v := (hcomplex α.val v).mp hv (j h)
        _ = map D.incl ((r α).val h • w) := by
          rw [map_smul, hw]
          exact congrArg (· • v) (LinearMap.congr_fun (hr α) h).symm
  refine ⟨A, hA, hZ, atlas, grp, emb, e, he, j, hj, fun x hx => ?_⟩
  obtain ⟨φ, hφ, _, hpos, _, hdom⟩ := directions x hx
  let simpleCoroot (α : HighestCharacters.simpleRoots (E := E) x) :=
    c ⟨α.val, α.prop.1.1⟩
  have annihilation (P : space L → Prop) (hzero : P 0) :
      (∀ α ∈ HighestCharacters.positiveRoots (E := E) x,
        ∀ y ∈ HighestCharacters.adjointWeightSpace (E := E) α, P y) ↔
      (∀ β : Module.Dual ℂ H, 0 < φ β → ∀ z ∈ rootSpace_value H β, P (map D.incl z)) := by
    constructor
    · intro ha β hβ z hz
      by_cases htriv : rootSpace_value H β = ⊥
      · rw [htriv, Submodule.mem_bot] at hz
        simpa only [hz, map_zero] using hzero
      · have hn : β ≠ 0 := by
          intro eq
          simpa [eq] using hβ
        let α := r.symm ⟨β, hn, htriv⟩
        have hrα : (r α).val = β := congrArg Subtype.val (r.apply_symm_apply ⟨β, hn, htriv⟩)
        have hα : α.val ∈ HighestCharacters.positiveRoots (E := E) x :=
          (hpos α).mpr ⟨(r α).prop, hrα.symm ▸ hβ⟩
        apply ha _ hα
        rw [← hroot α, hrα]
        exact ⟨z, hz, rfl⟩
    · intro ha α hα y hy
      let a : HighestCharacters.roots (E := E) U T := ⟨α, hα.1⟩
      have hα' := ((hpos a).mp hα).2
      rw [← hroot a] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ha (r a).val hα' z hz
  have diff_inj : Function.Injective δ := by
    intro χ ψ h
    apply differential_injective
    ext X
    have hx' := LinearMap.congr_fun h (((1 : ℂ) ⊗ₜ[ℝ] X))
    simpa only [show δ χ (((1 : ℂ) ⊗ₜ[ℝ] X)) = _ from by
      simpa only [one_mul] using GeoEleven.complexCharacterDifferential_tmul χ 1 X,
      show δ ψ (((1 : ℂ) ⊗ₜ[ℝ] X)) = _ from by
      simpa only [one_mul] using GeoEleven.complexCharacterDifferential_tmul ψ 1 X] using hx'
  have char_inj (χ ψ : SmoothCharacterValue U T)
      (hz : ∀ z, δ χ (k z) = δ ψ (k z)) (hH : ∀ h, δ χ (j h) = δ ψ (j h)) : χ = ψ := by
    apply diff_inj
    apply LinearMap.ext
    intro X
    obtain ⟨⟨z, h⟩, hX, _⟩ := decomp X
    change X = k z + j h at hX
    rw [hX, map_add, map_add, hz, hH]
  refine ⟨simpleCoroot, ?_, ?_⟩
  · intro V _ _ _ ρ hirr
    have hs := smooth_representation (E := E) ρ
    let ρ' := ρ.toRepresentation
    let d := RepresentationDifferential.complexDifferentialLieHom ρ' hs
    let s := ReductiveModules.restrict (centerDerivedEquiv split) d
    have hs_eval (a : space D) (v : V) : s a v = complexDifferential ρ' (map D.incl a) v := by
      change d ((ReductiveModules.split (centerDerivedEquiv split)).symm (0, a)) v = _
      rw [split_derived]
      rfl
    obtain ⟨_, hsimple, ζ, hζ⟩ := simple_restriction split ρ' hs hirr
    letI := LieRingModule.compLieHom V s
    letI := LieModule.compLieHom V s
    letI : IsSimpleOrder (LieSubmodule ℂ (space D) V) := hsimple
    obtain ⟨lam, v, hv, ⟨hvCartan, hvPos⟩, hdom', hLam, hline⟩ :=
      SimpleHighestWeights.simple_highest_weight hss H φ hφ V
    have algebraic_eigen (w : V) (h : ∀ a : H, s a w = lam a • w) (X : space F) :
        d (p X) w = (ζ (Classical.choose (decomp X)).1 +
          lam (Classical.choose (decomp X)).2) • w := by
      obtain ⟨hX, _⟩ := Classical.choose_spec (decomp X)
      change X = k (Classical.choose (decomp X)).1 + j (Classical.choose (decomp X)).2 at hX
      conv_lhs => rw [hX]
      rw [map_add, map_add, LinearMap.add_apply, hpk, hpj, add_smul, ← split_center split]
      exact congrArg₂ (· + ·) (hζ _ _) ((hs_eval _ _).symm.trans (h _))
    obtain ⟨b, ψ, hb⟩ := representation_weight_basis ρ emb
    let P (X : F) := realDifferential (E := E) ρ' (LieGroups.groupHomDifferentialValue T.subtype X)
    have hpR (X : F) : d (p (((1 : ℂ) ⊗ₜ[ℝ] X))) = P X := by
      change d (ofReal L (e X : L)) = _
      rw [he]
      change complexDifferential ρ' ((1 : ℂ) ⊗ₜ[ℝ] _) = _
      exact (RepresentationDifferential.complexDifferential_tmul
        ρ' 1 (LieGroups.groupHomDifferentialValue T.subtype X)).trans (one_smul ℂ _)
    have hbd (i : Fin (Module.finrank ℂ V)) (X : F) : P X (b i) =
        characterDifferentialValue (ψ i) X • b i :=
      weight_eigenvector _ hs emb.1.1 _ _ ((GeoEleven.mem_characterWeightSpace _ _ _).mpr (hb i)) X
    obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
      by_contra! hz
      exact hv (b.repr.injective (by ext i; simpa using hz i))
    let χ := ψ i
    have heχ (X : F) : P X v = characterDifferentialValue χ X • v := by
      have ha := algebraic_eigen v hvCartan (((1 : ℂ) ⊗ₜ[ℝ] X))
      rw [hpR] at ha
      have hb' := coord_eigenvector b P (fun i X => characterDifferentialValue (ψ i) X) hbd i X v
      rw [ha, map_smul, Finsupp.smul_apply, smul_eq_mul] at hb'
      rw [ha, mul_right_cancel₀ hi hb']
    have hvχ := (representation_weight_iff ρ emb χ v).mpr heχ
    have weight_complex (ψ : SmoothCharacterValue U T) (w : V)
        (h : w ∈ characterWeightSpaceValue (ρ'.comp T.subtype) ψ) (X : space F) :
        d (p X) w = δ ψ X • w := by
      let ev : Module.End ℂ V →ₗ[ℂ] V := LinearMap.applyₗ (R := ℂ) w
      exact complex_eigenvector (ev.comp (d.toLinearMap.comp p)) (δ ψ) w
        (fun a => by
          change d (p (((1 : ℂ) ⊗ₜ[ℝ] a))) w = _
          rw [hpR]
          have hδ : δ ψ ((1 : ℂ) ⊗ₜ[ℝ] a) = characterDifferentialValue ψ a :=
            (GeoEleven.complexCharacterDifferential_tmul ψ 1 a).trans (one_mul _)
          exact ((representation_weight_iff ρ emb ψ w).mp h a).trans (congrArg (· • w) hδ.symm)) X
    have centerχ (ψ : SmoothCharacterValue U T) (w : V) (hw : w ≠ 0)
        (h : w ∈ characterWeightSpaceValue (ρ'.comp T.subtype) ψ) (z : space Z) :
        ζ z = δ ψ (k z) := by
      apply smul_left_injective ℂ hw
      have hs := (hζ z w).symm
      rw [split_center, ← hpk] at hs
      exact hs.trans (weight_complex ψ w h (k z))
    have derivedχ (ψ : SmoothCharacterValue U T) (w : V)
        (h : w ∈ characterWeightSpaceValue (ρ'.comp T.subtype) ψ) (a : H) :
        s a w = δ ψ (j a) • w := by
      rw [hs_eval]
      exact (congrArg (fun q => d q w) (hpj a)).symm.trans (weight_complex ψ w h (j a))
    have hχLam : (δ χ).comp j = lam := by
      ext a
      exact smul_left_injective ℂ hv ((derivedχ χ v hvχ a).symm.trans (hvCartan a))
    have hχpos := (annihilation (fun q => d q v = 0) (by simp)).mpr
      (fun β hb z hz => (hs_eval z v).symm.trans (hvPos β hb z hz))
    have hχhigh : HighestCharacters.IsHighestCharacter (E := E) x ρ' χ :=
      ⟨v, hvχ, hv, hχpos⟩
    refine ⟨χ, hχhigh, ?_, (hdom χ).mpr (hχLam.symm ▸ hdom'), ?_, v, hv, ?_, ?_⟩
    · rintro ψ ⟨w, hw, hw0, hpos'⟩
      have hLam' : (δ ψ).comp j = lam := hLam _ w hw0
        ⟨derivedχ ψ w hw, fun β hb y hy =>
          (hs_eval y w).trans ((annihilation (fun q => d q w = 0) (by simp)).mp hpos' β hb y hy)⟩
      exact char_inj ψ χ (fun z => (centerχ ψ w hw0 hw z).symm.trans (centerχ χ v hv hvχ z))
        (fun h => LinearMap.congr_fun (hLam'.trans hχLam.symm) h)
    · intro z w
      exact (congrArg (fun q => d q w) (split_center split z)).symm.trans
        ((hζ z w).trans (congrArg (· • w) (centerχ χ v hv hvχ z)))
    · intro w
      constructor
      · rintro ⟨hw, hpos'⟩
        apply (hline w).mp
        refine ⟨?_, fun β hb y hy =>
          (hs_eval y w).trans ((annihilation (fun q => d q w = 0) (by simp)).mp hpos' β hb y hy)⟩
        intro h
        exact (derivedχ χ w hw h).trans (congrArg (· • w) (LinearMap.congr_fun hχLam h))
      · rintro ⟨a, rfl⟩
        exact ⟨Submodule.smul_mem _ _ hvχ, fun α ha y hy => by
          change d y (a • v) = _
          rw [map_smul, hχpos α ha y hy, smul_zero]⟩
    · intro h
      exact (hs_eval _ _).symm.trans (derivedχ χ v hvχ h)
  · intro V _ _ _ W _ _ _ ρ σ hiρ hiσ χ ψ hχ hψ
    have hρ := smooth_representation (E := E) ρ
    have hσ := smooth_representation (E := E) σ
    let eSplit := centerDerivedEquiv split
    let dρ := RepresentationDifferential.complexDifferentialLieHom ρ.toRepresentation hρ
    let dσ := RepresentationDifferential.complexDifferentialLieHom σ.toRepresentation hσ
    let sρ := ReductiveModules.restrict eSplit dρ
    let sσ := ReductiveModules.restrict eSplit dσ
    obtain ⟨hSimpleρ, hsρ, ζρ, hζρ⟩ := simple_restriction split ρ.toRepresentation hρ hiρ
    obtain ⟨hSimpleσ, hsσ, ζσ, hζσ⟩ := simple_restriction split σ.toRepresentation hσ hiσ
    letI := LieRingModule.compLieHom V sρ
    letI := LieModule.compLieHom V sρ
    letI := LieRingModule.compLieHom W sσ
    letI := LieModule.compLieHom W sσ
    letI : IsSimpleOrder (LieSubmodule ℂ (space D) V) := hsρ
    letI : IsSimpleOrder (LieSubmodule ℂ (space D) W) := hsσ
    have hsρ_eval (y : space D) (v : V) : sρ y v = dρ (map D.incl y) v := by
      change dρ ((ReductiveModules.split eSplit).symm (0, y)) v = _
      rw [split_derived]
    have hsσ_eval (y : space D) (v : W) : sσ y v = dσ (map D.incl y) v := by
      change dσ ((ReductiveModules.split eSplit).symm (0, y)) v = _
      rw [split_derived]
    obtain ⟨v, hvw, hv, hvpos⟩ := hχ
    obtain ⟨w, hww, hw, hwpos⟩ := hψ
    have hχeig (X : space F) : dρ (p X) v = δ χ X • v := by
      let ev : Module.End ℂ V →ₗ[ℂ] V := LinearMap.applyₗ (R := ℂ) v
      apply complex_eigenvector (ev.comp (dρ.toLinearMap.comp p)) (δ χ) v
      intro a
      change dρ (ofReal L (e a : L)) v = _
      rw [he]
      change complexDifferential ρ.toRepresentation ((1 : ℂ) ⊗ₜ[ℝ] _) v = _
      have hh := RepresentationDifferential.complexDifferential_tmul (E := E)
        ρ.toRepresentation 1 (LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype a)
      have hd := GeoEleven.complexCharacterDifferential_tmul χ 1 a
      exact (congrArg (fun f : Module.End ℂ V => f v) (hh.trans (one_smul ℂ _))).trans
        ((weight_eigenvector _ hρ emb.1.1 _ _ hvw a).trans
          (congrArg (· • v) ((hd.trans (one_mul _)).symm)))
    have hψeig (X : space F) : dσ (p X) w = δ ψ X • w := by
      let ev : Module.End ℂ W →ₗ[ℂ] W := LinearMap.applyₗ (R := ℂ) w
      apply complex_eigenvector (ev.comp (dσ.toLinearMap.comp p)) (δ ψ) w
      intro a
      change dσ (ofReal L (e a : L)) w = _
      rw [he]
      change complexDifferential σ.toRepresentation ((1 : ℂ) ⊗ₜ[ℝ] _) w = _
      have hh := RepresentationDifferential.complexDifferential_tmul (E := E)
        σ.toRepresentation 1 (LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype a)
      have hd := GeoEleven.complexCharacterDifferential_tmul ψ 1 a
      exact (congrArg (fun f : Module.End ℂ W => f w) (hh.trans (one_smul ℂ _))).trans
        ((weight_eigenvector _ hσ emb.1.1 _ _ hww a).trans
          (congrArg (· • w) ((hd.trans (one_mul _)).symm)))
    have hzχ (z : space Z) : ζρ z = δ χ (k z) := by
      apply smul_left_injective ℂ hv
      have hs := (hζρ z v).symm
      rw [split_center, ← hpk] at hs
      exact hs.trans (hχeig (k z))
    have hzψ (z : space Z) : ζσ z = δ ψ (k z) := by
      apply smul_left_injective ℂ hw
      have hs := (hζσ z w).symm
      rw [split_center, ← hpk] at hs
      exact hs.trans (hψeig (k z))
    have hvEq : HighestEquations H φ ((δ χ).comp j) v := by
      refine ⟨fun h => (hsρ_eval h v).trans ?_, fun β hb z hz => ?_⟩
      · rw [← hpj]
        exact hχeig (j h)
      · exact (hsρ_eval z v).trans ((annihilation (fun q => dρ q v = 0) (by simp)).mp hvpos β hb z hz)
    have hwEq : HighestEquations H φ ((δ ψ).comp j) w := by
      refine ⟨fun h => (hsσ_eval h w).trans ?_, fun β hb z hz => ?_⟩
      · rw [← hpj]
        exact hψeig (j h)
      · exact (hsσ_eval z w).trans ((annihilation (fun q => dσ q w = 0) (by simp)).mp hwpos β hb z hz)
    have hweights := SimpleHighestWeights.simple_equiv_iff_highest_weight_eq hss H φ hφ V W
      ((δ χ).comp j) ((δ ψ).comp j) v w hv hvEq hw hwEq
    have hsemisimple :
        ReductiveModules.Isomorphic sρ sσ ↔ (δ χ).comp j = (δ ψ).comp j := by
      rw [← hweights]
      constructor
      · rintro ⟨A, hA⟩
        exact ⟨{ A with map_lie' := fun {y x} => hA y x }⟩
      · rintro ⟨A⟩
        exact ⟨A.toLinearEquiv, fun y x => A.map_lie y x⟩
    have hiso := ReductiveModules.isomorphic_iff eSplit dρ dσ ζρ ζσ hSimpleρ hSimpleσ hζρ hζσ
    constructor
    · rintro ⟨⟨A, hA⟩⟩
      have hA' := (DerivedRepresentation.intertwines_iff
        ρ.toRepresentation σ.toRepresentation hρ hσ A.toLinearMap).mp hA
      obtain ⟨hz, hs⟩ := hiso.mp ⟨A, hA'⟩
      exact char_inj χ ψ (fun z => (hzχ z).symm.trans (hz ▸ hzψ z))
        (fun h => LinearMap.congr_fun (hsemisimple.mp hs) h)
    · intro eq
      have hz : ζρ = ζσ := by
        apply LinearMap.ext
        intro z
        rw [hzχ, hzψ, eq]
      obtain ⟨A, hA⟩ := hiso.mpr ⟨hz, hsemisimple.mpr (by rw [eq])⟩
      exact ⟨⟨A, (DerivedRepresentation.intertwines_iff
        ρ.toRepresentation σ.toRepresentation hρ hσ A.toLinearMap).mpr hA⟩⟩

end

end GeoEleven.D03.CompactHighestNecessity

universe v8_closure_9aa2ca782d986c2e_u0 v8_closure_9aa2ca782d986c2e_u1 v8_closure_9aa2ca782d986c2e_u2 v8_closure_9aa2ca782d986c2e_u3
theorem _root_.«GeoEleven».«D03».«CompactHighestNecessity».«compactHighestNecessity» : _root_.«Specs».«GeoEleven».«D03».«CompactHighestNecessity».«compactHighestNecessityType».{v8_closure_9aa2ca782d986c2e_u0, v8_closure_9aa2ca782d986c2e_u1, v8_closure_9aa2ca782d986c2e_u2, v8_closure_9aa2ca782d986c2e_u3} :=
  @_root_.«GeoEleven».«D03».«CompactHighestNecessity».«compactHighestNecessity_conditional».{v8_closure_9aa2ca782d986c2e_u0, v8_closure_9aa2ca782d986c2e_u1, v8_closure_9aa2ca782d986c2e_u2, v8_closure_9aa2ca782d986c2e_u3} (@_root_.«GeoEleven».«D03».«TorusDominance».«torusDominance».{v8_closure_9aa2ca782d986c2e_u0, v8_closure_9aa2ca782d986c2e_u1})
