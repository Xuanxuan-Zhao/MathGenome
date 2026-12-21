import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylGeneration
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylChambers
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.WeylRegularStabilizer
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootDatum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.MirrorChambers
import Mathlib.Analysis.Convex.Combination
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Homeomorph.Lemmas

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.WeylChambers
open Set
open scoped BigOperators ContDiff Manifold TensorProduct

namespace GeoEleven.C05

open Specs.GeoEleven
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.PeriodNormalization
open Specs.GeoEleven.WeylDefs
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.C05.WeylChambers (weylChambersType)
open Specs.GeoEleven.C05.WeylGeneration (weylGenerationType)
open Specs.GeoEleven.C05.WeylRegularStabilizer (IsRootRegularValue)
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)
open GeoEleven.D01.MirrorChambers (regularSet)

open private dense_regularSet from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.MirrorChambers
open private complexAdjoint complexAdjoint_smooth complexAdjoint_differential lie_ofReal
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights
open private weight_eq_of_eigenvector from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootSpaces

private theorem fixedPointInConvexSet
    {W A : Type*} [Group W] [Finite W] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (act : W →* (A ≃ₗᵢ[ℝ] A)) (w : W) {C : Set A}
    (hC : Convex ℝ C) (hPreserve : MapsTo (act w) C C) {x : A} (hx : x ∈ C) :
    ∃ y ∈ C, act w y = y := by
  classical
  let n := orderOf w
  have hn : 0 < n := orderOf_pos w
  let orbit (k : ℕ) := act (w ^ k) x
  have hStep (k : ℕ) : orbit (k + 1) = act w (orbit k) := by
    simp [orbit, pow_succ']
  have hZero : orbit 0 = x := by simp [orbit]
  have hLast : orbit n = orbit 0 := by simp only [orbit, n, pow_orderOf_eq_one, pow_zero]
  have hMem (k : ℕ) : orbit k ∈ C := by
    induction k with
    | zero => simpa only [hZero] using hx
    | succ k ih => exact hStep k ▸ hPreserve ih
  let y := (Finset.range n).centerMass (fun _ => (1 : ℝ)) orbit
  refine ⟨y, hC.centerMass_mem (fun _ _ => zero_le_one) ?_ (fun k _ => hMem k), ?_⟩
  · simpa using (Nat.cast_pos (α := ℝ)).2 hn
  · have hSum : (∑ k ∈ Finset.range n, orbit (k + 1)) =
        ∑ k ∈ Finset.range n, orbit k := by
      apply add_right_cancel (b := orbit 0)
      rw [← Finset.sum_range_succ', Finset.sum_range_succ, hLast]
    change (act w).toLinearEquiv.toLinearMap y = y
    simp only [y, Finset.centerMass, map_smul, one_smul, map_sum]
    change _ • (∑ k ∈ Finset.range n, act w (orbit k)) = _
    rw [← hSum]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => (hStep k).symm)

private theorem generateFromChambers
    {W A R : Type*} [Group W] [Finite W] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [Finite R] (forms : R → A →ₗ[ℝ] ℝ)
    (act : W →* (A ≃ₗᵢ[ℝ] A)) (s : R → W) (hForms : ∀ i, forms i ≠ 0)
    (hMirror : ∀ w i, ∃ j, act w '' ((forms i).ker : Set A) = (forms j).ker)
    (hConvex : ∀ x ∈ regularSet forms, Convex ℝ (connectedComponentIn (regularSet forms) x))
    (hTrans : ∀ x ∈ regularSet forms, ∀ y ∈ regularSet forms,
      ∃ v ∈ Subgroup.closure (range s),
        act v '' connectedComponentIn (regularSet forms) x =
          connectedComponentIn (regularSet forms) y)
    (hFree : ∀ x ∈ regularSet forms, ∀ w : W, act w x = x → w = 1) :
    Subgroup.closure (range s) = ⊤ := by
  have hReg (w : W) : MapsTo (act w) (regularSet forms) (regularSet forms) := by
    intro x hx i hi
    obtain ⟨j, hj⟩ := hMirror w⁻¹ i
    have hm : act w⁻¹ (act w x) ∈ ((forms j).ker : Set A) := by
      rw [← hj]
      exact mem_image_of_mem (act w⁻¹) (LinearMap.mem_ker.mpr hi)
    have he : act w⁻¹ (act w x) = x := by
      change (act w⁻¹ * act w) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [he] at hm
    exact hx j (LinearMap.mem_ker.mp hm)
  have hRegImage (w : W) : act w '' regularSet forms = regularSet forms := by
    apply (hReg w).image_subset.antisymm
    intro z hz
    refine ⟨act w⁻¹ z, hReg w⁻¹ hz, ?_⟩
    change (act w * act w⁻¹) z = z
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  obtain ⟨x, hx⟩ := (dense_regularSet forms hForms).nonempty
  let C := connectedComponentIn (regularSet forms) x
  apply top_unique
  intro w _
  have hImage (v : W) :
      act v '' C = connectedComponentIn (regularSet forms) (act v x) := by
    have hh := (act v).toHomeomorph.image_connectedComponentIn hx
    change act v '' C = connectedComponentIn (act v '' regularSet forms) (act v x) at hh
    rwa [hRegImage] at hh
  obtain ⟨v, hv, hvC⟩ := hTrans x hx (act w x) (hReg w hx)
  have hwC : act w '' C = act v '' C := (hImage w).trans hvC.symm
  have hResidual : MapsTo (act (v⁻¹ * w)) C C := by
    intro z hz
    obtain ⟨q, hq, hqz⟩ := hwC ▸ mem_image_of_mem (act w) hz
    have he : act (v⁻¹ * w) z = q := by
      rw [map_mul]
      change act v⁻¹ (act w z) = q
      rw [← hqz]
      change (act v⁻¹ * act v) q = q
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    exact he.symm ▸ hq
  obtain ⟨y, hy, hyfix⟩ := fixedPointInConvexSet act (v⁻¹ * w) (hConvex x hx)
    hResidual (mem_connectedComponentIn hx)
  have he := hFree y (connectedComponentIn_subset _ _ hy) _ hyfix
  simpa only [inv_mul_eq_one.mp he] using hv

universe u v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The chamber theorem and the regular stabilizer theorem imply Weyl generation. -/
theorem weylGeneration_conditional (chambers : weylChambersType.{u,v}) :
    weylGenerationType.{u,v} := by
  classical
  intro V G _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro T hT
  let L := GroupLieAlgebra 𝓘(ℝ, V) G
  letI : LieRing L := TangentLie.tangentLieRingValue (E := V) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
  letI : CommGroup T := {Subgroup.toGroup T with mul_comm := hT.1.2.2}
  obtain ⟨A, hA, atlas, grp, hemb, e, he, core, ρ, hρ, ambient, hAmbient,
    restricted, hRestricted, act, s, hW, hR, hAct, hForms, hMirror,
    hReflect, hChamber, hTrans, _⟩ := chambers (V := V) T hT
  let U : Submodule ℝ V := A.toSubmodule
  letI : ChartedSpace U T := atlas
  letI : LieGroup 𝓘(ℝ, U) ∞ T := grp
  letI : SecondCountableTopology T := hemb.2.secondCountableTopology
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : NormedAddCommGroup (space L) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (space L) := InnerProductSpace.ofCore core.toCore
  let originalTopology : TopologicalSpace A := instTopologicalSpaceSubtype
  letI : NormedAddCommGroup A := restricted.toNormedAddCommGroup
  letI : InnerProductSpace ℝ A := InnerProductSpace.ofCore restricted.toCore
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ V›
  letI : FiniteDimensional ℂ (space L) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] L))
  let W := characterWeightSpaceValue (E := U) (unitaryToRepresentation ρ)
  let R := {χ : SmoothCharacterValue U T // χ ≠ 0 ∧ W χ ≠ ⊥}
  let forms : R → A →ₗ[ℝ] ℝ := fun χ => (realCharacterValue χ.val).comp e.symm.toLinearMap
  letI : Finite R := hR
  letI : Finite (WeylGroupValue T) := hW
  refine ⟨A, hA, atlas, grp, hemb, e, he, core, ρ, hρ, ambient, hAmbient,
    restricted, hRestricted, act, s, hW, hR, hAct, hForms, hMirror, hReflect, ?_⟩
  let innerTopology : TopologicalSpace A :=
    (restricted.toNormedAddCommGroup).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  -- The chamber premise uses the subtype topology. The invariant norm induces
  -- the same topology by finite dimensionality.
  have hTopology : originalTopology = innerTopology := by
    let idEquiv : U ≃ₗ[ℝ] A := LinearEquiv.refl ℝ U
    have h := (idEquiv.toContinuousLinearEquiv.toHomeomorph).induced_eq
    change TopologicalSpace.induced id innerTopology = originalTopology at h
    rw [induced_id] at h
    exact h.symm
  have hComponent (x : A) :
      @connectedComponentIn A originalTopology (regularSet forms) x =
        @connectedComponentIn A innerTopology (regularSet forms) x :=
    congrArg (fun topology => @connectedComponentIn A topology (regularSet forms) x) hTopology
  refine generateFromChambers forms act s hForms hMirror
    (fun x hx => by
      rw [← hComponent x]
      exact (hChamber x hx).2)
    (fun x hx y hy => by
      rw [← hComponent x, ← hComponent y]
      exact hTrans x hx y hy) ?_
  intro x hx w hw
  have hOrbit (z : space L) : (fun t : T => ρ t z) =
      fun t : T => complexAdjoint (E := V) (t : G) z := by
    funext t
    induction z using TensorProduct.inductionOn with
    | tmul a y => exact hρ t a y
    | add a b ha hb => simp only [map_add, ha, hb]
  have hSmooth (z : space L) :
      ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, space L) ∞ (fun t : T => ρ t z) := by
    rw [hOrbit]
    exact complexAdjoint_smooth (E := V) (core := core) T.subtype hemb.1.1 z
  have hDeriv (z : space L) (X : U) :
      mfderiv 𝓘(ℝ, U) 𝓘(ℝ, space L) (fun t : T => ρ t z) 1 X =
        ⁅ofReal L (e X : L), z⁆ := by
    rw [hOrbit]
    have hd := complexAdjoint_differential (E := V) (F := U) (core := core)
      T.subtype hemb.1.1 z X
    rw [← he X] at hd
    exact hd.trans (lie_ofReal (e X : L) z).symm
  have hRootRegular : IsRootRegularValue A x := by
    intro α hα hEigen
    obtain ⟨z, hz, hEigen⟩ := hEigen
    obtain ⟨b, χ, hχ⟩ := TorusWeightDecomposition.exists_weightBasis (E := U) ρ hSmooth
    let weight (i : Fin (Module.finrank ℂ (space L))) (a : A) :=
      characterDifferentialValue (χ i) (e.symm a)
    have hBasis (i : Fin (Module.finrank ℂ (space L))) (a : A) :
        LieAlgebra.ad ℂ (space L) (ofReal L (a : L)) (b.toBasis i) =
          weight i a • b.toBasis i := by
      have hd := (TorusWeightDecomposition.mem_weightSpace_iff_derived
        (E := U) ρ hSmooth (χ i) (b i)).mp (hχ i) (e.symm a)
      rw [hDeriv, e.apply_symm_apply] at hd
      exact hd
    obtain ⟨i, hi⟩ := weight_eq_of_eigenvector b.toBasis
      (fun a : A => LieAlgebra.ad ℂ (space L) (ofReal L (a : L))) weight hBasis α hz hEigen
    have hχne : χ i ≠ 0 := by
      intro hzero
      apply hα
      ext a
      have ha := congrFun hi a
      change characterDifferentialValue (χ i) (e.symm a) = α a at ha
      rw [hzero] at ha
      change mfderiv 𝓘(ℝ, U) 𝓘(ℝ, ℂ) (fun _ : T => (1 : ℂ)) (1 : T) (e.symm a) = _ at ha
      simpa only [mfderiv_const, zero_apply, LinearMap.zero_apply] using ha.symm
    let r : R := ⟨χ i, hχne, (Submodule.ne_bot_iff _).2 ⟨b i, hχ i, b.toBasis.ne_zero i⟩⟩
    intro hαx
    have ha := congrFun hi x
    change characterDifferentialValue (χ i) (e.symm x) = α x at ha
    rw [hαx] at ha
    apply hx r
    change (2 * Real.pi)⁻¹ * (characterDifferentialValue (χ i) (e.symm x)).im = 0
    rw [ha, Complex.zero_im, mul_zero]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (T.subgroupOf (Subgroup.normalizer (T : Set G))) w
  change act (weylGroupMkValue T g) x = x at hw
  have hfix : Adjoint.adjointLinearValue (E := V) (g : G) (x : L) = (x : L) :=
    (hAct g x).symm.trans (congrArg Subtype.val hw)
  have hStab := (WeylRegularStabilizer.regularStabilizer (E := V) T hT A hA x hRootRegular).2
  have hg : (g : G) ∈ T := by
    exact (congrArg (fun S : Set G => (g : G) ∈ S) hStab).mp hfix
  exact (QuotientGroup.eq_one_iff g).mpr hg

/-- The rank-one construction and the reduced datum together with Weyl generation. -/
theorem corootCocharactersAndRootReflections_conditional (chambers : weylChambersType.{u,v}) :
    Specs.GeoEleven.C05.WeylGeneration.corootCocharactersAndRootReflectionsType.{u,v} :=
  ⟨CompactCoroot.compactCoroot, weylGeneration_conditional chambers,
    CompactRootDatum.compactRootDatum⟩

end GeoEleven.C05

universe v8_closure_1b71c6a18b994078_u0 v8_closure_1b71c6a18b994078_u1
theorem _root_.«GeoEleven».«C05».«corootCocharactersAndRootReflections» : _root_.«Specs».«GeoEleven».«C05».«WeylGeneration».«corootCocharactersAndRootReflectionsType».{v8_closure_1b71c6a18b994078_u0, v8_closure_1b71c6a18b994078_u1} :=
  @_root_.«GeoEleven».«C05».«corootCocharactersAndRootReflections_conditional».{v8_closure_1b71c6a18b994078_u0, v8_closure_1b71c6a18b994078_u1} (@_root_.«GeoEleven».«C05».«weylChambers».{v8_closure_1b71c6a18b994078_u0, v8_closure_1b71c6a18b994078_u1})
theorem _root_.«GeoEleven».«C05».«weylGeneration» : _root_.«Specs».«GeoEleven».«C05».«WeylGeneration».«weylGenerationType».{v8_closure_1b71c6a18b994078_u0, v8_closure_1b71c6a18b994078_u1} :=
  @_root_.«GeoEleven».«C05».«weylGeneration_conditional».{v8_closure_1b71c6a18b994078_u0, v8_closure_1b71c6a18b994078_u1} (@_root_.«GeoEleven».«C05».«weylChambers».{v8_closure_1b71c6a18b994078_u0, v8_closure_1b71c6a18b994078_u1})
