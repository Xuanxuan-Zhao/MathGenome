import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CompactHighestSufficiency
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.HighestDescent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.Unitarization
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootSpaces
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.UniversalHighestModule
open scoped ContDiff Manifold TensorProduct IsMulCommutative Specs.GeoEleven.MatrixGL
open Specs.GeoEleven

namespace GeoEleven.D03.CompactHighestSufficiency

open Specs.GeoEleven.D03
open Specs.GeoEleven.D03.CompactHighestSufficiency
open Specs.GeoEleven.D03.RepresentationDifferential (toGL IsSmooth realDifferential complexDifferential)
open Specs.GeoEleven.D03.HighestCharacters
open Specs.GeoEleven.CharacterDefs Specs.GeoEleven.D03.ComplexActions
open C05.Complexification (space ofReal)
open C05.ComplexLieBaseChange (map mapEquiv)
open C05.AdjointWeights (complexSubalgebra)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value rootSpace_value)
open LieAlgebrasAndRepresentations (mem_rootSpace)
open Specs.LieAlgebrasAndRepresentations.SerreRelations (positive)

open private complexAdjoint complexAdjoint_differential lie_ofReal scalarExtension_injective
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.AdjointWeights
open private bracket_mem_complexDerived from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootSpaces
open private nonempty_hermitianForm from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.Unitarization
open private circleInclusion_mdifferentiableAt from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CharacterDefs

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

section Cover

variable {E G F P V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [Group P] [TopologicalSpace P] [ChartedSpace F P]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private theorem smooth_of_pullback (p : P →* G)
    (hp : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (p : P → G))
    (hsurj : Function.Surjective p) (σ : Representation ℂ G V)
    (h : IsSmooth (E := F) (σ.comp p)) :
    IsSmooth (E := E) σ := by
  intro g
  obtain ⟨a, rfl⟩ := hsurj g
  have ha := hp a
  have hs := (h (ha.localInverse (p a))).comp (p a) ha.contMDiffAt_localInverse
  apply hs.congr_of_eventuallyEq
  filter_upwards [ha.localInverse_eventuallyEq_right] with y hy
  change p (ha.localInverse y) = y at hy
  calc
    toGL σ y = toGL σ (p (ha.localInverse y)) := congrArg (toGL σ) hy.symm
    _ = toGL (σ.comp p) (ha.localInverse y) := Units.ext rfl

private theorem differential_pullback (p : P →* G)
    (hp : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (p : P → G))
    (σ : Representation ℂ G V) (hσ : IsSmooth (E := E) σ)
    (a : space (GroupLieAlgebra 𝓘(ℝ, F) P)) :
    complexDifferential (E := F) (σ.comp p) a =
      complexDifferential (E := E) σ
        ((LieGroups.groupHomDifferentialValue p).toLinearMap.baseChange ℂ a) := by
  have hreal (z : GroupLieAlgebra 𝓘(ℝ, F) P) :
      realDifferential (E := F) (σ.comp p) z =
        realDifferential (E := E) σ (LieGroups.groupHomDifferentialValue p z) := by
    let R := V →L[ℂ] V
    let f : G → R := fun g => (toGL σ g : R)
    have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, R) ∞ f :=
      Units.contMDiff_val.comp hσ
    let alg := MatrixGL.endToContinuousValue (𝕜 := ℂ) (V := V)
    change alg.symm (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, R) (f ∘ p) 1 z) =
      alg.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) f 1 (LieGroups.groupHomDifferentialValue p z))
    congr 1
    change _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) f 1 (GeoEleven.groupHomDifferential p z)
    rw [GeoEleven.groupHomDifferential_apply]
    exact mfderiv_comp_apply_of_eq _ (hf.mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp)) p.map_one z
  induction a using TensorProduct.inductionOn with
  | tmul z a =>
    rw [LinearMap.baseChange_tmul]
    change z • realDifferential (E := F) (σ.comp p) a =
      z • realDifferential (E := E) σ (LieGroups.groupHomDifferentialValue p a)
    rw [hreal]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end Cover

section RootSpaces

variable {E A G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [Group G] [TopologicalSpace G]
  [T2Space G] [SecondCountableTopology G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {T : Subgroup G} [ChartedSpace A T]

local notation "L" => GroupLieAlgebra 𝓘(ℝ, E) G
local instance : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
local instance : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)

private theorem adjoint_weight_bracket
    (hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (T.subtype : T → G))
    (α : SmoothCharacterValue A T) (y : space L)
    (hy : y ∈ adjointWeightSpace (E := E) α)
    (a : space (TangentSpace 𝓘(ℝ, A) (1 : T))) :
    ⁅(LieGroups.groupHomDifferentialValue (E := A) (F := E) T.subtype).toLinearMap.baseChange ℂ a, y⁆ =
      complexCharacterDifferentialValue α a • y := by
  have hreal (x : TangentSpace 𝓘(ℝ, A) (1 : T)) :
      ⁅ofReal L (LieGroups.groupHomDifferentialValue (E := A) (F := E) T.subtype x), y⁆ =
        characterDifferentialValue α x • y := by
    let C := ℂ ⊗[ℝ] E
    obtain ⟨core⟩ := nonempty_hermitianForm C
    letI : NormedAddCommGroup C := core.toNormedAddCommGroup
    letI : InnerProductSpace ℂ C := InnerProductSpace.ofCore core.toCore
    letI : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ ℂ _
    letI : Module ℝ C := NormedSpace.toModule
    let yC : C := y
    let scale : ℂ →L[ℝ] C :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight yC).restrictScalars ℝ
    let char : T → ℂ := fun t => (characterHomValue α t : ℂ)
    have hchar : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, ℂ) char 1 :=
      (circleInclusion_mdifferentiableAt _).comp _
        ((GeoEleven.characterHom_smooth α).mdifferentiableAt (by simp))
    have hweight : ∀ t : T,
        (show L →ₗ[ℝ] L from
          (Adjoint.adjointLinearValue (E := E) (t : G)).toLinearMap).baseChange ℂ y =
          (characterHomValue α t : ℂ) • y := by
      simpa only [adjointWeightSpace, Submodule.mem_iInf, LinearMap.mem_ker,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] using hy
    have horbit : (fun t : T => (complexAdjoint (E := E) (t : G) yC : C)) = scale ∘ char :=
      funext hweight
    have hd := complexAdjoint_differential (E := E) (F := A) (core := core) T.subtype hf y x
    have hscale : mfderiv 𝓘(ℝ, A) 𝓘(ℝ, C)
        (fun t : T => (complexAdjoint (E := E) (t : G) yC : C)) 1 x =
        characterDifferentialValue α x • y := by
      rw [horbit]
      have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, C) scale (char 1) :=
        scale.hasFDerivAt.differentiableAt.mdifferentiableAt
      refine (mfderiv_comp_apply _ hs hchar x).trans ?_
      rw [mfderiv_eq_fderiv, scale.fderiv]
      rfl
    exact (lie_ofReal _ y).trans (hd.symm.trans hscale)
  induction a using TensorProduct.inductionOn with
  | tmul z a =>
    have hδ : complexCharacterDifferentialValue α (z ⊗ₜ[ℝ] a) =
        z * characterDifferentialValue α a := rfl
    rw [LinearMap.baseChange_tmul, hδ]
    change ⁅z ⊗ₜ[ℝ] (LieGroups.groupHomDifferentialValue (E := A) (F := E) T.subtype a : L), y⁆ = _
    have hz : z ⊗ₜ[ℝ] (LieGroups.groupHomDifferentialValue (E := A) (F := E) T.subtype a : L) =
        z • ofReal L (LieGroups.groupHomDifferentialValue (E := A) (F := E) T.subtype a) := by
      change _ = z • ((1 : ℂ) ⊗ₜ[ℝ] _)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz]
    exact (smul_lie z (ofReal L (LieGroups.groupHomDifferentialValue (E := A) (F := E) T.subtype a)) y).trans
      ((congrArg (z • ·) (hreal a)).trans (smul_smul z _ y))
  | add a b ha hb => rw [map_add, map_add, add_lie, ha, hb, add_smul]

end RootSpaces

set_option maxHeartbeats 1500000 in
theorem compactHighestSufficiency_conditional.{uE, uG}
    (lift : UniversalHighestModule.universalHighestModuleType.{uE, uG}) :
    compactHighestSufficiencyType.{uE, uG} := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ E›
  let D := LieAlgebra.derivedSeries ℝ L 1
  letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  letI : IsMulCommutative T := ⟨⟨hT.1.2.2⟩⟩
  obtain ⟨A, _, hA, atlas, grp, hemb, e, he, j, hj, r, hr, c, hLift⟩ := lift (E := E) T hT
  let U : Submodule ℝ E := A.toSubmodule
  letI : ChartedSpace U T := atlas
  letI : LieGroup 𝓘(ℝ, U) ∞ T := grp
  let H := complexSubalgebra (A.comap D.incl)
  refine ⟨U, hA, atlas, grp, hemb, c, ?_⟩
  intro x hx χ hχ
  obtain ⟨φ, _, hpos, hmodule⟩ := hLift x hx
  obtain ⟨s, V, instV, normV, finiteV, π, v, hs, _, _, _, hv, _, hann,
    M, P, instM, normM, finiteM, instP, topP, t2P, countP, atlasP, mfldP, grpP,
    simplyP, p, hcover, hp, hconn, hsurjT, m, hm, ρ, hρ, hirr, hdiff, heigen⟩ :=
    hmodule χ hχ
  letI := instV
  letI := normV
  letI := finiteV
  letI := instM
  letI := normM
  letI := finiteM
  letI := instP
  letI := topP
  letI := t2P
  letI := countP
  letI := atlasP
  letI := mfldP
  letI := grpP
  letI := simplyP
  letI : LieRing (GroupLieAlgebra 𝓘(ℝ, M) P) := TangentLie.tangentLieRingValue
  letI : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, M) P) := TangentLie.tangentLieAlgebraValue
  letI : IsTopologicalGroup P := topologicalGroup_of_lieGroup 𝓘(ℝ, M) ∞
  let B := T.comap p
  have hB : connectedTorusLift p T = B := by
    have hCC : connectedComponent (1 : B) = Set.univ := by
      let : ConnectedSpace B := isConnected_iff_connectedSpace.mp hconn
      exact PreconnectedSpace.connectedComponent_eq_univ _
    apply le_antisymm
    · rintro _ ⟨b, _, rfl⟩
      exact b.prop
    · intro b hb
      refine ⟨(⟨b, hb⟩ : B), ?_, rfl⟩
      change (⟨b, hb⟩ : B) ∈ connectedComponent (1 : B)
      rw [hCC]
      trivial
  let q : connectedTorusLift p T →* T :=
    (p.comp (connectedTorusLift p T).subtype).codRestrict T fun b => (le_of_eq hB) b.prop
  let liftedCharacter : connectedTorusLift p T →* ℂ :=
    (Circle.coeHom.comp (characterHomValue χ)).comp q
  have hcont : ∀ w : V, Continuous (fun a : P => ρ a w) := by
    intro w
    exact (ContinuousLinearMap.apply ℂ V w).continuous.comp
      (Units.continuous_val.comp hρ.continuous)
  let τ : ContinuousRepresentation P V := ⟨ρ, hcont⟩
  have heig (b : connectedTorusLift p T) : τ.toRepresentation b v = liftedCharacter b • v :=
    heigen ⟨b.val, (le_of_eq hB) b.prop⟩
  have hk (b : connectedTorusLift p T) (hb : (b : P) ∈ p.ker) : liftedCharacter b = 1 := by
    have hq : q b = 1 := Subtype.ext (MonoidHom.mem_ker.mp hb)
    change ((characterHomValue χ (q b) : Circle) : ℂ) = 1
    rw [hq, map_one]
    rfl
  obtain ⟨σ, hσirr, hσcomp, _⟩ :=
    (GeoEleven.D03.HighestDescent.eigenlineDescent (E := E) (F := M) p hcover.1 hp T hT τ hirr liftedCharacter
      ⟨v, hv, heig⟩).2.1.mp hk
  have hσ : IsSmooth (E := E) σ.toRepresentation := by
    apply smooth_of_pullback p hp hcover.1.2.1
    rw [hσcomp]
    exact hρ
  obtain ⟨_, _, b, _, _, _, _, _, hb, _⟩ := GeoEleven.D03.Unitarization.unitarization (E := E) σ
  refine ⟨V, instV, normV, finiteV, σ, b, hσ, hσirr, ⟨v, ?_, hv, ?_⟩, hb⟩
  · change ∀ t : T, σ.toRepresentation t.val v = (characterHomValue χ t : ℂ) • v
    intro t
    have ht : t.val ∈ B.map p := by
      rw [show B.map p = T from hsurjT]
      exact t.prop
    obtain ⟨a, ha, hpa⟩ := ht
    have hh := heigen ⟨a, ha⟩
    have hσa := congrArg (fun ρ' : Representation ℂ P V => ρ' a v) hσcomp
    exact (congrArg (fun g : G => σ.toRepresentation g v) hpa).symm.trans
      (hσa.trans (hh.trans (congrArg (fun t' : T => (characterHomValue χ t' : ℂ) • v)
        (Subtype.ext hpa))))
  · intro α hα y hy
    change y ∈ adjointWeightSpace (E := E) α at hy
    let α' : roots (E := E) U T := ⟨α, hα.1⟩
    have hαpos := (hpos α').mp hα
    let i := map D.incl
    have hi : Function.Injective i := scalarExtension_injective _ Subtype.val_injective
    have hyD : y ∈ complexSubalgebra D.toLieSubalgebra := by
      have h := bracket_mem_complexDerived (LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype x) y
      have heigX := adjoint_weight_bracket hemb.1.1 α y hy ((1 : ℂ) ⊗ₜ[ℝ] x)
      have hδ : complexCharacterDifferentialValue α ((1 : ℂ) ⊗ₜ[ℝ] x) =
          1 * characterDifferentialValue α x := rfl
      rw [LinearMap.baseChange_tmul, hδ, one_mul] at heigX
      change ⁅ofReal L (LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype x), y⁆ =
        characterDifferentialValue α x • y at heigX
      rw [heigX] at h
      have hn : characterDifferentialValue α x ≠ 0 := by
        intro hz
        have hlt : 0 < (characterDifferentialValue α x).im := hα.2
        rw [hz] at hlt
        exact (lt_irrefl 0) hlt
      have h' := (complexSubalgebra D.toLieSubalgebra).smul_mem
        (characterDifferentialValue α x)⁻¹ h
      rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at h'
    obtain ⟨z, hz⟩ := hyD
    change i z = y at hz
    have hroot : z ∈ rootSpace_value H (r α').val := by
      apply (mem_rootSpace H (r α').val z).mpr
      intro h
      apply hi
      rw [LieHom.map_lie, map_smul, hz, ← hj h]
      have he' : (LieGroups.groupHomDifferentialValue (E := U) (F := E) T.subtype).toLinearMap =
          A.incl.toLinearMap.comp e.toLinearMap := LinearMap.ext fun a => (he a).symm
      rw [hr α', LinearMap.comp_apply]
      have hbr := adjoint_weight_bracket hemb.1.1 α y hy (j h)
      rw [he', LinearMap.baseChange_comp] at hbr
      exact hbr
    have hπ : π y v = 0 := by
      rw [← hz]
      have hrestrict := hann (r α').val hαpos z hroot
      -- Identify restriction to the derived summand with the original inclusion.
      have heq (w : space D) : ReductiveModules.split s (i w) = (0, w) := by
        induction w using TensorProduct.inductionOn with
        | tmul c d =>
          have hd : s (d : L) = (0, d) := by
            have hsd : s.symm (0, d) = (d : L) := by simpa using hs 0 d
            exact (congrArg s hsd.symm).trans (s.apply_symm_apply _)
          change C05.ComplexLieBaseChange.prodEquiv _ _ (c ⊗ₜ[ℝ] s (d : L)) =
            (0, c ⊗ₜ[ℝ] d)
          rw [hd]
          change (c ⊗ₜ[ℝ] 0, c ⊗ₜ[ℝ] d) = (0, c ⊗ₜ[ℝ] d)
          rw [TensorProduct.tmul_zero]
        | add a b ha hb =>
          rw [map_add, map_add, ha, hb]
          rfl
      change π ((ReductiveModules.split s).symm (0, z)) v = 0 at hrestrict
      rwa [← heq z, LieEquiv.symm_apply_apply] at hrestrict
    let a := (mapEquiv m).symm y
    have hma : mapEquiv m a = y := (mapEquiv m).apply_symm_apply y
    have hmap : (LieGroups.groupHomDifferentialValue p).toLinearMap.baseChange ℂ a =
        mapEquiv m a := by
      have hm' : (LieGroups.groupHomDifferentialValue p).toLinearMap = m.toLinearMap :=
        LinearMap.ext fun w => (hm w).symm
      rw [hm']
      rfl
    have hchain := differential_pullback p hp.contMDiff σ.toRepresentation hσ a
    rw [hσcomp, hmap, hma] at hchain
    change complexDifferential (E := E) σ.toRepresentation y v = 0
    rw [← hchain, hdiff, hma, hπ]

end

end GeoEleven.D03.CompactHighestSufficiency

universe v8_closure_d5390b2c13358dae_u0 v8_closure_d5390b2c13358dae_u1
theorem _root_.«GeoEleven».«D03».«CompactHighestSufficiency».«compactHighestSufficiency» : _root_.«Specs».«GeoEleven».«D03».«CompactHighestSufficiency».«compactHighestSufficiencyType».{v8_closure_d5390b2c13358dae_u0, v8_closure_d5390b2c13358dae_u1} :=
  @_root_.«GeoEleven».«D03».«CompactHighestSufficiency».«compactHighestSufficiency_conditional».{v8_closure_d5390b2c13358dae_u0, v8_closure_d5390b2c13358dae_u1} (@_root_.«GeoEleven».«D03».«UniversalHighestModule».«universalHighestModule».{v8_closure_d5390b2c13358dae_u0, v8_closure_d5390b2c13358dae_u1})
