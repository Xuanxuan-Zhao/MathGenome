import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CompactHighestBijection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CompactHighestNecessity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CompactHighestSufficiency
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.DerivedRepresentation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.SmoothRepresentation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusWeightDecomposition
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Lie.Sl2

import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CompactHighestNecessity
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CompactHighestSufficiency
open scoped ContDiff Manifold IsMulCommutative TensorProduct

noncomputable section

namespace GeoEleven.D03.CompactHighestBijection

open Specs.GeoEleven
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.D03.HighestCharacters
open Specs.GeoEleven.D03.ComplexActions
open Specs.GeoEleven.D03.RepresentationDifferential
open Specs.GeoEleven.D03.CompactHighestBijection
open Specs.GeoEleven.D03.CompactHighestNecessity
open Specs.GeoEleven.D03.CompactHighestSufficiency

set_option backward.isDefEq.respectTransparency false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

section Coordinates

variable {G V : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private def inCoordinates (ρ : ContinuousRepresentation G V) :
    ContinuousRepresentation G (Fin (Module.finrank ℂ V) → ℂ) :=
  let e := (Module.finBasis ℂ V).equivFun
  { toRepresentation := e.conjRingEquiv.toMonoidHom.comp ρ.toRepresentation
    continuous_orbit := fun w =>
      e.toContinuousLinearEquiv.continuous.comp (ρ.continuous_orbit (e.symm w)) }

private def coordinatesIntertwiner (ρ : ContinuousRepresentation G V) :
    ρ.toRepresentation.Equiv (inCoordinates ρ).toRepresentation :=
  Representation.Equiv.mk (Module.finBasis ℂ V).equivFun (by
    intro g
    apply LinearMap.ext
    intro v
    change (Module.finBasis ℂ V).equivFun (ρ g v) =
      (Module.finBasis ℂ V).equivFun
        (ρ g ((Module.finBasis ℂ V).equivFun.symm ((Module.finBasis ℂ V).equivFun v)))
    rw [LinearEquiv.symm_apply_apply])

private theorem coordinatesIrreducible (ρ : ContinuousRepresentation G V)
    (hρ : ρ.toRepresentation.IsIrreducible) :
    (inCoordinates ρ).toRepresentation.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at hρ ⊢
  letI := hρ
  let f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (coordinatesIntertwiner ρ).toIntertwiningMap
  have hf : Function.Bijective f := (coordinatesIntertwiner ρ).toLinearEquiv.bijective
  exact IsSimpleModule.congr (LinearEquiv.ofBijective f hf).symm

end Coordinates

section TorusCharts

universe uA

variable {E G : Type*} {A B : Type uA}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {T : Subgroup G}

private abbrev SmoothId (a : ChartedSpace A T) (b : ChartedSpace B T) : Prop :=
  @ContMDiff ℝ _ A _ _ A _ 𝓘(ℝ, A) T _ a B _ _ B _ 𝓘(ℝ, B) T _ b ∞ id

private abbrev Char (a : ChartedSpace A T) :=
  @SmoothCharacterValue A T _ _ _ a _

private abbrev idDerivative (a : ChartedSpace A T) (b : ChartedSpace B T) : A →L[ℝ] B :=
  @mfderiv ℝ _ A _ _ A _ 𝓘(ℝ, A) T _ a B _ _ B _ 𝓘(ℝ, B) T _ b id 1

/-- The identity compares two embedded Lie group atlases on the same torus. -/
private theorem smoothIdOfEmbeddings [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (a : ChartedSpace A T) (b : ChartedSpace B T) (hT : IsClosed (T : Set G))
    (ha : letI := a
          IsManifold 𝓘(ℝ, A) ∞ T ∧ SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (T.subtype : T → G))
    (hb : letI := b
          IsManifold 𝓘(ℝ, B) ∞ T ∧ SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, E) (T.subtype : T → G)) :
    SmoothId a b ∧ SmoothId b a := by
  obtain ⟨K, _, atlas, m, g, _, _, _, unique⟩ :=
    GeoEleven.closedSubgroup.{_, _, 0, 0, uA} (E := E) T hT
  obtain ⟨ea, hea⟩ := unique a ha
  obtain ⟨eb, heb⟩ := unique b hb
  let e := ea.trans eb.symm
  have he (t : T) : e t = t := by
    change eb.symm (ea t) = t
    rw [hea]
    exact (heb (eb.symm t)).symm.trans (eb.apply_symm_apply t)
  have he' (t : T) : e.symm t = t :=
    (he (e.symm t)).symm.trans (e.apply_symm_apply t)
  exact ⟨e.contMDiff.congr (fun t => (he t).symm), e.symm.contMDiff.congr (fun t => (he' t).symm)⟩

private def pullCharacter {a : ChartedSpace A T} {b : ChartedSpace B T}
    (h : SmoothId a b) (χ : Char b) : Char a :=
  ⟨characterHomValue χ,
      (show @ContMDiff ℝ _ A _ _ A _ 𝓘(ℝ, A) T _ a
        (EuclideanSpace ℝ (Fin 1)) _ _ (EuclideanSpace ℝ (Fin 1)) _ (𝓡 1) Circle _ _ ∞ (characterHomValue χ)
        from (show ContMDiff 𝓘(ℝ, B) (𝓡 1) ∞ (characterHomValue χ) from χ.toMul.prop).comp h)⟩

private def characterEquiv {a : ChartedSpace A T} {b : ChartedSpace B T}
    (h : SmoothId a b) (h' : SmoothId b a) : Char b ≃ Char a where
  toFun := pullCharacter h
  invFun := pullCharacter h'
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem pullCharacter_differential {a : ChartedSpace A T} {b : ChartedSpace B T}
    (h : SmoothId a b) (χ : Char b) (x : A) :
    characterDifferentialValue (pullCharacter h χ) x =
      characterDifferentialValue χ (idDerivative a b x) := by
  letI := b
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hf : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, ℂ) ∞ (fun t : T => (characterHomValue χ t : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp χ.toMul.prop
  exact mfderiv_comp_apply (1 : T) (hf.mdifferentiableAt (by simp))
    (h.mdifferentiableAt (by simp)) x

private theorem pullCharacter_root {a : ChartedSpace A T} {b : ChartedSpace B T}
    (h : SmoothId a b) (h' : SmoothId b a) (χ : Char b) :
    @roots E G _ _ _ _ _ A _ _ T a (pullCharacter h χ) ↔
      @roots E G _ _ _ _ _ B _ _ T b χ := by
  change (pullCharacter h χ ≠ 0 ∧ adjointWeightSpace (E := E) (pullCharacter h χ) ≠ ⊥) ↔
    (χ ≠ 0 ∧ adjointWeightSpace (E := E) χ ≠ ⊥)
  have hzero : pullCharacter h (0 : Char b) = 0 := rfl
  have hne : pullCharacter h χ ≠ 0 ↔ χ ≠ 0 := by
    rw [← hzero]
    exact (characterEquiv h h').injective.ne_iff
  exact and_congr_left' hne

private theorem pullCharacter_positive {a : ChartedSpace A T} {b : ChartedSpace B T}
    (h : SmoothId a b) (h' : SmoothId b a) (χ : Char b) (x : A) :
    pullCharacter h χ ∈ @positiveRoots E A G _ _ _ _ _ _ _ T a x ↔
      χ ∈ @positiveRoots E B G _ _ _ _ _ _ _ T b (idDerivative a b x) := by
  change (_ ∧ 0 < (characterDifferentialValue (pullCharacter h χ) x).im) ↔
    (_ ∧ 0 < (characterDifferentialValue χ (idDerivative a b x)).im)
  rw [pullCharacter_differential]
  exact and_congr_left' (pullCharacter_root (E := E) h h' χ)

private theorem regular_transport {a : ChartedSpace A T} {b : ChartedSpace B T}
    (h : SmoothId a b) (h' : SmoothId b a) {x : A}
    (hx : @IsRegular E A G _ _ _ _ _ _ _ T a x) :
    @IsRegular E B G _ _ _ _ _ _ _ T b (idDerivative a b x) := by
  intro α hα
  rw [← pullCharacter_differential h]
  exact hx (pullCharacter h α) ((pullCharacter_root (E := E) h h' α).mpr hα)

private theorem highest_transport {a : ChartedSpace A T} {b : ChartedSpace B T}
    (h : SmoothId a b) (h' : SmoothId b a) (x : A)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (χ : Char b) :
    @IsHighestCharacter E A G _ _ _ _ _ _ _ T a V _ _ _ x ρ (pullCharacter h χ) ↔
      @IsHighestCharacter E B G _ _ _ _ _ _ _ T b V _ _ _ (idDerivative a b x) ρ χ := by
  constructor
  · rintro ⟨v, hv, hv0, hvpos⟩
    refine ⟨v, hv, hv0, fun α hα y hy => ?_⟩
    exact hvpos (pullCharacter h α) ((pullCharacter_positive (E := E) h h' α x).mpr hα) y hy
  · rintro ⟨v, hv, hv0, hvpos⟩
    refine ⟨v, hv, hv0, fun α hα y hy => ?_⟩
    obtain ⟨β, rfl⟩ := (characterEquiv h h').surjective α
    exact hvpos β ((pullCharacter_positive (E := E) h h' β x).mp hα) y hy

end TorusCharts

section HighestVectors

variable {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

open scoped Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

private theorem smoothRepresentation (ρ : ContinuousRepresentation G V) :
    IsSmooth (E := E) ρ.toRepresentation := by
  let b := Module.finBasis ℂ V
  letI := Specs.GeoEleven.MatrixGL.matrixGLChartedSpace (Module.finrank ℂ V) ℂ
  have h := (GeoEleven.MatrixGL.matrixGLToEnd_smooth b).1.comp
    (GeoEleven.D03.matrixRepresentation_smooth (E := E) b ρ)
  refine h.congr fun g => Units.ext ?_
  change Specs.GeoEleven.MatrixGL.endToContinuousValue (ρ g) =
    Specs.GeoEleven.MatrixGL.endToContinuousValue
      (Matrix.toLinAlgEquiv b (LinearMap.toMatrixAlgEquiv b (ρ g)))
  rw [← LinearMap.toMatrixAlgEquiv_symm, AlgEquiv.symm_apply_apply]

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {T : Subgroup G} [ChartedSpace A T]

private theorem highest_of_intertwiner [ConnectedSpace G]
    {ρ : ContinuousRepresentation G V} {σ : ContinuousRepresentation G W}
    (e : ρ.toRepresentation.Equiv σ.toRepresentation)
    {x : A} {χ : SmoothCharacterValue A T}
    (h : IsHighestCharacter (E := E) x ρ.toRepresentation χ) :
    IsHighestCharacter (E := E) x σ.toRepresentation χ := by
  obtain ⟨v, hv, hv0, hpos⟩ := h
  have hgroup (g : G) (w : V) : e (ρ g w) = σ g (e w) := by
    exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) w
  have hdiff := (GeoEleven.D03.DerivedRepresentation.intertwines_iff
    ρ.toRepresentation σ.toRepresentation (smoothRepresentation (E := E) ρ)
    (smoothRepresentation (E := E) σ) e.toLinearEquiv.toLinearMap).mp hgroup
  refine ⟨e v, ?_, fun hz => hv0 (e.toLinearEquiv.map_eq_zero_iff.mp hz), ?_⟩
  · intro t
    change σ (t : G) (e v) = (characterHomValue χ t : ℂ) • e v
    rw [← hgroup]
    have hvt : ρ (t : G) v = (characterHomValue χ t : ℂ) • v := hv t
    rw [hvt, map_smul]
  · intro α hα y hy
    have hd := hdiff y v
    change e (complexDifferential ρ.toRepresentation y v) =
      complexDifferential σ.toRepresentation y (e v) at hd
    rw [← hd, hpos α hα y hy, map_zero]

end HighestVectors

section Dominance

open private mfderiv_linear_comp from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusWeightDecomposition
open private exp_radialDerivative from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices
open scoped Specs.GeoEleven.MatrixGL

variable {E A G V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {T : Subgroup G} [ChartedSpace A T] [IsMulCommutative T] [LieGroup 𝓘(ℝ, A) ∞ T]
  [ConnectedSpace T] [CompactSpace T]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private theorem weightDifferential
    (inc : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (T.subtype : T → G))
    {ρ : Representation ℂ G V} (hs : IsSmooth (E := E) ρ)
    {χ : SmoothCharacterValue A T} {v : V}
    (hv : v ∈ characterWeightSpaceValue (ρ.comp T.subtype) χ) (w : A) :
    realDifferential (E := E) ρ (LieGroups.groupHomDifferentialValue (E := A) (F := E) T.subtype w) v =
      characterDifferentialValue χ w • v := by
  let f : G → (V →L[ℂ] V) := fun g => (toGL ρ g).val
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) ∞ f :=
    (GeoEleven.MatrixGL.contMDiff_endGL_iff (toGL ρ)).mp hs
  let ev := (ContinuousLinearMap.apply ℂ V v).restrictScalars ℝ
  let sv := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  have horbit : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (fun g => ρ g v) :=
    ev.contDiff.contMDiff.comp hf
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hχ : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℂ) ∞ (fun t : T => (characterHomValue χ t : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp χ.toMul.prop
  have heq : (fun t : T => ρ (t : G) v) = fun t => (characterHomValue χ t : ℂ) • v :=
    funext (fun t => hv t)
  change realDifferential (E := E) ρ (GeoEleven.groupHomDifferential T.subtype w) v = _
  rw [GeoEleven.groupHomDifferential_apply]
  let dw := mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) (T.subtype : T → G) (1 : T) w
  calc
    _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun g => ρ g v) 1 dw := by
      have hev : MDifferentiableAt 𝓘(ℝ, V →L[ℂ] V) 𝓘(ℝ, V) ev (f 1) :=
        ev.hasFDerivAt.differentiableAt.mdifferentiableAt
      have h := mvfderiv_comp_apply (1 : G) hev (hf.mdifferentiableAt (by simp)) dw
      rw [mvfderiv_eq_fderiv, ev.fderiv] at h
      exact h.symm
    _ = mfderiv 𝓘(ℝ, A) 𝓘(ℝ, V) (fun t : T => ρ (t : G) v) 1 w :=
      (mfderiv_comp_apply_of_eq (1 : T) (horbit.mdifferentiableAt (by simp))
        (inc.mdifferentiableAt (by simp)) T.subtype.map_one w).symm
    _ = _ := by
      rw [heq]
      exact mfderiv_linear_comp sv (hχ.mdifferentiableAt (by simp)) w

private theorem cocharacterDerivative [SecondCountableTopology T]
    (c : SmoothCocharacterValue A T) (w : A)
    (hw : ∀ t : ℝ, cocharacterHomValue c (Circle.exp t) =
      Exponential.expValue (G := T) (t • w)) :
    LieGroups.groupHomDifferentialValue (cocharacterHomValue c)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) = w := by
  have h := exp_radialDerivative (T := T) w
  rw [← funext hw] at h
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, A) (cocharacterHomValue c) (1 : Circle) :=
    (GeoEleven.cocharacterHom_smooth c 1).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (0 : ℝ) :=
    (contMDiff_circleExp (m := ∞) (0 : ℝ)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp_apply_of_eq (0 : ℝ) hc he Circle.exp_zero
    (show TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) from (1 : ℝ))
  exact (GeoEleven.groupHomDifferential_apply (cocharacterHomValue c) _).trans
    (hchain.symm.trans h)

/-- A highest vector is primitive for each simple-root triple, with eigenvalue
the integer pairing against the corresponding cocharacter of the torus. -/
private theorem highest_dominant (emb : SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, E) (T.subtype : T → G))
    (ρ : ContinuousRepresentation G V) {x : A}
    (c : ∀ α : simpleRoots (E := E) x,
      {co : SmoothCocharacterValue A T // IsCoroot (E := E) α.val co})
    {χ : SmoothCharacterValue A T} (hh : IsHighestCharacter (E := E) x ρ.toRepresentation χ) :
    IsDominant (E := E) c χ := by
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  have hs := smoothRepresentation (E := E) ρ
  obtain ⟨m, hm, haction⟩ :=
    GeoEleven.D03.RepresentationDifferential.exists_differentialLieModule ρ.toRepresentation hs
  letI := m
  letI := hm
  obtain ⟨v, hv, hv0, hkill⟩ := hh
  intro α
  let co := (c α).val
  obtain ⟨_, e, he, f, hf, he0, _, hef, hhe, hhf⟩ := (c α).prop
  let h := corootVector (E := E) co
  have triple : IsSl2Triple h e f := by
    refine ⟨?_, hef, ?_, ?_⟩
    · intro hz
      change ⁅h, e⁆ = (2 : ℂ) • e at hhe
      rw [hz, zero_lie, eq_comm, smul_eq_zero] at hhe
      exact he0 (hhe.resolve_left (by norm_num))
    · simpa only [two_smul] using hhe
    · simpa only [neg_smul, two_smul] using hhf
  letI : SecondCountableTopology T :=
    (Topology.IsEmbedding.subtypeVal (p := (· ∈ T))).secondCountableTopology
  obtain ⟨w, ⟨_, hw⟩, _⟩ := GeoEleven.C05.TorusLattices.cocharacterVelocity co
  obtain ⟨l, ⟨_, hl, hld⟩, _⟩ := GeoEleven.C05.TorusLattices.characterLinearForm χ
  have hp := (GeoEleven.C05.TorusLattices.pairingInteger χ co l w hl hw).2
  have heig : complexDifferential ρ.toRepresentation h v =
      (characterPairingValue χ co : ℂ) • v := by
    have hc : h = (-Complex.I) ⊗ₜ[ℝ]
        (LieGroups.groupHomDifferentialValue (E := A) (F := E) T.subtype w) :=
      congrArg (fun z : A => (-Complex.I) ⊗ₜ[ℝ]
        (LieGroups.groupHomDifferentialValue (E := A) (F := E) T.subtype z))
        (cocharacterDerivative co w hw)
    rw [hc]
    change (-Complex.I) •
      realDifferential (E := E) ρ.toRepresentation
        (LieGroups.groupHomDifferentialValue (E := A) (F := E) T.subtype w) v = _
    rw [weightDifferential emb.1.1 hs hv, hld, ← hp, smul_smul, Complex.ofReal_intCast]
    congr 1
    calc
      _ = -((characterPairingValue χ co : ℂ) * (Complex.I * Complex.I)) := by ring
      _ = _ := by simp [Complex.I_mul_I]
  have primitive : triple.HasPrimitiveVectorWith v (characterPairingValue χ co : ℂ) :=
    ⟨hv0, (haction h v).trans heig, (haction e v).trans (hkill α.val α.prop.1 e he)⟩
  obtain ⟨n, hn⟩ := primitive.exists_nat
  have hz : characterPairingValue χ co = (n : ℤ) := by exact_mod_cast hn
  rw [hz]
  exact Int.natCast_nonneg n

end Dominance

section Quotient

variable {G C : Type*} [Group G] [TopologicalSpace G]
  {highest : IrreducibleModel G → C → Prop} {dominant : C → Prop}

private theorem quotientBijection
    (existsHighest : ∀ a, ∃ χ, highest a χ ∧ dominant χ)
    (compare : ∀ a b χ ψ, highest a χ → highest b ψ →
      ((irreducibleModelSetoid G).r a b ↔ χ = ψ))
    (realize : ∀ χ, dominant χ → ∃ a, highest a χ) :
    ∃ e : IrreducibleClass G ≃ {χ : C // dominant χ},
      ∀ a χ, highest a χ ↔ (e (Quotient.mk (irreducibleModelSetoid G) a)).val = χ := by
  classical
  choose χ hχ hdom using existsHighest
  let f : IrreducibleClass G → {χ : C // dominant χ} :=
    Quotient.lift (fun a => ⟨χ a, hdom a⟩)
      (fun a b hab => Subtype.ext ((compare a b _ _ (hχ a) (hχ b)).mp hab))
  have hinj : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b hab
    exact Quotient.sound ((compare a b _ _ (hχ a) (hχ b)).mpr (congrArg Subtype.val hab))
  have hsurj : Function.Surjective f := by
    intro p
    obtain ⟨a, ha⟩ := realize p.val p.prop
    exact ⟨Quotient.mk _ a, Subtype.ext ((compare a a _ _ (hχ a) ha).mp ((irreducibleModelSetoid G).iseqv.refl a))⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_⟩
  intro a p
  change highest a p ↔ χ a = p
  exact ⟨fun hp => (compare a a _ _ (hχ a) hp).mp ((irreducibleModelSetoid G).iseqv.refl a), fun hp => hp ▸ hχ a⟩

end Quotient


set_option maxHeartbeats 1800000 in
/-- The highest-character classification, conditional on existence and comparison
for the two frozen upstream interfaces. -/
theorem compactHighestBijection_conditional.{uE, uG}
    (necessity : compactHighestNecessityType.{uE, uG, 0, 0})
    (sufficiency : compactHighestSufficiencyType.{uE, uG}) :
    compactHighestBijectionType.{uE, uG} := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  letI : IsMulCommutative T := ⟨⟨hT.1.2.2⟩⟩
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
  letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
  obtain ⟨U, hU, a, ga, hEa, c, realize⟩ := sufficiency (E := E) T hT
  letI : ChartedSpace U T := a
  letI : LieGroup 𝓘(ℝ, U) ∞ T := ga
  letI := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨K, _, _, b, gb, hEb, _, _, _, _, classify⟩ := necessity (E := E) T hT
  let B : Submodule ℝ E := K.toSubmodule
  have hb : letI : ChartedSpace B T := b
      IsManifold 𝓘(ℝ, B) ∞ T ∧
        SmoothEmbedding 𝓘(ℝ, B) 𝓘(ℝ, E) (T.subtype : T → G) := by
    letI : ChartedSpace B T := b
    letI : LieGroup 𝓘(ℝ, B) ∞ T := gb
    exact ⟨inferInstance, hEb⟩
  obtain ⟨hab, hba⟩ := smoothIdOfEmbeddings a b hT.1.1.isClosed
    ⟨inferInstance, hEa⟩ hb
  refine ⟨U, hU, a, ga, hEa, c, fun x hx => ?_⟩
  obtain ⟨_, existsHighest, compare⟩ :=
    classify (idDerivative a b x) (regular_transport hab hba hx)
  refine quotientBijection (G := G)
    (highest := fun m χ => IsHighestCharacter (E := E) x m.2.val.toRepresentation χ)
    (dominant := IsDominant (E := E) (x := x) (fun α => c ⟨α.val, α.prop.1.1⟩)) ?_ ?_ ?_
  · intro m
    obtain ⟨χ, hχ, _⟩ := existsHighest m.2.val m.2.prop
    have hpulled := (highest_transport hab hba x m.2.val.toRepresentation χ).mpr hχ
    exact ⟨pullCharacter hab χ, hpulled,
      highest_dominant (E := E) hEa m.2.val (fun α => c ⟨α.val, α.prop.1.1⟩) hpulled⟩
  · intro m n χ ψ hχ hψ
    obtain ⟨χ', rfl⟩ := (characterEquiv hab hba).surjective χ
    obtain ⟨ψ', rfl⟩ := (characterEquiv hab hba).surjective ψ
    have hm := (highest_transport hab hba x m.2.val.toRepresentation χ').mp hχ
    have hn := (highest_transport hab hba x n.2.val.toRepresentation ψ').mp hψ
    exact (compare m.2.val n.2.val m.2.prop n.2.prop χ' ψ' hm hn).trans
      (characterEquiv hab hba).injective.eq_iff.symm
  · intro χ hχ
    obtain ⟨V, iV, nV, fV, ρ, _, _, hρ, hh, _⟩ := realize x hx χ hχ
    letI := iV
    letI := nV
    letI := fV
    exact ⟨⟨Module.finrank ℂ V, inCoordinates ρ, coordinatesIrreducible ρ hρ⟩,
      highest_of_intertwiner (coordinatesIntertwiner ρ) hh⟩

end GeoEleven.D03.CompactHighestBijection

universe v8_closure_1e68b6bf7ab0dd60_u0 v8_closure_1e68b6bf7ab0dd60_u1
theorem _root_.«GeoEleven».«D03».«CompactHighestBijection».«compactHighestBijection» : _root_.«Specs».«GeoEleven».«D03».«CompactHighestBijection».«compactHighestBijectionType».{v8_closure_1e68b6bf7ab0dd60_u0, v8_closure_1e68b6bf7ab0dd60_u1} :=
  @_root_.«GeoEleven».«D03».«CompactHighestBijection».«compactHighestBijection_conditional».{v8_closure_1e68b6bf7ab0dd60_u0, v8_closure_1e68b6bf7ab0dd60_u1} (@_root_.«GeoEleven».«D03».«CompactHighestNecessity».«compactHighestNecessity».{v8_closure_1e68b6bf7ab0dd60_u0, v8_closure_1e68b6bf7ab0dd60_u1, 0, 0}) (@_root_.«GeoEleven».«D03».«CompactHighestSufficiency».«compactHighestSufficiency».{v8_closure_1e68b6bf7ab0dd60_u0, v8_closure_1e68b6bf7ab0dd60_u1})
