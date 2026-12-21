import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRootDatum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.TransportLieRoots

open scoped TensorProduct Manifold ContDiff

namespace Specs.GeoEleven.D02.CoverRootComparison

open _root_.GeoEleven.D02
open C05.Complexification (space ofReal)
open C05.ComplexLieBaseChange (map mapEquiv)
open C05.AdjointWeights (complexSubalgebra)
open C05.RealRootComparison (cartanPoint)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.MaximalTori (IsMaximalToral_value)
open Specs.LieAlgebrasAndRepresentations.SolvableRadical (IsSemisimple_value)

local notation "κ" => ((2 * Real.pi : ℝ) : ℂ) * Complex.I

/-- Evaluate an integral root on the real Lie algebra of the torus via the
canonical realification of the period lattice. -/
noncomputable def rootForm {U : Type*} [AddCommGroup U] [Module ℝ U]
    {Λ : Submodule ℤ U} (p : IntegralRootDatum.Realification Λ ≃ₗ[ℝ] U)
    (α : Module.Dual ℤ Λ) : Module.Dual ℝ U :=
  (IntegralRootDatum.realRoot α).comp p.symm.toLinearMap

/-- The comparison uses the normalized root datum of a torus in Lie-algebra
coordinates. Here `k` is its tangent inclusion, `j` the derived-algebra
inclusion, and `i` the inclusion of the semisimple torus in those coordinates. -/
structure Normalized {U L D : Type*} [AddCommGroup U] [Module ℝ U]
    [LieRing L] [LieAlgebra ℝ L] [LieRing D] [LieAlgebra ℝ D]
    [FiniteDimensional ℂ (space D)]
    (Λ : Submodule ℤ U) (datum : IntegralRootDatum Λ)
    (p : IntegralRootDatum.Realification Λ ≃ₗ[ℝ] U)
    (k : U →ₗ[ℝ] L) (j : D →ₗ⁅ℝ⁆ L) (C : LieSubalgebra ℝ D)
    (i : C →ₗ[ℝ] U) where
  roots : datum.roots ≃ rootSet_value (complexSubalgebra C)
  realification : ∀ (x : Λ), p (IntegralRootDatum.toReal x) = (x : U)
  root_apply : ∀ (α : datum.roots) (x : C),
    (roots α).val (cartanPoint C 1 x) = κ * (rootForm p α.val (i x) : ℂ)
  coroot : ∀ α : datum.roots,
    ofReal L (k ((datum.pairing α).val : U)) =
      κ • map j (coroot_value (complexSubalgebra C) (roots α).val : space D)
  vanishes_center : ∀ (α : datum.roots) (x : U),
    k x ∈ LieAlgebra.center ℝ L → rootForm p α.val x = 0

/-- Comparison in the tangent coordinates of the covering torus. The map `f`
is the derivative of the covering on the compact factor and `d` is its
restriction to the torus. The brackets and weights used on each side are the
ones of its own derived Lie algebra. -/
def compareType : Prop :=
  ∀ {U V L M D E : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [LieRing L] [LieAlgebra ℝ L]
    [LieRing M] [LieAlgebra ℝ M] [LieRing D] [LieAlgebra ℝ D]
    [LieRing E] [LieAlgebra ℝ E] [FiniteDimensional ℂ (space D)]
    [FiniteDimensional ℂ (space E)]
    {Λ : Submodule ℤ U} {Γ : Submodule ℤ V}
    {A : IntegralRootDatum Λ} {B : IntegralRootDatum Γ}
    {p : IntegralRootDatum.Realification Λ ≃ₗ[ℝ] U}
    {q : IntegralRootDatum.Realification Γ ≃ₗ[ℝ] V}
    {k : U →ₗ[ℝ] L} {l : V →ₗ[ℝ] M}
    {j : D →ₗ⁅ℝ⁆ L} {m : E →ₗ⁅ℝ⁆ M}
    {C : LieSubalgebra ℝ D} {H : LieSubalgebra ℝ E}
    {i : C →ₗ[ℝ] U} {o : H →ₗ[ℝ] V}
    (a : Normalized Λ A p k j C i) (b : Normalized Γ B q l m H o)
    (f : L →ₗ⁅ℝ⁆ M) (d : U →ₗ[ℝ] V) (e : D ≃ₗ⁅ℝ⁆ E)
    (h : C.map (e : D →ₗ⁅ℝ⁆ E) = H),
    IsSemisimple_value ℂ (space D) → IsSemisimple_value ℂ (space E) →
    IsMaximalToral_value (complexSubalgebra C) →
    IsMaximalToral_value (complexSubalgebra H) →
    Function.Injective l → Function.Surjective i →
    (∀ x : U, l (d x) = f (k x)) →
    (∀ x : D, f (j x) = m (e x)) →
    (∀ x : C, d (i x) = o (e.ofSubalgebras C H h x)) →
    ∃ (hc : (complexSubalgebra C).map
        (mapEquiv e : space D →ₗ⁅ℂ⁆ space E) = complexSubalgebra H)
      (F : A.roots ≃ B.roots),
      (∀ α : A.roots, (b.roots (F α)).val =
        TransportLieRoots.transportWeight (mapEquiv e) _ _ hc (a.roots α).val) ∧
      (∀ α : A.roots, ∀ (x : U) (z : V), l z ∈ LieAlgebra.center ℝ M →
        rootForm q (F α).val (d x + z) = rootForm p α.val x) ∧
      (∀ α : A.roots, d ((A.pairing α).val : U) = ((B.pairing (F α)).val : V)) ∧
      (Submodule.span ℤ ((↑) '' A.coroots : Set U)).map (d.restrictScalars ℤ) =
        Submodule.span ℤ ((↑) '' B.coroots : Set V)

/-- Extract the comparison coordinates from the compact root datum on the
actual full period lattice and with the actual tangent inclusion. -/
def compactNormalizedType : Prop :=
  ∀ {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace W G] [IsManifold 𝓘(ℝ, W) ∞ G] [LieGroup 𝓘(ℝ, W) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, W) G
    letI := TangentLie.tangentLieRingValue (E := W) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := W) (G := G)
    let D := LieAlgebra.derivedSeries ℝ L 1
    letI : FiniteDimensional ℝ D :=
      FiniteDimensional.of_injective
        ((tangentSpaceCastModel 𝓘(ℝ, W) (1 : G)).toLinearEquiv.toLinearMap.comp D.incl.toLinearMap)
        ((tangentSpaceCastModel 𝓘(ℝ, W) (1 : G)).injective.comp Subtype.val_injective)
    letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
    ∀ (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T),
      letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
      ∃ A : LieSubalgebra ℝ L,
        (A : Set L) = ClosedDirections.directionsValue T ∧
        let U : Submodule ℝ W := A.toSubmodule
        ∃ atlas : ChartedSpace U T,
          letI := atlas
          ∃ grpT : LieGroup 𝓘(ℝ, U) ∞ T,
            letI := grpT
            GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, W) (T.subtype : T → G) ∧
            ∃ e : U ≃ₗ[ℝ] A,
              (∀ x, (e x : L) = LieGroups.groupHomDifferentialValue T.subtype x) ∧
              let Λ := PeriodNormalization.periodLatticeValue U T
              let C := A.comap D.incl
              let i : C →ₗ[ℝ] U := e.symm.toLinearMap.comp
                ((D.incl.toLinearMap.comp C.incl.toLinearMap).codRestrict A.toSubmodule (fun y => y.property)
                  : C →ₗ[ℝ] A)
              (∀ x : U, x ∈ Λ ↔ Exponential.expValue (G := T) x = 1) ∧
              ∃ (datum : IntegralRootDatum Λ)
                (p : IntegralRootDatum.Realification Λ ≃ₗ[ℝ] U),
                Nonempty (Normalized Λ datum p (A.incl.toLinearMap.comp e.toLinearMap)
                  D.incl C i)


set_option backward.isDefEq.respectTransparency false
noncomputable section
section TorusChart

variable {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Group G]
  [TopologicalSpace G] [ChartedSpace W G] [LieGroup 𝓘(ℝ, W) ∞ G]

local instance : LieRing (GroupLieAlgebra 𝓘(ℝ, W) G) :=
  TangentLie.tangentLieRingValue (E := W) (G := G)

local instance : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, W) G) :=
  TangentLie.tangentLieAlgebraValue (E := W) (G := G)

private abbrev modelOf (A : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, W) G)) :
    Submodule ℝ W := A.toSubmodule

/-- Coordinates of an embedded maximal torus, with its identity differential. -/
structure TorusChart (T : Subgroup G) where
  algebra : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, W) G)
  directions : (algebra : Set (GroupLieAlgebra 𝓘(ℝ, W) G)) =
    ClosedDirections.directionsValue T
  atlas : ChartedSpace (modelOf algebra) T
  lieGroup : letI := atlas
    LieGroup 𝓘(ℝ, (modelOf algebra)) ∞ T
  embedding : letI := atlas
    GeoEleven.SmoothEmbedding 𝓘(ℝ, (modelOf algebra)) 𝓘(ℝ, W) (T.subtype : T → G)
  coordinates : (modelOf algebra) ≃ₗ[ℝ] algebra
  differential : letI := atlas
    ∀ x, (coordinates x : GroupLieAlgebra 𝓘(ℝ, W) G) =
      LieGroups.groupHomDifferentialValue T.subtype x

variable {T : Subgroup G}

abbrev TorusChart.model (t : TorusChart (W := W) T) : Submodule ℝ W :=
  modelOf t.algebra

/-- The torus period lattice in the chosen embedded chart. -/
def TorusChart.lattice (t : TorusChart (W := W) T) (hT : TorusDefs.IsMaximalTorusValue T) :
    Submodule ℤ t.model :=
  letI := t.atlas
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  PeriodNormalization.periodLatticeValue t.model T

def TorusChart.IsPeriod (t : TorusChart (W := W) T)
    (x : t.model) : Prop :=
  letI := t.atlas
  Exponential.expValue (G := T) x = 1

/-- The normalized datum uses the derived algebra of the ambient group and
the actual tangent inclusion of the torus. -/
def TorusChart.HasNormalized (t : TorusChart (W := W) T)
    (hT : TorusDefs.IsMaximalTorusValue T)
    (B : IntegralRootDatum (t.lattice hT))
    (p : IntegralRootDatum.Realification (t.lattice hT) ≃ₗ[ℝ] t.model)
    [FiniteDimensional ℂ (space (LieAlgebra.derivedSeries ℝ
      (GroupLieAlgebra 𝓘(ℝ, W) G) 1))] : Prop :=
  let D := LieAlgebra.derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, W) G) 1
  let C := t.algebra.comap D.incl
  let i : C →ₗ[ℝ] t.model := t.coordinates.symm.toLinearMap.comp
    ((D.incl.toLinearMap.comp C.incl.toLinearMap).codRestrict t.model
      (fun y => y.property) : C →ₗ[ℝ] t.algebra)
  Nonempty (Normalized (t.lattice hT) B p
    (t.algebra.incl.toLinearMap.comp t.coordinates.toLinearMap) D.incl C i)

end TorusChart

/-- Geometric specialization to the semisimple factor of the cover. Here
`q(k)=p(1,k)`. The marking and direction equalities are exactly the
semisimple restrictions of the covering and torus identifications. -/
def compareCoverType : Prop :=
  ∀ {W G V K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace W G] [IsManifold 𝓘(ℝ, W) ∞ G] [LieGroup 𝓘(ℝ, W) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace V K] [IsManifold 𝓘(ℝ, V) ∞ K] [LieGroup 𝓘(ℝ, V) ∞ K]
    [CompactSpace K] [ConnectedSpace K],
    let L := GroupLieAlgebra 𝓘(ℝ, W) G
    let N := GroupLieAlgebra 𝓘(ℝ, V) K
    letI := TangentLie.tangentLieRingValue (E := W) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := W) (G := G)
    letI := TangentLie.tangentLieRingValue (E := V) (G := K)
    letI := TangentLie.tangentLieAlgebraValue (E := V) (G := K)
    let S := LieAlgebra.derivedSeries ℝ L 1
    let D := LieAlgebra.derivedSeries ℝ N 1
    letI : FiniteDimensional ℝ L := FiniteDimensional.of_injective
      (tangentSpaceCastModel 𝓘(ℝ, W) (1 : G)).toLinearEquiv.toLinearMap
      (tangentSpaceCastModel 𝓘(ℝ, W) (1 : G)).injective
    letI : FiniteDimensional ℝ N := FiniteDimensional.of_injective
      (tangentSpaceCastModel 𝓘(ℝ, V) (1 : K)).toLinearEquiv.toLinearMap
      (tangentSpaceCastModel 𝓘(ℝ, V) (1 : K)).injective
    letI : FiniteDimensional ℝ S := FiniteDimensional.of_injective S.incl.toLinearMap Subtype.val_injective
    letI : FiniteDimensional ℝ D := FiniteDimensional.of_injective D.incl.toLinearMap Subtype.val_injective
    letI : FiniteDimensional ℂ (space S) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] S))
    letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
    ∀ (q : K →* G) (mark : N ≃ₗ⁅ℝ⁆ S)
      (T : Subgroup G) (TK : Subgroup K)
      (hT : TorusDefs.IsMaximalTorusValue T) (hTK : TorusDefs.IsMaximalTorusValue TK),
      (∀ x : N, LieGroups.groupHomDifferentialValue q x = (mark x : L)) →
      (∀ x : N, x ∈ ClosedDirections.directionsValue TK ↔
        (mark x : L) ∈ ClosedDirections.directionsValue T) →
      ∃ (g : TorusChart (W := W) T) (k : TorusChart (W := V) TK)
        (B : IntegralRootDatum (g.lattice hT)) (A : IntegralRootDatum (k.lattice hTK))
        (pG : IntegralRootDatum.Realification (g.lattice hT) ≃ₗ[ℝ] g.model)
        (pK : IntegralRootDatum.Realification (k.lattice hTK) ≃ₗ[ℝ] k.model)
        (d : k.model →ₗ[ℝ] g.model)
        (F : A.roots ≃ B.roots),
        g.HasNormalized hT B pG ∧ k.HasNormalized hTK A pK ∧
        (∀ x, x ∈ g.lattice hT ↔ g.IsPeriod x) ∧
        (∀ x, x ∈ k.lattice hTK ↔ k.IsPeriod x) ∧
        (∀ x, (g.coordinates (d x) : L) =
          LieGroups.groupHomDifferentialValue q (k.coordinates x : N)) ∧
        (∀ α : A.roots, ∀ x z, (g.coordinates z : L) ∈ LieAlgebra.center ℝ L →
          rootForm pG (F α).val (d x + z) = rootForm pK α.val x) ∧
        (∀ α : A.roots, d ((A.pairing α).val : k.model) =
          ((B.pairing (F α)).val : g.model)) ∧
        (Submodule.span ℤ ((↑) '' A.coroots : Set k.model)).map
          (d.restrictScalars ℤ) =
          Submodule.span ℤ ((↑) '' B.coroots : Set g.model)


end

end Specs.GeoEleven.D02.CoverRootComparison
