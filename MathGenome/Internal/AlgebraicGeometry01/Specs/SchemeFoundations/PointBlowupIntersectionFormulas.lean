import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupAlongSmoothCenter
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SurfaceDivisorIntersection

/-! The point blowup formulas of SUR04, with componentwise Cartier divisors. -/

namespace Specs.SchemeFoundations.PointBlowupIntersectionFormulas

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.SchemeFoundations.DivisorSpecs _root_.SchemeFoundations.LineBundleSpecs
open SmoothSurfaceComponents (IntegralPartition PointComparison pointIdeal pointBlowup exceptional)
open BlowupOfIdeal (imageIdeal)
open SmoothCenterBlowupCharts (idealModule)
open SurfaceDivisorIntersection
  (IsCurveDegree RepresentsEffective SurfaceChow divisorClass intersectionPairingValue)
open RelativeProjectiveSpace (PolynomialPieces projectiveSpace)
open ClassicalProjectiveMorphisms (ClassicallyProjective)

universe u


noncomputable section

variable {X Y : Scheme.{u}} {k : Type u} [Field k]

abbrev blowupScheme (p : X) : Scheme.{u} := (pointBlowup p).left
abbrev projection (p : X) : blowupScheme p ⟶ X := (pointBlowup p).hom
abbrev exceptionalScheme (p : X) : Scheme.{u} := (exceptional p).subscheme
abbrev exceptionalInclusion (p : X) : exceptionalScheme p ⟶ blowupScheme p :=
  (exceptional p).subschemeι

abbrev blowupOpens {ι : Type u} (U : ι → X.Opens) (p : X) :
    ι → (blowupScheme p).Opens :=
  fun j ↦ projection p ⁻¹ᵁ U j

abbrev PureSurface (X : Scheme.{u}) : Prop :=
  ∀ C : irreducibleComponents X, topologicalKrullDim ↥C.1 = 2

def componentCartierType :=
  ∀ {ι : Type u} {X : Scheme.{u}} (U : ι → X.Opens), IntegralPartition U → Type u

/-- Signed divisors on a disjoint open cover by integral components. In each factor
the shared Cartier sheaf uses nonzero rational equations modulo local units. -/
abbrev componentCartierValue : componentCartierType.{u} :=
  fun U hU ↦ ∀ j, @CartierDiv (U j).toScheme (hU.integral j)

abbrev ComponentCartier {ι : Type u} {U : ι → X.Opens} (hU : IntegralPartition U) :=
  componentCartierValue U hU

/-- A module glues the fractional line bundles of the component equations. -/
def GluesDivisor {ι : Type u} {U : ι → X.Opens} {hU : IntegralPartition U}
    (D : ComponentCartier hU) (M : X.Modules) : Prop :=
  IsLineBundle M ∧ ∀ j,
    letI := hU.integral j
    Nonempty ((Scheme.Modules.pullback (U j).ι).obj M ≅ associatedModule (D j))

/-- Characterization of the shared dominant Cartier pullback by its rational equations. -/
def IsPulledBack [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    (D : CartierDiv X) (D' : CartierDiv Y) : Prop :=
  ∀ (V : X.Opens) (a : X.functionFieldˣ), HasEquation D V a →
    HasEquation D' (f ⁻¹ᵁ V) (Units.map (functionFieldPullback f).toMonoidHom a)

def componentLineBundlesType : Prop :=
  ∀ {ι : Type u} {X : Scheme.{u}} (U : ι → X.Opens) (hU : IntegralPartition U)
    (D : ComponentCartier hU),
    ∃ M : X.Modules, GluesDivisor D M ∧
      ∀ N : X.Modules, GluesDivisor D N → Nonempty (M ≅ N)

/-- On an integral ambient scheme the identification is by ordinary restriction. -/
def integralComparisonType : Prop :=
  ∀ {ι : Type u} {X : Scheme.{u}} [IsIntegral X]
    (U : ι → X.Opens) (hU : IntegralPartition U),
    ∃ r : CartierDiv X ≃+ ComponentCartier hU,
      (∀ j (D : CartierDiv X), letI := hU.integral j
        ∃ h : IsDominant (U j).ι, letI := h
        IsPulledBack (U j).ι D (r D j)) ∧
      ∀ (D : CartierDiv X) (M : X.Modules), GluesDivisor (r D) M ↔
        Nonempty (M ≅ associatedModule D)

/-- The projection on an unaffected component is an isomorphism, so this
characterization transports the same Cartier divisor through that isomorphism. -/
def IsPointPullback {ι : Type u} {U : ι → X.Opens} {p : X}
    {hp : IsClosed ({p} : Set X)} {hU : IntegralPartition U} (C : PointComparison U p hp)
    (D : ComponentCartier hU) (D' : ComponentCartier C.partition) : Prop :=
  ∀ j, letI := hU.integral j; letI := C.partition.integral j; letI := C.dominant j
    IsPulledBack (projection p ∣_ U j) (D j) (D' j)

def pointPullbackType : Prop :=
  ∀ {ι : Type u} {X : Scheme.{u}} (U : ι → X.Opens) (hU : IntegralPartition U)
    (p : X) (hp : IsClosed ({p} : Set X)) (C : PointComparison U p hp),
    ∃ P : ComponentCartier hU →+ ComponentCartier C.partition,
      (∀ D, IsPointPullback C D (P D)) ∧
      ∀ (D : ComponentCartier hU) (D' : ComponentCartier C.partition),
        IsPointPullback C D D' → P D = D'

def pointPullbackLineBundleType : Prop :=
  ∀ {ι : Type u} {X : Scheme.{u}} (U : ι → X.Opens) (hU : IntegralPartition U)
    (p : X) (hp : IsClosed ({p} : Set X)) (C : PointComparison U p hp)
    (D : ComponentCartier hU) (D' : ComponentCartier C.partition),
    IsPointPullback C D D' →
    ∀ (M : X.Modules) (N : (blowupScheme p).Modules),
      GluesDivisor D M → GluesDivisor D' N →
      Nonempty ((Scheme.Modules.pullback (projection p)).obj M ≅ N)

/-- The signed divisor of an actual effective ideal on each component. -/
def RepresentsOnComponents {ι : Type u} {U : ι → X.Opens} {hU : IntegralPartition U}
    (I : X.IdealSheafData) (D : ComponentCartier hU) : Prop :=
  ∀ j, letI := hU.integral j
    ∃ h : IsEffectiveCartier (I.comap (U j).ι),
      RepresentsEffective ⟨I.comap (U j).ι, h⟩ (D j)

def effectiveRepresentationType : Prop :=
  ∀ {ι : Type u} {X : Scheme.{u}} (U : ι → X.Opens) (hU : IntegralPartition U)
    (I : EffectiveCartier X),
    ∃! D : ComponentCartier hU, RepresentsOnComponents I.val D

def effectivePullbackType : Prop :=
  ∀ {ι : Type u} {X : Scheme.{u}} (U : ι → X.Opens) (hU : IntegralPartition U)
    (p : X) (hp : IsClosed ({p} : Set X)) (C : PointComparison U p hp)
    (I : EffectiveCartier X) (D : ComponentCartier hU) (D' : ComponentCartier C.partition),
    RepresentsOnComponents I.val D → IsPointPullback C D D' →
    IsEffectiveCartier (imageIdeal I.val (projection p)) ∧
      RepresentsOnComponents (imageIdeal I.val (projection p)) D'

/-- The full exceptional divisor is contained in the inverse image of an
affine neighbourhood of the center. The comparison preserves its ideal. -/
def exceptionalAffineType : Prop :=
  ∀ {X : Scheme.{u}} (p : X) (hp : IsClosed ({p} : Set X)),
    ∃ (U : X.affineOpens) (hpU : p ∈ U.1),
      let q : U.1.toScheme := ⟨p, hpU⟩
      ∃ (b : blowupScheme q ⟶ blowupScheme p) (e : exceptionalScheme q ≅ exceptionalScheme p),
        IsPullback b (projection q) (projection p) U.1.ι ∧
        (exceptional p).comap b = exceptional q ∧
        e.hom ≫ exceptionalInclusion p = exceptionalInclusion q ≫ b ∧
        Nonempty ((Scheme.Modules.pullback (exceptionalInclusion p)).obj
            (dual (idealModule (exceptional p))) ≅
          (Scheme.Modules.pullback e.inv).obj
            ((Scheme.Modules.pullback (exceptionalInclusion q)).obj
              (dual (idealModule (exceptional q)))))

/-- The projective line and the inverse of its positive twist, over the
specified ground field. The polynomial pieces identify the twist with
degree-one homogeneous coordinates. -/
def exceptionalProjectiveLineType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (hX : PureSurface X)
    (p : X) (hp : IsClosed ({p} : Set X)),
    let S := Spec (.of k)
    ∃ (A : PolynomialPieces S 1),
      projectiveSpace S 1 = RelativeProj.relativeProj S A.algebra ∧
      ∃ F : exceptionalScheme p ≅ (RelativeProj.relativeProj S A.algebra).left,
        F.hom ≫ (RelativeProj.relativeProj S A.algebra).hom =
          exceptionalInclusion p ≫ projection p ≫ s ∧
        Nonempty ((Scheme.Modules.pullback (exceptionalInclusion p)).obj
          (dual (idealModule (exceptional p))) ≅
          (Scheme.Modules.pullback F.hom).obj (dual (ProjTwistingLine.twisting S A.algebra)))

def exceptionalRestrictionTrivialType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (p : X) (hp : IsClosed ({p} : Set X))
    (L : LineBundle X),
    Nonempty ((Scheme.Modules.pullback (exceptionalInclusion p ≫ projection p)).obj L.val ≅
      unit (exceptionalScheme p))

/-- The two degrees make sense on the actual exceptional curve even for
nonprojective or disconnected ambient surfaces. -/
def exceptionalDegreesType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (hX : PureSurface X)
    (p : X) (hp : IsClosed ({p} : Set X)),
    let e := exceptionalInclusion p
    let t := e ≫ projection p ≫ s
    ∃ (hI : IsIntegral (exceptionalScheme p)) (hN : IsNoetherian (exceptionalScheme p)),
      letI := hI; letI := hN
      IsCurveDegree t ((Scheme.Modules.pullback e).obj
        (dual (idealModule (exceptional p)))) (-1) ∧
      ∀ L : LineBundle X, IsCurveDegree t
        ((Scheme.Modules.pullback (e ≫ projection p)).obj L.val) 0

/-- A signed representative of an effective ideal has the dual ideal as its
line bundle. This relates the exceptional ideal model to component gluing. -/
def effectiveLineBundleType : Prop :=
  ∀ {ι : Type u} {X : Scheme.{u}} (U : ι → X.Opens) (hU : IntegralPartition U)
    (I : EffectiveCartier X) (D : ComponentCartier hU) (M : X.Modules),
    RepresentsOnComponents I.val D → GluesDivisor D M →
    Nonempty (M ≅ dual (idealModule I.val))

/-- When SUR02 applies, the degree computation is the Chow intersection number. -/
def projectiveIntersectionsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (hX : PureSurface X) (p : X) (hp : IsClosed ({p} : Set X)),
    let B := blowupScheme p
    let t := projection p ≫ s
    ∀ [IsIntegral X] [IsIntegral B] [IsNoetherian B] [IsDominant (projection p)] [Smooth t],
      ClassicallyProjective t →
      ∀ {hB : topologicalKrullDim B = 2} (A : SurfaceChow t hB)
        (H : EffectiveCartier B) (_ : H.val = exceptional p)
        (E D : CartierDiv B) (D₀ : CartierDiv X),
        RepresentsEffective H E → IsPulledBack (projection p) D₀ D →
        intersectionPairingValue A (divisorClass E) (divisorClass E) = -1 ∧
        intersectionPairingValue A (divisorClass D) (divisorClass E) = 0

/-- Scheme-theoretic closure of the restriction of the extended divisor's
ideal to the complement of the exceptional divisor. -/
def strictTransformIdeal {X : Scheme.{u}} (p : X) (I : X.IdealSheafData) :
    (blowupScheme p).IdealSheafData :=
  let W : (blowupScheme p).Opens := (exceptional p).support.compl
  ((I.comap (projection p)).comap W.ι).map W.ι

/-- For a principal nonzero stalk ideal this is the maximal-ideal order of
any generator. In particular the unit ideal has order zero. -/
def HasPointMultiplicity (p : X) (I : X.IdealSheafData) (m : ℕ) : Prop :=
  let J := ClosedSubschemes.idealStalk I p
  let M := IsLocalRing.maximalIdeal (X.presheaf.stalk p)
  J ≤ M ^ m ∧ ¬ J ≤ M ^ (m + 1)

def totalTransformType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s] (hX : PureSurface X)
    (U : irreducibleComponents X → X.Opens)
    (hU : IntegralPartition U) (_ : ∀ j, (U j : Set X) = j.1)
    (p : X) (hp : IsClosed ({p} : Set X)) (C : PointComparison U p hp)
    (I : EffectiveCartier X) (D : ComponentCartier hU)
    (T E : ComponentCartier C.partition),
    RepresentsOnComponents I.val D → IsPointPullback C D T →
    RepresentsOnComponents (exceptional p) E →
    ∃ (m : ℕ) (D' : ComponentCartier C.partition),
      HasPointMultiplicity p I.val m ∧
      IsEffectiveCartier (strictTransformIdeal p I.val) ∧
      RepresentsOnComponents (strictTransformIdeal p I.val) D' ∧
      T = D' + m • E ∧
      ∀ j, p ∉ U j → D' j = T j

end

end Specs.SchemeFoundations.PointBlowupIntersectionFormulas
