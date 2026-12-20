import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCLift
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Twisting

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.SpinCTwist

open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts
open Specs.Geo0702.Spin.Lines Specs.Geo0702.Spin.SpinCLift Specs.Geo0702.Spin.Twisting
open _root_.Geo0702
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.LieBracketData
open scoped Manifold ContDiff

universe u v

/-- The central circle in the Spin-c quotient, with only a universe change. -/
def centralCircle (n : ℕ) : UnitGroup.{u} →* SpinCGroup.{u} n :=
  MulEquiv.ulift.symm.toMonoidHom.comp
    ((SpinCSpec.circle n).comp MulEquiv.ulift.toMonoidHom)

def determinantOnCircleType : Prop :=
  ∀ (n : ℕ) (z : UnitGroup.{u}), determinantCharacter n (centralCircle n z) = z ^ 2

/-- The determinant of any realization of the contracted twist is the tensor
product of the original determinant and the tensor square of the twisting line. -/
def determinantTwistType : Prop :=
  ∀ {Y P Q : Type u} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    (P₀ : PrincipalBundle (FrameGroup.{u} n) Y P)
    (B : Structure hn e P₀ Q) {J : Type v} (L : HermitianLine Y J)
    (D : UnitFrameBundle L)
    (A : Structure hn e P₀ (ContractTotal (centralCircle n) B.bundle D.val)),
    IsTwist (centralCircle n) D.val B A →
    ∀ (T : HermitianLine Y (↥B.bundle.charts)) (T' : HermitianLine Y (↥A.bundle.charts)),
      DeterminantPresentation B.bundle T → DeterminantPresentation A.bundle T' →
      Nonempty (UnitaryIso (tensor T (tensor L L)) T')

def smoothDeterminantTwistType : Prop :=
  ∀ {Y P Q : Type u} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {n : ℕ} {m : ℕ} {a : ModelKind} {S : SmoothManifold m a Y}
    {LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n)}
    {LH : SmoothManifold (SpinCoverSpec.MatrixGroup.dim n) .euclidean (FrameGroup.{u} n)}
    {LU : SmoothManifold 1 .euclidean UnitGroup.{u}}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH} {UU : LieGroupStructure LU},
    LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas →
    IsSmoothMap LG LU (determinantCharacter n) →
    ∀ (hn : 2 ≤ n) (e : FrameIdentification n) (P₀ : SmoothPrincipalBundle S LH HH P)
      (B : SmoothStructure hn e P₀ LG GG Q) {J : Type v} (L : SmoothHermitianLine S J)
      (D : SmoothUnitFrameBundle L LU UU)
      (A : SmoothStructure hn e P₀ LG GG
        (ContractTotal (centralCircle n) B.bundle.toPrincipalBundle D.val.toPrincipalBundle)),
      IsSmoothTwist (centralCircle n) D.val B A →
      ∀ (T : SmoothHermitianLine S (↥B.bundle.charts))
        (T' : SmoothHermitianLine S (↥A.bundle.charts)),
        DeterminantPresentation B.bundle.toPrincipalBundle T.toUnitTransitions →
        DeterminantPresentation A.bundle.toPrincipalBundle T'.toUnitTransitions →
        ∃ V : SmoothHermitianLine S (↥B.bundle.charts × (J × J)),
          V.toUnitTransitions = tensor T.toUnitTransitions (tensor L.toUnitTransitions L.toUnitTransitions) ∧
          Nonempty (SmoothUnitaryIso V T')

/-- Circle-bundle classes act on classes with just the orthogonal marking. -/
def twistingTorsorType : Prop :=
  ∀ {Y P : Type u} [TopologicalSpace Y] [TopologicalSpace P] {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n) (P₀ : PrincipalBundle (FrameGroup.{u} n) Y P),
    ∃ (g : CommGroup (BundleClass UnitGroup.{u} Y))
      (act : @MulAction (BundleClass UnitGroup.{u} Y)
        (MarkedIsoClass (frameProjection hn e) P₀) g.toMonoid),
      (∀ {E F : Type u} [TopologicalSpace E] [TopologicalSpace F]
        (D₁ : PrincipalBundle UnitGroup.{u} Y E) (D₂ : PrincipalBundle UnitGroup.{u} Y F)
        (D₃ : PrincipalBundle UnitGroup.{u} Y (ContractTotal (MonoidHom.id _) D₁ D₂)),
        IsContract (MonoidHom.id _) D₁ D₂ D₃ →
          bundleClass D₃ = g.mul (bundleClass D₁) (bundleClass D₂)) ∧
      (∀ {Q E : Type u} [TopologicalSpace Q] [TopologicalSpace E]
        (B : Structure hn e P₀ Q) (D : PrincipalBundle UnitGroup.{u} Y E),
        ∃ A : Structure hn e P₀ (ContractTotal (centralCircle n) B.bundle D),
          IsTwist (centralCircle n) D B A) ∧
      (∀ {Q E : Type u} [TopologicalSpace Q] [TopologicalSpace E]
        (B : Structure hn e P₀ Q) (D : PrincipalBundle UnitGroup.{u} Y E)
        (A : Structure hn e P₀ (ContractTotal (centralCircle n) B.bundle D)),
        IsTwist (centralCircle n) D B A →
          liftClass A = act.smul (bundleClass D) (liftClass B)) ∧
      ∀ a b, ∃! x, act.smul x a = b

/-- On smooth classes the operation on circle bundles is contraction. -/
def SmoothTwistAction {Y P : Type u} [TopologicalSpace Y] [TopologicalSpace P]
    {n m : ℕ} {a : ModelKind} {S : SmoothManifold m a Y}
    {LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n)}
    {LH : SmoothManifold (SpinCoverSpec.MatrixGroup.dim n) .euclidean (FrameGroup.{u} n)}
    {LU : SmoothManifold 1 .euclidean UnitGroup.{u}}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH} (UU : LieGroupStructure LU)
    (hn : 2 ≤ n) (e : FrameIdentification n) (P₀ : SmoothPrincipalBundle S LH HH P) : Prop :=
    ∃ (g : CommGroup (SmoothBundleClass S LU UU))
      (act : @MulAction (SmoothBundleClass S LU UU)
        (SmoothMarkedIsoClass (frameProjection hn e) P₀ LG GG) g.toMonoid),
      (∀ {E F : Type u} [TopologicalSpace E] [TopologicalSpace F]
        (D₁ : SmoothPrincipalBundle S LU UU E) (D₂ : SmoothPrincipalBundle S LU UU F)
        (D₃ : SmoothPrincipalBundle S LU UU
          (ContractTotal (MonoidHom.id _) D₁.toPrincipalBundle D₂.toPrincipalBundle)),
        IsSmoothContract (MonoidHom.id _) D₁ D₂ D₃ →
          smoothBundleClass D₃ = g.mul (smoothBundleClass D₁) (smoothBundleClass D₂)) ∧
      (∀ {Q E : Type u} [TopologicalSpace Q] [TopologicalSpace E]
        (B : SmoothStructure hn e P₀ LG GG Q) (D : SmoothPrincipalBundle S LU UU E),
        ∃ A : SmoothStructure hn e P₀ LG GG
          (ContractTotal (centralCircle n) B.bundle.toPrincipalBundle D.toPrincipalBundle),
          IsSmoothTwist (centralCircle n) D B A) ∧
      (∀ {Q E : Type u} [TopologicalSpace Q] [TopologicalSpace E]
        (B : SmoothStructure hn e P₀ LG GG Q) (D : SmoothPrincipalBundle S LU UU E)
        (A : SmoothStructure hn e P₀ LG GG
          (ContractTotal (centralCircle n) B.bundle.toPrincipalBundle D.toPrincipalBundle)),
        IsSmoothTwist (centralCircle n) D B A →
          smoothLiftClass A = act.smul (smoothBundleClass D) (smoothLiftClass B)) ∧
      ∀ a b, ∃! x, act.smul x a = b

/-- The standard Spin-c atlas and the corresponding Cayley and circle atlases
give the smooth torsor over any fixed orthogonal marking. -/
def smoothTwistingTorsorType : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    (K : SpinCoverSpec.MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ)),
    ∃ C : ChartedSpace (SpinCSpec.Coord n) (SpinCSpec.SpinC n),
      letI := C
      SpinCSpec.StandardManifold n ∧
      ∀ {Y P : Type u} [TopologicalSpace Y] [TopologicalSpace P]
        {m : ℕ} {a : ModelKind} {S : SmoothManifold m a Y}
        {LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n)}
        {LH : SmoothManifold (SpinCoverSpec.MatrixGroup.dim n) .euclidean (FrameGroup.{u} n)}
        {LU : SmoothManifold 1 .euclidean UnitGroup.{u}}
        {GG : LieGroupStructure LG} {HH : LieGroupStructure LH} (UU : LieGroupStructure LU)
        (P₀ : SmoothPrincipalBundle S LH HH P),
        LG.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (transportAtlas Homeomorph.ulift.symm (SpinCSpec.standardAtlas n)) →
        LH.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (transportAtlas Homeomorph.ulift.symm (Set.range K.chart)) →
        LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas →
        IsSmoothMap LG LU (determinantCharacter n) ∧ SmoothTwistAction (GG := GG) UU hn e P₀

end Specs.Geo0702.Spin.SpinCTwist
