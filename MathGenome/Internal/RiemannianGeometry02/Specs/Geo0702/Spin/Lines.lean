import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.UnitCircle
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleGluing
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SingularChains
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! Unit transition presentations, with the convention (s_j=s_i g_{ij}). -/

set_option autoImplicit false
set_option linter.checkUnivs false

noncomputable section

namespace Specs.Geo0702.Spin.Lines

open Set Bundle
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.BundleData
open Specs.Geo0702.Core.Principal

universe u v w
variable {M : Type u} [TopologicalSpace M] {ι : Type v}

/-- The unit group of a real metric line in a unit frame, with its subspace topology. -/
abbrev Sign := Metric.sphere (0 : ℝ) 1

/-- The positive unit and the negative unit correspond to 0 and 1, respectively. -/
def signBit : Sign → ZMod 2 := fun s => if (s : ℝ) = 1 then 0 else 1

/-- Trivializing data for a metric line in local unit frames. The same
transition data also present its principal bundle of unit vectors. -/
structure UnitTransitions (G : Type*) [Group G] [TopologicalSpace G]
    (M : Type u) [TopologicalSpace M] (ι : Type v) where
  baseSet : ι → Set M
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  covers : ∀ x : M, ∃ i, x ∈ baseSet i
  g : ι → ι → M → G
  continuousOn_g : ∀ i j, ContinuousOn (g i j) (baseSet i ∩ baseSet j)
  self : ∀ i x, x ∈ baseSet i → g i i x = 1
  comp : ∀ i j k x, x ∈ baseSet i → x ∈ baseSet j → x ∈ baseSet k →
    g i j x * g j k x = g i k x

abbrev RealMetricLine (M : Type u) [TopologicalSpace M] (ι : Type v) :=
  UnitTransitions Sign M ι

abbrev HermitianLine (M : Type u) [TopologicalSpace M] (ι : Type v) :=
  UnitTransitions Circle M ι

section Transitions

variable {G : Type*} [Group G] [TopologicalSpace G] {F : Type*} [TopologicalSpace F]

/-- The glued bundle in the given representation. The transition from
j-coordinates to i-coordinates is the action of (g_{ij}). -/
def bundleCore (T : UnitTransitions G M ι) [MulAction G F]
    (hact : Continuous (fun z : G × F => z.1 • z.2)) :
    FiberBundleCore ι M F where
  baseSet := T.baseSet
  isOpen_baseSet := T.isOpen_baseSet
  indexAt x := (T.covers x).choose
  mem_baseSet_at x := (T.covers x).choose_spec
  coordChange i j x f := T.g j i x • f
  coordChange_self i x hx f := by rw [T.self i x hx, one_smul]
  continuousOn_coordChange i j := by
    exact hact.comp_continuousOn (((T.continuousOn_g j i).comp continuous_fst.continuousOn
      (fun p hp => ⟨hp.1.2, hp.1.1⟩)).prodMk continuous_snd.continuousOn)
  coordChange_comp i j k x hx f := by
    rw [← mul_smul, T.comp k j i x hx.2 hx.1.2 hx.1.1]

variable {K : Type*} [NontriviallyNormedField K]
abbrev UnitScalars (K : Type*) [NontriviallyNormedField K] := Metric.sphere (0 : K) 1

instance unitScalarAction : MulAction (UnitScalars K) K where
  smul z v := (z : K) * v
  one_smul v := one_mul v
  mul_smul z w v := mul_assoc (z : K) w v

/-- The linear bundle core in a local unit frame. It gives actual continuous
real or complex vector bundle operations on the glued total space. -/
def lineVectorCore (T : UnitTransitions (UnitScalars K) M ι) :
    VectorBundleCore K M K ι where
  baseSet := T.baseSet
  isOpen_baseSet := T.isOpen_baseSet
  indexAt x := (T.covers x).choose
  mem_baseSet_at x := (T.covers x).choose_spec
  coordChange i j x := ContinuousLinearMap.lsmul K K (T.g j i x : K)
  coordChange_self i x hx v := by
    change (T.g i i x : K) * v = v
    rw [T.self i x hx]
    exact one_mul v
  continuousOn_coordChange i j :=
    ((ContinuousLinearMap.lsmul K K).continuous.comp continuous_subtype_val).comp_continuousOn
      ((T.continuousOn_g j i).mono (fun _ h => ⟨h.2, h.1⟩))
  coordChange_comp i j k x hx v := by
    change (T.g k j x : K) * ((T.g j i x : K) * v) = (T.g k i x : K) * v
    rw [← mul_assoc]
    exact congrArg (fun z : UnitScalars K => (z : K) * v) (T.comp k j i x hx.2 hx.1.2 hx.1.1)

/-- The vector total space with the topology glued by the scalar transitions. -/
abbrev lineCore (T : UnitTransitions (UnitScalars K) M ι) : FiberBundleCore ι M K :=
  (lineVectorCore T).toFiberBundleCore

/-- The unit-vector total space, glued by the same transition functions. -/
def frameCore [ContinuousMul G] (T : UnitTransitions G M ι) : FiberBundleCore ι M G :=
  bundleCore T (continuous_fst.mul continuous_snd)

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

/-- Tensor coordinates are products of coordinates in the two local unit frames. -/
def tensor {J : Type*} [ContinuousMul A]
    (T : UnitTransitions A M ι) (U : UnitTransitions A M J) :
    UnitTransitions A M (ι × J) where
  baseSet i := T.baseSet i.1 ∩ U.baseSet i.2
  isOpen_baseSet i := (T.isOpen_baseSet i.1).inter (U.isOpen_baseSet i.2)
  covers x := by
    obtain ⟨i, hi⟩ := T.covers x
    obtain ⟨j, hj⟩ := U.covers x
    exact ⟨(i, j), hi, hj⟩
  g i j x := T.g i.1 j.1 x * U.g i.2 j.2 x
  continuousOn_g i j := ((T.continuousOn_g i.1 j.1).mono (fun _ hx => ⟨hx.1.1, hx.2.1⟩)).mul
    ((U.continuousOn_g i.2 j.2).mono (fun _ hx => ⟨hx.1.2, hx.2.2⟩))
  self i x hx := by rw [T.self _ _ hx.1, U.self _ _ hx.2, mul_one]
  comp i j k x hi hj hk := by
    rw [mul_mul_mul_comm, T.comp _ _ _ _ hi.1 hj.1 hk.1, U.comp _ _ _ _ hi.2 hj.2 hk.2]

/-- Dual coordinates use the inverse transition in the dual unit frame. -/
def dual [ContinuousInv A] (T : UnitTransitions A M ι) :
    UnitTransitions A M ι where
  baseSet := T.baseSet
  isOpen_baseSet := T.isOpen_baseSet
  covers := T.covers
  g i j x := (T.g i j x)⁻¹
  continuousOn_g i j := (T.continuousOn_g i j).inv
  self i x hx := by rw [T.self i x hx, inv_one]
  comp i j k x hi hj hk := by rw [← mul_inv, T.comp i j k x hi hj hk]

/-- Smoothness uses ambient real extensions in the given base atlas. For
unitary transitions the scalar test agrees with smoothness into the embedded
unit circle. For real signs it holds for locally constant transitions. -/
structure SmoothUnitTransitions {n : ℕ} {a : ModelKind} [NormedAlgebra ℝ K]
    (S : SmoothManifold n a M) (ι : Type v) extends UnitTransitions (UnitScalars K) M ι where
  smooth_g : ∀ i j, SmoothOnBase S (fun x => (g i j x : K)) (baseSet i ∩ baseSet j)

/-- A smooth real metric line given by local unit frames. -/
abbrev SmoothRealMetricLine {n : ℕ} {a : ModelKind} (S : SmoothManifold n a M)
    (ι : Type v) := SmoothUnitTransitions (K := ℝ) S ι

/-- A smooth Hermitian line given by local unitary frames. -/
abbrev SmoothHermitianLine {n : ℕ} {a : ModelKind} (S : SmoothManifold n a M)
    (ι : Type v) := SmoothUnitTransitions (K := ℂ) S ι

/-- Change only the universe of the structure group. -/
def liftTransitions (T : UnitTransitions G M ι) :
    UnitTransitions (ULift.{u} G) M ι where
  baseSet := T.baseSet
  isOpen_baseSet := T.isOpen_baseSet
  covers := T.covers
  g i j x := ULift.up (T.g i j x)
  continuousOn_g i j := Homeomorph.ulift.symm.continuous.comp_continuousOn (T.continuousOn_g i j)
  self i x hx := congrArg ULift.up (T.self i x hx)
  comp i j k x hi hj hk := congrArg ULift.up (T.comp i j k x hi hj hk)

/-- Undo the universe lift of the structure group without changing local frames. -/
def lowerTransitions {w : Type*} [Group w] [TopologicalSpace w]
    (T : UnitTransitions (ULift.{u} w) M ι) :
    UnitTransitions w M ι where
  baseSet := T.baseSet
  isOpen_baseSet := T.isOpen_baseSet
  covers := T.covers
  g i j x := (T.g i j x).down
  continuousOn_g i j := Homeomorph.ulift.continuous.comp_continuousOn (T.continuousOn_g i j)
  self i x hx := congrArg ULift.down (T.self i x hx)
  comp i j k x hi hj hk := congrArg ULift.down (T.comp i j k x hi hj hk)

/-- Removing a universe lift from the fiber coordinates preserves the glued topology. -/
def LiftedFrameComparisonType {X : Type u} [TopologicalSpace X] {J : Type v}
    {H : Type w} [Group H] [TopologicalSpace H] [ContinuousMul H]
    (T : UnitTransitions H X J) :=
  { e : (frameCore (liftTransitions T)).TotalSpace ≃ₜ (frameCore T).TotalSpace //
    ∀ p, (e p).proj = p.proj ∧
      (show H from (e p).2) = (show ULift.{u} H from p.2).down }

abbrev LiftedFrameComparisonConstructionType :=
  ∀ {X : Type u} [TopologicalSpace X] {J : Type v} {H : Type w}
    [Group H] [TopologicalSpace H] [ContinuousMul H]
    (T : UnitTransitions H X J), LiftedFrameComparisonType T

def SmoothTensorType {n : ℕ} {a : ModelKind} [NormedAlgebra ℝ K] {J : Type*}
    {S : SmoothManifold n a M} (T : SmoothUnitTransitions S ι (K := K))
    (U : SmoothUnitTransitions S J (K := K)) :=
  { V : SmoothUnitTransitions S (ι × J) (K := K) //
    V.toUnitTransitions = tensor T.toUnitTransitions U.toUnitTransitions }

def SmoothDualType {n : ℕ} {a : ModelKind} [NormedAlgebra ℝ K]
    {S : SmoothManifold n a M} (T : SmoothUnitTransitions S ι (K := K)) :=
  { V : SmoothUnitTransitions S ι (K := K) // V.toUnitTransitions = dual T.toUnitTransitions }

/-- The length on the glued total space in its chosen unit coordinates. -/
def lineLength (T : UnitTransitions (UnitScalars K) M ι)
    (p : (lineCore T).TotalSpace) : ℝ := ‖(show K from p.2)‖

/-- First-slot-linear fiber metric in the chosen unit coordinates. -/
def linePairing {𝕂 : Type*} [RCLike 𝕂] (T : UnitTransitions (UnitScalars 𝕂) M ι)
    {x : M} (v w : (lineCore T).Fiber x) : 𝕂 :=
  (show 𝕂 from v) * star (show 𝕂 from w)

def LinePairingInvariant : Prop :=
  ∀ {𝕂 : Type w} [RCLike 𝕂] (T : UnitTransitions (UnitScalars 𝕂) M ι)
    (i j : ι) (x : M) (v w : 𝕂),
    (lineCore T).coordChange i j x v * star ((lineCore T).coordChange i j x w) = v * star w

def UnitVectorSpace (T : UnitTransitions (UnitScalars K) M ι) :=
  { p : (lineCore T).TotalSpace // lineLength T p = 1 }

instance unitVectorSpaceTopology (T : UnitTransitions (UnitScalars K) M ι) :
    TopologicalSpace (UnitVectorSpace T) := inferInstanceAs
  (TopologicalSpace { p : (lineCore T).TotalSpace // lineLength T p = 1 })

def FrameUnitHomeomorphType (T : UnitTransitions (UnitScalars K) M ι) :=
  { e : (frameCore T).TotalSpace ≃ₜ UnitVectorSpace T //
    ∀ p : (frameCore T).TotalSpace,
      ((e p).val.proj = p.proj) ∧
      ((show K from (e p).val.2) = ((show UnitScalars K from p.2) : K)) }

end Transitions

section Principal

variable {G P : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace P]

/-- Presentation from local sections of the existing principal right bundle. -/
def PrincipalPresentationType (B : PrincipalBundle G M P) :=
  UnitTransitions G M (↥B.charts)

def PrincipalPresentationFormula (B : PrincipalBundle G M P) (T : PrincipalPresentationType B) :
    Prop :=
  (T.baseSet = fun i => i.val.baseSet) ∧
    ∀ (i j : ↥B.charts) (x : M) (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet),
      T.g i j x = i.val.transition j.val ⟨x, hi, hj⟩

/-- Principal realizations use the explicit open product charts of the frame core. -/
def FramePrincipalType [ContinuousMul G] (T : UnitTransitions G M ι) :=
  @PrincipalBundle G M (frameCore T).TotalSpace _ _ _ (frameCore T).toTopologicalSpace

def FramePrincipalFormula [ContinuousMul G] (T : UnitTransitions G M ι)
    (B : FramePrincipalType T) : Prop :=
  (∀ p, B.proj p = p.proj) ∧
  (∀ p g, B.action.act p g = ⟨p.proj, @HMul.hMul G G G _ p.2 g⟩) ∧
  ∃ c : ι → PrincipalChart B.proj B.action,
    B.charts = Set.range c ∧
    ∃ _h : ∀ i, (c i).baseSet = T.baseSet i,
      (∀ i (p : B.proj ⁻¹' (c i).baseSet),
        ((c i).trivialization p).2 = ((frameCore T).localTriv i p.val).2) ∧
      ∀ i j x (hi : x ∈ (c i).baseSet) (hj : x ∈ (c j).baseSet),
        (c i).transition (c j) ⟨x, hi, hj⟩ = T.g i j x

abbrev PresentPrincipalType := ∀ {X Q H : Type u} [TopologicalSpace X]
    [TopologicalSpace Q] [TopologicalSpace H] [Group H] (B : PrincipalBundle H X Q),
    {T : PrincipalPresentationType B // PrincipalPresentationFormula B T}

abbrev RealizeFramesType := ∀ {X H : Type u} [TopologicalSpace X]
    [TopologicalSpace H] [Group H] [IsTopologicalGroup H] {J : Type v}
    (T : UnitTransitions H X J), {B : FramePrincipalType T // FramePrincipalFormula T B}

/-- The line associated to a principal bundle of unit scalars, specified
by the scalar transitions of its actual local sections. -/
abbrev AssociateLineType :=
  ∀ {X P : Type u} [TopologicalSpace X] [TopologicalSpace P] {K : Type}
    [NontriviallyNormedField K]
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) X P),
    { T : UnitTransitions (UnitScalars K) X ↥B.charts //
      PrincipalPresentationFormula B (liftTransitions T) }

abbrev UnitFramesConstructionType :=
  ∀ {X : Type u} [TopologicalSpace X] {J : Type v} {K : Type}
    [NontriviallyNormedField K] (T : UnitTransitions (UnitScalars K) X J),
    { B : FramePrincipalType (liftTransitions T) //
      FramePrincipalFormula (liftTransitions T) B ∧
      ∃ e : (frameCore (liftTransitions T)).TotalSpace ≃ₜ UnitVectorSpace T,
        ∀ p : (frameCore (liftTransitions T)).TotalSpace,
          B.proj p = (e p).val.proj ∧
          ∀ g : ULift.{u} (UnitScalars K),
            (e (B.action.act p g)).val.proj = (e p).val.proj ∧
            (show K from (e (B.action.act p g)).val.2) =
              (show K from (e p).val.2) * (g.down : K) }

/-- Smooth principal unit-bundle data in local unit charts. This formulation
uses the inclusion of the sign group in the real line or the unit circle
in the complex plane to test the smooth transitions. -/
def SmoothPrincipalTransitions {n : ℕ} {a : ModelKind} {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℝ K] (S : SmoothManifold n a M)
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) M P) : Prop :=
  ∀ i j : ↥B.charts,
    ∃ f : M → K, SmoothOnBase S f (i.val.baseSet ∩ j.val.baseSet) ∧
      ∀ x : ↥(i.val.baseSet ∩ j.val.baseSet), f x = ((i.val.transition j.val x).down : K)

def PresentSmoothPrincipalType {n : ℕ} {a : ModelKind} {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℝ K] (S : SmoothManifold n a M)
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) M P) :=
  SmoothPrincipalTransitions S B →
    {T : SmoothUnitTransitions (K := K) S ↥B.charts //
      PrincipalPresentationFormula B (liftTransitions T.toUnitTransitions)}

def RealizeSmoothFramesType {n : ℕ} {a : ModelKind} {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra ℝ K] {S : SmoothManifold n a M}
    (T : SmoothUnitTransitions (K := K) S ι) :=
  {B : FramePrincipalType (liftTransitions T.toUnitTransitions) //
    FramePrincipalFormula (liftTransitions T.toUnitTransitions) B ∧
      SmoothPrincipalTransitions S B}

end Principal

section SmoothAtlas

open _root_.SmoothManifolds.MapData

/-- The stereographic atlas on the universe-lifted circle used in principal charts. -/
def circleFrameAtlas : Set (ModelChart 1 .euclidean (ULift.{u} Circle)) :=
  transportAtlas Homeomorph.ulift.symm Specs.Geo0702.Spin.UnitCircle.circleAtlasValue

abbrev CircleFrameAtlasType := type_of% @circleFrameAtlas

def SignFrameManifoldType : Prop :=
  Nonempty (SmoothManifold 0 .euclidean (ULift.{u} Sign))

def CircleFrameManifoldType : Prop :=
  ∃ L : SmoothManifold 1 .euclidean (ULift.{u} Circle),
    L.topologicalManifold.atlas = circleFrameAtlas ∧
    L.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas

/-- Scalar regularity of an overlap map, with extensions defined only as
required by the base smoothness test. -/
def OverlapScalarSmooth {n : ℕ} {a : ModelKind} {K : Type}
    [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    (S : SmoothManifold n a M) {U : Set M} (f : U → ULift.{u} (UnitScalars K)) : Prop :=
  ∃ F : M → K, SmoothOnBase S F U ∧ ∀ x : U, F x = (f x).down.val

def SignOverlapSmoothType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (L : SmoothManifold 0 .euclidean (ULift.{u} Sign))
    (U : Set M) (hU : IsOpen U) (f : U → ULift.{u} Sign),
    OverlapScalarSmooth S f ↔ IsSmoothMap (openManifold S U hU) L f

def CircleOverlapSmoothType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (L : SmoothManifold 1 .euclidean (ULift.{u} Circle)),
    L.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas →
    ∀ (U : Set M) (hU : IsOpen U) (f : U → ULift.{u} Circle),
      OverlapScalarSmooth S f ↔ IsSmoothMap (openManifold S U hU) L f

/-- Transition smoothness as used by principal bundles in the base and group atlases. -/
def AtlasPrincipalTransitions {n d : ℕ} {a : ModelKind} {G P : Type u}
    [Group G] [TopologicalSpace G] [TopologicalSpace P]
    (S : SmoothManifold n a M) (L : SmoothManifold d .euclidean G)
    (B : PrincipalBundle G M P) : Prop :=
  ∀ i j : ↥B.charts,
    IsSmoothMap (openManifold S (i.val.baseSet ∩ j.val.baseSet)
      (i.val.isOpen_baseSet.inter j.val.isOpen_baseSet)) L (i.val.transition j.val)

def SignPrincipalSmoothType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold n a M) (L : SmoothManifold 0 .euclidean (ULift.{u} Sign))
    (B : PrincipalBundle (ULift.{u} Sign) M P),
    SmoothPrincipalTransitions S B ↔ AtlasPrincipalTransitions S L B

def CirclePrincipalSmoothType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M P : Type u} [TopologicalSpace M] [TopologicalSpace P]
    (S : SmoothManifold n a M) (L : SmoothManifold 1 .euclidean (ULift.{u} Circle)),
    L.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas →
    ∀ (B : PrincipalBundle (ULift.{u} Circle) M P),
      SmoothPrincipalTransitions S B ↔ AtlasPrincipalTransitions S L B

end SmoothAtlas

section Edge

variable {P : Type u} [TopologicalSpace P]

/-- A pointwise choice of unit vectors. No continuity of the choice is required. -/
structure UnitVectorChoice (B : PrincipalBundle (ULift.{u} Sign) M P) where
  vector : M → P
  over : ∀ x, B.proj (vector x) = x

/-- A unit vector at each base point, obtained from any principal chart through it. -/
def chooseUnitVectors (B : PrincipalBundle (ULift.{u} Sign) M P) : UnitVectorChoice B where
  vector x := (B.covers x).choose.section ⟨x, (B.covers x).choose_spec.2⟩
  over x := (B.covers x).choose.section_proj ⟨x, (B.covers x).choose_spec.2⟩

abbrev chooseUnitVectorsType := type_of% @chooseUnitVectors

def SignCovering : Prop :=
  ∀ (B : PrincipalBundle (ULift.{u} Sign) M P) (x : M), IsEvenlyCovered B.proj x (ULift.{u} Sign)

/-- The barycentric 1-simplex in vertex order, using the standard interval identification. -/
def edgePath (e : P202Specs.SingularChains.Simplex (TopCat.of M) 1) :
    C(unitInterval, M) :=
  (P202Specs.SingularChains.simplexEquiv (TopCat.of M) 1 e).comp
    ⟨Convexity.StdSimplex.homeomorphI.symm, Convexity.StdSimplex.homeomorphI.symm.continuous⟩

/-- The edge discrepancy is the terminal sign relative to the selected
unit vector, computed after lifting from the selected initial unit vector. -/
def EdgeDiscrepancyType (B : PrincipalBundle (ULift.{u} Sign) M P) :=
  UnitVectorChoice B → P202Specs.SingularChains.Simplex (TopCat.of M) 1 → ZMod 2

def EdgeDiscrepancyFormula (B : PrincipalBundle (ULift.{u} Sign) M P) (d : EdgeDiscrepancyType B) :
    Prop :=
  ∀ s e (lift : C(unitInterval, P)),
    B.proj ∘ lift = edgePath e → lift 0 = s.vector (edgePath e 0) →
    ∃ g : ULift.{u} Sign, lift 1 = B.action.act (s.vector (edgePath e 1)) g ∧ d s e = signBit g.down

abbrev ConstructDiscrepancyType := ∀ {X Q : Type u} [TopologicalSpace X]
    [TopologicalSpace Q] (B : PrincipalBundle (ULift.{u} Sign) X Q),
    {d : EdgeDiscrepancyType B // EdgeDiscrepancyFormula B d}

end Edge

/-- In a unitary frame the underlying real plane has the ordered basis (1,i). -/
abbrev complexOrientation : Orientation ℝ ℂ (Fin 2) := Complex.basisOneI.orientation

def ComplexOrientationInvariant : Prop :=
  ∀ z : Circle, LinearMap.det ((rotation z).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = 1 ∧
    Orientation.map (Fin 2) (rotation z).toLinearEquiv complexOrientation = complexOrientation

def SignBitEquiv : Prop :=
  Function.Bijective signBit ∧ ∀ x y, signBit (x * y) = signBit x + signBit y

abbrev SignEquivType := Sign ≃* Multiplicative (ZMod 2)

def SignEquivFormula (e : SignEquivType) : Prop :=
  ∀ s : Sign, (e s).toAdd = signBit s

abbrev ConstructSignEquivType := { e : SignEquivType // SignEquivFormula e }

abbrev lineVectorCoreType := type_of% @lineVectorCore
abbrev linePairingType := type_of% @linePairing

abbrev lowerTransitionsType := type_of% @lowerTransitions
abbrev SmoothPrincipalTransitionsType := type_of% @SmoothPrincipalTransitions

abbrev SignCoveringType := ∀ {M P : Type u} [TopologicalSpace M] [TopologicalSpace P],
  SignCovering (M := M) (P := P)
abbrev LinePairingInvariantType := ∀ {M : Type u} [TopologicalSpace M] {ι : Type v},
  LinePairingInvariant.{u, v, w} (M := M) (ι := ι)
abbrev FrameUnitHomeomorphConstructionType :=
  ∀ {M : Type u} [TopologicalSpace M] {ι : Type v} {K : Type*} [NontriviallyNormedField K]
    (T : UnitTransitions (UnitScalars K) M ι), FrameUnitHomeomorphType T
abbrev SmoothTensorConstructionType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    {ι : Type v} {J : Type*} (T : SmoothUnitTransitions (K := K) S ι)
    (U : SmoothUnitTransitions (K := K) S J), SmoothTensorType T U
abbrev SmoothDualConstructionType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    {ι : Type v} (T : SmoothUnitTransitions (K := K) S ι), SmoothDualType T
abbrev PresentSmoothPrincipalConstructionType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {P : Type u} [TopologicalSpace P]
    {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    (B : PrincipalBundle (ULift.{u} (UnitScalars K)) M P), PresentSmoothPrincipalType S B
abbrev RealizeSmoothFramesConstructionType :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    (T : SmoothUnitTransitions (K := K) S ι), RealizeSmoothFramesType T

abbrev UnitTransitionsType := type_of% @UnitTransitions
abbrev UnitTransitionsValue : UnitTransitionsType := @UnitTransitions
abbrev RealMetricLineType := type_of% @RealMetricLine
abbrev HermitianLineType := type_of% @HermitianLine
abbrev SmoothUnitTransitionsType := type_of% @SmoothUnitTransitions
abbrev SmoothUnitTransitionsValue : SmoothUnitTransitionsType := @SmoothUnitTransitions
abbrev SmoothRealMetricLineType := type_of% @SmoothRealMetricLine
abbrev SmoothHermitianLineType := type_of% @SmoothHermitianLine
abbrev bundleCoreType := type_of% @bundleCore
abbrev lineCoreType := type_of% @lineCore
abbrev frameCoreType := type_of% @frameCore
abbrev lineLengthType := type_of% @lineLength
abbrev UnitVectorSpaceType := type_of% @UnitVectorSpace
abbrev tensorType := type_of% @tensor
abbrev dualType := type_of% @dual
abbrev liftTransitionsType := type_of% @liftTransitions
abbrev UnitVectorChoiceType := type_of% @UnitVectorChoice
abbrev UnitVectorChoiceValue : UnitVectorChoiceType := @UnitVectorChoice
abbrev signBitType := type_of% @signBit
abbrev edgePathType := type_of% @edgePath
abbrev complexOrientationType := type_of% @complexOrientation

end Specs.Geo0702.Spin.Lines
