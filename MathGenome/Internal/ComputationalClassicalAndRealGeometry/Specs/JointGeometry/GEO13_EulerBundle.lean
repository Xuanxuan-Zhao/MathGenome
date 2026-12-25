import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomIso
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CohomologyRing
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.OrientationClass

noncomputable section

open CategoryTheory Set Topology
open Bundle (TotalSpace)
open SmoothManifolds.ModelData (Euclidean)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair eulerClass)
open Geo0702.Cohomology.Spec (Absolute Relative relativePullback productSubspaces relativeExterior)
open P202Specs.RelativeCupProduct (TwoSubspaces)
open P202Specs.AlexanderWhitney (productSpace)
open JointGeometry.ThomIso.Specs (F₂ Normalized mem_punctured punctured_open FiberNorm)
open _root_.Specs.Geo0702.Spin.OrientationClass (SignBundle w1)
open _root_.Specs.Geo0702.Spin.Lines
open _root_.Specs.Geo0702.Core.Principal

namespace JointGeometry.EulerBundle.Specs

open private positiveCoordinates_continuous positiveCoordinates_ne_zero from
  MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.ThomData

universe u v w z

abbrev relativeProduct := JointGeometry.CohomologyRing.Specs.naturalRelativeProduct.{u}
abbrev cupRing := JointGeometry.CohomologyRing.Specs.naturalRing.{u}

section Whitney

variable {X : Type u} [TopologicalSpace X] {p q : ℕ}
  {I : Type v} {J : Type w} {K : Type z} {E F : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (TotalSpace (Euclidean p) E)]
  [TopologicalSpace (TotalSpace (Euclidean q) F)]
  [TopologicalSpace (TotalSpace (Euclidean (p + q)) fun x => E x × F x)]

variable (B : RealBundleAtlas p I E) (C : RealBundleAtlas q J F)
  (D : RealBundleAtlas (p + q) K fun x => E x × F x)

/-- The topology of a Whitney sum is the subspace topology from the product
of the two total spaces, using the equal-basepoint locus. -/
def whitneyEmbedding (x : (bundlePair D).space) :
    productSpace (bundlePair B).space (bundlePair C).space :=
  (⟨x.proj, x.snd.1⟩, ⟨x.proj, x.snd.2⟩)

abbrev IsWhitneyTopology : Prop := IsInducing (whitneyEmbedding B C D)

theorem productOpen : (productSubspaces (bundlePair B) (bundlePair C)).IsOpen :=
  ⟨(punctured_open B).preimage continuous_fst, (punctured_open C).preimage continuous_snd⟩

/-- The actual inclusion of the Whitney sum into the exterior direct sum
over the product base, as a map of punctured bundle pairs. -/
def whitneyPairMap (h : IsWhitneyTopology B C D) :
    bundlePair D ⟶ (productSubspaces (bundlePair B) (bundlePair C)).unionPair :=
  ⟨TopCat.ofHom ⟨whitneyEmbedding B C D, h.continuous⟩, fun x hx => by
    by_contra hn
    have h₁ := fun h => hn (Or.inl h)
    have h₂ := fun h => hn (Or.inr h)
    have e₁ : x.snd.1 = 0 := not_ne_iff.mp fun he =>
      h₁ ((mem_punctured B ⟨x.proj, x.snd.1⟩).2 he)
    have e₂ : x.snd.2 = 0 := not_ne_iff.mp fun he =>
      h₂ ((mem_punctured C ⟨x.proj, x.snd.2⟩).2 he)
    exact (mem_punctured D x).1 hx (Prod.ext e₁ e₂)⟩

/-- Multiply the two relative classes by exterior product and restrict
along the diagonal on the base. -/
def whitneyProduct (h : IsWhitneyTopology B C D)
    (a : Relative F₂ (bundlePair B) p) (b : Relative F₂ (bundlePair C) q) :
    Relative F₂ (bundlePair D) ((p + q : ℕ) : ℤ) :=
  relativePullback F₂ (whitneyPairMap B C D h) (p + q : ℕ)
    (relativeExterior F₂ relativeProduct (productOpen B C) p q a b)

def thomDirectSumStatement : Prop :=
  ∀ (h : IsWhitneyTopology B C D)
    (a : Relative F₂ (bundlePair B) p) (b : Relative F₂ (bundlePair C) q),
    Normalized B a → Normalized C b → Normalized D (whitneyProduct B C D h a b)

def eulerDirectSumStatement : Prop :=
  ∀ (h : IsWhitneyTopology B C D)
    (a : Relative F₂ (bundlePair B) p) (b : Relative F₂ (bundlePair C) q)
    (t : Relative F₂ (bundlePair D) (p + q : ℕ)),
    Normalized B a → Normalized C b → Normalized D t →
    eulerClass F₂ D t = (cupRing.ring (TopCat.of X)).product p q
      (eulerClass F₂ B a) (eulerClass F₂ C b)

end Whitney

section Stabilization

variable {X : Type u} [TopologicalSpace X] {p : ℕ} {I : Type v} {J : Type w}
  {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean p) E)]
  [TopologicalSpace (TotalSpace (Euclidean (p + 1)) fun x => E x × ULift.{u} ℝ)]

variable (B : RealBundleAtlas p I E)
  (D : RealBundleAtlas (p + 1) J fun x => E x × ULift.{u} ℝ)

/-- The punctured trivial line, in the base universe. -/
def realPair : JointGeometry.Homology.Specs.Pair.{u} :=
  ⟨TopCat.of (ULift.{u} ℝ), {t | t ≠ 0}⟩

/-- The generator is evaluated on the ordered one-simplex joining
opposite sides of zero in the real line. -/
def unitIntervalGeneratorMap : Geo0702.ThomData.Spec.liftedSimplex.{u} 1 ⟶ realPair.{u} where
  map := TopCat.ofHom ⟨fun x => ULift.up
    (P202Specs.ComplexProjectiveRing.positiveSimplexCoordinates 1 x.down 0),
    continuous_uliftUp.comp (continuous_apply 0 |>.comp
      ((positiveCoordinates_continuous 1).comp continuous_uliftDown))⟩
  mapsTo := by
    intro x hx h
    apply positiveCoordinates_ne_zero ⟨x.down, hx⟩
    ext i
    fin_cases i
    exact congrArg ULift.down h

def stabilizationEmbedding (x : (bundlePair D).space) :
    productSpace (bundlePair B).space realPair.space :=
  (⟨x.proj, x.snd.1⟩, x.snd.2)

abbrev IsStabilizationTopology : Prop := IsInducing (stabilizationEmbedding B D)

def stabilizationPairMap (h : IsStabilizationTopology B D) :
    bundlePair D ⟶ (productSubspaces (bundlePair B) realPair).unionPair :=
  ⟨TopCat.ofHom ⟨stabilizationEmbedding B D, h.continuous⟩, fun x hx => by
    by_contra hn
    have h₁ := fun hh => hn (Or.inl hh)
    have e₁ : x.snd.1 = 0 := not_ne_iff.mp fun he =>
      h₁ ((mem_punctured B ⟨x.proj, x.snd.1⟩).2 he)
    have e₂ : x.snd.2 = 0 := not_ne_iff.mp fun he => hn (Or.inr he)
    exact (mem_punctured D x).1 hx (Prod.ext e₁ e₂)⟩

/-- The cohomological suspension in the total-space-relative model,
by exterior product with the relative generator of the trivial line. -/
def suspendClass (h : IsStabilizationTopology B D) (k : ℕ)
    (a : Relative F₂ (bundlePair B) k) (b : Relative F₂ realPair.{u} 1) :
    Relative F₂ (bundlePair D) ((k + 1 : ℕ) : ℤ) :=
  relativePullback F₂ (stabilizationPairMap B D h) (k + 1 : ℕ)
    (relativeExterior F₂ relativeProduct (Q := realPair)
      ⟨(punctured_open B).preimage continuous_fst,
        (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ULift.{u} ℝ)))).preimage
          continuous_snd⟩
      k 1 a b)

def IsLineGenerator (s : Relative F₂ realPair.{u} 1) : Prop :=
  Geo0702.Cohomology.Spec.relativeEval F₂ realPair 1 s
    ((JointGeometry.Homology.Specs.relativeHomologyFunctor F₂ 1).map
      unitIntervalGeneratorMap (Geo0702.ThomData.Spec.simplexClass F₂ 1)) = 1

def thomStabilizationStatement : Prop :=
  ∀ (h : IsStabilizationTopology B D) (a : Relative F₂ (bundlePair B) p)
    (s : Relative F₂ realPair.{u} 1),
    Normalized B a → IsLineGenerator s → Normalized D (suspendClass B D h p a s)

def eulerStabilizationStatement : Prop :=
  ∀ (h : IsStabilizationTopology B D) (t : Relative F₂ (bundlePair D) (p + 1 : ℕ)),
    Normalized D t → eulerClass F₂ D t = 0

/-- Compatibility of the degree-shifted Thom cup map with adding a trivial
line, in the same relative model. -/
def thomCupStabilizationStatement : Prop :=
  ∀ (h : IsStabilizationTopology B D) (a : Relative F₂ (bundlePair B) p)
    (s : Relative F₂ realPair.{u} 1), Normalized B a → IsLineGenerator s →
    ∀ (k : ℕ) (x : Absolute F₂ (TopCat.of X) k),
      suspendClass B D h (k + p) (JointGeometry.ThomIso.Specs.multiply B k a x) s =
        (by simpa only [Nat.add_assoc] using
          JointGeometry.ThomIso.Specs.multiply D k (suspendClass B D h p a s) x :
          Relative F₂ (bundlePair D) ((k + p + 1 : ℕ) : ℤ))

end Stabilization

section RealLines

variable {X : Type u} [TopologicalSpace X] {I : Type v}
  {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean 1) E)]

/-- The unit-vector double cover of an actual metric real line. -/
abbrev UnitVectors (B : RealBundleAtlas 1 I E) (m : FiberNorm B) :=
  {x : (bundlePair B).space // m.length x = 1}

def IsUnitCover (B : RealBundleAtlas 1 I E) (m : FiberNorm B)
    (P : SignBundle X (UnitVectors B m)) : Prop :=
  (∀ x, P.proj x = x.val.proj) ∧
    ∀ (x : UnitVectors B m) (g : ULift.{u} Sign),
      (P.action.act x g).val = ⟨x.val.proj, (g.down : ℝ) • x.val.snd⟩

def realLineEulerStatement : Prop :=
  ∀ (B : RealBundleAtlas 1 I E) (m : FiberNorm B)
    (P : SignBundle X (UnitVectors B m)), IsUnitCover B m P →
    ∀ t : Relative F₂ (bundlePair B) 1, Normalized B t → eulerClass F₂ B t = w1 P

end RealLines

section TransitionLine

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def LineFiber (_T : RealMetricLine X I) (_x : X) := ULift.{u} ℝ

instance (T : RealMetricLine X I) (x : X) : AddCommGroup (LineFiber T x) :=
  inferInstanceAs (AddCommGroup (ULift.{u} ℝ))
instance (T : RealMetricLine X I) (x : X) : Module ℝ (LineFiber T x) :=
  inferInstanceAs (Module ℝ (ULift.{u} ℝ))

abbrev LineTotal (T : RealMetricLine X I) := TotalSpace (Euclidean 1) (LineFiber T)

def lineTotalEquiv (T : RealMetricLine X I) : LineTotal T ≃ (lineCore T).TotalSpace where
  toFun z := ⟨z.proj, (show ULift.{u} ℝ from z.snd).down⟩
  invFun z := ⟨z.proj, ULift.up z.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (T : RealMetricLine X I) : TopologicalSpace (LineTotal T) :=
  TopologicalSpace.induced (lineTotalEquiv T) inferInstance

def lineCoordinates : ℝ ≃ₗ[ℝ] Euclidean 1 where
  toFun r := WithLp.toLp 2 (fun _ : Fin 1 => r)
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by
    ext i
    fin_cases i
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lineChart (T : RealMetricLine X I) (i : I) : Bundle.Trivialization (Euclidean 1)
    (TotalSpace.proj (F := Euclidean 1) (E := LineFiber T)) :=
  let t := ((lineCore T).localTriv i).transFiberHomeomorph
    lineCoordinates.toContinuousLinearEquiv.toHomeomorph
  let e := (lineTotalEquiv T).toHomeomorphOfIsInducing ⟨rfl⟩
  { toOpenPartialHomeomorph := e.transOpenPartialHomeomorph t.toOpenPartialHomeomorph
    baseSet := T.baseSet i
    open_baseSet := T.isOpen_baseSet i
    source_eq := by
      change e ⁻¹' t.source = _
      rw [t.source_eq]
      rfl
    target_eq := t.target_eq
    proj_toFun := fun z h => t.proj_toFun (e z) h }

def lineAtlas (T : RealMetricLine X I) : RealBundleAtlas 1 I (LineFiber T) where
  trivialization := lineChart T
  covers := T.covers
  linear i := ⟨fun x _ => by
    let Z := lineVectorCore T
    let e := Z.coordChange (Z.indexAt x) i x
    let f := lineCoordinates.toLinearMap.comp
      (e.toLinearMap.comp (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).toLinearMap)
    exact f.isLinear⟩
  zero_continuous := by
    apply continuous_induced_rng.mpr
    let Z := lineVectorCore T
    exact Bundle.Trivialization.continuous_zeroSection (F := ℝ) (E := Z.Fiber) ℝ

def lineEuler (T : RealMetricLine X I) (a : Relative F₂ (bundlePair (lineAtlas T)) 1) :
    Absolute F₂ (TopCat.of X) 1 := eulerClass F₂ (lineAtlas T) a

def transitionLineEulerStatement (T : RealMetricLine X I) : Prop :=
  ∀ (P : FramePrincipalType (liftTransitions T)), FramePrincipalFormula (liftTransitions T) P →
    ∀ t : Relative F₂ (bundlePair (lineAtlas T)) 1, Normalized (lineAtlas T) t →
      lineEuler T t = w1 P

def dualEulerStatement (T : RealMetricLine X I) : Prop :=
  ∀ (a : Relative F₂ (bundlePair (lineAtlas T)) 1)
    (b : Relative F₂ (bundlePair (lineAtlas (dual T))) 1),
    Normalized (lineAtlas T) a → Normalized (lineAtlas (dual T)) b →
    lineEuler (dual T) b = lineEuler T a

def tensorEulerStatement {J : Type w} (T : RealMetricLine X I) (U : RealMetricLine X J) : Prop :=
  ∀ (a : Relative F₂ (bundlePair (lineAtlas T)) 1)
    (b : Relative F₂ (bundlePair (lineAtlas U)) 1)
    (c : Relative F₂ (bundlePair (lineAtlas (tensor T U))) 1),
    Normalized (lineAtlas T) a → Normalized (lineAtlas U) b →
    Normalized (lineAtlas (tensor T U)) c → lineEuler (tensor T U) c = lineEuler T a + lineEuler U b

end TransitionLine

section Expected

def thomDirectSum_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {p q : ℕ}
    {I : Type v} {J : Type w} {K : Type z} {E F : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (TotalSpace (Euclidean p) E)]
    [TopologicalSpace (TotalSpace (Euclidean q) F)]
    [TopologicalSpace (TotalSpace (Euclidean (p + q)) fun x => E x × F x)]
    (B : RealBundleAtlas p I E) (C : RealBundleAtlas q J F)
    (D : RealBundleAtlas (p + q) K fun x => E x × F x), thomDirectSumStatement B C D

def eulerDirectSum_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {p q : ℕ}
    {I : Type v} {J : Type w} {K : Type z} {E F : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [TopologicalSpace (TotalSpace (Euclidean p) E)]
    [TopologicalSpace (TotalSpace (Euclidean q) F)]
    [TopologicalSpace (TotalSpace (Euclidean (p + q)) fun x => E x × F x)]
    (B : RealBundleAtlas p I E) (C : RealBundleAtlas q J F)
    (D : RealBundleAtlas (p + q) K fun x => E x × F x), eulerDirectSumStatement B C D

def thomStabilization_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {p : ℕ} {I : Type v} {J : Type w}
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean p) E)]
    [TopologicalSpace (TotalSpace (Euclidean (p + 1)) fun x => E x × ULift.{u} ℝ)]
    (B : RealBundleAtlas p I E)
    (D : RealBundleAtlas (p + 1) J fun x => E x × ULift.{u} ℝ),
    thomStabilizationStatement B D

def eulerStabilization_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {p : ℕ} {I : Type v} {J : Type w}
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean p) E)]
    [TopologicalSpace (TotalSpace (Euclidean (p + 1)) fun x => E x × ULift.{u} ℝ)]
    (B : RealBundleAtlas p I E)
    (D : RealBundleAtlas (p + 1) J fun x => E x × ULift.{u} ℝ),
    eulerStabilizationStatement B D

def thomCupStabilization_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {p : ℕ} {I : Type v} {J : Type w}
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean p) E)]
    [TopologicalSpace (TotalSpace (Euclidean (p + 1)) fun x => E x × ULift.{u} ℝ)]
    (B : RealBundleAtlas p I E)
    (D : RealBundleAtlas (p + 1) J fun x => E x × ULift.{u} ℝ),
    thomCupStabilizationStatement B D

def realLineEuler_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v}
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)],
    realLineEulerStatement (X := X) (I := I) (E := E)

def transitionLineEuler_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} (T : RealMetricLine X I),
    transitionLineEulerStatement T

def dualEuler_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} (T : RealMetricLine X I),
    dualEulerStatement T

def tensorEuler_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {I : Type v} {J : Type w}
    (T : RealMetricLine X I) (U : RealMetricLine X J), tensorEulerStatement T U

end Expected

end JointGeometry.EulerBundle.Specs
