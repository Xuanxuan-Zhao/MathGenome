import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DChartSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DetOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.CompactOrientation

noncomputable section
open CategoryTheory SmoothManifolds ModelData OrientationData
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open JointTopology.DiskSpec JointTopology.LinearSignSpec
namespace JointTopology.OrientationSpec
universe u v w
variable {n : ℕ} {M : Type} [TopologicalSpace M]

def frame (n : ℕ) : E n ≃L[ℝ] Euclidean n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)

def unitSign (b : Bool) : ℤˣ := if b then 1 else -1

def centered (c : Chart n M) (x : c.source) :
    chartLocalPair c x ⟶ localPair (Euclidean n) 0 where
  map := TopCat.ofHom ⟨fun y : c.source => (c y.val).val - (c x.val).val,
    (continuous_subtype_val.comp c.continuousOn.restrict).sub continuous_const⟩
  mapsTo := fun y h e => h (c.injOn y.property x.property (Subtype.ext (sub_eq_zero.mp e)))

def Matches (R : Type u) [CommRing R] {S : JointTopology.Manifold n .euclidean M}
    (s : SignedCharts S) (o : LocalChoice R n M) : Prop :=
  ∀ (c : Chart n M) (hc : c ∈ S.smoothStructure.val) (x : c.source),
    ∃ a : relativeHomology R R (chartLocalPair c x) n,
      (relativeHomologyFunctor R R n).map (chartInclusion c x) a = o x.val ∧
      Oriented R (frame n) (unitSign (s.sign c hc x))
        ((relativeHomologyFunctor R R n).map (centered c x) a)

def conversionType : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (M : Type) [TopologicalSpace M]
    (S : JointTopology.Manifold n .euclidean M) (r : DetData.SmoothOrientation S),
    ∃ s : SignedCharts S, RepresentsSignedCharts r.val s ∧
      ∃ o : P202Specs.LocalOrientation.Orientation R (forgetSmooth S), Matches R s o.val

/-- Coefficient extension tested on every representing singular chain.
For the whole space this also tests ordinary classes via absoluteToSupported. -/
def coefficientsType : Prop :=
  ∀ (R : Type u) [CommRing R] (T : Type v) [CommRing T] (φ : R →+* T)
    (n : ℕ) (M : Type) [TopologicalSpace M] (S : JointTopology.Manifold n .euclidean M)
    (s : SignedCharts S) (o : P202Specs.LocalOrientation.Orientation R (forgetSmooth S))
    (p : P202Specs.LocalOrientation.Orientation T (forgetSmooth S)), Matches R s o.val → Matches T s p.val →
    ∀ (K : Set M), IsCompact K → ∀ (g : SupportedGroup R M K n)
      (h : SupportedGroup T M K n), HasLocalValues R o.val K g →
      HasLocalValues T p.val K h →
      ∀ a : Chains R (supportedPair M K).space n, Represents R (supportedPair M K) a g →
        Represents T (supportedPair M K) (change R φ a) h

def compactType : Prop := P202Specs.CompactOrientation.Expected.compactClass.{u,w}
def ordinaryType : Prop := P202Specs.CompactOrientation.Expected.ordinaryFundamentalClass.{u,w}
def detectionType : Prop := P202Specs.CompactOrientation.Expected.localDetection.{u,w}
def modTwoType : Prop := P202Specs.LocalOrientation.Expected.modTwoOrientation.{w}
def localType : Prop := P202Specs.LocalOrientation.Expected.localHomology.{u,w}

def topType : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (M : Type w) [TopologicalSpace M]
    (A : P202Specs.LocalOrientation.Manifold n M) (o : P202Specs.LocalOrientation.Orientation R A)
    [CompactSpace M] [ConnectedSpace M] (g : homology R R (TopCat.of M) n),
    HasLocalValues R o.val Set.univ (absoluteToSupported R M n g) → IsGenerator R g

def Degree (R : Type u) [CommRing R] {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X,Y)) (x : homology R R (TopCat.of X) n)
    (y : homology R R (TopCat.of Y) n) (d : R) : Prop :=
  (homologyFunctor R R n).map (TopCat.ofHom f) x = d • y

def degreeType : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (X Y : Type w) [TopologicalSpace X] [TopologicalSpace Y]
    (A : P202Specs.LocalOrientation.Manifold n X) (B : P202Specs.LocalOrientation.Manifold n Y)
    (o : P202Specs.LocalOrientation.Orientation R A) (p : P202Specs.LocalOrientation.Orientation R B) [CompactSpace X] [CompactSpace Y]
    [ConnectedSpace Y] (f : C(X,Y)),
    ∃! d : R, ∀ (x : homology R R (TopCat.of X) n) (y : homology R R (TopCat.of Y) n),
      HasLocalValues R o.val Set.univ (absoluteToSupported R X n x) →
      HasLocalValues R p.val Set.univ (absoluteToSupported R Y n y) → Degree R n f x y d
end JointTopology.OrientationSpec
