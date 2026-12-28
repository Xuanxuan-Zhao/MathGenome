import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEulerCochain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCircle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLoopCochain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_6

noncomputable section
open CategoryTheory P202.Cellular P202Specs.Topology P202Specs.SpheresDisks
open P202Specs.SingularChains
open Top03Specs.LocalSingular (postcompose)
namespace JointTopology.EulerOb
open EulerCell EulerSpec BOrientationSpec LocalSystems LinearSignSpec
open JointTopology.Homotopy ThomSpec Bundles DiskDegree
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
attribute [-instance] AddCommGroup.toIntModule
universe w

abbrev S (n : ℕ) := ↥(P202.Cellular.Sphere n)
def rim (n : ℕ) : (diskPair n).sub ≃ₜ S n where
  toFun x := ⟨x.val.val,mem_sphere_zero_iff_norm.mpr x.property⟩
  invFun x := ⟨boundaryInclusion n x,mem_sphere_zero_iff_norm.mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable {n : ℕ}
def boundary (f : SectionMap n) : C(S n,S n) :=
  ⟨fun z => rim n (normalized f ((rim n).symm z)), (rim n).continuous.comp ((normalized f).hom.continuous.comp (rim n).symm.continuous)⟩

def Degree (f : C(S n,S n)) (d : ℤ) : Prop :=
  ∀ z : (B n).obj (TopCat.of (S n)), (B n).map (TopCat.ofHom f) z = d • z

def higherType : Prop :=
  ∀ (m : ℕ) (p : S (m+3)), (∃ q : CubeMap (m+2) p, C2_6.Spec.presentation q) ∧
    ∀ q : CubeMap (m+2) p, C2_6.Spec.presentation q →
    ∀ x : S (m+3), ∃ D : HPi.Spec.additivePi (m+1) _ x ≃+ ℤ,
      ∀ f : PointedMap _ _ p x, Degree f.map (D (Additive.ofMul (cubeClass (cubeMap f q))))

open CoveringExamples in
def circleType : Prop :=
  ∃ (e : S 2 ≃ₜ Circle) (w : Pi1 Circle 1 ≃* Multiplicative ℤ),
    (∀ t, e (Loop.positive t) = BCircle.Spec.turn t) ∧ WindingFormula w ∧
    ∀ f : C(S 2,S 2), Degree f
      (w (loopClass (BCircle.Spec.normalize (Loop.around (⟨e ∘ f,e.continuous.comp f.continuous⟩))))).toAdd

def linearType : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A : DiskSpec.E n ≃L[ℝ] DiskSpec.E n,
    Degree (boundary (DiskSpec.intoLocal n ≫ induced A)) (sign A)

variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
abbrev diskH (n : ℕ) := (DiskDegree.H n).obj (diskPair n)
def Positive (k : diskH n) : Prop :=
  Gen k ∧ Oriented ℤ (ContinuousLinearEquiv.refl ℝ (DiskSpec.E n)) 1
    ((DiskDegree.H n).map (DiskSpec.intoLocal n) k)
def coeff (k : diskH V.rank) {x : X} (a : Frame V x) :=
  O.fiber x ((DiskDegree.H V.rank).map (induced a)
    ((DiskDegree.H V.rank).map (DiskSpec.intoLocal V.rank) k))

/-- In a chart the degree generator is parallel. Changes of frame
act by the same integer as their normalized sphere maps. -/
def Transport (k : diskH V.rank) : Prop :=
  (∀ x (a : Frame V x), Gen (coeff V O k a)) ∧
  (∀ x (a b : Frame V x), coeff V O k a = sign (a.trans b.symm) • coeff V O k b) ∧
  ∀ (e : BOrientationSpec.Chart V) {x y : X} (p : Path x y)
    (hx : x ∈ e.val.baseSet) (hy : y ∈ e.val.baseSet),
    (∀ t, p t ∈ e.val.baseSet) → ∀ d : ℤ,
    O.system.map (FundamentalGroupoid.fromPath (.mk p)) (d • coeff V O k (frame V e x hx)) =
      d • coeff V O k (frame V e y hy)

variable [CWStructure X]
def skeletonType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X), 2 ≤ V.rank →
    Nonempty V.Metric ∧ Nonempty (Orientation V) ∧
    ∀ g : V.Metric, ∃ v, UnitOn V g v

def primaryType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
    (hr : 2 ≤ V.rank) (O : Orientation V),
    ∃ k : diskH V.rank, Positive k ∧ Transport V O k ∧
    ∀ (g : V.Metric) (v : Partial V), UnitOn V g v →
    ∃ (s : ∀ x, V.E x) (b : cycles ℤ (rel V) O.system V.rank) (l : layer V O),
      Extends V v s ∧
      forgetLocal ℤ (rel V) O.system V.rank (Submodule.Quotient.mk b) =
        integralEuler V O (by omega) ∧
      (∀ t, l.val.val t = b.val.val (postcompose (inc V).map t)) ∧
      ∃ δ, Outward V.rank δ ∧
      ∀ c : Cell X V.rank, Nonempty (Coordinates V (chi V c)) ∧
        ∀ e : Coordinates V (chi V c), ∃ (f : SectionMap V.rank) (d : ℤ),
          (∀ x, f.map x = (e.frame x).symm (s (chi V c x))) ∧
          Degree (boundary f) d ∧
          (B V.rank).map (normalized f) (δ.hom k) = d • δ.hom k ∧
          ∀ y (T : contraction V y), Reads V O l c y T k (d • coeff V O k (e.frame y))

end JointTopology.EulerOb
