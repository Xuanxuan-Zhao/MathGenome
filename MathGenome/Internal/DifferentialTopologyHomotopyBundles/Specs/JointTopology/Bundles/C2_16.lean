import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_15
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_4
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section
open CategoryTheory P202Specs.CupProduct
namespace JointTopology.Characteristic
open ProjectiveFormula BundleOrientationSpec BOrientationSpec EulerSpec ThomSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe w
variable {X : Type w} [TopologicalSpace X]

/-- Real and imaginary coordinates for scalar extension, together with
the continuous conjugation in those coordinates. -/
structure Complexification (V : VBundle ℝ X) where
  W : VBundle ℂ X
  rank : W.rank = V.rank
  parts : W.underlyingReal.Iso (V.sum V)
  action : ∀ x (c : ℂ) (v : W.E x),
    let z := parts.equiv x v
    parts.equiv x (c • v) =
      (c.re • z.1 - c.im • z.2, c.im • z.1 + c.re • z.2)
  conj : W.underlyingReal.Iso W.underlyingReal
  coords : ∀ x v, parts.equiv x (conj.equiv x v) =
    ((parts.equiv x v).1, -(parts.equiv x v).2)

def complexificationExistsType : Prop :=
  ∀ {B : Type w} [TopologicalSpace B] (V : VBundle ℝ B), Nonempty (Complexification V)

variable (μ : NaturalCohomologyRing.{0,w} ℤ) {V : VBundle ℝ X}
  (C : Complexification V)

def pontryaginValue (i : ℕ) : H ℤ (TopCat.of X) (4*i) :=
  (-1 : ℤ)^i • ((show 2*(2*i) = 4*i by omega) ▸ chern μ C.W (2*i))

abbrev pontryaginType := VBundleSpec.signature (@pontryaginValue.{w})

def pontryaginZeroType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) {B : Type w} [TopologicalSpace B]
    {E : VBundle ℝ B} (A : Complexification E),
    letI := (μ.ring (TopCat.of B)).gradedRing
    pontryaginValue μ A 0 = (GradedMonoid.GOne.one : H ℤ (TopCat.of B) 0)

def pontryaginNaturalType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) {B Y : Type w} [TopologicalSpace B]
    [TopologicalSpace Y] {E : VBundle ℝ B} (A D : Complexification E)
    (i : ℕ), pontryaginValue μ A i = pontryaginValue μ D i ∧
    ∀ (f : C(Y,B)) (T : Complexification (E.pullback f)),
      pontryaginValue μ T i = hPullback ℤ (TopCat.ofHom f) _ (pontryaginValue μ A i)

def pontryaginReductionType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) (ν : NaturalCohomologyRing.{0,w} (ZMod 2))
    {B : Type w} [TopologicalSpace B] {E : VBundle ℝ B} (A : Complexification E)
    (i : ℕ) f, Rep (pontryaginValue μ A i) f →
    let a := sw ν E (2*i)
    Rep (n := 4*i) ((show 1*(2*i)+1*(2*i) = 4*i by omega) ▸
      (ν.ring (TopCat.of B)).product _ _ a a) (fun s => (f s : ZMod 2))

attribute [-instance] AddCommGroup.toIntModule
def EulerSquare {n : ℕ} (e : ordinary ℤ X n) (m : ℕ) (h : n = 2*m) : Prop :=
  ∃ a : cycles ℤ (base X) (constLine ℤ X) n, Submodule.Quotient.mk a = e ∧
    ∃ b : H ℤ (TopCat.of X) n, Rep b a.val.val ∧
      pontryaginValue μ C m = ((show n+n = 4*m by omega) ▸
        (μ.ring (TopCat.of X)).product n n b b)

def pontryaginTopType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) {B : Type w} [TopologicalSpace B]
    {E : VBundle ℝ B} (A : Complexification E) (m : ℕ) (h : E.rank = 2*m),
    (∀ (hp : 0 < E.rank) (O : Orientation E) (t : constLine ℤ B ≅ O.system),
      EulerSquare μ A (orientedEuler E O ℤ hp t) m h) ∧
    ∀ (hz : E.rank = 0) (t : constLine ℤ B ≅ constLine ℤ B),
      EulerSquare μ A (signedEuler E ℤ hz t) m (by omega)

def pontryaginOddType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) {B : Type w} [TopologicalSpace B]
    {E : VBundle ℝ B} (A : Complexification E) (i : ℕ),
    (2 : ℤ) • chern μ A.W (2*i+1) = 0

def defect {F : VBundle ℝ X} (D : Complexification F)
    (S : Complexification (V.sum F)) (k : ℕ) : H ℤ (TopCat.of X) (4*k) :=
  pontryaginValue μ S k - ∑ i : Fin (k+1),
    (show 4*i.val + 4*(k-i.val) = 4*k by omega) ▸
      (μ.ring (TopCat.of X)).product _ _ (pontryaginValue μ C i.val)
        (pontryaginValue μ D (k-i.val))

def pontryaginProductType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) {B : Type w} [TopologicalSpace B]
    {E F : VBundle ℝ B} (A : Complexification E) (D : Complexification F)
    (S : Complexification (E.sum F)) (k : ℕ),
    (2 : ℤ) • defect μ A D S k = 0 ∧
    ∀ f, Rep (defect μ A D S k) f →
      Rep (0 : H (Localization.Away (2 : ℤ)) (TopCat.of B) (4*k))
        (fun s => (f s : Localization.Away (2 : ℤ)))

def pontryaginStableType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,w} ℤ) {B : Type w} [TopologicalSpace B]
    {E : VBundle ℝ B} (A : Complexification E) (n : ℕ)
    (S : Complexification (E.sum (VBundle.trivial ℝ B n))) (i : ℕ),
    pontryaginValue μ S i = pontryaginValue μ A i

end JointTopology.Characteristic
