import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BClassify

noncomputable section
namespace JointTopology.Bundles.BJoint
open Geo0702 Geo0702.CliffordSpec Geo0702.SpinCoverSpec Geo0702.SpinCSpec
open Specs.Geo0702.Core.Principal P202.Cellular P202Specs.CupProduct Characteristic
open scoped unitInterval
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

open Classical in
def sign {G : Type} [One G] (g : G) : ZMod 2 := if g = 1 then 0 else 1

/-- Evaluate each monodromy character on loops via its lift starting at one. -/
def characterType : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n), IsFrameEquiv e →
    ∀ a : Path (1 : MatrixGroup.SO n × Circle) 1,
      ∃ (s : C(I,SpinGroup n)) (z : C(I,Circle)) (q : C(I,SpinC n)),
        s 0 = 1 ∧ z 0 = 1 ∧ q 0 = 1 ∧
        (∀ t, frameCover hn e (s t) = (a t).1) ∧ (∀ t, z t ^ 2 = (a t).2) ∧
        (∀ t, matrixJoint hn e (q t) = a t) ∧
        sign (q 1) = sign (s 1) + sign (z 1)

variable {G H X P Q : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]

def universal (U : PrincipalBundle G (BG G) (EG G)) : Prop :=
  U.proj = EG.proj ∧ U.action = EG.action G ∧ NumerablePrincipal U

def classifies (U : PrincipalBundle G (BG G) (EG G)) (B : PrincipalBundle G X P)
    (f : C(X,BG G)) : Prop := Nonempty (PrincipalIso B (pullback U f f.continuous))

def factorsType : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H],
    ∃ (U : PrincipalBundle G (BG G) (EG G)) (V : PrincipalBundle H (BG H) (EG H)),
      universal U ∧ universal V ∧
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] (P Q : Type)
        [TopologicalSpace P] [TopologicalSpace Q] (B : PrincipalBundle G X P)
        (D : PrincipalBundle H X Q), NumerablePrincipal B → NumerablePrincipal D →
        ∃ f : C(X,BG G × BG H), classifies U B (ContinuousMap.fst.comp f) ∧
          classifies V D (ContinuousMap.snd.comp f) ∧
          ∀ g : C(X,BG G × BG H), classifies U B (ContinuousMap.fst.comp g) →
            classifies V D (ContinuousMap.snd.comp g) → f.Homotopic g

/-- Extension of the joint bundle recovers the two constituent classifiers. -/
def extensionType : Prop :=
  ∀ {G H X P : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace P]
    (W : PrincipalBundle (G × H) (BG (G × H)) (EG (G × H)))
    (U : PrincipalBundle G (BG G) (EG G)) (V : PrincipalBundle H (BG H) (EG H)),
    universal W → universal U → universal V →
    ∀ (B : PrincipalBundle (G × H) X P) (f : C(X,BG (G × H))), classifies W B f →
      ∃ (L : Change.Extension B (MonoidHom.fst G H)) (R : Change.Extension B (MonoidHom.snd G H)),
        classifies U L.bundle ((BG.map ⟨MonoidHom.fst G H, continuous_fst⟩).comp f) ∧
        classifies V R.bundle ((BG.map ⟨MonoidHom.snd G H, continuous_snd⟩).comp f)

structure LineFrames (D : PrincipalBundle Circle X Q) (W : VBundle ℂ X) (m : W.Metric) where
  rank : W.rank = 1
  ev : Q → ℂ → W.Total
  cont : Continuous (Function.uncurry ev)
  act : ∀ q z v, ev (D.action.act q z) v = ev q ((z : ℂ) * v)
  linear : ∀ x q, D.proj q = x → ∃ a : ℂ ≃ₗ[ℂ] W.E x,
    (∀ v, ev q v = ⟨x,a v⟩) ∧ ∀ v w, m.inner x (a v) (a w) = star v * w

def obstructionType : Prop :=
  ∀ (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} (ZMod 2))
    (n : ℕ) (hn : 2 ≤ n) (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n), IsFrameEquiv e →
    ∀ {X P Q : Type} [TopologicalSpace X] [CWStructure X] [TopologicalSpace P]
      [TopologicalSpace Q] (B : PrincipalBundle (MatrixGroup.SO n) X P)
      (D : PrincipalBundle Circle X Q) (V : VBundle ℝ X) (W : VBundle ℂ X)
      (m : V.Metric) (l : W.Metric), C4_10.PositiveFrames B V m → LineFrames D W l →
      ∀ A : Change.Pair B D,
        let F := pullback A.bundle (fun x => (x,x)) (continuous_id.prodMk continuous_id)
        (∀ f, ProjectiveFormula.Rep (chern μ W 1) f →
          ProjectiveFormula.Rep (sw ν W.underlyingReal 2) (fun s => (f s : ZMod 2))) ∧
        (Nonempty (Marked.Lift (matrixJoint hn e) F) ↔ sw ν V 2 + sw ν W.underlyingReal 2 = 0)

end JointTopology.Bundles.BJoint
