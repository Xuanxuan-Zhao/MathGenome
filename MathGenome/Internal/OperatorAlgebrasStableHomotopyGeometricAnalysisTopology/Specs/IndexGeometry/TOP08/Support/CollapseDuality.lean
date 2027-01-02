import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreFilteredPairing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PD

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
namespace IndexGeometry.TOP08.CollapseDualitySpec
open ThomFamily FibreEvaluationSpec SectionModel FilteredPairing
universe u

/-- Both cone families have been suspended to the same rank r = k+l. -/
abbrev sphere (d : ℕ) := stage (atPt (TOP05.Spaces.plus pt.{u})) d
abbrev classes {X : TopCat.{u}} (D : Sectioned X) (d : ℕ) :=
  Stable (sphere d) (FilteredPairing.R D) ∅

def pointed (D : Sectioned pt.{u}) : BasedSpace.{u} :=
  based D.total (D.sec .unit)

def underlying {D E : Sectioned pt.{u}} (v : Maps D E) :
    BasedMap (pointed D) (pointed E) := ⟨v.map,v.based .unit⟩

variable {X : TopCat.{u}} (D E : Sectioned X) (d : ℕ)

/-- Sign-independent degree condition. The fundamental class generates top
homology, so either sign of a normalized collapse suffices. -/
def topOnto (a : classes D d) : Prop :=
  ∃ (m : ℕ) (v : Maps (stage (sphere d) m) (reducedStage D m)),
    a = cls (D := sphere d) (E := FilteredPairing.R D) m v ∧
    Function.Surjective (ThomFamily.push (underlying v) ((d : ℤ)+m)).hom

/-- The formula on representatives at every common suspension height. -/
def evaluates (a : classes D d) (f : Stable D E ∅ → classes E d) : Prop :=
  ∃ (r : Reduction D) (s : Reduction E),
    ∀ (m : ℕ) (h : Maps (stage D m) (stage E m))
      (v : Maps (stage (sphere d) m) (reducedStage D m)),
      a = cls (D := sphere d) (E := FilteredPairing.R D) m v →
      ∃ g : Maps (reducedStage D m) (reducedStage E m),
        (∀ z, g.map (r.e m ((stage D m).collapse z)) =
          s.e m ((stage E m).collapse (h.map z))) ∧
        f (cls (D := D) (E := E) m h) =
          cls (D := sphere d) (E := FilteredPairing.R E) m (FibreStableCone.comp g v)

def duality : Prop :=
  ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
    (n : ℕ) (z : PDSpec.Absolute X n), PDSpec.finiteComplex.{u,u} X n z →
    ∀ (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    let D := stage (fibreCone p) l
    let E := stage (fibreCone q) k
    ∀ a : classes D (n+k+l), topOnto D (n+k+l) a →
      ∃ f : Stable D E ∅ → classes E (n+k+l),
        evaluates D E (n+k+l) a f ∧ Function.Bijective f

end IndexGeometry.TOP08.CollapseDualitySpec
