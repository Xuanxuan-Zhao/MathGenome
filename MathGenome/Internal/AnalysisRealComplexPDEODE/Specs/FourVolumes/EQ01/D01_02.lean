import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Majorants
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ImplicitAnalytic
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.AnalyticODE

namespace FourVolumes.EQ01.D01_02.Spec
open FourVolumes.EQ01.Series.Spec

def arithmeticType : Prop :=
  ∀ {K D : Type} [RCLike K] (f g : Scalar D K) (F G : Scalar D ℝ),
    Majorized f F → Majorized g G →
    Majorized (plus f g) (plus F G) ∧ Majorized (times f g) (times F G)

def derivativeType : Prop :=
  ∀ {K D : Type} [RCLike K] (i : D) (f : Scalar D K) (F : Scalar D ℝ),
    Majorized f F → Majorized (diff i f) (diff i F)

def compositionType : Prop :=
  ∀ {K D J : Type} [RCLike K] [Fintype J]
    (f : Scalar J K) (g : Vector D J K) (F : Scalar J ℝ) (G : Vector D J ℝ),
    Majorized f F → VectorMajorized g G → ZeroConstants g → ZeroConstants G →
    Majorized (compose f g) (compose F G)

def vectorType : Prop :=
  (∀ {K D I : Type} [RCLike K] (f g : Vector D I K) (F G : Vector D I ℝ),
    VectorMajorized f F → VectorMajorized g G →
    VectorMajorized (vectorPlus f g) (vectorPlus F G) ∧
    VectorMajorized (vectorTimes f g) (vectorTimes F G)) ∧
  (∀ {K D I : Type} [RCLike K] (i : D) (f : Vector D I K) (F : Vector D I ℝ),
    VectorMajorized f F → VectorMajorized (vectorDiff i f) (vectorDiff i F)) ∧
  (∀ {K D I J : Type} [RCLike K] [Fintype J]
    (f : Vector J I K) (g : Vector D J K) (F : Vector J I ℝ) (G : Vector D J ℝ),
    VectorMajorized f F → VectorMajorized g G → ZeroConstants g → ZeroConstants G →
    VectorMajorized (vectorCompose f g) (vectorCompose F G))

/-- EQ01-D01-02, including the geometric series evaluation and absolute convergence. -/
def resultType : Prop :=
  Majorants.Spec.commonType ∧ Majorants.Spec.valueType ∧ Majorants.Spec.absoluteType ∧
  arithmeticType ∧ derivativeType ∧ compositionType ∧ vectorType ∧
  ImplicitAnalytic.Spec.branchType ∧ AnalyticODE.Spec.realType ∧ AnalyticODE.Spec.complexType

end FourVolumes.EQ01.D01_02.Spec
