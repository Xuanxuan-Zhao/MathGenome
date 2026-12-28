import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.StrongCompactness
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SupercompactForward
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SupercompactReverse

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Inf
namespace Specs.JointFoundations.FND02.D02_05

variable {V : Type w} [Nonempty V] (E : V → V → Prop) (k l : V)

def extension : Prop :=
  ∀ X F, properPowerFilter E X F → kappaComplete E k X F →
    ∃ U, powerUltrafilter E X U ∧ kappaComplete E k X U ∧ boolSubset E F U

def fineMeasures : Prop :=
  ∀ l, isInitial E l → setIncl E k l →
    ∃ P U, fineUltrafilter E k l P U ∧ kappaComplete E k P U

def compact : Prop :=
  ∀ f p T, satisfies E (theory 0 1 2 3) ![k,f,p,T] →
    satisfies E (localModels 0 1 2 3) ![k,f,p,T] →
    satisfies E (satisfiable 0 1 2) ![f,p,T]

def normalMeasureAt : Prop :=
  ∃ P U, fineUltrafilter E k l P U ∧ normalOnPositiveSets E U ∧ kappaComplete E k P U

/-- Class data are external. Closure covers every ambient set sequence into M. -/
def embeddingAt : Prop :=
  ∃ (M : Set V) (j : V → M), classEmbedding E M j ∧ criticalPoint E M j k ∧
    E l (j k).val ∧
    ∀ g, graphOn E g l → (∀ a x, E a l → graphValue E g a x → x ∈ M) → g ∈ M

def strongEquivalences_type : Prop :=
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop), (∀ σ ∈ ZFC, satisfies E σ default) →
  ∀ k, satisfies E (uncountableRegular ()) (fun _ => k) →
    (extension E k ↔ fineMeasures E k) ∧ (fineMeasures E k ↔ compact E k) ∧
    (compact E k ↔ extension E k)

def supercompactEquivalence_type : Prop :=
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop), (∀ σ ∈ ZFC, satisfies E σ default) →
  ∀ k, satisfies E (uncountableRegular ()) (fun _ => k) →
  ∀ l, isInitial E l → setIncl E k l → (normalMeasureAt E k l ↔ embeddingAt E k l)

def supercompactImpliesStrong_type : Prop :=
  ∀ {V : Type w} [Nonempty V] (E : V → V → Prop), (∀ σ ∈ ZFC, satisfies E σ default) →
  ∀ k, satisfies E (uncountableRegular ()) (fun _ => k) →
    (∀ l, isInitial E l → setIncl E k l → embeddingAt E k l) →
    extension E k ∧ fineMeasures E k ∧ compact E k

end Specs.JointFoundations.FND02.D02_05
