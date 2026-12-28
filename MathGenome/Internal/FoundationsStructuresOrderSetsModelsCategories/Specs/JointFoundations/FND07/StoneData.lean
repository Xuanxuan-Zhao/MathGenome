import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Ultrafilter
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.SetTopology

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Topology
namespace JointFoundations.FND07.Stone
variable {M : Type w} (E : M → M → Prop)

def spectrum (B z o m S : M) : Prop :=
  ∀ F, E F S ↔ boolUltrafilter E B z o m F

def hats (B S h : M) : Prop :=
  graphOn E h B ∧ ∀ a U, graphValue E h a U ↔ E a B ∧ ∀ F, E F U ↔ E F S ∧ E a F

def unionTopology (D T : M) : Prop :=
  ∀ U, E U T ↔ ∃ C, incl E C D ∧ ∀ x, E x U ↔ ∃ V, E V C ∧ E x V

def stoneSpace (X T : M) : Prop :=
  isCompact E X T ∧ isHausdorff E X T ∧
  ∃ D, isBasis E X T D ∧ ∀ U, E U D → isClopen E X T U

def clopenAlgebra (X T B z m j n : M) : Prop :=
  (∀ U, E U B ↔ isClopen E X T U) ∧ voidSet E z ∧
  isBooleanAlgebra E B z X m j n ∧
  (∀ U V W, E U B → E V B → (boolBinaryValue E m U V W ↔ intersection E U V W)) ∧
  (∀ U V W, E U B → E V B → (boolBinaryValue E j U V W ↔ ∀ x, E x W ↔ E x U ∨ E x V)) ∧
  ∀ U V, E U B → (graphValue E n U V ↔ complement E X U V)

def evaluation (X B e : M) : Prop :=
  graphOn E e X ∧ ∀ x F, graphValue E e x F ↔ E x X ∧ ∀ U, E U F ↔ E U B ∧ E x U

end JointFoundations.FND07.Stone
open JointFoundations.FND07.Stone
namespace Specs.JointFoundations.FND07

def spectrumExists_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B z o m, ∃ S h D, spectrum E B z o m S ∧ hats E B S h ∧ isRange E h D

def basisTopology_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ B z o m j n, isBooleanAlgebra E B z o m j n →
  ∀ S h D, spectrum E B z o m S → hats E B S h → isRange E h D →
  graphValue E h o S ∧ (∃ Z, graphValue E h z Z ∧ voidSet E Z) ∧
  (∀ a b c U V W, boolBinaryValue E m a b c → graphValue E h a U →
    graphValue E h b V → graphValue E h c W → intersection E U V W) ∧
  (∀ a b U V, graphValue E n a b → graphValue E h a U →
    graphValue E h b V → complement E S U V) ∧
  ∃ T, unionTopology E D T ∧ isBasis E S T D ∧ ∀ U, E U D → isClopen E S T U

def clopenExists_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T, isTopology E X T → ∃ B z m j n, clopenAlgebra E X T B z m j n

def evaluationExists_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ X T B z m j n, clopenAlgebra E X T B z m j n →
  ∃ e, evaluation E X B e ∧ ∀ x F, graphValue E e x F → boolUltrafilter E B z X m F

def spectrum_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → M → Prop
def spectrum_value : spectrum_type.{w} := @spectrum

def hats_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def hats_value : hats_type.{w} := @hats

def unionTopology_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def unionTopology_value : unionTopology_type.{w} := @unionTopology

def stoneSpace_type := ∀ {M : Type w}, (M → M → Prop) → M → M → Prop
def stoneSpace_value : stoneSpace_type.{w} := @stoneSpace

def clopenAlgebra_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → M → M → M → M → Prop
def clopenAlgebra_value : clopenAlgebra_type.{w} := @clopenAlgebra

def evaluation_type := ∀ {M : Type w}, (M → M → Prop) → M → M → M → Prop
def evaluation_value : evaluation_type.{w} := @evaluation

end Specs.JointFoundations.FND07
