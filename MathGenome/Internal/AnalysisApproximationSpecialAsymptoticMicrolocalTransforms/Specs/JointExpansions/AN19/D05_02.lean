import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GoodSupport

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.CharacteristicSpec
open AnalyticSpec OperatorSpec FiltrationSpec

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {M : Modules (operatorSheaf O)}

def transfers (F G : Pieces O M) (V : Opens X) (c : ℕ) : Prop :=
  ∀ (W : Opens X), W ≤ V → ∀ (x : W) (d : ℕ) (P : filtration O W d),
    annihilatesGradedAt O F x d P → ∀ N : ℕ, 2*c+1 ≤ N →
      ∃ Q : filtration O W (↑(N*d : ℕ)), Q.val = P.val ^ N ∧
        annihilatesGradedAt O G x (N*d) Q

def comparisonType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    (M : Modules (operatorSheaf O)) (F G : Pieces O M) (B C : Opens X),
    goodOn O F B → goodOn O G C → ∀ x : ↥(B ⊓ C),
    ∃ V : Opens X, x.val ∈ V ∧ V ≤ B ⊓ C ∧ ∃ c : ℕ,
      (∀ W : Opens X, W ≤ V → ∀ k : ℤ,
        F W (k-c) ⊆ G W k ∧ G W k ⊆ F W (k+c)) ∧
      transfers O F G V c ∧ transfers O G F V c

/-- A single family on the cotangent atlas which restricts to the prescribed
homogeneous annihilator locus for every local good filtration. -/
def characteristicType : Prop :=
  GoodSpec.goodSupportType.{u} ∧ comparisonType.{u} ∧
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    (M : Modules (operatorSheaf O)), coherent M →
    (∀ x : X, ∃ B : Opens X, x ∈ B ∧ ∃ F : Pieces O M, goodOn O F B) ∧
    ∃ S : ∀ {n : ℕ} (e : coordinateChart A n), Set (↥(chartDomain e) × Cn n),
      (∀ (F : Pieces O M) (B : Opens X), goodOn O F B →
        ∀ {n : ℕ} (e : coordinateChart A n),
          characteristicSet O F e B = {z | z.1.val ∈ B ∧ z ∈ S e}) ∧
      (∀ {n : ℕ} (e : coordinateChart A n) (x : chartDomain e) (ζ : Cn n),
        (x,ζ) ∈ S e → ∀ c : ℂ, (x,c • ζ) ∈ S e) ∧
      ∀ {n m : ℕ} (e : coordinateChart A n) (f : coordinateChart A m)
        (x : ↥(chartDomain e ⊓ chartDomain f)) (ζ : Cn m),
        ((⟨x.val,x.property.1⟩,cotangentChange e f x ζ) ∈ S e ↔
          (⟨x.val,x.property.2⟩,ζ) ∈ S f)

end JointExpansions.AN19.CharacteristicSpec
