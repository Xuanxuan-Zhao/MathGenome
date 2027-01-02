import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LocalizationLayerTorsion

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.StrictBordismLocalization.Extension
open OrthogonalSpec ConvolutionSpec Sequential StructuredBordismSpec
open Attachment StableConesSpec
variable {S : Submonoid ℤ}
namespace Ordered
abbrev Den (S : Submonoid ℤ) := {q : ℕ // (q : ℤ) ∈ S}
variable {k : ℕ} (q : Fin k → Den S)
abbrev Labels := ∀ i, Y (q i).val
def edge (y : Labels q) : Prop := ∃ i, y i ∈ Set.range (track (q i).val 1).hom
end Ordered
namespace Normal
open Ordered (Den Labels)
variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    {n k m : ℕ}

abbrev Label (S : Submonoid ℤ) := Σ q : Den S, Y q.val
def word (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (A : Sp.{0}) [MonObj A] {S : Submonoid ℤ} :
    (k : ℕ) → (Fin k → Label S) → Word A S k
  | 0,_ => .old (generator s A)
  | k+1,v => .mul (word s A k (Fin.init v))
    (.letter (v (Fin.last k)).1.val (v (Fin.last k)).1.property (v (Fin.last k)).2)

def assemble (q : Fin k → Den S) (y : Labels q) : Fin k → Label S := fun i => ⟨q i,y i⟩
end Normal
namespace Coefficient
variable {n k m : ℕ}

def axes (g : Equiv.Perm (Fin k)) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ g.symm
def perm (g : Equiv.Perm (Fin k)) : J k k :=
  OnePoint.some ⟨(axes g).toLinearIsometry,0,by simp⟩
end Coefficient

namespace Layer
open Topology
abbrev D (A : Sp.{0}) (S : Submonoid ℤ) (r n : ℕ) :=
  Σ m : ℕ, Σ q : Fin (r+1) → Ordered.Den S,
    Total (r+1+m) n × Ordered.Labels q × A.val.level m

variable {A : Sp.{0}} {r n : ℕ}
def v (b : D A S r n) := Normal.assemble b.2.1 b.2.2.2.1
def c (b : D A S r n) (j : Fin (r+1)) :=
  b.2.2.1.emb (joinV (EuclideanSpace.single j 1) (0 : V b.1))
def u (b : D A S r n) : J (r+1+b.1) n := OnePoint.some b.2.2.1

variable [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    {d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)}
    {s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n}
    [MonObj A] (G : FilteredFree d s A S) (r n : ℕ)

def eval (b : D A S r n) : quotientSpace ((G.step r).level n) :=
  letI : Nonempty ((G.F (r+1)).val.level n) := ⟨((G.F (r+1)).val.level n).point⟩
  Quot.mk _ (Function.invFun ((G.inc (r+1)).level n)
    (interpret d G.model (.move (u b) (.mul (Normal.word s A _ (v b)) (.old b.2.2.2.2)))))

def Final : Prop := IsQuotientMap (eval G r n)
def Fibers : Prop :=
  (∀ b : D A S r n, eval G r n b = (quotientSpace ((G.step r).level n)).point →
    Ordered.edge b.2.1 b.2.2.2.1 ∨
    ∃ (a : ℕ) (j : Total (r+1+a) n) (t : J b.1 a),
      u b = compose (.some j) (directSum (unit (r+1)) t) ∧
      A.val.act t b.2.2.2.2 = (A.val.level a).point) ∧
  (∀ b b' : D A S r n, eval G r n b = eval G r n b' →
    eval G r n b ≠ (quotientSpace ((G.step r).level n)).point →
    ∃ (g : Equiv.Perm (Fin (r+1))) (a : ℕ) (j : Total (r+1+a) n)
      (t : J b.1 a) (t' : J b'.1 a),
      v b' = v b ∘ g.symm ∧ c b' = c b ∘ g.symm ∧
      compose (u b) (directSum (Coefficient.perm g) (unit b.1)) =
        compose (.some j) (directSum (unit (r+1)) t) ∧
      u b' = compose (.some j) (directSum (unit (r+1)) t') ∧
      A.val.act t b.2.2.2.2 = A.val.act t' b'.2.2.2.2)
end Layer
def filteredTorsionOfPresentationType : Prop :=
  ∀ [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n),
    Coherent d s → ∀ (A : Sp.{0}) [MonObj A] [IsCommMonObj A]
    (p : ℕ) (hp : p.Prime)
    (G : FilteredFree d s A (LocalizationSpec.away p hp)) (r : ℕ),
    (∀ n, r < n → Layer.Final G r n) → (∀ n, r < n → Layer.Fibers G r n) →
    Torsion (LocalizationSpec.away p hp)
      (convenientMappingCofiber (restriction.map (G.step r))).obj

end IndexGeometry.TOP05.StrictBordismLocalization.Extension
