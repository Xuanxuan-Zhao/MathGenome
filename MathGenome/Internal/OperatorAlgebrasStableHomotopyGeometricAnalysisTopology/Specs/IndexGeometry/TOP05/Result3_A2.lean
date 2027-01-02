import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealPencil

noncomputable section
namespace IndexGeometry.TOP05.BalancedSpec
open RealSpec RealGluingSpec RealPencilSpec
open scoped TensorProduct
universe u

abbrev smash (Y : Pointed.{u}) := smashSpace Y balancedSphere

def collapseSphere (Y : Pointed.{u}) : Map (prod Y.action) (smash Y).action :=
  ⟨⟨Quot.mk _,continuous_quot_mk⟩,fun _ => rfl⟩

/-- Tensor coordinates for a product with the small sphere, allowing any base universe. -/
def Tensor {X : Type u} [TopologicalSpace X] {t : Action X}
    (E : RealBundle t) (L : RealBundle balancedSphere.action) (D : RealBundle (prod t)) : Prop :=
  ∃ e : ∀ x z, (E.F x ⊗[ℂ] L.F z) ≃ₗ[ℂ] D.F (x,z),
    (∀ x z v w, D.lift (x,z) (e x z (v ⊗ₜ[ℂ] w)) =
      e (t.act x) (balancedSphere.action.act z) (E.lift x v ⊗ₜ[ℂ] L.lift z w)) ∧
    ∀ i j k v w, ContinuousOn (fun p : X × S =>
      D.get k p (e p.1 p.2 (E.put i p.1 v ⊗ₜ[ℂ] L.put j p.2 w)))
        ((E.U i ×ˢ L.U j) ∩ D.U k)

/-- The reduced exterior product is uniquely detected on the cartesian product. -/
def periodic (Y : Pointed.{u}) : Prop :=
  ∃ (q : KR0 (smash Y).action →+ KR0 (prod Y.action))
    (m : KR0 Y.action →+ KR0 balancedSphere.action →+ KR0 (prod Y.action)),
    Pulls (collapseSphere Y) q ∧
    (∀ E L, ∃ D, Tensor E L D ∧ m (ofBundle _ E) (ofBundle _ L) = ofBundle _ D) ∧
    Function.Injective (fun z : reduced (smash Y) => q z.val) ∧
    ∃ e : reduced Y ≃+ reduced (smash Y), ∀ z, q (e z).val = m z.val b.val

def balancedType : Prop :=
  (∀ Y : Pointed.{u}, CompactSpace Y.base → T2Space Y.base → periodic Y) ∧
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {t : Action X} (A : Locus t), periodic (quotient A)

end IndexGeometry.TOP05.BalancedSpec
