import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCover
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringClassification
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringLifting

noncomputable section
universe u v w
namespace JointTopology.Homotopy.HCover
open P202Specs.Topology SubgroupCover P202.Topology.SubgroupCoverConstruction
open Path.Homotopic.Quotient
open Spec (Total)

theorem pathLifting : Spec.pathLiftingType.{u,v} := P202.Topology.pathLifting
theorem homotopyLifting : Spec.homotopyLiftingType.{u,v,w} := P202.Topology.homotopyLifting
theorem universalCover : Spec.universalCoverType.{u,v} :=
  P202.Topology.CoveringClassification.universalCover

abbrev groupRing := @Spec.groupRing.{u}
abbrev prepend := @Spec.prepend.{u}

variable {B : Type u} [TopologicalSpace B] {b z : B}

theorem class_injective : Function.Injective (mkClass (b := b) (z := z) ⊥) := by
  intro a c h
  have e := (mkClass_eq_iff ⊥ a c).mp h
  rw [Subgroup.mem_bot] at e
  have k : a.trans c.symm = Path.Homotopic.Quotient.refl b := congrArg pathClass e
  have l := congrArg (fun p : PathClass b b => p.trans c) k
  simpa only [trans_assoc, symm_trans, trans_refl, refl_trans] using l

theorem identification : Spec.identificationType.{u} := by
  intro B _ b
  constructor
  · rintro ⟨z,a⟩ ⟨w,c⟩ h
    have e : z = w := congrArg (endpoint ⊥) h
    subst w
    exact congrArg (Sigma.mk z) (class_injective h)
  · intro q
    exact ⟨⟨q.1,q.2.out⟩, congrArg (Sigma.mk q.1) (Quotient.out_eq q.2)⟩

theorem prependClass : Spec.prependClassType.{u} := by
  intro B _ b z g a
  have e : (Quotient.mk (classSetoid b ⊥ z) a).out = a :=
    class_injective (congrArg (Sigma.mk z) (Quotient.out_eq _))
  change mkClass ⊥ ((pathClass g).trans (Quotient.mk (classSetoid b ⊥ z) a).out) = _
  rw [e]

theorem prepend_one (q : Total b) : prepend 1 q = q := by
  obtain ⟨⟨z,a⟩,rfl⟩ := (identification b).2 q
  change Spec.prepend 1 (mkClass ⊥ a) = mkClass ⊥ a
  rw [prependClass]
  exact congrArg (mkClass ⊥) (refl_trans a)

theorem prepend_mul (g h : Pi1 B b) (q : Total b) :
    prepend (g*h) q = prepend g (prepend h q) := by
  obtain ⟨⟨z,a⟩,rfl⟩ := (identification b).2 q
  change Spec.prepend (g*h) (mkClass ⊥ a) = Spec.prepend g (Spec.prepend h (mkClass ⊥ a))
  rw [prependClass, prependClass, prependClass]
  exact congrArg (mkClass ⊥) (trans_assoc (pathClass g) (pathClass h) a)

theorem prepend_cancel (g : Pi1 B b) (q : Total b) :
    prepend g⁻¹ (prepend g q) = q := by
  rw [← prepend_mul, inv_mul_cancel, prepend_one]

theorem preimage_sheet (g : Pi1 B b) (a : PathClass b z) (U : Set B) :
    prepend g ⁻¹' sheet ⊥ a U = sheet ⊥ ((pathClass g⁻¹).trans a) U := by
  ext q
  change (∃ η : SourcePath z q.1, (∀ t, η t ∈ U) ∧
    mkClass ⊥ (a.trans (Path.Homotopic.Quotient.mk η)) = prepend g q) ↔
    ∃ η : SourcePath z q.1, (∀ t, η t ∈ U) ∧
    mkClass ⊥ (((pathClass g⁻¹).trans a).trans (Path.Homotopic.Quotient.mk η)) = q
  apply exists_congr
  intro η
  apply and_congr_right
  intro _
  rw [trans_assoc, ← prependClass]
  constructor
  · intro e
    rw [e]
    exact prepend_cancel g q
  · intro e
    apply Function.LeftInverse.injective (show Function.LeftInverse (prepend g)
      (prepend g⁻¹) from fun x => by rw [← prepend_mul, mul_inv_cancel, prepend_one])
    exact e.trans (prepend_cancel g q).symm

theorem continuous_prepend (g : Pi1 B b) : Continuous (prepend g) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨z,a,U,hU,hz,rfl⟩
  rw [preimage_sheet]
  exact sheet_isOpen ⊥ _ hU hz

theorem action : Spec.actionType.{u} := by
  intro B _ b
  exact ⟨prepend_one, prepend_mul, fun _ _ => rfl, continuous_prepend⟩

theorem simplyTransitive : Spec.simplyTransitiveType.{u} := by
  intro B _ b q r
  obtain ⟨⟨z,a⟩,rfl⟩ := (identification b).2 q
  obtain ⟨⟨w,c⟩,rfl⟩ := (identification b).2 r
  change z = w → ∃! g : Pi1 B b, Spec.prepend g (mkClass ⊥ a) = mkClass ⊥ c
  intro e
  subst w
  refine ⟨ofClass (c.trans a.symm), ?_, ?_⟩
  · dsimp only
    rw [prependClass]
    change mkClass ⊥ ((c.trans a.symm).trans a) = _
    rw [trans_assoc, symm_trans, trans_refl]
  · intro g hg
    rw [prependClass] at hg
    have h := class_injective hg
    rw [← h, trans_assoc, trans_symm, trans_refl]
    rfl

/-- The deck homeomorphism for the left action. -/
def deck (g : Pi1 B b) : Total b ≃ₜ Total b where
  toFun := prepend g
  invFun := prepend g⁻¹
  left_inv := prepend_cancel g
  right_inv := by
    intro q
    rw [← prepend_mul, mul_inv_cancel, prepend_one]
  continuous_toFun := continuous_prepend g
  continuous_invFun := continuous_prepend g⁻¹

def pathClasses (b : B) : (Σ z : B, PathClass b z) ≃ Total b :=
  Equiv.ofBijective _ (identification b)

@[instance_reducible] def deckAction (b : B) : MulAction (Pi1 B b) (Total b) where
  smul := prepend
  one_smul := prepend_one
  mul_smul := prepend_mul

theorem continuous_action [TopologicalSpace (Pi1 B b)] [DiscreteTopology (Pi1 B b)] :
    Continuous (fun p : Pi1 B b × Total b => prepend p.1 p.2) :=
  continuous_prod_of_discrete_left.mpr continuous_prepend

end JointTopology.Homotopy.HCover
