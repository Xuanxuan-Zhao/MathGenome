import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_20
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCG
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPi
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CW

noncomputable section
universe u
namespace JointTopology.Homotopy.Equivariant
open HCG
open Spec (rawFixed rawMap orbitMaps)

@[instance_reducible] def category := @Spec.category.{u}
abbrev isGCW := @Spec.isGCW.{u}
abbrev fixed := @Spec.fixed.{u}
abbrev mapping := @Spec.mapping.{u}
abbrev restrictFixed := @Spec.restrictFixed.{u}
abbrev fixedWeak := @Spec.fixedWeak.{u}
abbrev precomp := @Spec.precomp.{u}
abbrev diagram := @Spec.diagram.{u}

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] (H : Subgroup G)

private def rep (q : Coset H) : G := Quotient.out (show G ⧸ H from q)

private lemma rep_eq (q : Coset H) :
    (QuotientGroup.mk (rep H q) : G ⧸ H) = q :=
  QuotientGroup.out_eq' q

private lemma rep_base (q : Coset H) : rep H q • base H = q := by
  change (QuotientGroup.mk (rep H q * 1) : G ⧸ H) = q
  rw [mul_one, rep_eq]

omit [TopologicalSpace X] in
private lemma translate_eq (x : rawFixed X H) (a b : G)
    (h : (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b) :
    a • x.val = b • x.val := by
  have hx := x.property (a⁻¹ * b) (QuotientGroup.eq.mp h)
  calc
    a • x.val = a • ((a⁻¹ * b) • x.val) := congrArg (a • ·) hx.symm
    _ = b • x.val := by rw [← mul_smul, mul_inv_cancel_left]

private def evaluate : C(rawMap G (Coset H) X, rawFixed X H) where
  toFun f := ⟨f.val (base H), fun g hg => by
    have hb : g • base H = base H := by
      change (QuotientGroup.mk (g * 1) : G ⧸ H) = QuotientGroup.mk 1
      exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hg)
    rw [← f.property, hb]⟩
  continuous_toFun :=
    ((continuous_eval_const (base H)).comp continuous_subtype_val).subtype_mk _

variable [ContinuousConstSMul G X]

private def extendPoint : C(rawFixed X H, rawMap G (Coset H) X) where
  toFun x := ⟨⟨fun q => rep H q • x.val, continuous_of_discreteTopology⟩,
    fun g q => by
      change rep H (g • q) • x.val = g • rep H q • x.val
      rw [← mul_smul]
      apply translate_eq H x
      rw [rep_eq]
      exact congrArg (fun z : Coset H => g • z) (rep_eq H q).symm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ContinuousMap.homeoFnOfDiscrete.symm.continuous.comp
      (continuous_pi fun q => continuous_subtype_val.const_smul (rep H q))

/-- The inverse sends x to the orbit map gH ↦ g • x. -/
def evaluationHomeomorph : orbitMaps X H ≃ₜ fixed X H where
  toFun := kMap (evaluate H)
  invFun := kMap (extendPoint H)
  left_inv f := by
    apply (forgetK (X := rawMap G (Coset H) X)).injective
    apply Subtype.ext
    apply ContinuousMap.ext
    intro q
    change rep H q • (forgetK f).val (base H) = (forgetK f).val q
    rw [← (forgetK f).property, rep_base]
  right_inv x := by
    apply (forgetK (X := rawFixed X H)).injective
    apply Subtype.ext
    change rep H (base H) • (forgetK x).val = (forgetK x).val
    exact (translate_eq H (forgetK x) _ 1 (rep_eq H (base H))).trans (one_smul _ _)
  continuous_toFun := (kMap (evaluate H)).continuous
  continuous_invFun := (kMap (extendPoint H)).continuous

theorem evaluation : Spec.evaluationType.{u} := by
  intro G _ _ X _ _ _ _ H
  exact ⟨evaluationHomeomorph H, fun _ => rfl⟩

end JointTopology.Homotopy.Equivariant
