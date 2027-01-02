import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Signature
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs

noncomputable section
open CategoryTheory P202Specs.LocalOrientation P202Specs.SingularChains
open P202Specs.CupProduct P202Specs.CompactOrientation P202Specs.CohomologyPairs
open P202.CupProduct
namespace IndexGeometry.TOP08.OrientedSignature
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

theorem symmetric : Expected.symmetric.{u} := by
  intro m X _ _ A o
  constructor
  intro a b
  let C := (naturalCupRing ℝ P202.EilenbergZilber.equivalence).ring (TopCat.of X)
  have h := (Sigma.mk.inj_iff.mp (C.graded_commutative (2*m) (2*m) a b)).2.eq
  have he : Even (2*m*(2*m)) := (even_two.mul_right m).mul_right _
  rw [he.neg_one_pow, one_smul] at h
  exact congrArg (evaluate o) h

private lemma pull_cancel {X Y : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : TopCat.Homotopy (f ≫ g) (𝟙 _)) (n : ℕ) (a : H ℝ X n) :
    hPullback ℝ f n (hPullback ℝ g n a) = a := by
  have e := (P202.CohomologyPairs.homotopy_invariant ℝ ℝ).1 h (n : ℤ)
  rw [(P202.CohomologyPairs.functoriality ℝ ℝ).2.1 f g,
    (P202.CohomologyPairs.functoriality ℝ ℝ).1 X] at e
  exact congrArg (fun k => k a) e

theorem invariant : Expected.invariant.{u} := by
  intro m X Y _ _ _ _ _ _ A B o p _ f g h k hf
  let e : H ℝ (TopCat.of X) (2*m) ≃ₗ[ℝ] H ℝ (TopCat.of Y) (2*m) :=
    { hPullback ℝ f (2*m) with
      invFun := hPullback ℝ g (2*m)
      left_inv := pull_cancel g f k _
      right_inv := pull_cancel f g h _ }
  apply signature_congr _ _ e
  intro a b
  change evaluate p (hCup ℝ _ (2*m) (2*m) (hPullback ℝ f _ a) (hPullback ℝ f _ b)) =
    evaluate o (hCup ℝ _ (2*m) (2*m) a b)
  rw [← represented_product_natural ℝ (hCup ℝ) (hCup_represents ℝ) f]
  have hn := P202.UniversalCoefficientsCohomology.evaluation_natural ℝ ℝ ℝ
    ((ordinaryFunctor ℝ ℝ).map f) (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (dim m : ℤ)
    (hCup ℝ _ (2*m) (2*m) a b) (fundamental p)
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at hn
  unfold evaluate
  rw [← hf]
  exact hn

private lemma neg_generator {V : Type*} [AddCommGroup V] [Module ℝ V] {v : V}
    (h : IsGenerator ℝ v) : IsGenerator ℝ (-v) := by
  unfold IsGenerator
  simp only [smul_neg]
  exact (Equiv.neg V).bijective.comp h

theorem reversal : Expected.reversal.{u} := by
  intro m X _ _ _ A o _
  have hp : IsOrientation ℝ A (fun x => -o.val x) := by
    refine ⟨fun x => neg_generator (o.property.1 x), ?_⟩
    intro x
    obtain ⟨B,hx,z,hz,hy⟩ := o.property.2 x
    refine ⟨B,hx,-z,neg_generator hz,fun y h => ?_⟩
    rw [map_neg, hy y h]
  let p : Orientation ℝ A := ⟨_, hp⟩
  refine ⟨p, fun x => rfl, ?_⟩
  have hc := (P202.CompactOrientation.ordinaryFundamentalClass ℝ (dim m) X A o
    isCompact_univ).2.exists.choose_spec
  have hd := (P202.CompactOrientation.ordinaryFundamentalClass ℝ (dim m) X A p
    isCompact_univ).2
  have hneg : fundamental p = -fundamental o := by
    apply hd.unique hd.exists.choose_spec
    intro x hx
    rw [map_neg, map_neg]
    exact congrArg Neg.neg (hc x hx)
  have he : form p = -form o := by
    ext a b
    change evaluate p _ = -evaluate o (hCup ℝ (TopCat.of X) (2*m) (2*m) a b)
    unfold evaluate
    rw [hneg, map_neg]
    rfl
  rw [he, signature_neg]
end IndexGeometry.TOP08.OrientedSignature
