import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseCapDiagonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.AlexanderWhitney
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open CategoryTheory P202.Cellular CellPages JointTopology.CellComparison
open P202Specs.SingularChains P202Specs.AlexanderWhitney P202Specs.RelativeSingularChains
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped TensorProduct Classical
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : TopCat.{u}} [CWStructure X] {G : Ab.{u}} {j d n : ℕ}
set_option maxHeartbeats 900000
open HomologicalComplex

private lemma proj_d (k : ℕ) (z : Chains ℤ X (k+1)) :
    (Sing (emptyPair X)).d (k+1) k (capProjection X (k+1) z) =
    capProjection X k (boundary ℤ ℤ X k z) :=
  congrArg (fun g => g z)
    ((projection (chainFunctor ℤ ℤ) ⟨X,(emptyPair X).carrier⟩).comm (k+1) k)

private abbrev contractCap (v : (Sing (emptyPair X)).X j →+ G) (k : ℕ) :
    Summand ℤ X X j k →ₗ[ℤ] G ⊗[ℤ] (Sing (emptyPair X)).X k :=
  TensorProduct.map ((v.comp (capProjection X j).toAddMonoidHom).toIntLinearMap)
    (capProjection X k)

private lemma left_zero (v : (Sing (emptyPair X)).X j →+ G)
    (hv : coD (Sing (emptyPair X)) G j (j+1) v = 0)
    (z : Summand ℤ X X (j+1) d) :
    contractCap v d (leftBoundary ℤ X X j d z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,zero_add]
  | tmul a b =>
    change v (capProjection X j (boundary ℤ ℤ X j a)) ⊗ₜ[ℤ] capProjection X d b = 0
    rw [← proj_d]
    have h := DFunLike.congr_fun hv (capProjection X (j+1) a)
    change v ((Sing (emptyPair X)).d (j+1) j (capProjection X (j+1) a)) = 0 at h
    rw [h,TensorProduct.zero_tmul]

private lemma right_diff (v : (Sing (emptyPair X)).X j →+ G)
    (z : Summand ℤ X X j (d+1)) :
    contractCap v d (rightBoundary ℤ X X j d z) =
      chD (Sing (emptyPair X)) G (d+1) d (contractCap v (d+1) z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    change v (capProjection X j a) ⊗ₜ[ℤ] capProjection X d (boundary ℤ ℤ X d b) =
      v (capProjection X j a) ⊗ₜ[ℤ] (Sing (emptyPair X)).d (d+1) d (capProjection X (d+1) b)
    rw [proj_d]

theorem productCap_boundary : DiagonalSpec.boundaryType.{u} := by
  intro X _ G j d n e v hv b
  change contractCap v d (aw ℤ X X n (boundary ℤ ℤ _ n b) ⟨(j,d),e⟩) ∈ _
  have h := LinearMap.congr_fun (P202.AlexanderWhitney.chain_identity ℤ X X n) b
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at h
  erw [← h]
  let z := aw ℤ X X (n+1) b
  change contractCap v d (leftBoundary ℤ X X j d (z ⟨(j+1,d),by dsimp; omega⟩) +
    (-1 : ℤ)^j • rightBoundary ℤ X X j d (z ⟨(j,d+1),by dsimp; omega⟩)) ∈ _
  rw [map_add,left_zero v hv,zero_add,map_zsmul,right_diff]
  exact ⟨_,map_zsmul _ _ _⟩

private lemma prism_difference {W Y : TopCat.{u}} {f g : W ⟶ Y}
    (H : TopCat.Homotopy f g) (c : PDSpec.cycles (X := W) ∅ n) :
    ∃ b, boundary ℤ ℤ Y n b =
      ((chainMap ℤ ℤ g).f n).hom c.val - ((chainMap ℤ ℤ f).f n).hom c.val := by
  let P := P202.PrismHomotopy.chainPrism ℤ ℤ H
  have hz : (dNext n P.hom).hom c.val = 0 := by
    cases n with
    | zero =>
      rw [dNext_eq_zero _ _ (by simp)]
      rfl
    | succ k =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k+1) k by simp)]
      have hc : boundary ℤ ℤ W k c.val = 0 :=
        CollapseOrientation.injectπ W k (c.property.trans (map_zero _).symm)
      change (P.hom k (k+1)).hom (boundary ℤ ℤ W k c.val) = 0
      rw [hc,map_zero]
  refine ⟨(P.hom n (n+1)).hom c.val,?_⟩
  have h := P.comm n
  rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n by simp)] at h
  have a := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) c.val
  change ((chainMap ℤ ℤ g).f n).hom c.val = (dNext n P.hom).hom c.val +
    boundary ℤ ℤ Y n ((P.hom n (n+1)).hom c.val) + ((chainMap ℤ ℤ f).f n).hom c.val at a
  rw [hz,zero_add] at a
  exact (sub_eq_of_eq_add a).symm

private abbrev diagMap (X : TopCat.{u}) : X ⟶ productSpace X X :=
  TopCat.ofHom ((ContinuousMap.id X).prodMk (ContinuousMap.id X))

private lemma diag_eval (e : j+d=n) (v : (Sing (emptyPair X)).X j →+ G)
    (w : Chains ℤ X n) :
    productCap e v (((chainMap ℤ ℤ (diagMap X)).f n).hom w) =
      ∑ s ∈ w.support, w s •
        (v (capProjection X j (Finsupp.single (interval s 0 j (by omega)) 1)) ⊗ₜ[ℤ]
          capProjection X d (Finsupp.single (interval s j d e.le) 1)) := by
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [P202.SingularChains.chainMap_single]
  change contractCap v d (aw ℤ X X n (Finsupp.single _ (w s)) ⟨(j,d),e⟩) = _
  rw [P202.AlexanderWhitney.formula,map_zsmul]
  rfl

theorem productCap_diagonal : DiagonalSpec.comparisonType.{u} := by
  intro X W _ G j d n e v hv f d₂ d₁ K H c w ε hc he
  let y : PDSpec.cycles (X := X) ∅ n := ⟨_,hc⟩
  have hy : PDSpec.cls (y - (ε : ℤ) • w) = 0 := by
    unfold PDSpec.cls
    rw [map_sub,map_zsmul]
    exact sub_eq_zero.mpr he
  obtain ⟨a,ha⟩ := (CollapseOrientation.null_iff _).mp hy
  let D := diagMap X
  let F : W ⟶ productSpace X X := TopCat.ofHom f ≫ D
  let T : W ⟶ productSpace X X := TopCat.ofHom (d₂.prodMk d₁)
  obtain ⟨b,hb⟩ := prism_difference (f := F) (g := T) (K.prodMk H) c
  have hd : boundary ℤ ℤ (productSpace X X) n (((chainMap ℤ ℤ D).f (n+1)).hom a) =
      ((chainMap ℤ ℤ D).f n).hom (boundary ℤ ℤ X n a) :=
    congrArg (fun g => g a) ((chainMap ℤ ℤ D).comm (n+1) n)
  have hf : ((chainMap ℤ ℤ F).f n).hom c.val = ((chainMap ℤ ℤ D).f n).hom y.val :=
    congrArg (fun g => g.f n c.val) (P202.SingularChains.chainMap_comp ℤ ℤ (TopCat.ofHom f) D)
  have eq : boundary ℤ ℤ (productSpace X X) n
      (b + ((chainMap ℤ ℤ D).f (n+1)).hom a) =
      ((chainMap ℤ ℤ T).f n).hom c.val - (ε : ℤ) • ((chainMap ℤ ℤ D).f n).hom w.val := by
    rw [map_add,hb,hd,ha,hf]
    change _ + ((chainMap ℤ ℤ D).f n).hom (y.val - (ε : ℤ) • w.val) = _
    rw [map_sub,map_zsmul,sub_add_sub_cancel]
  have r := productCap_boundary e v hv (b + ((chainMap ℤ ℤ D).f (n+1)).hom a)
  rw [eq,map_sub,map_zsmul,diag_eval] at r
  exact r

/-- The cycle proof used to form the pushed class in the comparison. -/
lemma capPush_cycle {W Y : TopCat.{u}} (f : C(W,Y)) (c : PDSpec.cycles (X := W) ∅ n) :
    ((chainMap ℤ ℤ (TopCat.ofHom f)).f n).hom c.val ∈ PDSpec.cycles (X := Y) ∅ n := by
  apply (CollapseOrientation.memCycle _).mpr
  intro k
  let F := chainMap ℤ ℤ (TopCat.ofHom f)
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.comm n k)) c.val
  exact h.trans ((congrArg (F.f k).hom
    ((CollapseOrientation.memCycle c.val).mp c.property k)).trans (map_zero _))

end IndexGeometry.TOP08.CollapseCap
