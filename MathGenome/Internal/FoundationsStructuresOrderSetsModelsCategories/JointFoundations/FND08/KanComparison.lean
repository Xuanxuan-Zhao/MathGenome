import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.KanComparison
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanUnit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanPullbacks
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RealizedSphere
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
open Specs.JointFoundations.FND08 (realizedVertex realizedVertex_map)
open P202Specs.Topology (rawHigherMap componentMap)
universe u
set_option backward.isDefEq.respectTransparency false
variable {K L : SSet.{u}}

theorem kanComponents : Specs.JointFoundations.FND08.kanComponents.{u} := by
  obtain ⟨e, he, _⟩ := singularComponents.{u}
  refine ⟨fun K h => (Equiv.ofBijective _ (TestProof.bij (kanUnit K h))).trans (e |K|), ?_, ?_⟩
  · intro K h v
    change e |K| (.mk ((sSetTopAdj.unit.app K).app _ v)) = _
    rw [← he]
    unfold realizedVertex
    rw [Equiv.symm_apply_apply]
  · intro K L f h k a
    obtain ⟨v,rfl⟩ := π₀.mk_surjective a
    change e |L| (.mk ((sSetTopAdj.unit.app L).app _ (f.app _ v))) =
      componentMap _ (e |K| (.mk ((sSetTopAdj.unit.app K).app _ v)))
    have aux (X : SSet.{u}) (x : X _⦋0⦌) :
        e |X| (.mk ((sSetTopAdj.unit.app X).app _ x)) = .mk (realizedVertex x) := by
      rw [← he]
      unfold realizedVertex
      rw [Equiv.symm_apply_apply]
    rw [aux, aux, ← realizedVertex_map]
    rfl

namespace Comparison
variable (v : K _⦋0⦌) (n : ℕ)

abbrev F := (EvaluationFiber v n).toSSet
abbrev rightLeg : F v n ⟶ (ihom (SimplexSphere n)).obj K :=
  (EvaluationFiber v n).ι ≫ (kanExponentialIso _ _).inv
def mark : Δ[0] ⟶ SimplicialExponential Δ[0] K where
  app _ := TypeCat.ofHom fun _ => SSet.const v
  naturality _ _ _ := rfl
abbrev bottom := mark v ≫ (kanExponentialIso _ _).inv
abbrev topLeg : F v n ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

lemma isoLeft (e : K ≅ L) (m : ℕ) (x : K _⦋m⦌) : e.inv.app _ (e.hom.app _ x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id _) x

set_option maxHeartbeats 600000 in
lemma pb : IsPullback (topLeg v n) (rightLeg v n) (bottom v)
    ((pre (spherePoint n)).app K) := by
  have w : topLeg v n ≫ bottom v = rightLeg v n ≫ (pre (spherePoint n)).app K := by
    apply (cancel_mono (kanExponentialIso Δ[0] K).hom).mp
    simp only [bottom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    ext ⟨⟨m⟩⟩ x
    let e := kanExponentialIso (SimplexSphere n) K
    change SSet.const v = (kanExponentialIso Δ[0] K).hom.app _
      (((pre (spherePoint n)).app K).app _ (e.inv.app _ x.val))
    rw [kanExponentialIso_pre]
    have eq : (kanExponentialIso (SimplexSphere n) K).hom.app _ (e.inv.app _ x.val) = x.val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) _
    rw [eq]
    exact Eq.symm x.property
  refine ⟨⟨w⟩, ⟨evaluationJointlyReflectsLimits _ (fun ⟨⟨m⟩⟩ => ?_)⟩⟩
  refine (isLimitMapConePullbackConeEquiv _ _).2 (IsPullback.isLimit ?_)
  dsimp
  rw [Types.isPullback_iff]
  refine ⟨congr($(w).app _), fun x y h => ?_, ?_⟩
  · exact (injective_of_mono ((rightLeg v n).app _)) h.2
  · intro x y h
    let e := kanExponentialIso (SimplexSphere n) K
    have hy : spherePoint n ▷ Δ[m] ≫ e.hom.app _ y = SSet.const v := by
      rw [← kanExponentialIso_pre, ← h]
      change ((mark v ≫ (kanExponentialIso _ _).inv) ≫ (kanExponentialIso _ _).hom).app _ x = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl
    refine ⟨⟨e.hom.app _ y,hy⟩,?_,?_⟩
    · apply yonedaEquiv.symm.injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · change e.inv.app _ (e.hom.app _ y) = y
      exact isoLeft e m y

lemma fiberEquiv [KanComplex K] [KanComplex L] (f : K ⟶ L)
    (hf : SimplicialHomotopyEquivalence f) {w : L _⦋0⦌} (h : f.app _ v = w) :
    Function.Bijective (basedMap v f h (n+1)) := by
  subst w
  have : KanComplex (Δ[0] : SSet.{u}) := by
    apply KanComplex.iff.mpr
    intro m i s _
    exact ⟨stdSimplex.isTerminalObj₀.from _, fun _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : Mono (spherePoint.{u} n) :=
    ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  apply TestProof.bij
  refine kanPullbackEquivalence (pb v n) (pb (f.app _ v) n)
    (kanRestriction _ _) (kanRestriction _ _) (𝟙 _) ((ihom _).map f) ((ihom _).map f)
    (fiberPostcompose v f rfl n) ?_ ((pre _).naturality f).symm
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    ⟨𝟙 _,by rw [Category.id_comp]; exact .refl _,by rw [Category.id_comp]; exact .refl _⟩
    (KanProof.powerEquiv _ hf) (KanProof.powerEquiv _ hf)
  · rw [Category.id_comp]
    apply (cancel_mono (kanExponentialIso _ _).hom).mp
    simp only [bottom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    ext ⟨⟨m⟩⟩ x
    let e := kanExponentialIso (Δ[0] : SSet.{u}) K
    change (kanExponentialIso Δ[0] L).hom.app _
      (((ihom Δ[0]).map f).app (Opposite.op ⦋m⦌) (e.inv.app _ (SSet.const v))) = SSet.const (f.app _ v)
    rw [kanExponentialIso_map]
    have eq : (kanExponentialIso Δ[0] K).hom.app (Opposite.op ⦋m⦌) (e.inv.app _ (SSet.const v)) = SSet.const v :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) _
    rw [eq, SSet.const_comp]
  · apply (cancel_mono (kanExponentialIso _ _).hom).mp
    simp only [rightLeg, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    ext ⟨⟨m⟩⟩ x
    let e := kanExponentialIso (SimplexSphere n) K
    change x.val ≫ f = (kanExponentialIso (SimplexSphere n) L).hom.app _
      (((ihom (SimplexSphere n)).map f).app _ (e.inv.app _ x.val))
    rw [kanExponentialIso_map]
    have eq : (kanExponentialIso (SimplexSphere n) K).hom.app _ (e.inv.app _ x.val) = x.val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) _
    rw [eq]

lemma unitPoint : (sSetTopAdj.unit.app K).app _ v =
    TopCat.toSSetObj₀Equiv.symm (realizedVertex v) :=
  (Equiv.symm_apply_apply _ _).symm

lemma bijUnit (h : IsKanComplex K) :
    Function.Bijective (basedMap v _ (unitPoint v) (n+1)) := by
  have : KanComplex ((SSet.toTop ⋙ TopCat.toSSet).obj K) := singularKan |K|
  exact fiberEquiv v n _ (kanUnit K h) (unitPoint v)
end Comparison
open Comparison

theorem kanHigher : Specs.JointFoundations.FND08.kanHigher.{u} := by
  intro n
  obtain ⟨c,hc,_,E,H,pt,_⟩ := realizedSphere.{u} n
  let e := fun (K : SSet.{u}) (h : IsKanComplex K) (v : K _⦋0⦌) =>
    (Equiv.ofBijective _ (bijUnit v n h)).trans (E |K| (realizedVertex v))
  have rep (K : SSet.{u}) (h : IsKanComplex K) (v : K _⦋0⦌) (a : BasedRepresentative v n) :
      ∃ b : GenLoop (Fin (n+1)) |K| (realizedVertex v),
        (∀ z, b (c z) = Realization.map a.val z) ∧ e K h v (basedClass v a) = ⟦b⟧ := by
    obtain ⟨b,hb,he⟩ := H |K| (realizedVertex v) (postRepresentative v _ (unitPoint v) a)
    refine ⟨b,fun z => (hb z).trans ?_,?_⟩
    · have eq : (sSetTopAdj.homEquiv _ |K|).symm (a.val ≫ sSetTopAdj.unit.app K) =
          Realization.map a.val := by
        apply (sSetTopAdj.homEquiv _ _).injective
        rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
        exact sSetTopAdj.unit.naturality a.val
      exact ConcreteCategory.congr_hom eq z
    · change E _ _ (basedMap v _ (unitPoint v) _ (basedClass v a)) = _
      rw [basedMap_class]
      exact he
  refine ⟨c,hc,e,rep,?_,?_⟩
  · intro K h v
    change E _ _ (basedMap v _ (unitPoint v) _ (basedPoint v (n+1))) = _
    rw [basedMap_point]
    exact pt _ _
  · intro K L f h k v x
    obtain ⟨a,rfl⟩ := basedClass_surjective v n x
    obtain ⟨b,hb,eb⟩ := rep K h v a
    obtain ⟨d,hd,ed⟩ := rep L k _ (postRepresentative v f rfl a)
    change e L k _ (basedMap v f rfl _ (basedClass v a)) = _
    rw [basedMap_class, ed, eb]
    apply congrArg (Quotient.mk _)
    apply GenLoop.ext
    intro t
    obtain ⟨z,rfl⟩ := c.surjective t
    change d (c z) = Realization.map f (b (c z))
    rw [hb,hd]
    exact ConcreteCategory.congr_hom (Realization.map_comp a.val f) z

namespace Comparison
open P202Specs.Topology P202.Topology
lemma squareBij {A B C D : Type u} (i : A ≃ C) (j : B ≃ D) (f : A → B) (g : C → D)
    (h : ∀ a, j (f a) = g (i a)) : Function.Bijective g ↔ Function.Bijective f := by
  rw [← Function.Bijective.of_comp_iff g i.bijective,
    ← j.bijective.of_comp_iff' f, show j ∘ f = g ∘ i from funext h]

variable {X Y : TopCat.{u}} (p : X ⟶ Y) (n : ℕ)
abbrev induced (x : X) := rawHigherMap n (⟨p.hom,rfl⟩ : PointedMap X Y x (p x))

lemma move {x y : X} (d : Path x y) :
    Function.Bijective (induced p n y) ↔ Function.Bijective (induced p n x) := by
  obtain ⟨i,hi⟩ := higherBasepointTransport n X x y d
  obtain ⟨j,hj⟩ := higherBasepointTransport n Y _ _ (d.map p.hom.continuous)
  refine squareBij ((MulOpposite.opEquiv.trans i.toEquiv).trans MulOpposite.opEquiv.symm)
    ((MulOpposite.opEquiv.trans j.toEquiv).trans MulOpposite.opEquiv.symm) _ _ ?_
  intro a
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective a
  obtain ⟨b,⟨H⟩⟩ := movingCubeLift n X x y d a
  have M : MovingCubeHomotopy (d.map p.hom.continuous)
      (MapBasedCube p (n+1) x a) (MapBasedCube p (n+1) y b) := {
    toFun := fun z => p (H.toHomotopy z)
    continuous_toFun := p.hom.continuous.comp H.toHomotopy.continuous
    map_zero_left := fun z => congrArg p (H.toHomotopy.apply_zero z)
    map_one_left := fun z => congrArg p (H.toHomotopy.apply_one z)
    boundary := fun t z hz => congrArg p (H.boundary t z hz) }
  change (j (cubeClass (MapBasedCube p (n+1) x a))).unop =
    induced p n y (i (cubeClass a)).unop
  rw [hi a b ⟨H⟩, hj _ _ ⟨M⟩]
  rfl

lemma topIff : TopologicalWeakEquivalence p ↔ Function.Bijective (componentMap p.hom) ∧
    ∀ (n : ℕ) (x : X), Function.Bijective (induced p n x) := by
  constructor
  · rintro ⟨⟨e,he⟩,H⟩
    constructor
    · have eq : componentMap p.hom = e := by
        funext a
        obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
        exact (he x).symm
      rw [eq]
      exact e.bijective
    · intro m x
      obtain ⟨i,hi⟩ := H m x
      have eq : ⇑(induced p m x) = i := by
        funext a
        obtain ⟨b,rfl⟩ := Quotient.mk_surjective a
        exact (hi b).symm
      rw [eq]
      exact i.bijective
  · rintro ⟨h,H⟩
    exact ⟨⟨Equiv.ofBijective _ h,fun _ => rfl⟩,fun m x =>
      ⟨MulEquiv.ofBijective _ (H m x),fun _ => rfl⟩⟩

lemma adjustPoint (x : X) {y : Y} (h : p x = y) :
    Function.Bijective (induced p n x) ↔
      Function.Bijective (rawHigherMap n (⟨p.hom,h⟩ : PointedMap X Y x y)) := by
  subst y
  rfl
end Comparison

theorem kanWeakCriterion : Specs.JointFoundations.FND08.kanWeakCriterion.{u} := by
  intro K L f h k
  obtain ⟨e,he,hn⟩ := kanComponents.{u}
  let p := Realization.map f
  have vertexIff (n : ℕ) (v : K _⦋0⦌) :
      Function.Bijective (induced p n (realizedVertex v)) ↔
      Function.Bijective (basedMap v f rfl (n+1)) := by
    obtain ⟨_,_,E,_,_,H⟩ := kanHigher.{u} n
    exact (adjustPoint p n _ (realizedVertex_map f v)).trans
      (squareBij (E K h v) (E L k _) _ _ (H f h k v))
  apply (topIff p).trans
  refine and_congr (squareBij (e K h) (e L k) _ _ (hn f h k)) ?_
  constructor
  · exact fun H n v => (vertexIff n v).mp (H n _)
  · intro H n x
    obtain ⟨a,ha⟩ := (e K h).surjective (.mk x)
    obtain ⟨v,rfl⟩ := π₀.mk_surjective a
    rw [he] at ha
    have j : Joined (realizedVertex v) x := Quotient.exact ha
    exact (move p n j.somePath).mpr ((vertexIff n v).mpr (H n v))

end JointFoundations.FND08
