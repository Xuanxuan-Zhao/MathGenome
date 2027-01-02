import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.WedgeHomology
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cellular
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GoodPairQuotient

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.ChainLES
open P202Specs.UniversalCoefficientsHomology (tensorFunctor)
open P202Specs.CohomologyPairs (dualFunctor)
open JointGeometry.Spectra.Specs P202.Cellular P202Specs.CellularChains P202.Homology
open JointTopology.Homology
universe u v
namespace IndexGeometry.TOP05.Ordinary
open OrdinarySpec
set_option backward.isDefEq.respectTransparency false

private theorem changeScalar {B : Type u} [AddCommGroup B] (m m' : Module ℤ B) :
    @ModuleCat.of ℤ _ B _ m = @ModuleCat.of ℤ _ B _ m' := by
  rw [Subsingleton.elim m m']

private theorem commuteScalar {B C : Type u} [AddCommGroup B] [AddCommGroup C]
    {m m' : Module ℤ B} {n n' : Module ℤ C}
    (f : @ModuleCat.of ℤ _ B _ m ⟶ @ModuleCat.of ℤ _ C _ n)
    (g : @ModuleCat.of ℤ _ B _ m' ⟶ @ModuleCat.of ℤ _ C _ n')
    (h : ∀ x : B, (f x : C) = g x) :
    f ≫ eqToHom (changeScalar n n') = eqToHom (changeScalar m m') ≫ g := by
  obtain rfl := Subsingleton.elim m m'
  obtain rfl := Subsingleton.elim n n'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact ModuleCat.hom_ext (LinearMap.ext h)

theorem models : OrdinarySpec.models.{u,v} := by
  intro K A _
  constructor
  · refine HomologicalComplex.ext (funext fun i => changeScalar _ _) ?_
    intro i j _
    exact commuteScalar _ _ (fun x => rfl)
  · rfl

theorem longSequence {c : ComplexShape ℤ}
    (S : ShortComplex (HomologicalComplex (ModuleCat.{u} ℤ) c))
    (h : DegreewiseShortExact S) : LongSequence S :=
  ⟨h, (P202.ChainLES.exactness S h).1, (P202.ChainLES.exactness S h).2,
    P202.ChainLES.module_lift S h, fun φ k => P202.ChainLES.naturality φ h k⟩

theorem bothOfSplit (S : ShortComplex Ch.{u})
    (s : ∀ n, (S.map (eval _ _ n)).Splitting)
    (A : Type v) [AddCommGroup A] : Both S A := by
  constructor
  · apply longSequence
    intro n
    exact ((s n).map (tensorFunctor ℤ A)).shortExact
  · apply longSequence
    intro n
    exact ((s n).op.map (dualFunctor ℤ A)).shortExact

theorem pairs : OrdinarySpec.pairs.{u,v} := by
  intro P A _
  apply bothOfSplit
  intro n
  have h := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P n
  have : Module.Free ℤ ((ordinary ℤ ℤ P).X n) :=
    P202.CohomologyExcisionMV.relative_ordinary_free ℤ P n
  have : Projective ((ordinary ℤ ℤ P).X n) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
  exact @ShortComplex.ShortExact.splittingOfProjective _ _ _ _ h this inferInstance

theorem isoOfEquiv {K L : Ch.{u}} (e : HomotopyEquiv K L)
    (A : Type v) [AddCommGroup A] : isoOnGroups e.hom A :=
  ⟨((tensorFunctor ℤ A).mapHomotopyEquiv e).quasiIso_hom,
    (P202.CohomologyExcisionMV.dualHomotopyEquiv ℤ A e).quasiIso_hom⟩

theorem excision : OrdinarySpec.excision.{u,v} := by
  intro D A _
  have := JointTopology.Singular.ordinaryExcision ℤ D
  have : ∀ n, Module.Free ℤ ((ordinary ℤ ℤ D.excised).X n) :=
    P202.CohomologyExcisionMV.relative_ordinary_free ℤ _
  have : ∀ n, Module.Free ℤ ((ordinary ℤ ℤ D.pair).X n) :=
    P202.CohomologyExcisionMV.relative_ordinary_free ℤ _
  obtain ⟨e, he⟩ := P202.FreeChainDual.homotopy_equivalence
    (ordinary ℤ ℤ D.excised) (ordinary ℤ ℤ D.pair)
    ⟨0, fun n hn => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ D.excised n hn).1⟩
    ⟨0, fun n hn => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ D.pair n hn).1⟩
    (relativeMap sing D.inclusion)
  rw [← he]
  exact isoOfEquiv e A

theorem invariantOfHomotopy {K L : Ch.{u}} {f g : K ⟶ L} (h : Homotopy f g)
    (A : Type v) [AddCommGroup A] : invariant f g A := by
  intro n
  exact ⟨((tensorFunctor ℤ A).mapHomotopy h).homologyMap_eq n,
    ((dualFunctor ℤ A).mapHomotopy h.op).homologyMap_eq n⟩

theorem homotopy : OrdinarySpec.homotopy.{u,v} := by
  intro A _
  constructor
  · intro X Y f g H
    obtain ⟨h⟩ := P202.PrismHomotopy.ordinary ℤ ℤ H
    exact invariantOfHomotopy h.symm A
  · intro P Q f g H
    obtain ⟨_,_,h,_⟩ := JointTopology.Singular.relative ℤ ℤ H
    exact invariantOfHomotopy h.symm A

theorem incidence : OrdinarySpec.incidence.{u} := by
  intro X _ _ n z b
  let L := (Finsupp.lapply b : (Cell X n →₀ ℤ) →ₗ[ℤ] ℤ).comp
    ((Chains.cellCoordinates X n).toLinearMap.comp
      ((differential X ℤ ℤ n).hom.comp (Chains.cellCoordinates X (n+1)).symm.toLinearMap))
  change L z = z.sum (fun c a => a * L (Finsupp.single c 1))
  conv => lhs; rw [← Finsupp.sum_single z]
  rw [Finsupp.sum, map_sum, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]


open scoped unitInterval

lemma push_square {W X Y Z : BasedSpace.{u}} (i : BasedMap W X) (j : BasedMap Y Z)
    (f : BasedMap W Y) (g : BasedMap X Z) (h : ∀ x, g (i x) = j (f x)) :
    push i ≫ push g = push f ≫ push j := by
  let F := relativeFunctor sing
  unfold push
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp]
  apply F.congr_map
  apply PairMap.ext
  ext x
  exact h x

theorem coneMaps : OrdinarySpec.coneMaps.{u} := by
  intro X Y X' Y' f g a b h
  let v : C(I × X, mappingCone g) :=
    ⟨fun p => coneCylinder g (p.1,a p.2), (coneCylinder g).continuous.comp
      (continuous_fst.prodMk (a.hom.continuous.comp continuous_snd))⟩
  let c := Cofiber.glue f ((coneInclusion g).comp b) v
    (fun x => (coneCylinder_zero g (a x)).trans (congrArg (coneInclusion g) (h x).symm))
    (fun x => coneCylinder_one g (a x))
    (fun t => by change coneCylinder g (t,a X.point) = _; rw [a.point_eq,coneCylinder_point])
  have sq := push_square (coneInclusion f) (coneInclusion g) b c (fun _ => rfl)
  let d := cokernel.map _ _ (push b) (push c) sq
  have hd : (coneSeq f).g ≫ d = push c ≫ (coneSeq g).g := cokernel.π_desc _ _ _
  refine ⟨c,ShortComplex.Hom.mk (push b) (push c) d sq.symm hd.symm,
    fun _ => rfl,fun _ _ => rfl,rfl,rfl,?_⟩
  intro p p' q q' hp hp' hq hq'
  change d ≫ q' = _
  apply (cancel_epi (cokernel.π (push (coneInclusion f)))).mp
  change (coneSeq f).g ≫ d ≫ q' = (coneSeq f).g ≫ q ≫ _
  rw [← Category.assoc, hd, Category.assoc, hq', ← Category.assoc, hq]
  apply push_square
  intro z
  refine Cofiber.coneInd f (P := fun w => p' (c w) = suspMap a (p w)) ?_ ?_ z
  · intro y
    change p' (coneInclusion g (b y)) = _
    rw [hp'.1, hp.1, (suspMap a).point_eq]
  · intro t x
    change p' (coneCylinder g (t,a x)) = _
    rw [hp'.2, hp.2, suspMap_mk]

open scoped Simplicial

private lemma absRetract {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X)
    (hf : Function.Injective f) (i : ℤ) :
    ∃ r, (sing.map f).f i ≫ r = 𝟙 _ := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    let t := (TopCat.toSSet.map f).app (op ⦋n⦌)
    have ht : Function.Injective t := by
      intro a b h
      apply (simplexEquiv X n).injective
      ext z
      exact hf (congrArg (fun s => simplexEquiv Y n s z) h)
    have : Nonempty (Simplex X n) := ⟨(simplexEquiv X n).symm (ContinuousMap.const _ x)⟩
    let r := (finsuppFunctor ℤ ℤ).map (TypeCat.ofHom (Function.invFun t))
    have hr : (chainMap ℤ ℤ f).f n ≫ r = 𝟙 _ := by
      change (finsuppFunctor ℤ ℤ).map t ≫ (finsuppFunctor ℤ ℤ).map _ = _
      rw [← Functor.map_comp]
      exact ((finsuppFunctor ℤ ℤ).congr_map (show t ≫ TypeCat.ofHom (Function.invFun t) =
        𝟙 _ from by ext z; exact Function.leftInverse_invFun ht z)).trans (CategoryTheory.Functor.map_id _ _)
    have e : (degreeEmbedding 0).f n = (n : ℤ) := by change (0 : ℤ) + n = n; omega
    refine ⟨(ordinaryNonnegativeIso ℤ ℤ Y n).hom ≫ r ≫
      (ordinaryNonnegativeIso ℤ ℤ X n).inv, ?_⟩
    change (extendMap (chainMap ℤ ℤ f) (degreeEmbedding 0)).f _ ≫ _ = _
    unfold ordinaryNonnegativeIso
    rw [extendMap_f _ _ e]
    simp [reassoc_of% hr]; rfl
  · refine ⟨0,?_⟩
    exact (isZero_extend_X (complex ℤ ℤ X) (degreeEmbedding 0) i
      (by intro n; change (0 : ℤ) + n ≠ i; omega)).eq_of_src _ _

private lemma descendRetract {S T : ShortComplex (ModuleCat.{u} ℤ)}
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (a : T.X₁ ⟶ S.X₁) (ha : a ≫ φ.τ₁ = 𝟙 _)
    (b : T.X₂ ⟶ S.X₂) (hb : φ.τ₂ ≫ b = 𝟙 _) :
    ∃ r, φ.τ₃ ≫ r = 𝟙 _ := by
  have := hS.epi_g
  have := hT.epi_g
  have hz : T.f ≫ b ≫ S.g = 0 := by
    have he : T.f ≫ b = a ≫ S.f := by
      calc
        _ = a ≫ (φ.τ₁ ≫ T.f) ≫ b := by simp [reassoc_of% ha]
        _ = _ := by rw [φ.comm₁₂, Category.assoc S.f, hb, Category.comp_id]
    rw [← Category.assoc, he, Category.assoc, S.zero, comp_zero]
  obtain ⟨r,hr⟩ := hT.exact.desc' _ hz
  refine ⟨r, (cancel_epi S.g).mp ?_⟩
  rw [← Category.assoc, ← φ.comm₂₃, Category.assoc, hr, ← Category.assoc, hb,
    Category.id_comp, Category.comp_id]

lemma pushRetract {X Y : BasedSpace.{u}} (f : BasedMap X Y) (hf : Function.Injective f)
    (i : ℤ) : ∃ r, (push f).f i ≫ r = 𝟙 _ := by
  let P : Pair := ⟨X.space,{X.point}⟩
  let Q : Pair := ⟨Y.space,{Y.point}⟩
  let g : P ⟶ Q := ⟨TopCat.ofHom f.hom, by rintro _ rfl; exact f.point_eq⟩
  let j : Q.sub ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨X.point,rfl⟩)
  have hj : j ≫ g.restrict = 𝟙 _ := by
    ext y
    exact f.point_eq.trans (show y.val = Y.point from y.property).symm
  obtain ⟨b,hb⟩ := absRetract g.map X.point hf i
  refine descendRetract ((HomologicalComplex.eval _ _ i).mapShortComplex.map (sequenceMap sing g))
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P i)
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ Q i) ((sing.map j).f i) ?_ b hb
  change (sing.map j).f i ≫ (sing.map g.restrict).f i = _
  rw [← comp_f, ← Functor.map_comp, hj, CategoryTheory.Functor.map_id, id_f]
  rfl

lemma coneExact {X Y : BasedSpace.{u}} (f : BasedMap X Y) (A : Type v) [AddCommGroup A] :
    Both (coneSeq f) A := by
  apply bothOfSplit
  intro i
  have hi : Function.Injective (coneInclusion f) := by
    intro y z e
    have h := Cofiber.Kernel.same f (z := .inl y) (w := .inl z) e
    rw [Cofiber.Kernel.normLow f (.inl rfl), Cofiber.Kernel.normLow f (.inl rfl)] at h
    exact Sum.inl.inj h
  let hr := pushRetract (coneInclusion f) hi i
  let r := hr.choose
  exact ShortComplex.Splitting.ofExactOfRetraction _
    ((ShortComplex.cokernelSequence_exact _).map (HomologicalComplex.eval _ _ i)) r hr.choose_spec (by
      change Epi ((HomologicalComplex.eval _ _ i).map (cokernel.π (push (coneInclusion f))))
      infer_instance)


lemma push_const (X Y : BasedSpace.{u}) : push (.const X Y) = 0 := by
  let P : Pair := ⟨X.space,{X.point}⟩
  let Q : Pair := ⟨Y.space,{Y.point}⟩
  let j : P.space ⟶ Q.sub := TopCat.ofHom (ContinuousMap.const _ ⟨Y.point,rfl⟩)
  apply (cancel_epi (projection sing P)).mp
  unfold push
  rw [projection_map, comp_zero]
  change sing.map (j ≫ Q.inclusion) ≫ projection sing Q = _
  rw [sing.map_comp, Category.assoc]
  exact (congrArg (fun g => sing.map j ≫ g) (cokernel.condition (inclusion sing Q))).trans
    (comp_zero)

private lemma coneContract (X : BasedSpace.{u}) :
    let C := mappingCone (BasedMap.id X)
    (ContinuousMap.id C).HomotopicRel (ContinuousMap.const _ C.point) {C.point} := by
  let f := BasedMap.id X
  let C := mappingCone f
  let H := Cofiber.family f (coneCylinder f)
    (⟨fun p => coneCylinder f (max p.1 p.2.1,p.2.2),
      (coneCylinder f).continuous.comp
        ((continuous_fst.max (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))⟩ : C(I × I × X, C))
    (by intro s x; change coneCylinder f (max s 0,x) = coneCylinder f (s,x); rw [max_eq_left unitInterval.nonneg'])
    (by intro s x; change coneCylinder f (max s 1,x) = coneCylinder f (s,X.point)
        rw [max_eq_right unitInterval.le_one',coneCylinder_one,coneCylinder_point])
    (by intro s t; change coneCylinder f (max s t,X.point) = coneCylinder f (s,X.point)
        rw [coneCylinder_point,coneCylinder_point])
  refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · refine Cofiber.coneInd f (P := fun z => H (0,z) = z) (fun x => coneCylinder_zero f x) ?_
    intro t x
    change coneCylinder f (max 0 t,x) = _
    rw [max_eq_right unitInterval.nonneg']
  · refine Cofiber.coneInd f (P := fun z => H (1,z) = C.point) (fun x => coneCylinder_one f x) ?_
    intro t x
    change coneCylinder f (max 1 t,x) = _
    rw [max_eq_left unitInterval.le_one',coneCylinder_one]
  · rintro t _ (rfl : _ = C.point)
    exact coneCylinder_point f t

lemma contractibleGroups (X : BasedSpace.{u})
    (h : (ContinuousMap.id X).HomotopicRel (ContinuousMap.const _ X.point) {X.point})
    (A : Type v) [AddCommGroup A] (n : ℤ) :
    IsZero (((cov A).obj (red X)).homology n) ∧
    IsZero (((contra A).obj (op (red X))).homology n) := by
  let P : Pair := ⟨X.space,{X.point}⟩
  let c : P ⟶ P := ⟨TopCat.ofHom (ContinuousMap.const _ X.point),fun _ _ => rfl⟩
  obtain ⟨H⟩ := h
  have hh : P202Specs.PrismHomotopy.PairHomotopy (𝟙 P) c :=
    ⟨H.toHomotopy, by rintro t ⟨x,hx⟩; exact (H.eq_fst t hx).trans hx⟩
  have e := (homotopy A).2 hh n
  change homologyMap ((cov A).map ((relativeFunctor sing).map (𝟙 P))) n =
    homologyMap ((cov A).map (push (.const X X))) n ∧
    homologyMap ((contra A).map ((relativeFunctor sing).map (𝟙 P)).op) n =
    homologyMap ((contra A).map (push (.const X X)).op) n at e
  rw [IsZero.iff_id_eq_zero,IsZero.iff_id_eq_zero]
  simp only [CategoryTheory.Functor.map_id, push_const, op_id, op_zero,
    CategoryTheory.Functor.map_zero, homologyMap_id, homologyMap_zero] at e
  exact e

theorem suspensionIso : OrdinarySpec.suspensionIso.{u,v} := by
  intro X _ A _
  obtain ⟨⟨h,_⟩,⟨k,_⟩⟩ := coneExact (.id X) A
  refine ⟨h,k,fun n => ?_⟩
  have z := contractibleGroups _ (coneContract X) A
  exact ⟨(shortExact_of_degreewise_shortExact _ h).isIso_δ _ _ _ (z _).1 (z _).1,
    (shortExact_of_degreewise_shortExact _ k).isIso_δ _ _ _ (z _).2 (z _).2⟩

lemma push_comp {X Y Z : BasedSpace.{u}} (f : BasedMap X Y) (g : BasedMap Y Z) :
    push f ≫ push g = push (g.comp f) := by
  let F := relativeFunctor sing
  unfold push
  change F.map _ ≫ F.map _ = F.map _
  rw [← F.map_comp]
  rfl

variable {X Y : BasedSpace.{u}} (f : BasedMap X Y)

def coneProjection : (coneSeq f).X₃ ⟶ red (suspension X) :=
  cokernel.desc (push (coneInclusion f)) (push (Cofiber.boundary f)) (by
    rw [push_comp]
    exact push_const Y (suspension X))

lemma coneProjection_eq : (coneSeq f).g ≫ coneProjection f = push (Cofiber.boundary f) :=
  cokernel.π_desc _ _ _

lemma coneBoundary : CofiberSpec.Boundary f (Cofiber.boundary f) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩


open P202Specs.GoodPairQuotient

lemma goodQuotient (D : Data.{u}) (A : Type v) [AddCommGroup A] :
    isoOnGroups (relativeMap sing (quotientPairMap D.pair)) A := by
  let P := D.pair
  let Q := quotientPair P
  let g := quotientPairMap P
  have hn : QuasiIso (relativeMap (chainFunctor ℤ ℤ) g) := by
    rw [quasiIso_iff]
    intro n
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
      (P202.GoodPairQuotient.relative_quotient_isIso_conditional
        P202.Excision.isomorphism P202.Excision.naturality ℤ D n)
  have h := P202.CohomologyExcisionMV.relativeExtensionIso_natural ℤ g
  have hq : QuasiIso ((P202.CohomologyExcisionMV.relativeExtensionIso ℤ P).hom ≫
      relativeMap sing g) := by
    rw [h]
    infer_instance
  have h' : QuasiIso (relativeMap sing g) := (quasiIso_iff_comp_left _ _).mp hq
  have : ∀ n, Module.Free ℤ ((ordinary ℤ ℤ P).X n) :=
    P202.CohomologyExcisionMV.relative_ordinary_free ℤ _
  have : ∀ n, Module.Free ℤ ((ordinary ℤ ℤ Q).X n) :=
    P202.CohomologyExcisionMV.relative_ordinary_free ℤ _
  obtain ⟨e, he⟩ := P202.FreeChainDual.homotopy_equivalence
    (ordinary ℤ ℤ P) (ordinary ℤ ℤ Q)
    ⟨0, fun n hn => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P n hn).1⟩
    ⟨0, fun n hn => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ Q n hn).1⟩
    (relativeMap sing g)
  change isoOnGroups (relativeMap sing g) A
  rw [← he]
  exact isoOfEquiv e A


abbrev pt (Z : BasedSpace.{u}) : Pair := ⟨Z.space,{Z.point}⟩
abbrev imagePair : Pair := ⟨(mappingCone f).space,Set.range (coneInclusion f)⟩
def collapseMap : imagePair f ⟶ pt (suspension X) :=
  ⟨TopCat.ofHom (Cofiber.boundary f).hom, by rintro _ ⟨y,rfl⟩; exact (coneBoundary f).1 y⟩

private lemma collapseFactor :
    ∃ e : quotientPair (imagePair f) ≅ pt (suspension X),
      quotientPairMap (imagePair f) ≫ e.hom = collapseMap f := by
  let P := imagePair f
  let Q := quotientPair P
  let q := quotientProjection P
  let b := Cofiber.boundary f
  have eq : ∀ y, q (coneInclusion f y) = q (mappingCone f).point := fun y =>
    (P202.GoodPairQuotient.quotient_eq_iff P _ _).mpr
      (.inr ⟨⟨y,rfl⟩,⟨Y.point,rfl⟩⟩)
  let a : Q ⟶ pt (suspension X) := by
    have ht : ∀ x y, (collapseSetoid P).r x y → b x = b y := by
      rintro x y (rfl|⟨⟨u,rfl⟩,⟨v,rfl⟩⟩) <;> rfl
    refine ⟨TopCat.ofHom ⟨Quotient.lift b ht,(P202.GoodPairQuotient.quotientProjection_isQuotientMap P).continuous_iff.mpr b.hom.continuous⟩,?_⟩
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    rfl
  let B := based Q.space (q (mappingCone f).point)
  let r : BasedMap (suspension X) B :=
    suspDesc (q.hom.comp (coneCylinder f)) (by
      rintro ⟨t,x⟩ h
      change t = 0 ∨ t = 1 ∨ x = X.point at h
      change q (coneCylinder f (t,x)) = q (mappingCone f).point
      rcases h with rfl|rfl|rfl
      · rw [coneCylinder_zero,eq]
      · rw [coneCylinder_one]
      · rw [coneCylinder_point])
  let d : pt (suspension X) ⟶ Q :=
    ⟨TopCat.ofHom r.hom, by
      rintro _ (rfl : _ = (suspension X).point)
      exact ⟨_,⟨Y.point,rfl⟩,r.point_eq.symm⟩⟩
  refine ⟨⟨a,d,?_,?_⟩,PairMap.ext _ _ rfl⟩
  · apply PairMap.ext
    ext z
    obtain ⟨w,rfl⟩ := (P202.GoodPairQuotient.quotientProjection_isQuotientMap P).surjective z
    change r (b w) = q w
    exact Cofiber.coneInd f (P := fun w => r (b w) = q w)
      (fun y => r.point_eq.trans (eq y).symm) (fun _ _ => rfl) w
  · apply PairMap.ext
    ext z
    exact Cofiber.susInd X (P := fun w => a.map (r w) = w) (fun _ _ => rfl) z

lemma collapseIso (D : Data.{u}) (hD : D.pair = imagePair f)
    (A : Type v) [AddCommGroup A] :
    isoOnGroups (relativeMap sing (collapseMap f)) A := by
  have h := goodQuotient D A
  rw [hD] at h
  obtain ⟨e,he⟩ := collapseFactor f
  let F := relativeFunctor sing
  change isoOnGroups (F.map (collapseMap f)) A
  rw [← he,F.map_comp]
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · rw [CategoryTheory.Functor.map_comp]
    exact (quasiIso_iff_comp_right _ _).mpr h₁
  · rw [op_comp,CategoryTheory.Functor.map_comp]
    exact (quasiIso_iff_comp_left _ _).mpr h₂


open Topology

set_option maxHeartbeats 800000 in
lemma coneCokernel (hi : IsEmbedding (coneInclusion f)) :
    ∃ e : (coneSeq f).X₃ ≅ ordinary ℤ ℤ (imagePair f),
      e.hom ≫ relativeMap sing (collapseMap f) = coneProjection f := by
  let P := imagePair f
  let C := mappingCone f
  let i := TopCat.ofHom (coneInclusion f).hom
  let π := projection sing (pt C)
  let p := (coneSeq f).g
  let q := projection sing P
  have hp : push (coneInclusion f) ≫ p = 0 := (coneSeq f).zero
  have hπ : sing.map i ≫ π = projection sing (pt Y) ≫ push (coneInclusion f) :=
    (projection_map sing (P := pt Y) (Q := pt C) ⟨i,by rintro _ rfl; rfl⟩).symm
  let e : Y.space ≅ P.sub := TopCat.isoOfHomeo hi.toHomeomorph
  have he : e.hom ≫ P.inclusion = i := rfl
  have hq : sing.map i ≫ q = 0 := by
    rw [← he,sing.map_comp,Category.assoc]
    exact (congrArg (fun g => sing.map e.hom ≫ g)
      (cokernel.condition (inclusion sing P))).trans comp_zero
  have hπq : inclusion sing (pt C) ≫ q = 0 := by
    let b : (pt C).sub ⟶ Y.space := TopCat.ofHom (ContinuousMap.const _ Y.point)
    have hb : (pt C).inclusion = b ≫ i := by
      ext x
      exact x.property
    unfold P202Specs.RelativeSingularChains.inclusion
    rw [hb,sing.map_comp,Category.assoc,hq,comp_zero]
  let d := cokernel.desc _ q hπq
  have hd : π ≫ d = q := cokernel.π_desc _ _ _
  have hd' : push (coneInclusion f) ≫ d = 0 := by
    apply (cancel_epi (projection sing (pt Y))).mp
    rw [← Category.assoc, ← hπ, Category.assoc, hd, hq, comp_zero]
  let a := cokernel.desc _ d hd'
  have ha : p ≫ a = d := cokernel.π_desc _ _ _
  have hz : inclusion sing P ≫ π ≫ p = 0 := by
    apply (cancel_epi (sing.map e.hom)).mp
    unfold P202Specs.RelativeSingularChains.inclusion
    rw [← Category.assoc,← sing.map_comp,he,← Category.assoc,hπ,Category.assoc,hp,comp_zero,comp_zero]
  let b := cokernel.desc _ _ hz
  have hb : q ≫ b = π ≫ p := cokernel.π_desc _ _ _
  have ep : Epi p := inferInstanceAs (Epi (cokernel.π (push (coneInclusion f))))
  have eq : Epi q := inferInstanceAs (Epi (cokernel.π (inclusion sing P)))
  have eπ : Epi π := inferInstanceAs (Epi (cokernel.π (inclusion sing (pt C))))
  refine ⟨⟨a,b,?_,?_⟩,?_⟩
  · apply (cancel_epi p).mp
    apply (cancel_epi π).mp
    rw [← Category.assoc p,ha,← Category.assoc,hd,hb,Category.comp_id]
  · apply (cancel_epi q).mp
    rw [← Category.assoc,hb,Category.assoc,ha,hd,Category.comp_id]
  · apply (cancel_epi p).mp
    apply (cancel_epi π).mp
    change π ≫ p ≫ a ≫ _ = _
    rw [← Category.assoc p,ha,← Category.assoc,hd]
    change projection sing P ≫ relativeMap sing (collapseMap f) =
      projection sing (pt C) ≫ (coneSeq f).g ≫ coneProjection f
    rw [coneProjection_eq,projection_map]
    unfold push
    rw [projection_map]
    rfl


open Cofiber.Kernel Set

lemma coneInjective : Function.Injective (coneInclusion f) := by
  intro y z e
  have h := same f (z := .inl y) (w := .inl z) e
  rw [normLow f (.inl rfl), normLow f (.inl rfl)] at h
  exact Sum.inl.inj h

lemma coneClosed [T2Space X] : IsClosedEmbedding (coneInclusion f) := by
  refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨(coneInclusion f).hom.continuous,coneInjective f,?_⟩
  intro s hs
  let q := Quot.mk (coneRel f)
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  apply ((isQuotientMap_iff_isClosed.mp hq).2 _).mpr
  have e : q ⁻¹' (coneInclusion f '' s) =
      ((Set.ofPred fun z : Raw X Y => low z) ∩ (label f ⁻¹' s)) ∪
      ((Set.ofPred fun z : Raw X Y => height z = 1) ∩ (Set.ofPred fun _ => Y.point ∈ s)) := by
    ext z
    by_cases hl : low z
    · have hz : q z = coneInclusion f (label f z) := by
        rw [show q z = q (Cofiber.Kernel.norm f z) from (normQuot f z).symm,normLow f hl]
        rfl
      constructor
      · rintro ⟨y,hy,he⟩
        have h := coneInjective f (he.trans hz)
        exact .inl ⟨hl,show label f z ∈ s from h ▸ hy⟩
      · rintro (⟨_,hy⟩|⟨hh,hy⟩)
        · exact ⟨_,hy,hz.symm⟩
        · exact ⟨Y.point,hy,by
            rw [show q z = q (Cofiber.Kernel.norm f z) from (normQuot f z).symm,normHigh f hh]
            rfl⟩
    · constructor
      · rintro ⟨y,hy,he⟩
        have h := same f (z := .inl y) (w := z) he
        rw [normLow f (.inl rfl)] at h
        by_cases ht : height z = 1
        · rw [normHigh f ht] at h
          exact .inr ⟨ht, (show y = Y.point from Sum.inl.inj h) ▸ hy⟩
        simp only [Cofiber.Kernel.norm, ite_eq_right hl, ite_eq_right ht] at h
        exact (hl (h ▸ (show low (A := X) (X := Y) (.inl y) from .inl rfl))).elim
      · rintro (⟨h,_⟩|⟨hh,hy⟩)
        · exact (hl h).elim
        · exact ⟨Y.point,hy,by
            rw [show q z = q (Cofiber.Kernel.norm f z) from (normQuot f z).symm,normHigh f hh]
            rfl⟩
  rw [e]
  have lo : IsClosed (Set.ofPred fun z : Raw X Y => low z) :=
    (isClosed_eq height.continuous continuous_const).union
      (isClosed_eq coord.continuous continuous_const)
  exact (lo.inter (hs.preimage (label f).continuous)).union
    ((isClosed_eq height.continuous continuous_const).inter isClosed_const)

private lemma restrictQuotient {U V W : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] {q : V → W} (hq : IsQuotientMap q) {m : U → V}
    (hm : Continuous m) (ho : IsOpenMap m)
    (hs : ∀ z x, q z = q (m x) → z ∈ range m) :
    IsOpen (range (q ∘ m)) ∧ IsQuotientMap (rangeFactorization (q ∘ m)) := by
  let r := rangeFactorization (q ∘ m)
  have op : ∀ s : Set (range (q ∘ m)), IsOpen (r ⁻¹' s) → IsOpen (Subtype.val '' s) := by
    intro s h
    rw [← hq.isOpen_preimage]
    have e : q ⁻¹' (Subtype.val '' s) = m '' (r ⁻¹' s) := by
      ext z
      constructor
      · rintro ⟨⟨_,⟨x,rfl⟩⟩,hx,he⟩
        obtain ⟨y,rfl⟩ := hs z x he.symm
        exact ⟨y,show r y ∈ s from (show (r x) = r y from Subtype.ext he) ▸
          (show r x ∈ s from hx),rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨r x,hx,rfl⟩
    exact e.symm ▸ ho _ h
  constructor
  · simpa only [Set.image_univ,Subtype.range_val] using op univ isOpen_univ
  · refine ⟨.of_isOpen_preimage_iff_isOpen fun s => ⟨fun h => ?_,fun h => ?_⟩,
      rangeFactorization_surjective⟩
    · simpa using (op s h).preimage (continuous_subtype_val (p := (· ∈ range (q ∘ m))))
    · exact h.preimage ((hq.continuous.comp hm).subtype_mk _)


private lemma deformQuotient {P : Pair.{u}} (hne : P.subspace.Nonempty)
    (hc : IsClosed P.subspace) {V : Set P.space} (ho : IsOpen V) (hs : P.subspace ⊆ V)
    {U : Type u} [TopologicalSpace U] (q : U → V) (hq : IsQuotientMap q)
    (F : C(I × U,U)) (h₀ : ∀ x, F (0,x) = x)
    (h₁ : ∀ x, (q (F (1,x))).val ∈ P.subspace)
    (fix : ∀ t x, (q x).val ∈ P.subspace → F (t,x) = x)
    (inj : ∀ x y, q x = q y → (q x).val ∉ P.subspace → x = y) :
    ∃ D : Data.{u}, D.pair = P := by
  let H : I × V → V := fun p => q (F (p.1,Function.surjInv hq.surjective p.2))
  have eq (t : I) (x : U) : H (t,q x) = q (F (t,x)) := by
    let y := Function.surjInv hq.surjective (q x)
    have e : q y = q x := Function.surjInv_eq _ _
    change q (F (t,y)) = _
    by_cases h : (q y).val ∈ P.subspace
    · rw [fix t y h,fix t x (by rw [← e];exact h),e]
    rw [inj y x e h]
  have cont : Continuous H := by
    apply hq.continuous_lift_prod_right
    simp_rw [eq]
    exact hq.continuous.comp F.continuous
  refine ⟨⟨P,hne,hc,V,ho,hs,⟨H,cont⟩,?_,?_,?_⟩,rfl⟩
  · intro z
    obtain ⟨x,rfl⟩ := hq.surjective z
    exact (eq 0 x).trans (congrArg q (h₀ x))
  · intro z
    exact h₁ _
  · intro t z hz
    obtain ⟨x,rfl⟩ := hq.surjective z
    exact (eq t x).trans (congrArg q (fix t x hz))

open private cylinderGoodPair from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

lemma cylMem (z : I × X) : coneCylinder f z ∈ (imagePair f).subspace ↔
    z.1 = 0 ∨ z.1 = 1 ∨ z.2 = X.point := by
  rcases z with ⟨t,x⟩
  constructor
  · rintro ⟨y,h⟩
    have e := same f (z := .inl y) (w := .inr (t,x)) h
    rw [normLow f (.inl rfl)] at e
    unfold Cofiber.Kernel.norm at e
    split at e
    · rename_i h
      exact h.imp id Or.inr
    split at e
    · exact .inr (.inl (by assumption))
    contradiction
  · rintro (ht|ht|hx)
    · change t = 0 at ht
      subst t
      exact ⟨f x,(coneCylinder_zero f x).symm⟩
    · change t = 1 at ht
      subst t
      exact ⟨Y.point,(coneCylinder_one f x).symm⟩
    · change x = X.point at hx
      subst x
      exact ⟨Y.point,(coneCylinder_point f t).symm⟩


lemma rawUnique (z w : Raw X Y) (h : Quot.mk (coneRel f) z = Quot.mk _ w)
    (hz : Quot.mk (coneRel f) z ∉ (imagePair f).subspace) : z = w := by
  have normId (p : Raw X Y) (hp : Quot.mk (coneRel f) p ∉ (imagePair f).subspace) :
      Cofiber.Kernel.norm f p = p := by
    have e := normQuot f p
    unfold Cofiber.Kernel.norm at e ⊢
    split
    · rename_i a
      rw [ite_eq_left a] at e
      exact (hp ⟨_,e⟩).elim
    · rename_i a
      rw [ite_eq_right a] at e
      split
      · rename_i b
        rw [ite_eq_left b] at e
        exact (hp ⟨_,e⟩).elim
      · rfl
  exact (normId z hz).symm.trans ((same f h).trans (normId w (h ▸ hz)))

set_option maxHeartbeats 800000 in
lemma coneGood (C : Spaces.basedCells X) : ∃ D : Data.{u}, D.pair = imagePair f := by
  have : CWStructure X := C.val
  let D := cylinderGoodPair
    ⟨X,C.val,Cellular.point_mem_zero X C⟩
  let U := Y ⊕ D.neighborhood
  let m : U → Raw X Y := Sum.map id Subtype.val
  have hm : Continuous m := continuous_id.sumMap continuous_subtype_val
  have ho : IsOpenMap m := IsOpenMap.id.sumMap D.open_neighborhood.isOpenMap_subtype_val
  let q : Raw X Y → mappingCone f := Quot.mk (coneRel f)
  have sat (z : Raw X Y) (x : U) (h : q z = q (m x)) : z ∈ range m := by
    by_cases hz : q z ∈ (imagePair f).subspace
    · rcases z with y|p
      · exact ⟨.inl y,rfl⟩
      · exact ⟨.inr ⟨p,D.subset_neighborhood ((cylMem f p).mp hz)⟩,rfl⟩
    exact ⟨x,(rawUnique f _ _ h hz).symm⟩
  obtain ⟨hv,hr⟩ := restrictQuotient (show IsQuotientMap q from isQuotientMap_quot_mk) hm ho sat
  let r := rangeFactorization (q ∘ m)
  let F : C(I × U,U) :=
    ⟨fun p => Sum.elim Sum.inl (fun x => Sum.inr (D.deformation (p.1,x))) p.2,
      ((continuous_sumElim.mpr ⟨continuous_inl.comp continuous_snd,
        continuous_inr.comp D.deformation.continuous⟩).comp
          Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t, x|x⟩ <;> rfl)⟩
  refine deformQuotient (P := imagePair f) ⟨_,Y.point,rfl⟩ (coneClosed f).isClosed_range
    hv ?_ r hr F ?_ ?_ ?_ ?_
  · rintro _ ⟨y,rfl⟩
    exact ⟨.inl y,rfl⟩
  · rintro (y|p)
    · rfl
    · exact congrArg Sum.inr (D.at_zero p)
  · rintro (y|p)
    · exact ⟨y,rfl⟩
    · exact (cylMem f _).mpr (D.at_one p)
  · rintro t (y|p) hp
    · rfl
    · exact congrArg Sum.inr (D.fixes t p ((cylMem f _).mp hp))
  · intro x y h hx
    have hinj : Function.Injective m :=
      Function.Injective.sumMap Function.injective_id Subtype.val_injective
    exact hinj (rawUnique f _ _ (congrArg Subtype.val h) hx)

theorem cones : OrdinarySpec.cones.{u,v} := by
  intro X Y f hX _
  obtain ⟨C⟩ := hX
  have : CWStructure X := C.val
  obtain ⟨D,hD⟩ := coneGood f C
  obtain ⟨e,he⟩ := coneCokernel f (coneClosed f).isEmbedding
  refine ⟨Cofiber.boundary f,coneProjection f,coneBoundary f,coneProjection_eq f,?_⟩
  intro A _
  refine ⟨coneExact f A,?_⟩
  rw [← he]
  obtain ⟨h,k⟩ := collapseIso f D hD A
  constructor
  · rw [CategoryTheory.Functor.map_comp]
    exact (quasiIso_iff_comp_left _ _).mpr h
  · rw [op_comp,CategoryTheory.Functor.map_comp]
    exact (quasiIso_iff_comp_right _ _).mpr k


section Additive
open P202.OrdinaryHomologyAxioms
open scoped TensorProduct
variable {J : Type u}
set_option backward.defeqAttrib.useBackward true

private def tensorSum {R : Type*} [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    (V : J → ModuleCat.{u} R) (B : ModuleCat.{u} R) (i : ∀ j, V j ⟶ B)
    (h : IsColimit (Cofan.mk B i)) :
    IsColimit (Cofan.mk ((tensorFunctor R A).obj B)
      (fun j => (tensorFunctor R A).map (i j))) := by
  classical
  let F := tensorFunctor R A
  let e := h.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit V)
  let W := fun j => F.obj (V j)
  let d : F.obj (ModuleCat.coproductCocone V).pt ≅ (ModuleCat.coproductCocone W).pt :=
    (TensorProduct.directSumLeft R R (fun j => V j) A).toModuleIso
  refine IsColimit.ofIsoColimit (ModuleCat.coproductCoconeIsColimit W)
    (Cofan.ext (F.mapIso e ≪≫ d).symm ?_)
  intro j
  apply (Iso.comp_inv_eq _).mpr
  have hj : i j ≫ e.hom = ModuleCat.ofHom (DirectSum.lof R J (fun j => V j) j) :=
    h.comp_coconePointUniqueUpToIso_hom (ModuleCat.coproductCoconeIsColimit V) ⟨j⟩
  change _ = F.map (i j) ≫ F.map e.hom ≫ d.hom
  rw [← Category.assoc,← F.map_comp,hj]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  ext x a
  exact (TensorProduct.directSumLeft_tmul_lof R R (M₁ := fun j => V j) j x a).symm

abbrev homF (A : Type v) [AddCommGroup A] (n : ℤ) :=
  cov.{u,v} A ⋙ HomologicalComplex.homologyFunctor _ _ n

abbrev coF (A : Type v) [AddCommGroup A] (n : ℤ) :=
  (contra.{u,v} A ⋙ HomologicalComplex.homologyFunctor _ _ n).rightOp

def unionHomology (Z : J → TopCat.{u}) (A : Type v) [AddCommGroup A] (n : ℤ) :
    IsColimit (Cofan.mk ((homF A n).obj (sing.obj (TopCat.of (Σ j, Z j))))
      (fun j => (homF A n).map (sing.map (TopCat.sigmaι Z j)))) := by
  letI : HasCoproducts.{u} (ModuleCat.{max u v} ℤ) := hasCoproducts_shrink
  letI : HasExactColimitsOfShape (Discrete J) (ModuleCat.{max u v} ℤ) :=
    moduleExactCoproducts.{0,u,v} («I» := J) (R := ℤ)
  let c := Cofan.mk ((cov A).obj (sing.obj (TopCat.of (Σ j, Z j))))
    (fun j => (cov A).map (sing.map (TopCat.sigmaι Z j)))
  have hc : IsColimit c := by
    apply isColimitOfEval
    intro k
    refine (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval _ _ k) _ _).symm ?_
    exact tensorSum A (fun j => (sing.obj (Z j)).X k) _ (fun j => (sing.map (TopCat.sigmaι Z j)).f k) (isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval _ _ k) _ _ (ordinaryChainIsColimit Z ℤ ℤ))
  exact (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.homologyFunctor _ _ n) _ (fun j => (cov A).map (sing.map (TopCat.sigmaι Z j)))) (complexHomologyIsColimit _ _ hc n)


def unionCohomology (Z : J → TopCat.{u}) (A : Type v) [AddCommGroup A] (n : ℤ) :
    IsColimit (Cofan.mk ((coF A n).obj (sing.obj (TopCat.of (Σ j, Z j))))
      (fun j => (coF A n).map (sing.map (TopCat.sigmaι Z j)))) := by
  let G := sing.op ⋙ contra A ⋙ HomologicalComplex.homologyFunctor _ _ n
  let W := fun j => G.obj (op (Z j))
  let B := G.obj (op (TopCat.of (Σ j, Z j)))
  let p : ∀ j, B ⟶ W j := fun j => G.map (TopCat.sigmaι Z j).op
  let g : B ⟶ (ModuleCat.productCone W).pt := (ModuleCat.productConeIsLimit W).lift (Fan.mk B p)
  have hg : IsIso g := (ConcreteCategory.isIso_iff_bijective g).mpr
    (JointTopology.Singular.cohomologyProduct ℤ A J Z n)
  have h : IsLimit (Fan.mk B p) :=
    IsLimit.ofIsoLimit (ModuleCat.productConeIsLimit W)
      (Fan.ext (c₁ := Fan.mk B p) (c₂ := ModuleCat.productCone W) (asIso g) (fun j => ((ModuleCat.productConeIsLimit W).fac (Fan.mk B p) ⟨j⟩).symm)).symm
  exact Fan.IsLimit.op h

private def unopProduct {C : Type*} [Category* C] {B : C} {W : J → C}
    (p : ∀ j, B ⟶ W j) (h : IsColimit (Cofan.mk (op B) (fun j => (p j).op))) :
    IsLimit (Fan.mk B p) := by
  refine Fan.IsLimit.mk _ (fun s => (Cofan.IsColimit.desc h
    (fun j => (s.proj j).op)).unop) ?_ ?_
  · intro s j
    exact congrArg Quiver.Hom.unop (Cofan.IsColimit.fac h (fun j => (s.proj j).op) j)
  · intro s m hm
    apply Quiver.Hom.op_inj
    apply Cofan.IsColimit.hom_ext h
    intro j
    exact (congrArg Quiver.Hom.op (hm j)).trans
      (Cofan.IsColimit.fac h (fun j => (s.proj j).op) j).symm


private def retractColimit {C : Type*} [Category* C] {B D : C} {V W : J → C}
    (i : ∀ j, V j ⟶ B) (k : ∀ j, W j ⟶ D) (h : IsColimit (Cofan.mk B i))
    (p : B ⟶ D) (r : D ⟶ B) (e : r ≫ p = 𝟙 D)
    (a : ∀ j, V j ⟶ W j) (b : ∀ j, W j ⟶ V j)
    (ha : ∀ j, b j ≫ a j = 𝟙 _) (hp : ∀ j, i j ≫ p = a j ≫ k j)
    (hr : ∀ j, k j ≫ r = b j ≫ i j) : IsColimit (Cofan.mk D k) := by
  refine Cofan.IsColimit.mk _ (fun s => r ≫ Cofan.IsColimit.desc h
    (fun j => a j ≫ s.inj j)) ?_ ?_
  · intro s j
    change k j ≫ r ≫ _ = _
    rw [← Category.assoc, hr, Category.assoc]
    have hh : i j ≫ Cofan.IsColimit.desc h (fun l => a l ≫ s.inj l) = a j ≫ s.inj j :=
      Cofan.IsColimit.fac h (fun l => a l ≫ s.inj l) j
    rw [hh]
    rw [← Category.assoc,ha,Category.id_comp]
  · intro s m hm
    have he : p ≫ m = Cofan.IsColimit.desc h (fun j => a j ≫ s.inj j) := by
      apply Cofan.IsColimit.hom_ext h
      intro j
      rw [Cofan.IsColimit.fac]
      change i j ≫ p ≫ m = _
      rw [← Category.assoc,hp,Category.assoc]
      exact congrArg (fun u => a j ≫ u) (hm j)
    rw [← he,← Category.assoc,e]
    exact (Category.id_comp m).symm

private lemma sectionOfRetract (P : Pair.{u}) (s : P.space ⟶ P.sub)
    (h : P.inclusion ≫ s = 𝟙 _) :
    ∃ r : ordinary ℤ ℤ P ⟶ sing.obj P.space,
      r ≫ projection sing P = 𝟙 _ ∧
      projection sing P ≫ r = 𝟙 _ - sing.map (s ≫ P.inclusion) := by
  have hz : inclusion sing P ≫ (𝟙 _ - sing.map (s ≫ P.inclusion)) = 0 := by
    unfold P202Specs.RelativeSingularChains.inclusion
    rw [Preadditive.comp_sub,Category.comp_id,← sing.map_comp,← Category.assoc,h,
      Category.id_comp,sub_self]
  let r := cokernel.desc _ _ hz
  have hr : projection sing P ≫ r = 𝟙 _ - sing.map (s ≫ P.inclusion) :=
    cokernel.π_desc _ _ _
  refine ⟨r, (cancel_epi (projection sing P)).mp ?_,hr⟩
  rw [← Category.assoc,hr,Preadditive.sub_comp,Category.id_comp,Category.comp_id,
    sing.map_comp, Category.assoc]
  have he : sing.map P.inclusion ≫ projection sing P = 0 := cokernel.condition _
  rw [he,comp_zero,sub_zero]

variable (Z : J → BasedSpace.{u})
abbrev unionPair : Pair.{u} := ⟨TopCat.of (Σ j, Z j),{x | x.2 = (Z x.1).point}⟩
abbrev summand (j : J) : pt (Z j) ⟶ unionPair Z :=
  ⟨TopCat.sigmaι (fun j => (Z j).space) j,fun _ h => h⟩

private lemma reducedColimit {C : Type*} [Category* C] (K : Ch.{u} ⥤ C)
    (h : IsColimit (Cofan.mk (K.obj (sing.obj (unionPair Z).space))
      (fun j => K.map (sing.map (summand Z j).map)))) :
    Nonempty (IsColimit (Cofan.mk (K.obj (ordinary ℤ ℤ (unionPair Z)))
      (fun j => K.map (relativeMap sing (summand Z j))))) := by
  let P := unionPair Z
  let s : P.space ⟶ P.sub := TopCat.ofHom
    ⟨fun x => ⟨⟨x.1,(Z x.1).point⟩,rfl⟩, continuous_sigma_iff.mpr (fun j => continuous_const (y := (⟨⟨j,(Z j).point⟩,rfl⟩ : P.sub)))⟩
  let t (j : J) : (pt (Z j)).space ⟶ (pt (Z j)).sub :=
    TopCat.ofHom (ContinuousMap.const _ ⟨(Z j).point,rfl⟩)
  obtain ⟨r,er,hr⟩ := sectionOfRetract P s (by
    apply TopCat.hom_ext; apply ContinuousMap.ext; intro x; apply Subtype.ext
    exact congrArg (fun z : Z x.val.1 => (⟨x.val.1,z⟩ : Σ i, Z i)) (show x.val.2 = (Z x.val.1).point from x.property).symm)
  choose b eb hb using fun j => sectionOfRetract (pt (Z j)) (t j) (by
    ext x
    exact (show x.val = (Z j).point from x.property).symm)
  refine ⟨retractColimit _ _ h (K.map (projection sing P)) (K.map r)
    (by rw [← K.map_comp,er,K.map_id])
    (fun j => K.map (projection sing (pt (Z j)))) (fun j => K.map (b j))
    (fun j => by rw [← K.map_comp,eb,K.map_id]) ?_ ?_⟩
  · intro j
    rw [← K.map_comp,← K.map_comp,projection_map]
  · intro j
    rw [← K.map_comp,← K.map_comp]
    apply K.congr_map
    apply (cancel_epi (projection sing (pt (Z j)))).mp
    rw [← Category.assoc, projection_map, Category.assoc,hr,← Category.assoc,hb,
      Preadditive.comp_sub,Preadditive.sub_comp,Category.comp_id,Category.id_comp,
      ← sing.map_comp,← sing.map_comp]
    rfl


private lemma unionGood (j₀ : J) (h : ∀ j, Nonempty (Spaces.basedCells (Z j))) :
    ∃ D : Data.{u}, D.pair = unionPair Z := by
  have good (j : J) : P202Specs.WedgeHomology.Good ⟨(Z j).space,(Z j).point⟩ := by
    obtain ⟨c⟩ := h j
    exact @P202.WedgeHomology.good_of_vertex ⟨(Z j).space,(Z j).point⟩ c.val c.property
  choose U ho hu using fun j => (good j).2
  choose H h₀ h₁ hf using fun j => (hu j).2
  let V := Σ j, U j
  let m : V → (unionPair Z).space := fun x => ⟨x.1,x.2.val⟩
  have hm : Continuous m := continuous_sigma fun j =>
    continuous_sigmaMk.comp continuous_subtype_val
  have hmo : IsOpenMap m := isOpenMap_sigma.mpr fun j =>
    isOpenMap_sigmaMk.comp (ho j).isOpenMap_subtype_val
  have hmi : Function.Injective m := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain rfl : i = j := congrArg Sigma.fst e
    have hi : Function.Injective (@Sigma.mk J (fun j => ↥(Z j)) i) := sigma_mk_injective
    exact congrArg (fun z : U i => (⟨i,z⟩ : V)) (Subtype.ext (hi e))
  let r := rangeFactorization m
  have hr : IsQuotientMap r := (IsOpenEmbedding.of_continuous_injective_isOpenMap
    hm hmi hmo).isEmbedding.toHomeomorph.isQuotientMap
  let G : C((Σ j, U j × I),V) := ⟨fun p => ⟨p.1,H p.1 p.2⟩,continuous_sigma fun j =>
    continuous_sigmaMk.comp (H j).continuous⟩
  let F : C(I × V,V) :=
    ⟨fun p => ⟨p.2.1,H p.2.1 (p.2.2,p.1)⟩,
      G.continuous.comp
        (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)⟩
  refine deformQuotient (P := unionPair Z) ⟨⟨j₀,(Z j₀).point⟩,rfl⟩
    (isClosed_sigma_iff.mpr fun j => (good j).1) hmo.isOpen_range ?_
    r hr F ?_ ?_ ?_ ?_
  · rintro ⟨j,x⟩ hx
    exact ⟨⟨j,x,(hu j).1 hx⟩,rfl⟩
  · rintro ⟨j,x⟩
    exact congrArg (fun z : U j => (⟨j,z⟩ : V)) (h₀ j x)
  · rintro ⟨j,x⟩
    exact h₁ j x
  · rintro t ⟨j,x⟩ hx
    exact congrArg (fun z : U j => (⟨j,z⟩ : V)) (hf j x t hx)
  · exact fun _ _ e _ => hmi (congrArg Subtype.val e)

private def wedgeCollapse : unionPair Z ⟶ pt (wedgeSpace Z) :=
  ⟨TopCat.ofHom ⟨fun p => wedgeInclusion Z p.1 p.2,continuous_sigma fun j =>
    (wedgeInclusion Z j).hom.continuous⟩,by
      rintro ⟨j,x⟩ (hx : x = (Z j).point)
      subst x
      exact (wedgeInclusion Z j).point_eq⟩

private lemma wedgeFactor (j₀ : J) :
    ∃ e : quotientPair (unionPair Z) ≅ pt (wedgeSpace Z),
      quotientPairMap (unionPair Z) ≫ e.hom = wedgeCollapse Z := by
  let P := unionPair Z
  let Q := quotientPair P
  let q := quotientProjection P
  let y : P.space := ⟨j₀,(Z j₀).point⟩
  let b := wedgeCollapse Z
  have eq (j : J) : q ⟨j,(Z j).point⟩ = q y :=
    (P202.GoodPairQuotient.quotient_eq_iff P _ _).mpr (.inr ⟨rfl,rfl⟩)
  let a : Q ⟶ pt (wedgeSpace Z) := by
    have ht : ∀ x y, (collapseSetoid P).r x y → b.map x = b.map y := by
      rintro x y (rfl|⟨hx,hy⟩)
      · rfl
      exact (show b.map x = (wedgeSpace Z).point from b.mapsTo hx).trans
        (show b.map y = (wedgeSpace Z).point from b.mapsTo hy).symm
    refine ⟨TopCat.ofHom ⟨Quotient.lift b.map ht,
      (P202.GoodPairQuotient.quotientProjection_isQuotientMap P).continuous_iff.mpr
        b.map.hom.continuous⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact b.mapsTo hx
  let g : C(PUnit.{u+1} ⊕ (Σ j, Z j),Q.space) :=
    ⟨Sum.elim (fun _ => q y) q,continuous_sumElim.mpr ⟨continuous_const,q.hom.continuous⟩⟩
  let d : pt (wedgeSpace Z) ⟶ Q :=
    ⟨TopCat.ofHom ⟨Quot.lift g (by rintro _ _ ⟨j,rfl,rfl⟩;exact eq j),
      continuous_quot_lift _ g.continuous⟩, by
        rintro _ (rfl : _ = (wedgeSpace Z).point)
        exact ⟨y,rfl,rfl⟩⟩
  refine ⟨⟨a,d,?_,?_⟩,PairMap.ext _ _ rfl⟩
  · apply PairMap.ext
    ext z
    obtain ⟨w,rfl⟩ := (P202.GoodPairQuotient.quotientProjection_isQuotientMap P).surjective z
    rfl
  · apply PairMap.ext
    ext z
    induction z using Quot.ind with
    | _ w =>
      rcases w with _|⟨j,x⟩
      · exact (wedgeInclusion Z j₀).point_eq
      · rfl


private lemma wedgeIso (j₀ : J) (h : ∀ j, Nonempty (Spaces.basedCells (Z j)))
    (A : Type v) [AddCommGroup A] : isoOnGroups (relativeMap sing (wedgeCollapse Z)) A := by
  obtain ⟨D,hD⟩ := unionGood Z j₀ h
  have hg := goodQuotient D A
  rw [hD] at hg
  obtain ⟨e,he⟩ := wedgeFactor Z j₀
  let F := relativeFunctor sing
  change isoOnGroups (F.map (wedgeCollapse Z)) A
  rw [← he,F.map_comp]
  constructor
  · rw [CategoryTheory.Functor.map_comp]
    exact (quasiIso_iff_comp_right _ _).mpr hg.1
  · rw [op_comp,CategoryTheory.Functor.map_comp]
    exact (quasiIso_iff_comp_left _ _).mpr hg.2

private lemma wedgeColimit {C : Type*} [Category* C] (K : Ch.{u} ⥤ C)
    (h : IsColimit (Cofan.mk (K.obj (sing.obj (unionPair Z).space))
      (fun j => K.map (sing.map (summand Z j).map))))
    (he : IsIso (K.map (relativeMap sing (wedgeCollapse Z)))) :
    Nonempty (IsColimit (Cofan.mk (K.obj (red (wedgeSpace Z)))
      (fun j => K.map (push (wedgeInclusion Z j))))) := by
  obtain ⟨hc⟩ := reducedColimit Z K h
  refine ⟨IsColimit.ofIsoColimit hc (Cofan.ext (asIso (K.map (relativeMap sing (wedgeCollapse Z)))) ?_)⟩
  intro j
  let F := relativeFunctor sing
  change K.map (F.map (summand Z j)) ≫ K.map (F.map (wedgeCollapse Z)) = _
  rw [← K.map_comp,← F.map_comp]
  rfl

theorem wedges : OrdinarySpec.wedges.{u,v} := by
  intro J Z h A _ n
  cases isEmpty_or_nonempty J with
  | inl hj =>
    have ht : (ContinuousMap.id (wedgeSpace Z)).HomotopicRel
        (ContinuousMap.const _ (wedgeSpace Z).point) {(wedgeSpace Z).point} := by
      have e : ContinuousMap.id (wedgeSpace Z) = ContinuousMap.const _ (wedgeSpace Z).point := by
        ext x
        induction x using Quot.ind with
        | _ w =>
          rcases w with _|⟨j,_⟩
          · rfl
          · exact (hj.false j).elim
      rw [e]
      exact ContinuousMap.HomotopicRel.refl _
    obtain ⟨p,q⟩ := contractibleGroups _ ht A n
    constructor
    · refine isIso_of_source_target_iso_zero _ (IsZero.isoZero ?_) p.isoZero
      rw [IsZero.iff_id_eq_zero]
      apply Sigma.hom_ext; intro j; exact (hj.false j).elim
    · refine isIso_of_source_target_iso_zero _ q.isoZero (IsZero.isoZero ?_)
      rw [IsZero.iff_id_eq_zero]
      apply Pi.hom_ext; intro j; exact (hj.false j).elim
  | inr hn =>
    obtain ⟨j⟩ := hn
    obtain ⟨p,q⟩ := wedgeIso Z j h A
    let T := fun j => (Z j).space
    constructor
    · let d := fun j => homologyMap ((cov A).map (push (wedgeInclusion Z j))) n
      refine (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk _ d)).mp ?_
      exact wedgeColimit Z (homF A n) (unionHomology T A n)
        (show IsIso (homologyMap ((cov A).map (relativeMap sing (wedgeCollapse Z))) n)
          from inferInstance)
    · have hu : IsIso (homologyMap ((contra A).map (relativeMap sing (wedgeCollapse Z)).op) n) :=
        inferInstance
      obtain ⟨hc⟩ := wedgeColimit Z (coF A n) (unionCohomology T A n)
        (show IsIso (homologyMap ((contra A).map (relativeMap sing (wedgeCollapse Z)).op) n).op
          from inferInstance)
      let d := fun j => homologyMap ((contra A).map (push (wedgeInclusion Z j)).op) n
      exact (Fan.nonempty_isLimit_iff_isIso_piLift (Fan.mk _ d)).mp ⟨unopProduct d hc⟩

end Additive

def GradedSplit (S : ShortComplex Ch.{u}) := ∀ n, (S.map (HomologicalComplex.eval _ _ n)).Splitting

lemma compareOfSplit {S T : ShortComplex Ch.{u}} (φ : S ⟶ T)
    (s : GradedSplit S) (t : GradedSplit T)
    (A : Type v) [AddCommGroup A] (h₁ : isoOnGroups φ.τ₁ A) (h₂ : isoOnGroups φ.τ₂ A) :
    Compare φ A := by
  refine ⟨bothOfSplit S s A,bothOfSplit T t A,h₁,h₂,?_,?_⟩
  · exact HomologySequence.quasiIso_τ₃ ((cov A).mapShortComplex.map φ)
      (shortExact_of_degreewise_shortExact _ (bothOfSplit S s A).1.choose)
      (shortExact_of_degreewise_shortExact _ (bothOfSplit T t A).1.choose) h₁.1 h₂.1
  · let D := opFunctor (ModuleCat.{max u v} ℤ) (ComplexShape.up ℤ)
    have hex (U : ShortComplex Ch.{u}) (a : GradedSplit U) :
        (((U.op.map (contra A)).op).map D).ShortExact := by
      apply shortExact_of_degreewise_shortExact
      intro n
      exact ((a n).op.map (dualFunctor ℤ A)).op.shortExact
    let ψ := (contra A).mapShortComplex.map (ShortComplex.opMap φ)
    apply (quasiIso_opFunctor_map_iff _).mp
    exact HomologySequence.quasiIso_τ₃ (D.mapShortComplex.map (ShortComplex.opMap ψ))
      (hex S s) (hex T t) ((quasiIso_opFunctor_map_iff _).mpr h₁.2)
      ((quasiIso_opFunctor_map_iff _).mpr h₂.2)

section Simplicial
local instance moduleSums : HasCoproducts.{u} (ModuleCat.{u} ℤ) := by infer_instance
open KTheoryFoundations.TopologyModelSpec (normalizedIntegralChains)

abbrev coeff := coefficientModule.{0,0,u} ℤ ℤ
abbrev N := SSet.normalizedChainComplexFunctorObj coeff.{u}
abbrev U := (SSet.chainComplexFunctor _).obj coeff.{u}
abbrev L := (SimplicialObject.whiskering _ _).obj (finsuppFunctor.{0,0,u} ℤ ℤ)
abbrev R := L.{u} ⋙ AlgebraicTopology.alternatingFaceMapComplex _

def rawIso : U.{u} ≅ R :=
  CategoryTheory.Functor.isoWhiskerRight ((SimplicialObject.whiskering _ _).mapIso
    (P202.SingularDegreeZero.coproductFinsuppNatIso.{0,0,u} ℤ ℤ)) _

def fromN : N.{u} ⟶ U where
  app X := X.fromNormalizedChainComplex coeff
  naturality := by
    intro X Y g
    change SSet.normalizedChainComplexMap g coeff.{u} ≫ Y.fromNormalizedChainComplex coeff.{u} =
      X.fromNormalizedChainComplex coeff.{u} ≫ SSet.chainComplexMap g coeff.{u}
    rw [SSet.normalizedChainComplexMap,Category.assoc,Category.assoc,
      SSet.toNormalizedChainComplex_fromNormalizedChainComplex,SSet.chainComplexMap_PInfty,
      ← Category.assoc,← SSet.toNormalizedChainComplex_fromNormalizedChainComplex,
      ← Category.assoc,SSet.fromNormalizedChainComplex_toNormalizedChainComplex,Category.id_comp]

def includeN : N.{u} ⟶ R := fromN ≫ rawIso.hom
def projectN : R.{u} ⟶ N := rawIso.inv ≫ SSet.toNormalizedChainComplexNatTrans coeff.{u}

lemma splitN (B : SSet.{u}) : includeN.app B ≫ projectN.app B = 𝟙 _ := by
  simp only [includeN,projectN,NatTrans.comp_app,Category.assoc,Iso.hom_inv_id_app_assoc]
  exact B.fromNormalizedChainComplex_toNormalizedChainComplex coeff.{u}

def compareNat : N.{u} ⟶ SSet.toTop ⋙ chainFunctor ℤ ℤ where
  app B := includeN.app B ≫ R.map (sSetTopAdj.unit.app B)
  naturality := by
    intro B X g
    have h : g ≫ sSetTopAdj.unit.app X = sSetTopAdj.unit.app B ≫ TopCat.toSSet.map (SSet.toTop.map g) := sSetTopAdj.unit.naturality g
    rw [← Category.assoc,includeN.naturality,Category.assoc,← R.map_comp,
      h,R.map_comp,← Category.assoc]
    rfl

lemma compareQuasi (B : SSet.{u}) : QuasiIso (compareNat.app B) := by
  let i : normalizedIntegralChains.{u} ⟶ R :=
    CategoryTheory.Functor.whiskerLeft L (AlgebraicTopology.inclusionOfMooreComplex _)
  have hi (X : SSet.{u}) : QuasiIso (i.app X) :=
    AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex.quasiIso_hom
  have := KTheoryFoundations.SimplicialHomology.quasiIso_unit_integral B
  have hg : QuasiIso (R.map (sSetTopAdj.unit.app B)) := by
    apply (quasiIso_iff_comp_left (i.app B) _).mp
    rw [← i.naturality]
    infer_instance
  have hx : QuasiIso (fromN.app B) :=
    (B.homotopyEquivNormalizedChainComplex coeff.{u}).quasiIso_inv
  change QuasiIso ((fromN.app B ≫ rawIso.hom.app B) ≫ R.map (sSetTopAdj.unit.app B))
  infer_instance


lemma rawProjective (B : SSet.{u}) (n : ℕ) : Projective ((R.obj B).X n) := by
  change Projective (ModuleCat.of ℤ (B _⦋n⦌ →₀ ℤ))
  exact ModuleCat.projective_of_free Finsupp.basisSingleOne

lemma normProjective (B : SSet.{u}) (n : ℕ) : Projective ((N.obj B).X n) := by
  have := rawProjective B n
  have h : Retract ((N.obj B).X n) ((R.obj B).X n) :=
    ⟨(includeN.app B).f n,(projectN.app B).f n,by rw [← comp_f,splitN,id_f]⟩
  exact h.projective

def realizationMap : normChains.{u} ⟶ realizeChains :=
  CategoryTheory.Functor.whiskerRight compareNat ((degreeEmbedding 0).extendFunctor _)

lemma realizationIso (B : SSet.{u}) (A : Type v) [AddCommGroup A] :
    isoOnGroups (realizationMap.app B) A := by
  have := normProjective B
  have h (n : ℕ) : Projective (((SSet.toTop ⋙ chainFunctor ℤ ℤ).obj B).X n) :=
    rawProjective _ n
  have he := (ChainComplex.quasiIso_iff_of_projective (compareNat.app B)).mp (compareQuasi B)
  obtain ⟨e,heq⟩ := (homotopyEquivalences_extendMap_iff _ (degreeEmbedding 0)).mpr he
  change isoOnGroups (extendMap (compareNat.app B) (degreeEmbedding 0)) A
  rw [← heq]
  exact isoOfEquiv e A

lemma rawSplit {B X : SSet.{u}} (i : B ⟶ X) [Mono i] (n : ℕ) :
    ∃ r, (R.map i).f n ≫ r = 𝟙 _ := by
  have hi := (CategoryTheory.mono_iff_injective _).mp
    ((NatTrans.mono_iff_mono_app i).mp ‹Mono i› (op ⦋n⦌))
  refine ⟨ModuleCat.ofHom (Finsupp.lcomapDomain (R := ℤ) (M := ℤ) _ hi),?_⟩
  exact ModuleCat.hom_ext (LinearMap.ext (Finsupp.leftInverse_lcomapDomain_mapDomain (R := ℤ) _ hi))

lemma normSplit {B X : SSet.{u}} (i : B ⟶ X) [Mono i] (n : ℕ) :
    ∃ r, (N.map i).f n ≫ r = 𝟙 _ := by
  obtain ⟨r,hr⟩ := rawSplit i n
  refine ⟨(includeN.app X).f n ≫ r ≫ (projectN.app B).f n,?_⟩
  rw [← Category.assoc,← comp_f,includeN.naturality,comp_f,Category.assoc,
    ← Category.assoc ((R.map i).f n),hr,Category.id_comp,← comp_f,splitN,id_f]

def extendSplit {B X : ChainComplex (ModuleCat.{u} ℤ) ℕ} (i : B ⟶ X)
    (h : ∀ n, ∃ r, i.f n ≫ r = 𝟙 _) :
    GradedSplit (ShortComplex.cokernelSequence (extendMap i (degreeEmbedding 0))) := by
  intro k
  let g := extendMap i (degreeEmbedding 0)
  have hk : ∃ r, g.f k ≫ r = 𝟙 _ := by
    by_cases hk : 0 ≤ k
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hk
      obtain ⟨r,hr⟩ := h n
      have hn : (degreeEmbedding 0).f n = (n : ℤ) := by change (0 : ℤ) + n = n; omega
      refine ⟨(X.extendXIso _ hn).hom ≫ r ≫ (B.extendXIso _ hn).inv,?_⟩
      unfold g
      rw [extendMap_f _ _ hn]
      simp [reassoc_of% hr]
    · exact ⟨0,(isZero_extend_X B (degreeEmbedding 0) k
        (by intro n; change (0 : ℤ) + n ≠ k; omega)).eq_of_src _ _⟩
  exact ShortComplex.Splitting.ofExactOfRetraction _
    ((ShortComplex.cokernelSequence_exact g).map (HomologicalComplex.eval _ _ k))
    hk.choose hk.choose_spec (by
      change Epi ((HomologicalComplex.eval _ _ k).map (cokernel.π g))
      infer_instance)

open private isClosedEmbedding_realizationMap from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.SimplicialHomology

theorem simplicial : OrdinarySpec.simplicial.{u,v} := by
  refine ⟨realizationMap,?_⟩
  intro B X i hi
  let e := realizationMap.{u}
  let g := TopCat.toSSet.map (SSet.toTop.map i)
  have h : Mono (SSet.toTop.map i) :=
    (TopCat.mono_iff_injective _).mpr (isClosedEmbedding_realizationMap i).injective
  have hg : Mono g := inferInstanceAs (Mono (TopCat.toSSet.map (SSet.toTop.map i)))
  let d := cokernel.map _ _ (e.app B) (e.app X) (e.naturality i)
  let φ : ShortComplex.cokernelSequence (normChains.map i) ⟶
      ShortComplex.cokernelSequence (realizeChains.map i) :=
    ShortComplex.Hom.mk (e.app B) (e.app X) d (e.naturality i).symm (cokernel.π_desc _ _ _).symm
  refine ⟨φ,rfl,rfl,fun A _ => ?_⟩
  exact compareOfSplit φ (extendSplit _ (normSplit i)) (extendSplit (R.map g) (rawSplit g))
    A (realizationIso B A) (realizationIso X A)

end Simplicial

namespace CW
open JointTopology.CellChains JointTopology.CellQuotients JointTopology.CellComparison
open KTheoryFoundations.RelativeObstructionStages
open P202Specs.CellularDegrees (cellClass)
open Preadditive
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

abbrev NatCh := ChainComplex (ModuleCat.{u} ℤ) ℕ
abbrev SF := chainFunctor.{0,0,u} ℤ ℤ
abbrev RF := relativeFunctor SF.{u}
abbrev E := (degreeEmbedding 0).extendFunctor (ModuleCat.{u} ℤ)
abbrev cell (X : Type u) [TopologicalSpace X] [CWStructure X] := cellularComplex X ℤ ℤ

variable {X Y : Type u} [TopologicalSpace X] [CWStructure X]
  [TopologicalSpace Y] [CWStructure Y]
variable (B : Subcomplex X) (D : Subcomplex Y)

def bot (X : Type u) [TopologicalSpace X] [CWStructure X] : Subcomplex X :=
  ⟨fun _ => ∅,fun _ _ h => False.elim h⟩

lemma noCell {x : X} (h : x ∈ (bot X).carrier) : False := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  obtain ⟨c,_⟩ := mem_iUnion.mp hn
  exact c.property

def trivialAction : Action Unit B where
  act _ := CellularMap.id X
  one _ := rfl
  mul _ _ _ := rfl
  stable _ _ h := h
  perm _ _ := Equiv.refl _
  transport _ _ _ _ := rfl
  free _ _ _ _ := rfl

def cmp : Comparison (trivialAction B) := (existsComparison (trivialAction B)).1.some
abbrev P := (cmp B).e.hom
abbrev Q := project B ℤ ℤ
abbrev F (g : CellularMap X Y) (h : MapsTo g.map B.carrier D.carrier) :=
  chainMapOf B D ℤ ℤ g h
abbrev G (g : CellularMap X Y) (h : MapsTo g.map B.carrier D.carrier) :=
  JointTopology.CellComparison.push B D g h
abbrev top (g : CellularMap X Y) := TopCat.ofHom g.map
abbrev cMap (g : CellularMap X Y) := cellularChainMap ℤ ℤ g
abbrev sMap (g : CellularMap X Y) := SF.map (top g)
abbrev π := projection SF (spacePair B)

lemma Q_nat (g : CellularMap X Y) (h : MapsTo g.map B.carrier D.carrier) :
    cMap g ≫ Q D = Q B ≫ F B D g h := by
  apply HomologicalComplex.hom_ext
  intro n
  let T := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  change T.map (g.onPair n) ≫ T.map (fromSkeleton D n) =
    T.map (fromSkeleton B n) ≫ T.map (onLayer B D g h n)
  rw [← T.map_comp,← T.map_comp]
  rfl

lemma π_nat (g : CellularMap X Y) (h : MapsTo g.map B.carrier D.carrier) :
    π B ≫ G B D g h = sMap g ≫ π D :=
  projection_map SF (onTotal B D g h)

lemma Q_iso (X : Type u) [TopologicalSpace X] [CWStructure X] : IsIso (Q (bot X)) := by
  suffices ∀ n, IsIso ((Q (bot X)).f n) from HomologicalComplex.Hom.isIso_of_components _
  intro n
  let A := bot X
  let r : layer A n ⟶ skeletalPair X n :=
    ⟨TopCat.ofHom ⟨fun x => ⟨x.val,x.property.resolve_left noCell⟩,
      continuous_subtype_val.subtype_mk _⟩,fun _ hx => hx.resolve_left noCell⟩
  have : IsIso (fromSkeleton A n) := ⟨r,PairMap.ext _ _ rfl,PairMap.ext _ _ rfl⟩
  exact inferInstanceAs (IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (fromSkeleton A n)))

lemma π_iso (X : Type u) [TopologicalSpace X] [CWStructure X] : IsIso (π (bot X)) := by
  have : IsEmpty (spacePair (bot X)).sub := ⟨fun z => noCell z.property⟩
  apply cokernel.π_of_zero
  apply HomologicalComplex.hom_ext
  intro n
  exact (P202.SingularDegreeZero.emptyComplexX ℤ ℤ (spacePair (bot X)).sub n).eq_of_src _ _

attribute [local instance] Q_iso π_iso

def emptyMap (X : Type u) [TopologicalSpace X] [CWStructure X] :
    cell X ⟶ SF.obj (TopCat.of X) := Q (bot X) ≫ P (bot X) ≫ inv (π (bot X))

lemma emptyEq : emptyMap X ≫ π (bot X) = Q (bot X) ≫ P (bot X) := by
  simp [emptyMap]

lemma cmpNat (g : CellularMap X Y) (h : MapsTo g.map B.carrier D.carrier) :
    Nonempty (Homotopy (P B ≫ G B D g h) (F B D g h ≫ P D)) := by
  obtain ⟨l,hl,k,_⟩ := JointTopology.CellComparison.naturality (trivialAction B)
    (trivialAction D) (cmp B) (cmp D) (MonoidHom.id _) g h (fun _ _ => rfl)
  have e : l = F B D g h := HomologicalComplex.hom_ext _ _ hl
  subst l
  exact ⟨k⟩

lemma emptyNat (g : CellularMap X Y) :
    Nonempty (Homotopy (emptyMap X ≫ sMap g) (cMap g ≫ emptyMap Y)) := by
  have h : MapsTo g.map (bot X).carrier (bot Y).carrier := fun _ hx => (noCell hx).elim
  obtain ⟨l⟩ := cmpNat (bot X) (bot Y) g h
  have k := (l.compLeft (Q (bot X))).compRight (inv (π (bot Y)))
  have eq : inv (π (bot X)) ≫ sMap g = G (bot X) (bot Y) g h ≫ inv (π (bot Y)) := by
    rw [IsIso.inv_comp_eq,← Category.assoc,π_nat,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  unfold emptyMap
  rw [Category.assoc,Category.assoc,eq,← Category.assoc (cMap g),Q_nat _ _ g h]
  simpa only [Category.assoc] using Nonempty.intro k


abbrev subCell := letI := subcomplexCWStructure B; cell B
abbrev uMap : subCell B ⟶ cell X :=
  letI := subcomplexCWStructure B
  cMap (Chains.cellInclusion B)

abbrev disk (n : ℕ) := relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ)
abbrev gen (n : ℕ) (c : Cell X n) : disk.{u} n ⟶ (cell X).X n :=
  (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (characteristicPairMap n c)

lemma gen_ext (n : ℕ) {V : ModuleCat.{u} ℤ} {g k : (cell X).X n ⟶ V}
    (h : ∀ c a, g (gen n c a) = k (gen n c a)) : g = k := by
  apply (cancel_epi (cellGroupSumIso X ℤ ℤ n n).hom).mp
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro c a
  change g ((cellGroupSumIso X ℤ ℤ n n).hom (Finsupp.single c a)) =
    k ((cellGroupSumIso X ℤ ℤ n n).hom (Finsupp.single c a))
  rw [cellGroupSumIso_single]
  exact h c a

abbrev subgen (n : ℕ) (c : B.cells n) : disk.{u} n ⟶ (subCell B).X n :=
  letI := subcomplexCWStructure B
  gen (X := ↥B) n c

lemma inc_gen (n : ℕ) (c : B.cells n) :
    subgen B n c ≫ (uMap B).f n = gen n c.val := by
  letI := subcomplexCWStructure B
  let T := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  change T.map (characteristicPairMap (X := ↥B) n c) ≫
    T.map ((Chains.cellInclusion B).onPair n) = T.map (characteristicPairMap n c.val)
  rw [← T.map_comp]
  rfl

lemma liftSum {R : Type*} [CommRing R] {J : Type u} {M V W : ModuleCat.{u} R}
    (e : V ≃ₗ[R] (J →₀ M)) (t : J → (M ⟶ W)) :
    ∃ g : V ⟶ W, ∀ j a, g (e.symm (Finsupp.single j a)) = t j a := by
  refine ⟨ModuleCat.ofHom ((Finsupp.lsum R (fun j => (t j).hom)).comp e.toLinearMap),?_⟩
  intro j a
  simp

lemma splitCell (n : ℕ) :
    ∃ (r : (cell X).X n ⟶ (subCell B).X n) (s : (CCell B).X n ⟶ (cell X).X n),
      (uMap B).f n ≫ r = 𝟙 _ ∧ s ≫ (Q B).f n = 𝟙 _ ∧
      r ≫ (uMap B).f n + (Q B).f n ≫ s = 𝟙 _ ∧ s ≫ r = 0 ∧
      (uMap B).f n ≫ (Q B).f n = 0 := by
  classical
  obtain ⟨e,he⟩ := (columns ℤ ℤ B n).2.2
  let t (c : Cell X n) := if h : c ∈ B.cells n then subgen B n ⟨c,h⟩ else 0
  obtain ⟨r,hr'⟩ := liftSum (V := (cell X).X n) (M := disk.{u} n)
    (cellGroupSumIso X ℤ ℤ n n).symm.toLinearEquiv t
  obtain ⟨s,hs⟩ := liftSum (V := (CCell B).X n) (M := disk.{u} n) e
    (fun c : Index B n => gen n c.val)
  have hr (c : Cell X n) (a : disk.{u} n) : r (gen n c a) = t c a := by
    change r ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (characteristicPairMap n c) a) = _
    rw [← cellGroupSumIso_single]
    exact hr' c a
  have hq (c : Cell X n) (a : disk.{u} n) :
      e ((Q B).f n (gen n c a)) =
        if h : c ∈ B.cells n then 0 else Finsupp.single ⟨c,h⟩ a := he c a
  have hk (c : Cell X n) (hc : c ∈ B.cells n) (a : disk.{u} n) :
      (Q B).f n (gen n c a) = 0 := by
    apply e.injective
    rw [hq,dite_eq_left hc,map_zero]
  have ht (c : B.cells n) (a : disk.{u} n) :
      (uMap B).f n (subgen B n c a) = gen n c.val a := by
    rw [← ModuleCat.comp_apply,inc_gen]
  refine ⟨r,s,?_,?_,?_,?_,?_⟩
  · letI := subcomplexCWStructure B
    apply gen_ext (X := ↥B)
    intro c a
    change r ((uMap B).f n (subgen B n c a)) = subgen B n c a
    rw [ht,hr]
    simp [t,(show B.cells n from c).property]
  · apply (cancel_epi e.symm.toModuleIso.hom).mp
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro c a
    change (Q B).f n (s (e.symm (Finsupp.single c a))) = e.symm (Finsupp.single c a)
    erw [hs c a]
    apply e.injective
    rw [hq,dite_eq_right c.property,e.apply_symm_apply]
  · apply gen_ext
    intro c a
    change (uMap B).f n (r (gen n c a)) + s ((Q B).f n (gen n c a)) = gen n c a
    rw [hr]
    by_cases h : c ∈ B.cells n
    · simp only [t,dite_eq_left h,ht,hk c h,map_zero,add_zero]
    · rw [← e.symm_apply_apply ((Q B).f n _),hq,dite_eq_right h]
      erw [hs ⟨c,h⟩ a]
      simp [t,h]
  · apply (cancel_epi e.symm.toModuleIso.hom).mp
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro c a
    change r (s (e.symm (Finsupp.single c a))) = 0
    erw [hs c a,hr]
    simp [t,c.property]
  · letI := subcomplexCWStructure B
    apply gen_ext (X := ↥B)
    intro c a
    change (Q B).f n ((uMap B).f n (subgen B n c a)) = 0
    rw [ht,hk _ (show B.cells n from c).property]


def seq : ShortComplex NatCh.{u} :=
  ShortComplex.mk (uMap B) (Q B)
    (HomologicalComplex.hom_ext _ _ fun n => (splitCell B n).choose_spec.choose_spec.2.2.2.2)

def split (n : ℕ) : ((seq B).map (HomologicalComplex.eval _ _ n)).Splitting :=
  let h := (splitCell B n).choose_spec.choose_spec
  ⟨_,_,h.1,h.2.1,h.2.2.1⟩

lemma exactSeq : (seq B).ShortExact :=
  shortExact_of_degreewise_shortExact _ (fun n => (split B n).shortExact)

abbrev ret (n : ℕ) : (cell X).X n ⟶ (subCell B).X n := (split B n).r
abbrev sec (n : ℕ) : (CCell B).X n ⟶ (cell X).X n := (split B n).s
lemma u_ret (n : ℕ) : (uMap B).f n ≫ ret B n = 𝟙 _ := (split B n).f_r
lemma sec_Q (n : ℕ) : sec B n ≫ (Q B).f n = 𝟙 _ := (split B n).s_g
lemma sec_ret (n : ℕ) : sec B n ≫ ret B n = 0 := (split B n).s_r

abbrev absMap (X : Type u) [TopologicalSpace X] [CWStructure X] :=
  Q (bot X) ≫ P (bot X)

abbrev subAbs := letI := subcomplexCWStructure B; absMap B

abbrev forgetSub : Sing (bot X) ⟶ Sing B := G (bot X) B (CellularMap.id X) (fun _ hx => (noCell hx).elim)
abbrev incSing :=
  letI := subcomplexCWStructure B
  G (bot B) (bot X) (Chains.cellInclusion B) (fun _ hx => (noCell hx).elim)

lemma supported (g : CellularMap X Y) (h : MapsTo g.map B.carrier D.carrier) :
    ∃ k : Homotopy (P B ≫ G B D g h) (F B D g h ≫ P D),
      ∀ n, ∃ t, k.hom n (n+1) = t ≫ into D n (n+1) := by
  let a := trivialAction B
  let b := trivialAction D
  let z := difference a b (cmp B) (cmp D) g h
  obtain ⟨y,hy,hy'⟩ := buildFillings a b (MonoidHom.id _) z
    (differenceSmall a b (cmp B) (cmp D) g h)
    (differenceEquiv a b (MonoidHom.id _) (cmp B) (cmp D) g h (fun _ _ => rfl))
  let k (i j : ℕ) : (CCell B).X i ⟶ (Sing D).X j :=
    if e : i+1 = j then e ▸ (show (CCell B).X i ⟶ (Sing D).X (i+1) from (y i).y) else 0
  have hk (i : ℕ) : k i (i+1) = (y i).y := by simp [k]
  have he : z = Homotopy.nullHomotopicMap k := by
    apply HomologicalComplex.hom_ext
    intro i
    cases i with
    | zero => rw [ChainComplex.nullHomotopicMap_f_zero,hk,hy]
    | succ i =>
      rw [ChainComplex.nullHomotopicMap_f_succ,hk,hk,hy']
      simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d,JointTopology.CellComparison.D,add_sub_cancel]
  have hz : ∀ i j, ¬ (ComplexShape.down ℕ).Rel j i → k i j = 0 := by
    intro i j hij
    exact dite_eq_right (show i+1 ≠ j from fun e => hij (by simp [← e]))
  let w := (Homotopy.nullHomotopy k hz).add (Homotopy.refl (F B D g h ≫ P D))
  have e : Homotopy.nullHomotopicMap k + (F B D g h ≫ P D) = P B ≫ G B D g h := by
    rw [← he]
    exact sub_add_cancel _ _
  refine ⟨((Homotopy.ofEq e).symm.trans w).trans (Homotopy.ofEq (zero_add _)),?_⟩
  intro n
  obtain ⟨t,ht⟩ := (y n).stage
  refine ⟨t,?_⟩
  simp [w,Homotopy.ofEq,Homotopy.nullHomotopy,hk,ht]


lemma incHom :
    ∃ k : Homotopy (subAbs B ≫ incSing B) (uMap B ≫ absMap X),
      ∀ n, ∃ t, k.hom n (n+1) = t ≫ into (bot X) n (n+1) := by
  letI := subcomplexCWStructure B
  let i := Chains.cellInclusion B
  have h : MapsTo i.map (bot B).carrier (bot X).carrier := fun _ hx => (noCell hx).elim
  obtain ⟨k,hk⟩ := supported (bot B) (bot X) i h
  have eq : uMap B ≫ absMap X = Q (bot B) ≫ F (bot B) (bot X) i h ≫ P (bot X) := by
    unfold absMap uMap
    rw [← Category.assoc,Q_nat _ _ i h,Category.assoc]
  unfold subAbs absMap
  rw [Category.assoc,show uMap B ≫ Q (bot X) ≫ P (bot X) = _ from eq]
  refine ⟨k.compLeft (Q (bot B)),?_⟩
  intro n
  obtain ⟨t,ht⟩ := hk n
  exact ⟨(Q (bot B)).f n ≫ t,by rw [Category.assoc,← ht]; rfl⟩

def liftK (k : Homotopy (subAbs B ≫ incSing B) (uMap B ≫ absMap X))
    (i j : ℕ) : (cell X).X i ⟶ (Sing (bot X)).X j := ret B i ≫ k.hom i j

def adjust (k : Homotopy (subAbs B ≫ incSing B) (uMap B ≫ absMap X)) :=
  Homotopy.nullHomotopicMap (liftK B k) + absMap X

lemma adjustment (k : Homotopy (subAbs B ≫ incSing B) (uMap B ≫ absMap X)) :
    uMap B ≫ adjust B k = subAbs B ≫ incSing B := by
  rw [adjust,comp_add,Homotopy.comp_nullHomotopicMap]
  have e : (fun i j => (uMap B).f i ≫ liftK B k i j) = k.hom := by
    funext i j
    rw [liftK,← Category.assoc,u_ret,Category.id_comp]
  rw [e,← k.sub_eq_nullHomotopicMap,sub_add_cancel]

lemma adjustHom (k : Homotopy (subAbs B ≫ incSing B) (uMap B ≫ absMap X)) :
    Nonempty (Homotopy (adjust B k) (absMap X)) := by
  have hz : ∀ i j, ¬ (ComplexShape.down ℕ).Rel j i → liftK B k i j = 0 :=
    fun i j h => by rw [liftK,k.zero i j h,comp_zero]
  exact ⟨((Homotopy.nullHomotopy (liftK B k) hz).add
    (Homotopy.refl (absMap X))).trans (Homotopy.ofEq (zero_add _))⟩

lemma π_forget : π (bot X) ≫ forgetSub B = π B := by
  rw [forgetSub,π_nat]
  change SF.map (𝟙 (TopCat.of X)) ≫ _ = _
  rw [SF.map_id,Category.id_comp]

lemma inc_zero : incSing B ≫ forgetSub B = 0 := by
  letI := subcomplexCWStructure B
  apply (cancel_epi (π (bot B))).mp
  unfold incSing
  rw [← Category.assoc,π_nat,Category.assoc,π_forget,comp_zero]
  exact cokernel.condition (P202Specs.RelativeSingularChains.inclusion SF (spacePair B))

lemma relativeLift (k : Homotopy (subAbs B ≫ incSing B) (uMap B ≫ absMap X)) :
    ∃ w : CCell B ⟶ Sing B, Q B ≫ w = adjust B k ≫ forgetSub B := by
  have hz : uMap B ≫ adjust B k ≫ forgetSub B = 0 := by
    rw [← Category.assoc,adjustment,Category.assoc,inc_zero,comp_zero]
  have := (exactSeq B).epi_g
  exact (exactSeq B).exact.desc' _ hz

lemma smallPre {A : Subcomplex X} {C : Subcomplex X} (n : ℕ)
    (v : group C ℤ ℤ n ⟶ group A ℤ ℤ n) {x : group A ℤ ℤ n ⟶ (Sing B).X n}
    (h : SmallClass (A := A) (B := B) n x) :
    SmallClass (A := C) (B := B) n (v ≫ x) := by
  obtain ⟨t,ht,hz⟩ := h
  exact ⟨v ≫ t,by rw [Category.assoc,ht],by rw [Category.assoc,hz,comp_zero]⟩

lemma smallBase (n : ℕ) : SmallClass (A := B) (B := B) n
    (sec B n ≫ (absMap X ≫ forgetSub B).f n - (P B).f n) := by
  let g := CellularMap.id X
  have h : MapsTo g.map (bot X).carrier B.carrier := fun _ hx => (noCell hx).elim
  have hu : Q (bot X) ≫ F (bot X) B g h = Q B := by
    rw [← Q_nat]
    unfold cMap g
    rw [cellularChainMap_id,Category.id_comp]
  have hh := smallPre B (A := bot X) (C := B) n (sec B n ≫ (Q (bot X)).f n)
    (differenceSmall (trivialAction (bot X)) (trivialAction B) (cmp (bot X)) (cmp B) g h n)
  have eq : Q (bot X) ≫ difference (trivialAction (bot X)) (trivialAction B) (cmp (bot X)) (cmp B) g h = absMap X ≫ forgetSub B - Q B ≫ P B := by
    unfold difference
    rw [comp_sub,← hu,Category.assoc,Category.assoc]
  rw [Category.assoc,← comp_f,eq,HomologicalComplex.sub_f_apply,comp_sub,comp_f (Q B),← Category.assoc (sec B n) ((Q B).f n),sec_Q,Category.id_comp] at hh
  exact hh


lemma prev (n : ℕ) (l : group B ℤ ℤ (n+1) ⟶ (St (bot X) n).X ((n+1 : ℕ) : ℤ)) :
    SmallClass (A := B) (B := B) (n+1)
      (l ≫ into (bot X) n (n+1) ≫ (forgetSub B).f (n+1)) := by
  let f := CellularMap.id X
  have h : MapsTo f.map (bot X).carrier B.carrier := fun _ hx => (noCell hx).elim
  let m := stagePush f h n
  have em : m ≫ unionMap B n = unionMap (bot X) n ≫
      JointTopology.CellComparison.R.map (onTotal (bot X) B f h) := by
    unfold m stagePush unionMap
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  have hz : inc B n ≫ pr B (n+1) = 0 := by
    unfold inc step pr
    rw [Functor.map_comp,Category.assoc]
    exact (show JointTopology.CellComparison.R.map _ ≫ (seqT B ℤ ℤ (n+1)).f ≫
      (seqT B ℤ ℤ (n+1)).g = 0 by rw [ShortComplex.zero,comp_zero])
  refine ⟨l ≫ m.f _ ≫ (inc B n).f _,?_,?_⟩
  · unfold into
    simp only [Category.assoc]
    rw [← Category.assoc ((inc B n).f _),← comp_f,inc_union,
      ← Category.assoc (m.f _),← comp_f,em,comp_f,Category.assoc]
    exact congrArg (fun k => l ≫ (unionMap (bot X) n).f ((n+1 : ℕ) : ℤ) ≫ k)
      (P202.MayerVietoris.ordinaryDegreeIso_naturality ℤ (onTotal (bot X) B f h) (n+1))
  · simp only [Category.assoc]
    rw [← Category.assoc ((inc B n).f _),← comp_f,hz,zero_f]
    simp

lemma relHom (k : Homotopy (subAbs B ≫ incSing B) (uMap B ≫ absMap X))
    (hk : ∀ n, ∃ t, k.hom n (n+1) = t ≫ into (bot X) n (n+1))
    (w : CCell B ⟶ Sing B) (hw : Q B ≫ w = adjust B k ≫ forgetSub B) :
    Nonempty (Homotopy w (P B)) := by
  have h0 (n : ℕ) : SmallClass (A := B) (B := B) n 0 := ⟨0,by simp,by simp⟩
  have hs (n : ℕ) : SmallClass (A := B) (B := B) n
      (sec B n ≫ (Homotopy.nullHomotopicMap (liftK B k)).f n ≫ (forgetSub B).f n) := by
    cases n with
    | zero =>
      rw [ChainComplex.nullHomotopicMap_f_zero,liftK,Category.assoc,Category.assoc,
        ← Category.assoc (sec B 0),sec_ret,zero_comp]
      exact h0 _
    | succ n =>
      obtain ⟨t,ht⟩ := hk n
      simp only [ChainComplex.nullHomotopicMap_f_succ,liftK,add_comp,comp_add,
        Category.assoc,reassoc_of% (sec_ret B (n+1)),zero_comp,add_zero,ht]
      simpa only [Category.assoc] using prev B n
        (sec B (n+1) ≫ (cell X).d (n+1) n ≫ ret B n ≫ t)
  have hh (n : ℕ) : SmallClass (A := B) (B := B) n ((w-P B).f n) := by
    have h := smallSub n (hs n) (smallSub n (h0 n) (smallBase B n))
    rw [HomologicalComplex.sub_f_apply,← Category.id_comp (w.f n),← sec_Q B n,
      Category.assoc,← comp_f,hw,adjust,comp_f,HomologicalComplex.add_f_apply,
      add_comp,comp_add,add_sub_assoc]
    simpa only [zero_sub,sub_neg_eq_add,comp_f] using h
  refine ⟨(homotopic (trivialAction B) (trivialAction B) (MonoidHom.id _) w (P B) hh ?_).choose⟩
  intro n g
  have hc : leftC (trivialAction B) g n = 𝟙 _ :=
    (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map_id (layer B n)
  have ht : leftS (trivialAction B) ((MonoidHom.id _) g) = 𝟙 _ :=
    RF.map_id (total B)
  rw [hc,ht,id_f,Category.id_comp]; exact (Category.comp_id _).symm


abbrev subEmpty := letI := subcomplexCWStructure B; emptyMap B

structure Data where
  b : cell X ⟶ SF.obj (TopCat.of X)
  w : CCell B ⟶ Sing B
  left : uMap B ≫ b = subEmpty B ≫ SF.map (spacePair B).inclusion
  right : Q B ≫ w = b ≫ π B
  hb : Homotopy b (emptyMap X)
  hw : Homotopy w (P B)

def data : Data B := Classical.choice (by
  letI := subcomplexCWStructure B
  obtain ⟨k,hk⟩ := incHom B
  obtain ⟨w,hw⟩ := relativeLift B k
  obtain ⟨j⟩ := adjustHom B k
  obtain ⟨l⟩ := relHom B k hk w hw
  refine ⟨adjust B k ≫ inv (π (bot X)),w,?_,?_,?_,l⟩
  · rw [← Category.assoc,adjustment,IsIso.comp_inv_eq,Category.assoc]
    change (Q (bot B) ≫ P (bot B)) ≫ incSing B = emptyMap B ≫ sMap (Chains.cellInclusion B) ≫ π (bot X)
    rw [← emptyEq,Category.assoc]
    exact congrArg (emptyMap B ≫ ·) (π_nat (bot B) (bot X) (Chains.cellInclusion B)
      (fun _ hx => (noCell hx).elim))
  · rw [hw,Category.assoc,← π_forget B,IsIso.inv_hom_id_assoc]
  · simpa only [absMap,emptyMap,Category.assoc] using j.compRight (inv (π (bot X))))

abbrev NSeq := ShortComplex.cokernelSequence (uMap B)
def d : (NSeq B).X₃ ⟶ CCell B := cokernel.desc _ (Q B) (seq B).zero
lemma gd : (NSeq B).g ≫ d B = Q B := cokernel.π_desc _ _ _

attribute [local instance] P202.CohomologyExcisionMV.extend_preserves_finite_colimits
abbrev relIso := P202.CohomologyExcisionMV.relativeExtensionIso ℤ (spacePair B)
lemma relπ : E.map (π B) ≫ (relIso B).hom = projection sing (spacePair B) :=
  PreservesCokernel.π_iso_hom E (P202Specs.RelativeSingularChains.inclusion SF (spacePair B))

def e : cellSeq B ⟶ sequence sing (spacePair B) where
  τ₁ := E.map (subEmpty B)
  τ₂ := E.map (data B).b
  τ₃ := E.map (d B ≫ (data B).w) ≫ (relIso B).hom
  comm₁₂ := by
    change E.map _ ≫ E.map (SF.map (spacePair B).inclusion) = E.map (uMap B) ≫ E.map _
    rw [← E.map_comp,← E.map_comp,(data B).left]
  comm₂₃ := by
    change E.map _ ≫ projection sing (spacePair B) = E.map (NSeq B).g ≫ _
    rw [← relπ,← Category.assoc,← E.map_comp,← Category.assoc (E.map (NSeq B).g),
      ← E.map_comp,← Category.assoc (NSeq B).g,gd,(data B).right]

lemma absIso {b : cell X ⟶ SF.obj (TopCat.of X)} (h : Homotopy b (emptyMap X))
    (A : Type v) [AddCommGroup A] : isoOnGroups (E.map b) A := by
  let t := (HomotopyEquiv.ofIso (asIso (Q (bot X)))).trans
    ((cmp (bot X)).e.trans (HomotopyEquiv.ofIso (asIso (π (bot X))).symm))
  have hb := (t.copy (g := b) h.symm).homotopyEquivalences_hom
  obtain ⟨j,hj⟩ := (homotopyEquivalences_extendMap_iff b (degreeEmbedding 0)).mpr hb
  change isoOnGroups (extendMap b (degreeEmbedding 0)) A
  rw [← hj]
  exact isoOfEquiv j A

def cellSplit : GradedSplit (cellSeq B) := by
  let i := uMap B
  let j : cellSeq B ≅ ShortComplex.cokernelSequence (E.map i) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (PreservesCokernel.iso E i)
      (by rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]; rfl)
      (by rw [Iso.refl_hom,Category.id_comp]; exact (PreservesCokernel.π_iso_hom E i).symm)
  intro n
  exact (extendSplit i (fun k => ⟨ret B k,u_ret B k⟩) n).ofIso
    ((HomologicalComplex.eval _ _ n).mapShortComplex.mapIso j.symm)

lemma comparison (A : Type v) [AddCommGroup A] : Compare (e B) A := by
  refine compareOfSplit _ (cellSplit B) ?_ A ?_ (absIso (data B).hb A)
  · intro n
    let P := spacePair B
    have h := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P n
    have : Module.Free ℤ ((ordinary ℤ ℤ P).X n) :=
      P202.CohomologyExcisionMV.relative_ordinary_free ℤ P n
    have : Projective ((ordinary ℤ ℤ P).X n) :=
      ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
    exact @ShortComplex.ShortExact.splittingOfProjective _ _ _ _ h this inferInstance
  · letI := subcomplexCWStructure B
    exact absIso (Homotopy.refl (emptyMap B)) A


open private subcomplex_skeleton from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.RelativeObstructionStages

variable (g : CellularMap X Y) (h : MapsTo g.map B.carrier D.carrier)
include h

def restrict : letI := subcomplexCWStructure B
               letI := subcomplexCWStructure D
               CellularMap B D := by
  letI := subcomplexCWStructure B
  letI := subcomplexCWStructure D
  refine ⟨⟨fun b => ⟨g.map b.val,h b.property⟩,
    (g.map.continuous.comp continuous_subtype_val).subtype_mk _⟩,?_⟩
  intro n b hb
  erw [subcomplex_skeleton B] at hb
  erw [subcomplex_skeleton D]
  exact g.skeletal n (show b.val ∈ skeletonLT X n from hb)

def ψ : NSeq B ⟶ NSeq D := by
  letI := subcomplexCWStructure B
  letI := subcomplexCWStructure D
  let r := restrict B D g h
  have he : uMap B ≫ cMap g = cMap r ≫ uMap D := by
    unfold uMap cMap
    rw [← cellularChainMap_comp,← cellularChainMap_comp]
    rfl
  exact ShortComplex.Hom.mk (cMap r) (cMap g) (cokernel.map _ _ _ _ he) he.symm
    (cokernel.π_desc _ _ _).symm

lemma ψd : (ψ B D g h).τ₃ ≫ d D = d B ≫ F B D g h := by
  have : Epi (NSeq B).g := inferInstanceAs (Epi (cokernel.π (uMap B)))
  apply (cancel_epi (NSeq B).g).mp
  rw [← Category.assoc,← (ψ B D g h).comm₂₃,Category.assoc,gd,← Category.assoc,gd]
  exact Q_nat B D g h

lemma third : Nonempty (Homotopy ((ψ B D g h).τ₃ ≫ d D ≫ (data D).w)
    ((d B ≫ (data B).w) ≫ G B D g h)) := by
  obtain ⟨j⟩ := cmpNat B D g h
  rw [← Category.assoc,ψd,Category.assoc,Category.assoc]
  exact ⟨((((data D).hw.compLeft _).trans j.symm).trans
    ((data B).hw.symm.compRight _)).compLeft (d B)⟩

lemma natural : Natural (E.mapShortComplex.map (ψ B D g h) ≫ e D)
    (e B ≫ sequenceMap sing ⟨TopCat.ofHom g.map,h⟩) := by
  letI := subcomplexCWStructure B
  letI := subcomplexCWStructure D
  let r := restrict B D g h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨k⟩ := emptyNat r
    change Nonempty (Homotopy (E.map (cMap r) ≫ E.map (emptyMap D))
      (E.map (emptyMap B) ≫ E.map (sMap r)))
    rw [← E.map_comp,← E.map_comp]
    exact ⟨k.symm.extend _⟩
  · obtain ⟨k⟩ := emptyNat g
    change Nonempty (Homotopy (E.map (cMap g) ≫ E.map (data D).b)
      (E.map (data B).b ≫ E.map (sMap g)))
    rw [← E.map_comp,← E.map_comp]
    exact ⟨((((data D).hb.compLeft _).trans k.symm).trans
      ((data B).hb.symm.compRight _)).extend _⟩
  · obtain ⟨k⟩ := third B D g h
    change Nonempty (Homotopy (E.map (ψ B D g h).τ₃ ≫ E.map (d D ≫ (data D).w) ≫ (relIso D).hom)
      ((E.map (d B ≫ (data B).w) ≫ (relIso B).hom) ≫ relativeMap sing (onTotal B D g h)))
    have ht : (relIso B).hom ≫ relativeMap sing (onTotal B D g h) =
        E.map (G B D g h) ≫ (relIso D).hom :=
      P202.CohomologyExcisionMV.relativeExtensionIso_natural ℤ (onTotal B D g h)
    rw [Category.assoc,ht,← Category.assoc,← E.map_comp,
      ← Category.assoc (E.map (d B ≫ (data B).w)),← E.map_comp]
    exact ⟨(k.extend (degreeEmbedding 0)).compRight _⟩

end CW

theorem cellular : OrdinarySpec.cellular.{u,v} := by
  refine ⟨fun B => CW.e B,fun B A _ => CW.comparison B A,?_⟩
  intro X Y _ _ _ _ B D f h
  exact ⟨CW.restrict B D f h,CW.E.mapShortComplex.map (CW.ψ B D f h),
    fun _ => rfl,rfl,rfl,CW.natural B D f h⟩

end IndexGeometry.TOP05.Ordinary
