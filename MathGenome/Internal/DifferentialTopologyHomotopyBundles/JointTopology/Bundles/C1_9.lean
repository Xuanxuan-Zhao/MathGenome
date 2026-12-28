import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWParacompact
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCup
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
universe u v
namespace JointTopology.Bundles
namespace Comparison
open P202Specs.Topology P202.Topology Specs.Geo0702.Core.Principal
open JointTopology.Homotopy P202.Cellular

section Cohomology
open CategoryTheory HomologicalComplex P202Specs.SingularChains
open P202Specs.CohomologyPairs P202Specs.CupProduct
open P202.SpheresDisks.IntegralCoefficients P202.Homology.Coefficients

private theorem changeCoefficients {X Y : TopCat.{u}} (f : X ⟶ Y)
    (h : homotopyEquivalences _ _ (chainMap ℤ ℤ f)) (R : Type v) [CommRing R] :
    homotopyEquivalences _ _ ((ordinaryFunctor R R).map f) := by
  apply (homotopyEquivalences_extendMap_iff (chainMap R R f) (degreeEmbedding 0)).mpr
  apply ((homotopyEquivalences _ _).cancel_left_of_respectsIso
    (tensorComplexIso R R X).hom _).mp
  rw [← tensorComplexIso_natural]
  apply ((homotopyEquivalences _ _).cancel_right_of_respectsIso _ _).mpr
  exact (integralTensorFunctor R R).homotopyEquivalences_mapHomologicalComplex_map _ h

private theorem degreeBij {X Y : TopCat.{u}} (f : X ⟶ Y)
    (h : homotopyEquivalences _ _ (chainMap ℤ ℤ f)) (R : Type v) [CommRing R] (n : ℕ) :
    Function.Bijective (hPullback R f n) := by
  have q : QuasiIso ((ordinaryCochainFunctor R R).map f.op) := by
    apply homotopyEquivalences_le_quasiIso _ _
    change homotopyEquivalences _ _
      ((dualComplexFunctor R R (.down ℤ)).map ((ordinaryFunctor R R).map f).op)
    generalize he : (ordinaryFunctor R R).map f = F
    have hF := he ▸ changeCoefficients f h R
    obtain ⟨e,rfl⟩ := hF
    apply (dualFunctor R R).homotopyEquivalences_mapHomologicalComplex_map
    refine ⟨⟨_, (opFunctor _ (.down ℤ)).map e.inv.op, ?_, ?_⟩, rfl⟩
    · exact e.homotopyInvHomId.op
    · exact e.homotopyHomInvId.op
  let m := (ordinaryCohomologyFunctor R R (n : ℤ)).map f.op
  have : IsIso m := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (q.quasiIsoAt (n : ℤ))
  exact ⟨(ModuleCat.mono_iff_injective m).mp inferInstance,
    (ModuleCat.epi_iff_surjective m).mp inferInstance⟩

private theorem ringBij {X Y : TopCat.{u}} (f : X ⟶ Y)
    (h : homotopyEquivalences _ _ (chainMap ℤ ℤ f)) (R : Type v) [CommRing R]
    (A : NaturalCohomologyRing.{v,u} R) : Function.Bijective (A.pullback f) := by
  let := (A.ring X).gradedRing
  let := (A.ring X).algebra
  let := (A.ring Y).gradedRing
  let := (A.ring Y).algebra
  let d := fun n => (hPullback R f n).toAddMonoidHom
  have eq : (A.pullback f).toAddMonoidHom = DirectSum.map d := by
    apply DirectSum.addHom_ext
    intro i a
    rw [DirectSum.map_of]
    exact A.pullback_homogeneous f i a
  change Function.Bijective (A.pullback f).toAddMonoidHom
  rw [eq]
  exact ⟨(DirectSum.map_injective d).mpr fun i => (degreeBij f h R i).1,
    (DirectSum.map_surjective d).mpr fun i => (degreeBij f h R i).2⟩

open HCG
/-- Compact generation changes no singular simplex, hence gives an
isomorphism of integral complexes even on a non-generated base. -/
private theorem forgetIso (X : Type u) [TopologicalSpace X] (h : Continuous (forgetK (X := X))) :
    IsIso (chainMap ℤ ℤ (TopCat.ofHom (⟨forgetK,h⟩ : C(K X,X)))) := by
  let f := TopCat.ofHom (⟨forgetK,h⟩ : C(K X,X))
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ (chainMap ℤ ℤ f) ?_
  intro n
  have := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).firstCountableTopology
  let a := simplexEquiv (TopCat.of (K X)) n
  let b := simplexEquiv (TopCat.of X) n
  let e : C(Convexity.StdSimplex ℝ (Fin (n+1)),K X) ≃
      C(Convexity.StdSimplex ℝ (Fin (n+1)),X) :=
    ⟨fun z => f.hom.comp z, fun z => ⟨_, HCGMaps.liftContinuous z.continuous⟩,
      fun _ => rfl, fun _ => rfl⟩
  let E := a.trans (e.trans b.symm)
  let L := Finsupp.domLCongr (M := ℤ) (R := ℤ) E
  have eq : (chainMap ℤ ℤ f).f n = L.toModuleIso.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (chainMap ℤ ℤ f).f n z = L z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single s m =>
      change ((chainMap ℤ ℤ f).f n).hom (Finsupp.single s m) =
        Finsupp.domLCongr (R := ℤ) E (Finsupp.single s m)
      rw [P202.SingularChains.chainMap_single, Finsupp.domLCongr_single]
      apply congrArg (fun i => Finsupp.single i m)
      apply b.injective
      exact (P202.SingularChains.simplexEquiv_postcomp f n s).trans
        (b.apply_symm_apply (e (a s))).symm
  rw [eq]
  infer_instance

theorem weakChains {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (h : HPi.Spec.weakEquivalence f) :
    homotopyEquivalences _ _ (chainMap ℤ ℤ (TopCat.ofHom f)) := by
  obtain ⟨hx, wx⟩ := HCGMaps.weak X
  obtain ⟨hy, wy⟩ := HCGMaps.weak Y
  let a : C(K X,X) := ⟨_,hx⟩
  let b : C(K Y,Y) := ⟨_,hy⟩
  let g : C(K X,K Y) := ⟨_,(HCGMaps.disk f).1⟩
  have wg := (HWeakLaws.twoOfThree g b).2.1 wy ((HWeakLaws.twoOfThree a f).1 wx h)
  have ha : IsIso (chainMap ℤ ℤ (TopCat.ofHom a)) := forgetIso X hx
  have hb : IsIso (chainMap ℤ ℤ (TopCat.ofHom b)) := forgetIso Y hy
  apply ((homotopyEquivalences _ _).cancel_left_of_respectsIso
    (chainMap ℤ ℤ (TopCat.ofHom a)) _).mp
  rw [← Functor.map_comp,
    show TopCat.ofHom a ≫ TopCat.ofHom f = TopCat.ofHom g ≫ TopCat.ofHom b from rfl,
    Functor.map_comp]
  apply ((homotopyEquivalences _ _).cancel_right_of_respectsIso _ _).mpr
  exact (C2_4.weakHomology.{u,0} g wg).1

theorem cohomology {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (h : HPi.Spec.weakEquivalence f) (R : Type v) [CommRing R] :
    ∃ A : NaturalCohomologyRing.{v,u} R, Function.Bijective (A.pullback (TopCat.ofHom f)) := by
  obtain ⟨A⟩ := DCup.products.{v,u}.2.1 R
  exact ⟨A, ringBij _ (weakChains f h) R A⟩
end Cohomology

variable {G B T X E Y D : Type u} [Group G] [TopologicalSpace G]
  [TopologicalSpace B] [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace Y] [TopologicalSpace D]

/-- Convert a pullback identification to the covering map of total spaces. -/
def coverMap (P : PrincipalBundle G B T) (U : PrincipalBundle G Y D) (f : C(B,Y))
    (e : PrincipalIso P (pullback U f f.continuous)) : PrincipalMap P U f where
  toFun := ⟨fun z => (e.toHomeomorph z).val.2,
    (continuous_subtype_val.comp e.toHomeomorph.continuous).snd⟩
  over_base z := (e.toHomeomorph z).property.symm.trans (congrArg f (e.over_base z))
  equivariant z r := congrArg (fun w : PullbackTotal U f => w.val.2) (e.equivariant z r)

private theorem recenter {x : B} {y : Y} (f : C(B,Y)) (p : f x = y) (n : ℕ)
    (h : Function.Bijective (higherInduced n (⟨f,p⟩ : PointedMap B Y x y))) :
    Function.Bijective (higherInduced n (⟨f,rfl⟩ : PointedMap B Y x (f x))) := by
  subst y
  exact h

theorem weakBase (P : PrincipalBundle G B T) (U : PrincipalBundle G Y D)
    (hp : NumerablePrincipal P) (hu : NumerablePrincipal U)
    (ht : BFibration.weak T) (hd : BFibration.weak D)
    (f : C(B,Y)) (a : PrincipalMap P U f) : HPi.Spec.weakEquivalence f := by
  constructor
  · have := ht.1
    have := hd.1
    have hB := (Classification.surj P).pathConnectedSpace P.continuous_proj
    have hY := (Classification.surj U).pathConnectedSpace U.continuous_proj
    obtain ⟨⟨b⟩,s⟩ := pathConnectedSpace_iff_zerothHomotopy.mp hB
    have := (pathConnectedSpace_iff_zerothHomotopy.mp hY).2
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨b,Subsingleton.elim _ _⟩⟩
  · intro n x
    obtain ⟨z,rfl⟩ := Classification.surj P x
    obtain ⟨L,hL⟩ := BFibration.boundary P hp z
    obtain ⟨M,hM⟩ := BFibration.boundary U hu (a.toFun z)
    let l : PointedMap B Y (P.proj z) (U.proj (a.toFun z)) := ⟨f,(a.over_base z).symm⟩
    obtain ⟨high,low⟩ := BFibration.natural P U z (a.toFun z) L M ⟨a.toFun,rfl⟩ l
      (MonoidHom.id G) continuous_id a.over_base a.equivariant
    apply recenter f l.point n
    cases n with
    | zero =>
      apply ((hM hd).2.2.of_comp_iff' _).mp
      have eq : M.low ∘ higherInduced 0 l = ⇑L.low := by
        funext r
        refine (low r).trans ?_
        obtain ⟨g,hg⟩ := ZerothHomotopy.mk_surjective (L.low r)
        rw [← hg]
        rfl
      rw [eq]
      exact (hL ht).2.2
    | succ n =>
      apply (((hM hd).2.1 n).of_comp_iff' _).mp
      have eq : M.high n ∘ higherInduced (n+1) l = ⇑(L.high n) := by
        funext r
        refine (high n r).trans ?_
        change higherInduced n (PointedMap.id (1 : G)) _ = _
        rw [higherInduced_id]
        rfl
      rw [eq]
      exact (hL ht).2.1 n

private def reverseIso {P : PrincipalBundle G X T} {Q : PrincipalBundle G X E}
    (i : PrincipalIso P Q) : PrincipalIso Q P where
  toHomeomorph := i.toHomeomorph.symm
  over_base z := by
    rw [← i.over_base, Homeomorph.apply_symm_apply]
  equivariant z g := by
    apply i.toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply, i.equivariant, Homeomorph.apply_symm_apply]

private def composeIso {P : PrincipalBundle G X T} {Q : PrincipalBundle G X E}
    {V : PrincipalBundle G X D} (i : PrincipalIso P Q) (j : PrincipalIso Q V) :
    PrincipalIso P V where
  toHomeomorph := i.toHomeomorph.trans j.toHomeomorph
  over_base z := (j.over_base _).trans (i.over_base z)
  equivariant z g := (congrArg j.toHomeomorph (i.equivariant z g)).trans (j.equivariant _ _)

private theorem cwNum [CWStructure X] (Q : PrincipalBundle G X E) :
    NumerablePrincipal Q := by
  have := CWParacompact.base X
  choose c _ hc using Q.covers
  refine ⟨X, fun x => (c x).baseSet, paracompactNumerable _
    (fun x => (c x).isOpen_baseSet) (fun x => ⟨x,hc x⟩),fun x => ⟨c x,rfl⟩⟩

private theorem transfer [T2Space G] [IsTopologicalGroup G]
    (P : PrincipalBundle G B T) (hp : NumerablePrincipal P)
    (U : PrincipalBundle G (BG G) (EG G)) (pr : U.proj = EG.proj)
    (act : U.action = EG.action G) (hu : NumerablePrincipal U)
    (f : C(B,BG G)) (a : PrincipalMap P U f) (hw : HPi.Spec.weakEquivalence f)
    (W : Type u) [TopologicalSpace W] [CWStructure W] :
    (∀ g k : C(W,B), g.Homotopic k ↔
      Nonempty (PrincipalIso (pullback P g g.continuous) (pullback P k k.continuous))) ∧
    ∀ {V : Type u} [TopologicalSpace V] (Q : PrincipalBundle G W V),
      ∃ g : C(W,B), Nonempty (PrincipalIso Q (pullback P g g.continuous)) := by
  obtain ⟨F,hF,rep⟩ := HWeakLift.free f hw W
  obtain ⟨_,iffIso,onto,_⟩ := Classification.classification G U pr act hu W
  have pull (g : C(W,B)) : Nonempty (PrincipalIso (pullback P g g.continuous)
      (pullback U (f.comp g) (f.comp g).continuous)) := by
    obtain ⟨l,_⟩ := Pull.principal P U g (f.comp g) (ContinuousMap.id W) f a (fun _ => rfl)
    exact ⟨(Associated.iso _ _ l).choose⟩
  constructor
  · intro g k
    refine ⟨Classification.pullHomotopic P hp g k, ?_⟩
    rintro ⟨i⟩
    have h := (iffIso (f.comp g) (f.comp k)).mpr
      ⟨composeIso (reverseIso (pull g).some) (composeIso i (pull k).some)⟩
    have eq := (rep g).trans ((Quotient.sound (s := HWeakLift.Spec.freeSetoid W (BG G)) h).trans
      (rep k).symm)
    exact Quotient.exact (hF.injective eq)
  · intro V _ Q
    obtain ⟨l,_,i,_⟩ := onto Q (cwNum Q)
    obtain ⟨q,eq⟩ := hF.surjective (Quotient.mk _ l)
    obtain ⟨g,rfl⟩ := Quotient.exists_rep q
    have hom : l.Homotopic (f.comp g) := Quotient.exact (eq.symm.trans (rep g))
    obtain ⟨j⟩ := (iffIso l (f.comp g)).mp hom
    exact ⟨g,⟨composeIso i (composeIso j (reverseIso (pull g).some))⟩⟩

end Comparison
open Comparison

theorem comparison : Expected.comparison.{u,v} := by
  intro d G _ _ S L B T _ _ _ P hp ht
  have : T2Space G := S.topologicalManifold.hausdorff
  have := P.group_topology
  obtain ⟨_,_,_,hc,_⟩ := milnor.{u,u} G S L
  have he := BFibration.weak_of_contractible (EG G)
  constructor
  · obtain ⟨U,pr,act,hu,classify,_⟩ := classificationAndGroups G S L
    obtain ⟨f,⟨i⟩⟩ := (classify B).2.2.1 P hp
    let a := coverMap P U f i
    exact transfer P hp U pr act hu f a (weakBase P U hp hu ht he f a)
  · rintro U _ _ hu f ⟨i⟩
    have hw := weakBase P U hp hu ht he f (coverMap P U f i)
    exact ⟨hw,cohomology f hw⟩

end JointTopology.Bundles
