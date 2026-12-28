import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCycleModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFreeCone
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.PrismHomotopy
open P202Specs.UniversalCoefficientsHomology P202Specs.CohomologyPairs
open JointTopology.CycleModel
universe u v
namespace JointTopology.Homotopy.C2_4

local notation "Kℤ" => chainFunctor ℤ ℤ

private lemma cycle_iff (P : Pair.{u}) (n : ℕ) (c : Chains ℤ P.space n) :
    RelativeCycle P n c ↔ (nonnegative ℤ ℤ P).d n (n-1) ((projection Kℤ P).f n c) = 0 := by
  cases n with
  | zero =>
    rw [(nonnegative ℤ ℤ P).shape 0 (0-1) (by decide)]
    exact iff_of_true trivial rfl
  | succ n =>
    change (∀ s ∈ (boundary ℤ ℤ P.space n c).support, InSubspace P n s) ↔
      (nonnegative ℤ ℤ P).d (n+1) n ((projection Kℤ P).f (n+1) c) = 0
    rw [← ModuleCat.comp_apply, Hom.comm, ModuleCat.comp_apply]
    obtain ⟨e, he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ P n
    rw [← e.map_eq_zero_iff, he]
    constructor
    · intro h
      ext s
      change (show Chains ℤ P.space n from boundary ℤ ℤ P.space n c) s.val = 0
      exact Finsupp.notMem_support_iff.mp (fun hs => s.property (h s.val hs))
    · intro h s hs
      by_contra hn
      exact Finsupp.mem_support_iff.mp hs (DFunLike.congr_fun h ⟨s, hn⟩)

open P202.PrismHomotopy in
private lemma nullMap (P Q : Pair.{u}) (f : Q ⟶ P) (g : C(Q.space,P.space))
    (hg : Set.range g ⊆ P.subspace) (H : ContinuousMap.HomotopicRel f.map.hom g Q.subspace) :
    Nonempty (Homotopy (relativeMap Kℤ f) 0) := by
  obtain ⟨H⟩ := H
  let b : Q ⟶ P := ⟨TopCat.ofHom g, fun x _ => hg ⟨x,rfl⟩⟩
  let B : PairHomotopy f b := ⟨H.toHomotopy, fun t x => by
    change H (t,x.val) ∈ P.subspace
    rw [H.eq_snd t x.property]
    exact hg ⟨_,rfl⟩⟩
  have hb : relativeMap Kℤ b = 0 := by
    let l : Q.space ⟶ P.sub := TopCat.ofHom
      ⟨fun x => ⟨g x, hg ⟨x,rfl⟩⟩, g.continuous.subtype_mk _⟩
    rw [← cancel_epi (projection Kℤ Q), projection_map, comp_zero,
      show b.map = l ≫ P.inclusion from rfl, Functor.map_comp, Category.assoc]
    rw [show (chainFunctor ℤ ℤ).map P.inclusion ≫ projection Kℤ P = 0 from cokernel.condition _, comp_zero]
  rw [← hb]
  exact ⟨(quotientPrism Kℤ (f := f) (g := b) (chainPrism ℤ ℤ B.homotopy)
    (chainPrism ℤ ℤ (restrictHomotopy B)) (chainPrism_subspace ℤ ℤ B)).symm⟩

private lemma relativeAcyclic (P : Pair.{u}) [HCG.Spec.Generated P.space]
    (hw : HPi.Spec.weakEquivalence P.inclusion.hom) : (nonnegative ℤ ℤ P).Acyclic := by
  obtain ⟨hc, hp⟩ := (HRelWeak.vanishing P.subspace).mp hw
  intro n
  rw [exactAt_iff' _ (n+1) n (n-1) (by simp) (by cases n <;> simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro y hy
  change (nonnegative ℤ ℤ P).d n (n-1) y = 0 at hy
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((projection Kℤ P).f n)).mp inferInstance y
  obtain ⟨Q, cw, L, f, z, _, hL, _, hz, he⟩ :=
    represent P n c ((cycle_iff P n c).mpr hy)
  obtain ⟨g,hg,H⟩ := C2_1.compression Q.space L P.space P.subspace f.map.hom
    (hL.symm ▸ f.mapsTo) (fun k => hc _) (fun m _ _ a _ => hp m a)
  rw [hL] at H
  obtain ⟨T⟩ := nullMap P Q f g hg H
  let x := (projection Kℤ Q).f n z
  have hx : (nonnegative ℤ ℤ Q).d n (n-1) x = 0 := (cycle_iff Q n z).mp hz
  refine ⟨T.hom n (n+1) x, ?_⟩
  have h := T.comm n
  rw [dNext_nat, prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
    zero_f, add_zero] at h
  have h' := congrArg ModuleCat.Hom.hom h
  have hh := DFunLike.congr_fun h' x
  change (relativeMap Kℤ f).f n x =
    T.hom (n-1) n ((nonnegative ℤ ℤ Q).d n (n-1) x) +
    (nonnegative ℤ ℤ P).d (n+1) n (T.hom n (n+1) x) at hh
  rw [hx, map_zero, zero_add] at hh
  change (nonnegative ℤ ℤ P).d (n+1) n _ = (projection Kℤ P).f n c
  rw [← hh, ← he]
  have heq := congrArg (fun r => r.f n) (projection_map Kℤ f)
  exact congrArg (fun r : (complex ℤ ℤ Q.space).X n ⟶ (nonnegative ℤ ℤ P).X n => r z) heq

private lemma inclusionQuasi (P : Pair.{u}) [HCG.Spec.Generated P.space]
    (hw : HPi.Spec.weakEquivalence P.inclusion.hom) : QuasiIso (inclusion Kℤ P) := by
  have h := relativeAcyclic P hw
  have hs : (sequence Kℤ P).ShortExact :=
    (shortExact_iff_degreewise_shortExact _).mpr
      (P202.RelativeSingularChains.sequence_shortExact Kℤ P)
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (homologyMap (inclusion Kℤ P) n) :=
    (hs.homology_exact₁ (n+1) n rfl).mono_g ((h (n+1)).isZero_homology.eq_of_src _ _)
  have he : Epi (homologyMap (inclusion Kℤ P) n) :=
    (hs.homology_exact₂ n).epi_f ((h n).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
open P202Specs.Topology

private lemma inverseQuasi {f : C(X,Y)} (h : HasHomotopyInverse f) :
    QuasiIso (chainMap ℤ ℤ (TopCat.ofHom f)) := by
  obtain ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩ := h
  apply homotopyEquivalences_le_quasiIso _ _
  refine ⟨⟨_, chainMap ℤ ℤ (TopCat.ofHom g), ?_, ?_⟩, rfl⟩
  · rw [← Functor.map_comp, ← (chainFunctor ℤ ℤ).map_id (TopCat.of X)]
    exact (P202.PrismHomotopy.chainPrism ℤ ℤ h₁).symm
  · rw [← Functor.map_comp, ← (chainFunctor ℤ ℤ).map_id (TopCat.of Y)]
    exact (P202.PrismHomotopy.chainPrism ℤ ℤ h₂).symm

private lemma compQuasi (f : C(X,Y)) (g : C(Y,Z))
    (hf : QuasiIso (chainMap ℤ ℤ (TopCat.ofHom f)))
    (hg : QuasiIso (chainMap ℤ ℤ (TopCat.ofHom g))) :
    QuasiIso (chainMap ℤ ℤ (TopCat.ofHom (g.comp f))) := by
  change QuasiIso ((chainFunctor ℤ ℤ).map (TopCat.ofHom f ≫ TopCat.ofHom g))
  rw [Functor.map_comp]
  exact quasiIso_comp _ _

private lemma embeddingQuasi [HCG.Spec.Generated Y] (f : C(X,Y))
    (he : Topology.IsEmbedding f) (hw : HPi.Spec.weakEquivalence f) :
    QuasiIso (chainMap ℤ ℤ (TopCat.ofHom f)) := by
  let P : Pair := ⟨TopCat.of Y, Set.range f⟩
  let e : C(X,P.sub) := ⟨he.toHomeomorph, he.toHomeomorph.continuous⟩
  let d : C(P.sub,X) := ⟨he.toHomeomorph.symm, he.toHomeomorph.symm.continuous⟩
  have hi : HasHomotopyInverse e := by
    refine ⟨d, ?_, ?_⟩
    · rw [show d.comp e = ContinuousMap.id X by
        ext x; exact he.toHomeomorph.symm_apply_apply x]
    · rw [show e.comp d = ContinuousMap.id P.sub by
        apply ContinuousMap.ext; exact he.toHomeomorph.apply_symm_apply]
  exact compQuasi e P.inclusion.hom (inverseQuasi hi)
    (inclusionQuasi P ((HWeakLaws.twoOfThree e P.inclusion.hom).2.2
      (HWeakLaws.ofHomotopyInverse hi) hw))

open private embedding from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
open HReplacements.Spec HCG
open scoped unitInterval

private lemma weakQuasi [HCG.Spec.Generated X] [HCG.Spec.Generated Y]
    (f : C(X,Y)) (hw : HPi.Spec.weakEquivalence f) :
    QuasiIso (chainMap ℤ ℤ (TopCat.ofHom f)) := by
  obtain ⟨⟨gen,hi,_⟩, eq, hj,hp,hpj,H,h0,h1,_⟩ := HCylinder.factor.{u,u} f
  let i : C(X,cylinder f) := ⟨_,hi⟩
  let p : C(cylinder f,Y) := ⟨_,hp⟩
  let j : C(Y,cylinder f) := ⟨_,hj⟩
  have hr : HasHomotopyInverse p := by
    refine ⟨j, ContinuousMap.Homotopic.symm ⟨?_⟩, ?_⟩
    · exact ⟨⟨fun z => H (forgetK.symm (z.2,z.1)),
        H.continuous.comp ((HCGMaps.product (cylinder f) I).comp continuous_swap)⟩, h0, h1⟩
    · rw [show p.comp j = ContinuousMap.id Y from ContinuousMap.ext hpj]
  have ef : p.comp i = f := ContinuousMap.ext eq
  rw [← ef] at hw ⊢
  exact compQuasi i p (embeddingQuasi i (embedding f)
    ((HWeakLaws.twoOfThree i p).2.1 (HWeakLaws.ofHomotopyInverse hr) hw)) (inverseQuasi hr)

private lemma projChains (T : TopCat.{u}) (n : ℕ) : Projective ((complex ℤ ℤ T).X n) := by
  exact ModuleCat.projective_of_free (Finsupp.basisSingleOne (R := ℤ) (ι := Simplex T n))

private lemma coefficients {L M : ChainComplex (ModuleCat.{u} ℤ) ℕ}
    (F : L ⟶ M) (h : homotopyEquivalences _ _ F) (A : Type v) [AddCommGroup A] (n : ℕ) :
    IsIso (homologyMap (((tensorFunctor ℤ A).mapHomologicalComplex _).map F) n) ∧
    IsIso (homologyMap ((dualComplexFunctor ℤ A (.down ℕ)).map F.op) n) := by
  constructor
  · apply (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    have q : QuasiIso (((tensorFunctor ℤ A).mapHomologicalComplex _).map F) :=
      homotopyEquivalences_le_quasiIso _ _ _
        ((tensorFunctor ℤ A).homotopyEquivalences_mapHomologicalComplex_map F h)
    exact q.quasiIsoAt n
  · apply (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    suffices q : QuasiIso ((dualComplexFunctor ℤ A (.down ℕ)).map F.op) from q.quasiIsoAt n
    apply homotopyEquivalences_le_quasiIso _ _
    obtain ⟨e,rfl⟩ := h
    apply (dualFunctor ℤ A).homotopyEquivalences_mapHomologicalComplex_map
    refine ⟨⟨_, (opFunctor _ (.down ℕ)).map e.inv.op, ?_, ?_⟩, rfl⟩
    · exact e.homotopyInvHomId.op
    · exact e.homotopyHomInvId.op

theorem weakHomology : Spec.weakHomology.{u,v} := by
  intro X Y _ _ _ _ f hw F
  let := projChains (TopCat.of X)
  let := projChains (TopCat.of Y)
  have h := HFreeCone.equivalence F (weakQuasi f hw)
  exact ⟨h, coefficients F h⟩

end JointTopology.Homotopy.C2_4
