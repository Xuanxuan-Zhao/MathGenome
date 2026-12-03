import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.RingPlusModel
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.WhiteheadLemma
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.CoverHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusExtension
import Mathlib.Algebra.Homology.HomologySequence
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Topology
open P202Specs.Topology P202Specs.RelativeSingularChains P202Specs.ChainLES
open P202Specs.SingularChains P202.Cellular
open scoped MonoidAlgebra

namespace KTheoryFoundations.Plus

open PlusCellModelSpec PlusExtensionSpec RingPlusModelSpec
open CoverSpec CoverHomologySpec GroupClassifyingSpec

universe u v

/-- The group in degree `n + 1` at the original vertex of the ring plus pair. -/
abbrev plusK {R : Type u} [Ring R] (X : PlusPair R) (n : ℕ) : Type u :=
  RingPlusModelSpec.plusK X n

section SingularPair

variable {X Y E : TopCat.{u}} (f : C(X, Y)) (p : C(E, Y))
variable {D : Type u} [Group D] (a : D →* deck p) (A : Set Y)

private def pullbackPreimage (hf : IsEmbedding f) (hA : A = range f) :
    CoverPullback f p ≃ₜ (p ⁻¹' A : Set E) where
  toFun z := ⟨z.val.2, hA ▸ ⟨z.val.1, z.property.symm⟩⟩
  invFun z :=
    let y : range f := ⟨p z.val, hA ▸ z.property⟩
    ⟨(hf.toHomeomorph.symm y, z.val),
      (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply y)).symm⟩
  left_inv z := by
    apply Subtype.ext
    refine Prod.ext (hf.injective ?_) rfl
    exact (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply
      ⟨p z.val.2, ⟨z.val.1, z.property.symm⟩⟩)).trans z.property
  right_inv _ := rfl
  continuous_toFun := (pullbackLift f p).continuous.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (hf.toHomeomorph.symm.continuous.comp
      ((p.continuous.comp continuous_subtype_val).subtype_mk _)).prodMk
        continuous_subtype_val

private def relativeProjection : absoluteCoverChains p a ⟶ singularChains p a A :=
  representedChainMap (projection (ordinaryFunctor ℤ ℤ) (liftedPair p A)) (fun q =>
    (projection_map (ordinaryFunctor ℤ ℤ) ((liftedPairAction p a A q).asHom)).symm)

private def pullbackPreimageIso (hf : IsEmbedding f) (hA : A = range f) :
    TopCat.of (CoverPullback f p) ≅ (liftedPair p A).sub :=
  TopCat.isoOfHomeo (pullbackPreimage f p A hf hA)

private lemma pullback_inclusion (hf : IsEmbedding f) (hA : A = range f) :
    (pullbackPreimageIso f p A hf hA).hom ≫ (liftedPair p A).inclusion =
      TopCat.ofHom (pullbackLift f p) := rfl

private def coverPairSequence (hf : IsEmbedding f) (hA : A = range f) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℤ[D]) ℤ) :=
  ShortComplex.mk (pullbackChainMap f p a) (relativeProjection p a A) (by
    have heq : (ordinaryFunctor ℤ ℤ).map (TopCat.ofHom (pullbackLift f p)) ≫
        projection (ordinaryFunctor ℤ ℤ) (liftedPair p A) = 0 := by
      rw [← pullback_inclusion f p A hf hA, Functor.map_comp, Category.assoc]
      rw [cokernel.condition, comp_zero]
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun F => F.f i x) heq)

private theorem coverPairSequence_exact (hf : IsEmbedding f) (hA : A = range f) :
    DegreewiseShortExact (coverPairSequence f p a A hf hA) := by
  intro i
  let T := (sequence (ordinaryFunctor ℤ ℤ) (liftedPair p A)).map
    (HomologicalComplex.eval (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) i)
  -- The underlying integral sequence is the singular sequence of the cover pair.
  have hT : T.ShortExact :=
    P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ (liftedPair p A) i
  let e := (ordinaryFunctor ℤ ℤ).mapIso (pullbackPreimageIso f p A hf hA)
  have he : e.hom ≫ inclusion (ordinaryFunctor ℤ ℤ) (liftedPair p A) =
      (ordinaryFunctor ℤ ℤ).map (TopCat.ofHom (pullbackLift f p)) := by
    change (ordinaryFunctor ℤ ℤ).map (pullbackPreimageIso f p A hf hA).hom ≫
      (ordinaryFunctor ℤ ℤ).map (liftedPair p A).inclusion = _
    rw [← Functor.map_comp, pullback_inclusion]
  have hf_apply (x : (absoluteCoverChains (E := TopCat.of (CoverPullback f p))
      (pullbackProjection f p) ((pullbackDeck f p).comp a)).X i) :
      (pullbackChainMap f p a).f i x = T.f (e.hom.f i x) :=
    (congrArg (fun F => F.f i x) he).symm
  have := hT.mono_f
  have := hT.epi_g
  have hi : Function.Injective T.f := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hepi : Function.Surjective T.g := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have he_bij : Function.Bijective (e.hom.f i) := by
    let e' := (HomologicalComplex.eval (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) i).mapIso e
    exact (ConcreteCategory.isIso_iff_bijective e'.hom).mp inferInstance
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact
    intro x
    change T.g x = 0 ↔ x ∈ range ((pullbackChainMap f p a).f i)
    rw [hex x]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := he_bij.2 y
      exact ⟨z, hf_apply z⟩
    · rintro ⟨z, rfl⟩
      exact ⟨e.hom.f i z, (hf_apply z).symm⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    apply he_bij.1
    apply hi
    exact (hf_apply x).symm.trans (h.trans (hf_apply y))
  · exact (ModuleCat.epi_iff_surjective _).mpr hepi

private theorem tensor_coverPairSequence_exact (hf : IsEmbedding f) (hA : A = range f)
    (hp : IsRegular p a) (M : Type v) [AddCommGroup M] [Module ℤ[D]ᵐᵒᵖ M] :
    let F := (rightTensor ℤ[D] M).mapHomologicalComplex (ComplexShape.down ℤ)
    (ShortComplex.map (coverPairSequence f p a A hf hA) F).ShortExact := by
  let S := coverPairSequence f p a A hf hA
  let T := rightTensor ℤ[D] M
  apply shortExact_of_degreewise_shortExact
  intro i
  -- Relative singular chains are projective in each degree over the group ring.
  have hS := coverPairSequence_exact f p a A hf hA i
  have : Projective ((S.map (eval _ _ i)).X₃) :=
    CoverHomology.singularChains_projective p a hp A i
  exact ((hS.splittingOfProjective).map T).shortExact

end SingularPair

private theorem exact_of_two_cell_degrees (K : ChainComplex (ModuleCat.{u} ℤ) ℤ)
    (h : ∀ i, i ≠ 2 → i ≠ 3 → IsZero (K.X i)) [IsIso (K.d 3 2)] :
    K.Acyclic := by
  intro i
  by_cases hi : i = 2
  · subst i
    rw [K.exactAt_iff' 3 2 1 ((ComplexShape.down ℤ).prev_eq' (by decide))
      ((ComplexShape.down ℤ).next_eq' (by decide))]
    apply (ShortComplex.exact_iff_epi (S := K.sc' 3 2 1) ?_).2
    · change Epi (K.d 3 2)
      infer_instance
    · exact (h 1 (by decide) (by decide)).eq_of_tgt _ _
  by_cases hj : i = 3
  · subst i
    rw [K.exactAt_iff' 4 3 2 ((ComplexShape.down ℤ).prev_eq' (by decide))
      ((ComplexShape.down ℤ).next_eq' (by decide))]
    apply (ShortComplex.exact_iff_mono (S := K.sc' 4 3 2) ?_).2
    · change Mono (K.d 3 2)
      infer_instance
    · exact (h 4 (by decide) (by decide)).eq_of_src _ _
  exact ExactAt.of_isZero (h i hi hj)

private theorem relativeCellular_acyclic {Y E : TopCat.{u}} (p : C(E, Y))
    {D J : Type u} [Group D] (a : D →* deck p) [CWStructure Y] (A : Subcomplex Y)
    (b₂ : Module.Basis J ℤ[D] ((cellularChains p a A).X 2))
    (b₃ : Module.Basis J ℤ[D] ((cellularChains p a A).X 3))
    (hboundary : ∀ j, cellularBoundary p a A 2 (b₃ j) = b₂ j)
    (hzero : ∀ n, n ≠ 2 → n ≠ 3 → IsZero ((cellularChains p a A).X n))
    (M : Type v) [AddCommGroup M] [Module ℤ[D]ᵐᵒᵖ M] :
    (localCellularChainsInt p a A M).Acyclic := by
  let C := cellularChains p a A
  let L := cellularIntegralGraded p a A
  -- The differential is the transport of the identity between the two bases.
  have hd : IsIso (C.d 3 2) := by
    let e := b₃.repr.trans b₂.repr.symm
    have he : C.d 3 2 = e.toModuleIso.hom := by
      apply ModuleCat.hom_ext
      apply b₃.ext
      intro j
      change cellularBoundary p a A 2 (b₃ j) = b₂.repr.symm (b₃.repr (b₃ j))
      rw [hboundary j, Module.Basis.repr_self, Module.Basis.repr_symm_single_one]
    rw [he]
    infer_instance
  have hL : IsIso (L.d 3 2) := by
    change IsIso ((C.extend (degreeEmbedding 0)).d 3 2)
    rw [C.extend_d_eq (degreeEmbedding 0)
      (show (degreeEmbedding 0).f 3 = 3 by rfl) (show (degreeEmbedding 0).f 2 = 2 by rfl)]
    infer_instance
  let F := rightTensor ℤ[D] M
  have : IsIso ((localCellularChainsInt p a A M).d 3 2) := F.map_isIso (L.d 3 2)
  apply exact_of_two_cell_degrees
  intro i h₂ h₃
  apply F.map_isZero
  change IsZero (L.X i)
  cases i with
  | ofNat n =>
    exact (hzero n (by rintro rfl; exact h₂ rfl)
      (by rintro rfl; exact h₃ rfl)).of_iso (cellularDegreeIso p a A n)
  | negSucc n =>
    exact isZero_extend_X _ _ _ (fun k hk => by
      change (0 : ℤ) + (k : ℤ) = Int.negSucc n at hk
      omega)

private theorem relabel_regular {Y E : TopCat.{u}} (p : C(E, Y))
    {D D' : Type u} [Group D] [Group D'] (a : D' →* deck p)
    (e : D ≃* D') (h : IsRegular p a) :
    IsRegular p (a.comp e.toMonoidHom) := by
  refine ⟨h.1, ?_⟩
  intro y x x'
  obtain ⟨q, hq, hu⟩ := h.2 y x x'
  refine ⟨e.symm q, ?_, ?_⟩
  · change deckFiber p y (a (e (e.symm q))) x = x'
    rw [e.apply_symm_apply]
    exact hq
  · intro b hb
    apply e.injective
    rw [e.apply_symm_apply]
    exact hu (e b) hb

open private plusInclusion_induced from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusExtension

set_option maxHeartbeats 1200000 in
/-- The based ring plus model and the homology isomorphism for its inclusion. -/
theorem ringPlusModel : RingPlusModelSpec.ringPlusModel.{u,v} := by
  refine ⟨KTheoryFoundations.Plus.plusPairExists, ?_⟩
  intro R _ X
  let := X.normal
  refine ⟨X.connected, plusInclusion_induced X, ?_, ?_⟩
  · refine ⟨(higherPiOneEquiv X.point).trans
      (X.piPlus.symm.trans (KOne.equivElementaryQuotient R).symm), ?_⟩
    intro g
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, plusInclusion_induced X]
    apply (KOne.equivElementaryQuotient R).injective
    rw [MulEquiv.apply_symm_apply]
    exact (X.piPlus.symm_apply_apply (QuotientGroup.mk' (P R) g)).trans
      (KOne.equivElementaryQuotient_of g).symm
  · intro M _ _ i
    let := X.bgCW
    let := X.twoCW.cw
    let := X.threeCW.cw
    let p := X.universalPlus.projection.map
    let a := (X.piPlus.trans X.universalPlus.deckEquiv).toMonoidHom
    let F := (rightTensor ℤ[Q R] M).mapHomologicalComplex (ComplexShape.down ℤ)
    have hf : IsEmbedding X.incl :=
      X.threeCW.oldEmbedding.isEmbedding.comp X.twoCW.oldEmbedding.isEmbedding
    have hp : IsRegular p a := relabel_regular p X.universalPlus.deckEquiv.toMonoidHom
      X.piPlus X.universalPlus.regular
    have hS := tensor_coverPairSequence_exact X.incl p a X.original.carrier
      hf X.original_carrier hp M
    have hrel := relativeCellular_acyclic p a X.original X.twoBasis.basis
      X.threeBasis.basis X.boundary_eq X.otherCellsZero M
    obtain ⟨e⟩ := CoverHomology.localHomologyComparison p a hp
      X.original M i
    obtain ⟨e'⟩ := CoverHomology.localHomologyComparison p a hp
      X.original M (i + 1)
    have hz := (hrel i).isZero_homology.of_iso e.symm
    have hz' := (hrel (i + 1)).isZero_homology.of_iso e'.symm
    change IsIso (homologyMap ((ShortComplex.map
      (coverPairSequence X.incl p a X.original.carrier hf X.original_carrier) F).f) i)
    have hm := (hS.homology_exact₁ (i + 1) i (by simp)).mono_g (hz'.eq_of_src _ _)
    have he := (hS.homology_exact₂ i).epi_f (hz.eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _

end KTheoryFoundations.Plus
