import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBasis
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesOpen
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.AlgebraicGeometry.Sites.Proetale

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe v u
noncomputable section
namespace GeoVolumeTwo.EtaBasis
set_option maxHeartbeats 800000

theorem affineSmall : Specs.GeoVolumeTwo.EtaBasis.affineSmall.{u} := by
  intro X
  infer_instance

theorem affineComparison : Specs.GeoVolumeTwo.EtaBasis.affineComparison.{v,u} := by
  intro X A _ _
  exact Functor.isEquivalence_of_isOneHypercoverDense.{u} _ _ _ _

theorem sheafification : Specs.GeoVolumeTwo.EtaBasis.sheafification.{u} := by
  intro X R _
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem abelianStructure : Specs.GeoVolumeTwo.EtaBasis.abelianStructure.{u} := by
  intro X R _
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem points : Specs.GeoVolumeTwo.EtaBasis.points.{u} := by
  intro X Y
  have : Scheme.etaleTopology.{u}.Subcanonical :=
    .of_le (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
  have : (Scheme.Etale.forget X).IsContinuous X.smallEtaleTopology
      (Scheme.etaleTopology.over X) := by
    have : RepresentablyFlat (Scheme.Etale.forget X) := flat_of_preservesFiniteLimits _
    have : (Scheme.Etale.forget X).LocallyCoverDense (Scheme.etaleTopology.over X) :=
      Scheme.locallyCoverDense_of_le X (P := @Etale.{u}) (Q := @Etale.{u}) le_rfl
    apply Functor.isContinuous_iff_coverPreserving.mpr
    exact Functor.coverPreserving_restrictedTopology
      (Scheme.Etale.forget X) (Scheme.etaleTopology.over X)
  exact (((Scheme.Etale.forget X).sheafPushforwardContinuous (Type u)
    X.smallEtaleTopology (Scheme.etaleTopology.over X)).obj
    ((Scheme.etaleTopology.over X).yoneda.obj Y)).property

private def evalIso {X : Scheme.{u}} {A : Type (u+1)} [Category.{u} A]
    [HasSheafify X.smallEtaleTopology A] {L : Type u ⥤ A} {D : A ⥤ Type u}
    (adj : L ⊣ D) (U : X.Etale) :
    coyoneda.obj (op ((presheafToSheaf X.smallEtaleTopology A).obj (yoneda.obj U ⋙ L))) ≅
    (sheafSections X.smallEtaleTopology A).obj (op U) ⋙ D ⋙ uliftFunctor.{u+1} := by
  let e := (adj.whiskerRight X.Etaleᵒᵖ).comp (sheafificationAdjunction X.smallEtaleTopology A)
  refine NatIso.ofComponents (fun F =>
    (((e.homEquiv (yoneda.obj U) F).trans yonedaEquiv).trans Equiv.ulift.symm).toIso) ?_
  intro F G f
  ext a
  apply congrArg ULift.up
  exact (congrArg (fun t => yonedaEquiv t) (e.homEquiv_naturality_right a f)).trans
    (yonedaEquiv_comp _ _)

theorem evaluationMod : Specs.GeoVolumeTwo.EtaBasis.evaluationMod.{u} := by
  intro X R _ U
  exact ⟨evalIso (ModuleCat.adj R) U⟩

theorem evaluationAb : Specs.GeoVolumeTwo.EtaBasis.evaluationAb.{u} := by
  intro X U
  exact ⟨evalIso AddCommGrpCat.adj U⟩

private lemma qcCover {X : Scheme.{u}} (U : X.Etale) :
    ∃ (ι : Type u) (V : ι → (qcqs X).FullSubcategory)
      (f : ∀ i, (qcqs X).ι.obj (V i) ⟶ U), Sieve.ofArrows _ f ∈ X.smallEtaleTopology U := by
  let C := U.left.affineCover
  let V : C.I₀ → (qcqs X).FullSubcategory := fun i =>
    ⟨Scheme.Etale.mk (C.f i ≫ U.hom), by
      change CompactSpace (C.X i) ∧ QuasiSeparatedSpace (C.X i)
      exact ⟨inferInstance, inferInstance⟩⟩
  refine ⟨_, V, fun i => MorphismProperty.Over.homMk (C.f i) rfl trivial, ?_⟩
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i,y,hy⟩ := C.exists_eq x
  exact Set.mem_iUnion.mpr ⟨i,y,hy⟩

instance qcDense (X : Scheme.{u}) : (qcqs X).ι.IsCoverDense X.smallEtaleTopology where
  is_cover U := by
    obtain ⟨ι,V,f,h⟩ := qcCover U
    refine X.smallEtaleTopology.superset_covering ?_ h
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun i => ⟨⟨V i, 𝟙 _, f i, by simp⟩⟩

theorem qcComparison : Specs.GeoVolumeTwo.EtaBasis.qcComparison.{v,u} := by
  intro X _ _
  refine ⟨qcDense X, ?_⟩
  intro A _ _
  have : (qcqs X).ι.IsOneHypercoverDense.{u} (qcTopology X) X.smallEtaleTopology :=
    Functor.IsOneHypercoverDense.of_hasPullbacks qcCover
  exact Functor.isEquivalence_of_isOneHypercoverDense.{u} _ _ _ _


theorem finiteCovers : Specs.GeoVolumeTwo.EtaBasis.finiteCovers.{u} := by
  intro X _ _ U S
  have : CompactSpace U.obj.left := U.property.1
  constructor
  · obtain ⟨I,V,f,rfl⟩ := S.exists_eq_ofArrows
    rw [qcTopology, Functor.mem_inducedTopology_iff_of_isCoverDense,
      Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
    intro h
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
      (fun i => Set.range (f i).hom.left)
      (fun i => (f i).hom.left.isOpenMap.isOpen_range) h.ge
    let e := (Fintype.equivFin s).symm
    refine ⟨_, fun i => V (e i), fun i => f (e i), fun i =>
      (Sieve.mem_ofArrows_iff ..).mpr ⟨_, 𝟙 _, (Category.id_comp _).symm⟩, ?_⟩
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    exact Set.mem_iUnion.mpr ⟨j, Eq.mpr (congrArg (fun k : s => x ∈ Set.range (f k).hom.left) hj) hx⟩
  · rintro ⟨n,V,f,hf,h⟩
    refine (qcTopology X).superset_covering (S := Sieve.ofArrows V f) ?_ ?_
    · rwa [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    · rw [qcTopology, Functor.mem_inducedTopology_iff_of_isCoverDense,
        Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
      exact h

theorem qcPullbacks : Specs.GeoVolumeTwo.EtaBasis.qcPullbacks.{u} := by
  intro X _ _ U V W f g
  have : CompactSpace U.obj.left := U.property.1
  have : QuasiSeparatedSpace U.obj.left := U.property.2
  have : CompactSpace V.obj.left := V.property.1
  have : QuasiSeparatedSpace V.obj.left := V.property.2
  have : QuasiSeparatedSpace W.obj.left := W.property.2
  let e : (pullback f.hom g.hom).left ≅ pullback f.hom.left g.hom.left :=
    (((IsPullback.of_hasPullback f.hom g.hom).map (Scheme.Etale.forget X)).map
      (Over.forget X)).isoPullback
  exact ⟨e.inv.homeomorph.compactSpace, (quasiSeparatedSpace_congr e.hom.homeomorph).mpr
    (quasiSeparatedSpace_of_quasiSeparated (pullback.fst _ _))⟩

private theorem detect {X : Scheme.{u}} {A : Type (u+1)} [Category.{u} A]
    (D : A ⥤ Type u) [D.Faithful]
    (L : X.Etale → Sheaf X.smallEtaleTopology A)
    (e : ∀ U, Nonempty (coyoneda.obj (op (L U)) ≅
      (sheafSections X.smallEtaleTopology A).obj (op U) ⋙ D ⋙ uliftFunctor.{u+1}))
    {F G : Sheaf X.smallEtaleTopology A} (f g : F ⟶ G)
    (h : ∀ (U : X.AffineEtale) (a : L ((Scheme.AffineEtale.Spec X).obj U) ⟶ F),
      a ≫ f = a ≫ g) [HasLimitsOfSize.{u,u} A] : f = g := by
  let T := (Scheme.AffineEtale.Spec X).sheafPushforwardContinuous A
    (Scheme.AffineEtale.topology X) X.smallEtaleTopology
  have : T.IsEquivalence := affineComparison X A
  apply T.map_injective
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let V := (Scheme.AffineEtale.Spec X).obj U.unop
  obtain ⟨i⟩ := e V
  have he : (coyoneda.obj (op (L V))).map f = (coyoneda.obj (op (L V))).map g := by
    ext a
    exact h U.unop a
  apply (D ⋙ uliftFunctor.{u+1}).map_injective
  exact (NatIso.naturality_1 i f).symm.trans (by rw [he]; exact NatIso.naturality_1 i g)

theorem generatorsMod : Specs.GeoVolumeTwo.EtaBasis.generatorsMod.{u} := by
  intro X R _ F G f g h
  exact detect (forget (ModuleCat.{u} R)) (free R) (evaluationMod X R) f g h

theorem generatorsAb : Specs.GeoVolumeTwo.EtaBasis.generatorsAb.{u} := by
  intro X F G f g h
  exact detect (forget AddCommGrpCat.{u}) freeAb (evaluationAb X) f g h

end GeoVolumeTwo.EtaBasis
