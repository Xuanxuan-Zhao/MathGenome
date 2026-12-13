import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSite
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedClosedSubschemes
import Mathlib.AlgebraicGeometry.PullbackCarrier
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SegreClosedImmersion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations
universe u v
noncomputable section
namespace GeoVolumeTwo.MotSite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type u} [Field k]

private abbrev Code (k : Type u) [Field k] :=
  Σ n : ℕ, Σ U : (projectiveSpace (Spec (CommRingCat.of k)) n).left.Opens,
    U.toScheme.IdealSheafData

private def model (c : Code k) : SchemeOverRing k :=
  Over.mk (c.2.2.subschemeι ≫ c.2.1.ι ≫ (projectiveSpace (Spec (CommRingCat.of k)) c.1).hom)

private theorem hasCode (A : Site k) : ∃ c : Code k, Nonempty (obj A ≅ model c) := by
  have h : smProperty k (obj A) := ((fromSkeleton _).obj A).property
  obtain ⟨n, i, hi⟩ := h.2.2.2
  refine ⟨⟨n, i.left.coborderRange, i.left.liftCoborder.ker⟩,
    ⟨Over.isoMk (asIso i.left.liftCoborder.toImage) ?_⟩⟩
  change i.left.liftCoborder.toImage ≫ i.left.liftCoborder.imageι ≫
    i.left.coborderRange.ι ≫ _ = _
  rw [← Category.assoc, Scheme.Hom.toImage_imageι, ← Category.assoc,
    Scheme.Hom.liftCoborder_ι, Over.w]

theorem smallSite : Specs.GeoVolumeTwo.MotSite.smallSite.{u} := by
  intro k _
  choose c hc using (hasCode (k := k))
  have hs : Small.{u} (Site k) := by
    apply small_of_injective (f := c)
    intro A B e
    apply skeleton_skeletal (Sm k)
    exact ⟨(forgetSite k).preimageIso ((hc A).some ≪≫
      eqToIso (congrArg model e) ≪≫ (hc B).some.symm)⟩
  exact ⟨(essentiallySmall_iff _).mpr ⟨hs, inferInstance⟩, hs, skeleton_isSkeleton _⟩

private lemma liftField {X : Scheme.{u}} {K : Type u} [Field K]
    (a : Spec (CommRingCat.of K) ⟶ X) :
    ∃ (x : X) (b : Spec (CommRingCat.of K) ⟶ Spec (X.residueField x)),
      b ≫ X.fromSpecResidueField x = a := by
  obtain ⟨⟨x, b⟩, h⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective a
  exact ⟨x, Spec.map b, h⟩

theorem covers : Specs.GeoVolumeTwo.MotSite.covers.{u,v} := by
  intro ι X T Y p f h
  have := h.1
  refine ⟨fun i => inferInstance, fun x => ?_⟩
  obtain ⟨z, b, hb⟩ := liftField (T.fromSpecResidueField x ≫ f)
  obtain ⟨i, a, ha⟩ := h.2 z
  exact ⟨i, pullback.lift (b ≫ a) (T.fromSpecResidueField x)
    (by rw [Category.assoc, ha, hb]), pullback.lift_snd _ _ _⟩

theorem complement : Specs.GeoVolumeTwo.MotSite.complement.{u} := by
  intro X U V Z _ j p i hi h
  refine ⟨fun e => ⟨e.1, e.2.1, e.2.2 Z i hi⟩, ?_⟩
  rintro ⟨hj, hp, he⟩
  refine ⟨hj, hp, fun T _ t ht => ?_⟩
  obtain ⟨a, rfl⟩ := h T t ht
  rw [← pullbackLeftPullbackSndIso_inv_snd_snd p i a]
  infer_instance

theorem squareCover : Specs.GeoVolumeTwo.MotSite.squareCover.{u} := by
  intro X U V j p h x
  have := h.1
  let t := X.fromSpecResidueField x
  by_cases hx : x ∈ Set.range j
  · have hs : Set.range t ⊆ Set.range j := by
      rw [Scheme.range_fromSpecResidueField]
      exact Set.singleton_subset_iff.mpr hx
    exact .inl ⟨_, IsOpenImmersion.lift_fac j t hs⟩
  · have := h.2.2 _ t (by simpa [t] using fun _ : Spec (X.residueField x) => hx)
    exact .inr ⟨inv (pullback.snd p t) ≫ pullback.fst p t, by
      rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

private theorem qp {X Y T : SchemeOverRing k} (p : Y ⟶ X) (f : T ⟶ X)
    (hy : smProperty k Y) (ht : smProperty k T) :
    ∃ (n : ℕ) (i : change p f ⟶ projectiveSpace (Spec (CommRingCat.of k)) n),
      IsImmersion i.left := by
  obtain ⟨m, i, hi⟩ := hy.2.2.2
  obtain ⟨n, j, hj⟩ := ht.2.2.2
  let S := Spec (CommRingCat.of k)
  let r := Specs.SchemeFoundations.SegreClosedImmersion.dimension m n
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts S m
  obtain ⟨D⟩ := RelativeProjectiveSpace.standardCharts S n
  obtain ⟨E⟩ := RelativeProjectiveSpace.standardCharts S r
  obtain ⟨_, _, _, s, _, _, _, _, hs⟩ := SegreClosedImmersion.construction C D E
  have : IsClosedImmersion s.left := SegreClosedImmersion.closedImmersion C D E s hs
  have e₁ : p.left ≫ X.hom = i.left ≫ (projectiveSpace S m).hom :=
    (Over.w p).trans (Over.w i).symm
  have e₂ : f.left ≫ X.hom = j.left ≫ (projectiveSpace S n).hom :=
    (Over.w f).trans (Over.w j).symm
  let a := pullback.mapDesc p.left f.left X.hom
  let b := pullback.map (p.left ≫ X.hom) (f.left ≫ X.hom)
    (projectiveSpace S m).hom (projectiveSpace S n).hom i.left j.left (𝟙 S)
    ((Category.comp_id _).trans e₁) ((Category.comp_id _).trans e₂)
  have hb : IsImmersion b := MorphismProperty.pullbackMap (P := @IsImmersion) hi hj e₁ e₂
  refine ⟨r, Over.homMk (a ≫ b ≫ s.left) ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, Over.w s]
    change a ≫ b ≫ pullback.fst _ _ ≫ (projectiveSpace S m).hom =
      pullback.snd p.left f.left ≫ T.hom
    unfold b a pullback.mapDesc
    simp only [pullback.map, pullback.lift_fst_assoc, Category.assoc, Category.comp_id]
    rw [← e₁, ← Category.assoc, pullback.condition, Category.assoc, Over.w f]
  · change IsImmersion (a ≫ b ≫ s.left)
    infer_instance

theorem stable : Specs.GeoVolumeTwo.MotSite.stable.{u} := by
  intro k _ X Y T p f _ hy ht hp
  have := hy.2.1
  have := hy.2.2.1
  have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : IsNoetherian Y.left := { __ := LocallyOfFiniteType.isLocallyNoetherian Y.hom }
  have := ht.1
  have := ht.2.1
  have := ht.2.2.1
  refine ⟨?_, ?_, ?_, qp p f hy ht⟩ <;>
    dsimp only [change, Over.mk_hom] <;> infer_instance

private lemma elementaryChange {X U V T : Scheme.{u}} (j : U ⟶ X) (p : V ⟶ X)
    (f : T ⟶ X) (h : Elementary j p) :
    Elementary (pullback.snd j f) (pullback.snd p f) := by
  have := h.1
  have := h.2.1
  refine ⟨inferInstance, inferInstance, fun Z _ t ht => ?_⟩
  have he := h.2.2 Z (t ≫ f) (fun z => by
    specialize ht z
    rw [IsOpenImmersion.range_pullbackSnd] at ht
    exact ht)
  rw [← pullbackLeftPullbackSndIso_hom_snd p f t]
  infer_instance

theorem squares : Specs.GeoVolumeTwo.MotSite.squares.{u} := by
  intro k _ X U V T j p f hx hu hv ht h
  have := h.1
  have hj := stable j f hx hu ht inferInstance
  have hp := stable p f hx hv ht h.2.1
  have e : Elementary (changedMap j f).left (changedMap p f).left :=
    elementaryChange _ _ _ h
  have := e.1
  exact ⟨stable j p hx hu hv inferInstance, hj, hp, e,
    stable _ _ ht hj hp inferInstance⟩

private lemma good (A : Site k) : smProperty k (obj A) := ((fromSkeleton _).obj A).property

private lemma arrow_comp {X Y Z : Site k} (a : X ⟶ Y) (b : Y ⟶ Z) :
    arrow (a ≫ b) = arrow a ≫ arrow b := by
  unfold arrow
  rw [Functor.map_comp, Over.comp_left]

private lemma pullStable {X T : Site k} {R : Sieve X} (f : T ⟶ X)
    (h : CoversSieve X R) : CoversSieve T (R.pullback f) := by
  intro x
  obtain ⟨z, b, hb⟩ := liftField ((obj T).left.fromSpecResidueField x ≫ arrow f)
  obtain ⟨Y, p, hr, hp, a, ha⟩ := h z
  let F := forgetSite k
  let D := change (F.map p) (F.map f)
  have hd : smProperty k D := stable _ _ (good X) (good Y) (good T) hp
  let B : Sm k := ⟨D, hd⟩
  let A := toSkeleton B
  let e : obj A ≅ D := (smProperty k).ι.mapIso (fromSkeletonToSkeletonIso B)
  let d : D ⟶ obj Y := Over.homMk (pullback.fst (arrow p) (arrow f)) (by
    change pullback.fst _ _ ≫ (obj Y).hom = pullback.snd _ _ ≫ (obj T).hom
    rw [← Over.w (F.map p), ← Over.w (F.map f), ← Category.assoc,
      ← Category.assoc, pullback.condition])
  let g : A ⟶ T := F.preimage (e.hom ≫ changedMap (F.map p) (F.map f))
  let l : A ⟶ Y := F.preimage (e.hom ≫ d)
  have hg : arrow g = e.hom.left ≫ pullback.snd (arrow p) (arrow f) := by
    change (F.map (F.preimage _)).left = _
    rw [Functor.map_preimage]
    rfl
  have hl : arrow l = e.hom.left ≫ pullback.fst (arrow p) (arrow f) := by
    change (F.map (F.preimage _)).left = _
    rw [Functor.map_preimage]
    rfl
  refine ⟨A, g, ?_, ?_, ?_⟩
  · change R (g ≫ f)
    have eq : g ≫ f = l ≫ p := by
      apply F.map_injective
      apply Over.OverMorphism.ext
      change arrow (g ≫ f) = arrow (l ≫ p)
      rw [arrow_comp, arrow_comp, hg, hl, Category.assoc, Category.assoc, pullback.condition]
    rw [eq]
    exact R.downward_closed hr l
  · rw [hg]
    infer_instance
  · let w := pullback.lift (b ≫ a) ((obj T).left.fromSpecResidueField x)
      (show (b ≫ a) ≫ arrow p = _ ≫ arrow f by rw [Category.assoc, ha, hb])
    refine ⟨w ≫ e.inv.left, ?_⟩
    rw [hg, Category.assoc, ← Category.assoc e.inv.left, ← Over.comp_left,
      e.inv_hom_id, Over.id_left, Category.id_comp]
    exact pullback.lift_snd _ _ _

theorem topology : Specs.GeoVolumeTwo.MotSite.topology.{u} := by
  intro k _
  refine ⟨{ sieves := fun X => {R | CoversSieve X R}
            top_mem' := ?_
            pullback_stable' := fun _ _ _ f h => pullStable f h
            transitive' := ?_ }, fun _ _ => Iff.rfl⟩
  · intro X x
    have e : arrow (𝟙 X) = 𝟙 _ := by rfl
    exact ⟨X, 𝟙 X, trivial, by rw [e]; infer_instance,
      _, by rw [e, Category.comp_id]⟩
  · intro X R h S hs x
    obtain ⟨Y, f, hr, hf, a, ha⟩ := h x
    obtain ⟨y, b, hb⟩ := liftField a
    obtain ⟨Z, g, hg, he, c, hc⟩ := hs hr y
    refine ⟨Z, g ≫ f, hg, by rw [arrow_comp]; infer_instance, b ≫ c, ?_⟩
    rw [arrow_comp, Category.assoc, ← Category.assoc c, hc, ← Category.assoc, hb, ha]

open Specs.SchemeFoundations.ReducedClosedSubschemes in
theorem elementary_iff_reducedComplement {X U V : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (p : V ⟶ X) :
    Elementary j p ↔ Etale p ∧ IsIso (pullback.snd p
      (reducedClosedImmersion X ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩)) := by
  let W : TopologicalSpace.Closeds X :=
    ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let i := reducedClosedImmersion X W
  obtain ⟨hr, hc, hi, _⟩ := ReducedClosedSubschemes.reduced_closed_structure X W
  have h : Set.range i = (Set.range j)ᶜ := hi
  have hz (z) : i z ∉ Set.range j := by
    change i z ∈ (Set.range j)ᶜ
    rw [← h]
    exact Set.mem_range_self z
  rw [complement j p i hz ?_, and_iff_right (inferInstance : IsOpenImmersion j)]
  intro T _ t ht
  have : Surjective (pullback.snd i t) := by
    constructor
    rw [← Set.range_eq_univ, Scheme.Pullback.range_snd, h]
    exact Set.eq_univ_of_forall ht
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i t)
  exact ⟨inv (pullback.snd i t) ≫ pullback.fst i t, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem coversSieve_iff_family {X : Site k} (R : Sieve X) :
    CoversSieve X R ↔ ∃ (ι : Type u) (Y : ι → Site k) (p : ∀ i, Y i ⟶ X),
      (∀ i, R (p i)) ∧ Cover (fun i => arrow (p i)) := by
  constructor
  · intro h
    unfold CoversSieve at h
    choose Y p hp he a ha using h
    exact ⟨(obj X).left, Y, p, hp, he, fun x => ⟨x, a x, ha x⟩⟩
  · rintro ⟨ι, Y, p, hp, he, hs⟩ x
    obtain ⟨i, a, ha⟩ := hs x
    exact ⟨Y i, p i, hp i, he i, a, ha⟩
end GeoVolumeTwo.MotSite
