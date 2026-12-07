import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeGluing

/-! The scheme and morphism gluing theorem for open subschemes. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.SchemeGluing (OpenGluingData Realization toChart)

universe u v

namespace SchemeFoundations.SchemeGluing

noncomputable section

variable {I : Type u} {X : I → Scheme.{u}} (D : OpenGluingData X)

private abbrev triple (i j k : I) : (X i).Opens :=
  D.opens i j ⊓ D.opens i k

/-- The transition between the two presentations of a triple intersection. -/
private def tripleMap (i j k : I) :
    (triple D i j k).toScheme ⟶ (triple D j k i).toScheme :=
  (isPullback_opens_inf (D.opens j k) (D.opens j i)).lift
    (D.cocycle i j k).choose
    ((X i).homOfLE inf_le_left ≫ (D.transition i j).hom)
    (D.cocycle i j k).choose_spec.1

@[reassoc]
private lemma tripleMap_fst (i j k : I) :
    tripleMap D i j k ≫ (X j).homOfLE (show triple D j k i ≤ D.opens j k from inf_le_left) =
      (D.cocycle i j k).choose := by
  exact (isPullback_opens_inf (D.opens j k) (D.opens j i)).lift_fst _ _ _

@[reassoc]
private lemma tripleMap_snd (i j k : I) :
    tripleMap D i j k ≫ (X j).homOfLE (show triple D j k i ≤ D.opens j i from inf_le_right) =
      (X i).homOfLE inf_le_left ≫ (D.transition i j).hom := by
  exact (isPullback_opens_inf (D.opens j k) (D.opens j i)).lift_snd _ _ _

private lemma tripleMap_ι (i j k : I) :
    tripleMap D i j k ≫ (triple D j k i).ι = toChart D.opens D.transition i j k := by
  rw [← (X j).homOfLE_ι (show triple D j k i ≤ D.opens j k from inf_le_left)]
  rw [tripleMap_fst_assoc]
  exact (D.cocycle i j k).choose_spec.1

private lemma tripleMap_toChart (i j k : I) :
    tripleMap D i j k ≫ toChart D.opens D.transition j k i =
      (X i).homOfLE inf_le_right ≫ (D.transition i k).hom ≫ (D.opens k i).ι := by
  rw [toChart, tripleMap_fst_assoc]
  exact (D.cocycle i j k).choose_spec.2

@[reassoc]
private lemma tripleMap_cocycle (i j k : I) :
    tripleMap D i j k ≫ tripleMap D j k i ≫ tripleMap D k i j = 𝟙 _ := by
  rw [← cancel_mono (triple D i j k).ι]
  simp only [Category.assoc, Category.id_comp, tripleMap_ι]
  rw [tripleMap_toChart, tripleMap_snd_assoc]
  simp only [congrArg Iso.hom (D.inverse_transition i j),
    Iso.symm_hom, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]

private abbrev triplePullbackIso (i j k : I) :
    (triple D i j k).toScheme ≅ pullback (D.opens i j).ι (D.opens i k).ι :=
  (isPullback_opens_inf (D.opens i j) (D.opens i k)).isoPullback

private def pullbackTransition (i j k : I) :
    pullback (D.opens i j).ι (D.opens i k).ι ⟶ pullback (D.opens j k).ι (D.opens j i).ι :=
  (triplePullbackIso D i j k).inv ≫ tripleMap D i j k ≫ (triplePullbackIso D j k i).hom

/-- Convert the source's open intersections to the pullbacks in Mathlib's gluing datum. -/
private def glueData : Scheme.GlueData.{u} where
  J := I
  U := X
  V ij := (D.opens ij.1 ij.2).toScheme
  f i j := (D.opens i j).ι
  f_id i := D.self_open i ▸ (X i).topIso.isIso_hom
  t i j := (D.transition i j).hom
  t_id := D.self_transition
  t' := pullbackTransition D
  t_fac i j k := by
    change pullbackTransition D i j k ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (D.transition i j).hom
    simp only [pullbackTransition, Category.assoc, triplePullbackIso,
      IsPullback.isoPullback_hom_snd]
    rw [tripleMap_snd, IsPullback.isoPullback_inv_fst_assoc]
  cocycle i j k := by
    change pullbackTransition D i j k ≫ pullbackTransition D j k i ≫
      pullbackTransition D k i j = 𝟙 _
    simp only [pullbackTransition, Category.assoc, Iso.hom_inv_id_assoc,
      tripleMap_cocycle_assoc, Iso.inv_hom_id]
  f_open _ _ := inferInstance

theorem gluing_exists : Specs.SchemeFoundations.SchemeGluing.gluing_exists := by
  intro I X D
  let A := glueData D
  refine ⟨A.glued, ⟨{
    chart := A.ι
    isOpenImmersion := A.ι_isOpenImmersion
    covers := A.ι_jointly_surjective
    overlap := fun i j => ?_
  }⟩⟩
  exact IsPullback.of_isLimit (A.vPullbackConeIsLimit i j)

private abbrev realizationCover {Z : Scheme.{u}} (G : Realization D Z) : Z.OpenCover.{u} where
  I₀ := I
  X := X
  f := G.chart
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨G.covers, G.isOpenImmersion⟩

theorem overlap_eq_intersection :
    Specs.SchemeFoundations.SchemeGluing.overlap_eq_intersection := by
  intro I X D Z G i j
  have : IsOpenImmersion (G.chart i) := G.isOpenImmersion i
  let p := G.overlap i j
  have h := p.isoPullback_hom_fst_assoc (G.chart i)
  rw [← h]
  change Set.range ((pullback.fst (G.chart i) (G.chart j) ≫ G.chart i) ∘ p.isoPullback.hom) = _
  have hs : Function.Surjective p.isoPullback.hom := by
    intro x
    exact ⟨p.isoPullback.inv x, congr($(p.isoPullback.inv_hom_id) x)⟩
  rw [hs.range_comp]
  exact IsOpenImmersion.range_pullback_to_base_of_left _ _

theorem open_cover_morphisms : Specs.SchemeFoundations.SchemeGluing.open_cover_morphisms.{u, v} := by
  intro Z Y C f
  constructor
  · intro hf
    refine ⟨C.glueMorphisms f hf, C.ι_glueMorphisms f hf, ?_⟩
    intro g hg
    exact C.hom_ext _ _ fun i => (hg i).trans (C.ι_glueMorphisms f hf i).symm
  · rintro ⟨g, hg, _⟩ i j
    rw [← hg i, ← hg j, pullback.condition_assoc]

theorem glue_morphisms : Specs.SchemeFoundations.SchemeGluing.glue_morphisms := by
  intro I X D Z G Y f hf
  let C := realizationCover D G
  apply (open_cover_morphisms Z Y C f).mp
  intro (i : I) (j : I)
  have : IsOpenImmersion (G.chart i) := G.isOpenImmersion i
  let p := G.overlap i j
  change pullback.fst (G.chart i) (G.chart j) ≫ f i = pullback.snd _ _ ≫ f j
  rw [← cancel_epi p.isoPullback.hom, p.isoPullback_hom_fst_assoc, p.isoPullback_hom_snd_assoc]
  simpa only [Category.assoc] using hf i j

theorem gluing_unique : Specs.SchemeFoundations.SchemeGluing.gluing_unique := by
  intro I X D Z Z' G G'
  obtain ⟨f, hf, _⟩ := glue_morphisms D Z G Z' G'.chart fun i j => by
    simpa only [Category.assoc] using (G'.overlap i j).w
  obtain ⟨g, hg, _⟩ := glue_morphisms D Z' G' Z G.chart fun i j => by
    simpa only [Category.assoc] using (G.overlap i j).w
  have hfg : f ≫ g = 𝟙 Z := by
    apply (realizationCover D G).hom_ext
    intro (i : I)
    change G.chart i ≫ (f ≫ g) = G.chart i ≫ 𝟙 Z
    rw [← Category.assoc, hf, hg, Category.comp_id]
  have hgf : g ≫ f = 𝟙 Z' := by
    apply (realizationCover D G').hom_ext
    intro (i : I)
    change G'.chart i ≫ (g ≫ f) = G'.chart i ≫ 𝟙 Z'
    rw [← Category.assoc, hg, hf, Category.comp_id]
  refine ⟨⟨f, g, hfg, hgf⟩, hf, ?_⟩
  intro e he
  apply Iso.ext
  exact (realizationCover D G).hom_ext _ _ fun i => (he i).trans (hf i).symm

end

end SchemeFoundations.SchemeGluing
