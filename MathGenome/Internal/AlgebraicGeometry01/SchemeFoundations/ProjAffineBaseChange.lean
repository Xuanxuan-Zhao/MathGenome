import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjAffineBaseChange
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Affine base change of projective spectra. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped TensorProduct

namespace SchemeFoundations.ProjAffineBaseChange

open Specs.SchemeFoundations.ProjAffineBaseChange

universe u

variable {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] (G : ℕ → Submodule R B) [GradedAlgebra G]

theorem gradedPieces : GradingType (S := S) G := by
  intro i
  exact ⟨LinearEquiv.ofBijective ((G i).toBaseChange S)
    (DirectSum.toBaseChange_bijective G i), fun _ _ => rfl⟩

theorem gradedMultiplication : MultiplicationType (S := S) G :=
  fun _ _ _ _ hx hy => SetLike.mul_mem_graded hx hy

theorem irrelevant_le_map : ChartGenerating (S := S) G := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le (grading S G)).mpr
  intro i hi x hx
  change x ∈ (G i).baseChange S at hx
  obtain ⟨z, rfl⟩ := (G i).toBaseChange_surjective' S hx
  clear hx
  induction z using TensorProduct.inductionOn with
  | tmul s b =>
    change (s ⊗ₜ[R] (b : B)) ∈ ((HomogeneousIdeal.irrelevant G).map
      (scalarInclusion (S := S) G)).toIdeal
    rw [show (s ⊗ₜ[R] (b : B)) = (s ⊗ₜ[R] (1 : B)) *
        scalarInclusion (S := S) G (b : B) by
          change _ = (s ⊗ₜ[R] (1 : B)) * ((1 : S) ⊗ₜ[R] (b : B))
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    exact Ideal.mul_mem_left _ _ <| Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem G hi b.2)
  | add a b ha hb =>
    rw [map_add, Submodule.coe_add]
    exact Ideal.add_mem _ ha hb

theorem standardChartsCover : CoverType (S := S) G := by
  apply Proj.iSup_basicOpen_eq_top
  have h : (HomogeneousIdeal.irrelevant (grading S G)).toIdeal ≤
      ((HomogeneousIdeal.irrelevant G).map (scalarInclusion (S := S) G)).toIdeal :=
    irrelevant_le_map G
  refine h.trans ?_
  apply Ideal.map_le_of_le_comap
  apply (HomogeneousIdeal.toIdeal_irrelevant_le G).mpr
  intro i hi b hb
  exact Ideal.subset_span ⟨⟨⟨i, hi⟩, ⟨b, hb⟩⟩, rfl⟩

section Fractions

variable {d : ℕ} {f : B} (hf : f ∈ G d)

/-- The fraction map at denominator exponent `n`. -/
private def fractionLinear (n : ℕ) : G (n • d) →ₗ[R] Away G f where
  toFun b := Away.mk G hf n b b.2
  map_add' x y := by
    apply val_injective
    simpa only [Away.val_mk, val_add, Submodule.coe_add] using
      (Localization.add_mk_self (x : B) (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) (y : B)).symm
  map_smul' r x := by
    apply val_injective
    change (Away.mk G hf n (r • (x : B)) _).val =
      (algebraMap R (Away G f) r * Away.mk G hf n x x.2).val
    rw [val_mul, Away.val_mk, Away.val_mk]
    change Localization.mk (r • (x : B)) _ =
      Localization.mk (algebraMap R B r) (1 : Submonoid.powers f) * Localization.mk (x : B) _
    rw [Localization.mk_mul, one_mul, Algebra.smul_def]

/-- Increase the denominator exponent by multiplying the numerator by the same power. -/
private def transition (n m k : ℕ) (h : m = n + k) : G (n • d) →ₗ[R] G (m • d) where
  toFun x := ⟨(x : B) * f ^ k, by
    rw [h, add_nsmul]
    exact SetLike.mul_mem_graded x.2 (SetLike.pow_mem_graded k hf)⟩
  map_add' x y := Subtype.ext (add_mul _ _ _)
  map_smul' r x := by
    apply Subtype.ext
    change (r • (x : B)) * f ^ k = r • ((x : B) * f ^ k)
    exact smul_mul_assoc r (x : B) (f ^ k)

private theorem fractionLinear_transition (n m k : ℕ) (h : m = n + k) :
    (fractionLinear G hf m).comp (transition G hf n m k h) = fractionLinear G hf n := by
  subst m
  apply LinearMap.ext
  intro b
  apply val_injective
  simp only [LinearMap.comp_apply, fractionLinear, transition, LinearMap.coe_mk,
    AddHom.coe_mk, Away.val_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [pow_add, mul_comm, mul_left_comm]⟩

private abbrev tensorFraction (n : ℕ) :
    S ⊗[R] G (n • d) →ₗ[S] S ⊗[R] Away G f :=
  (fractionLinear G hf n).baseChange S

private theorem tensorFraction_transition (n m k : ℕ) (h : m = n + k)
    (x : S ⊗[R] G (n • d)) :
    tensorFraction (S := S) G hf m ((transition G hf n m k h).baseChange S x) =
      tensorFraction (S := S) G hf n x := by
  change (((fractionLinear G hf m).baseChange S).comp
    ((transition G hf n m k h).baseChange S)) x = _
  rw [← LinearMap.baseChange_comp, fractionLinear_transition]

private theorem tensorFraction_exists (x : S ⊗[R] Away G f) :
    ∃ (n : ℕ) (b : S ⊗[R] G (n • d)), tensorFraction G hf n b = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective G hf a
    exact ⟨n, s ⊗ₜ[R] ⟨b, hb⟩, rfl⟩
  | add a b ha hb =>
    obtain ⟨m, c, rfl⟩ := ha
    obtain ⟨n, e, rfl⟩ := hb
    refine ⟨m + n, (transition G hf m (m + n) n rfl).baseChange S c +
      (transition G hf n (m + n) m (Nat.add_comm m n)).baseChange S e, ?_⟩
    rw [map_add, tensorFraction_transition, tensorFraction_transition]

private theorem chartMap_tensorFraction (n : ℕ) (x : S ⊗[R] G (n • d)) :
    chartMap (S := S) G f (tensorFraction G hf n x) =
      fractionLinear (grading S G) ((scalarInclusion (S := S) G).map_mem hf) n
        ((G (n • d)).toBaseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b =>
    change algebraMap S (Away (grading S G) (scalarInclusion (S := S) G f)) s *
        Away.map (scalarInclusion (S := S) G) f (Away.mk G hf n b b.2) =
      Away.mk (grading S G) ((scalarInclusion (S := S) G).map_mem hf) n
        (s ⊗ₜ[R] (b : B)) (Submodule.tmul_mem_baseChange_of_mem s b.2)
    rw [Away.map_mk]
    apply val_injective
    rw [val_mul, Away.val_mk, Away.val_mk]
    change Localization.mk (s ⊗ₜ[R] (1 : B)) 1 *
      Localization.mk ((1 : S) ⊗ₜ[R] (b : B)) _ = _
    rw [Localization.mk_mul, one_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    congr 1
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem tensorTransition_val (n m k : ℕ) (h : m = n + k)
    (x : S ⊗[R] G (n • d)) :
    ((G (m • d)).toBaseChange S ((transition G hf n m k h).baseChange S x) : S ⊗[R] B) =
      ((G (n • d)).toBaseChange S x : S ⊗[R] B) *
        scalarInclusion (S := S) G f ^ k := by
  induction x using TensorProduct.inductionOn with
  | tmul s b =>
    simp only [LinearMap.baseChange_tmul, Submodule.coe_toBaseChange_tmul, ← map_pow]
    change s ⊗ₜ[R] ((b : B) * f ^ k) =
      (s ⊗ₜ[R] (b : B)) * ((1 : S) ⊗ₜ[R] (f ^ k))
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add a b ha hb => simp only [map_add, Submodule.coe_add, add_mul, ha, hb]

theorem chartMap_bijective : ChartType (S := S) G := by
  intro d f _ hf
  refine ⟨(injective_iff_map_eq_zero (chartMap (S := S) G f)).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨n, b, rfl⟩ := tensorFraction_exists G hf x
    rw [chartMap_tensorFraction] at hx
    have hv := congrArg HomogeneousLocalization.val hx
    change (Away.mk (grading S G) ((scalarInclusion (S := S) G).map_mem hf) n
      ((G (n • d)).toBaseChange S b : S ⊗[R] B) _).val = (0 : Away _ _).val at hv
    rw [Away.val_mk, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hv
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hv
    have hz : (transition G hf n (n + k) k rfl).baseChange S b = 0 := by
      apply DirectSum.toBaseChange_injective G ((n + k) • d)
      apply Subtype.ext
      rw [map_zero, Submodule.coe_zero, tensorTransition_val, mul_comm]
      exact hk
    rw [← tensorFraction_transition G hf n (n + k) k rfl b, hz, map_zero]
  · intro x
    obtain ⟨n, b, hb, rfl⟩ :=
      Away.mk_surjective (grading S G) ((scalarInclusion (S := S) G).map_mem hf) x
    obtain ⟨z, hz⟩ := (G (n • d)).toBaseChange_surjective S ⟨b, hb⟩
    refine ⟨tensorFraction G hf n z, ?_⟩
    rw [chartMap_tensorFraction, hz]
    rfl

end Fractions

@[reassoc]
private theorem chart_structure {d : ℕ} {f : B} (hf : f ∈ G d) (hd : 0 < d) :
    Proj.awayι G f hf hd ≫ structureMap G =
      Spec.map (CommRingCat.ofHom (algebraMap R (Away G f))) := by
  rw [structureMap, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

private theorem chartMap_includeRight (f : B) (a : Away G f) :
    chartMap (S := S) G f ((1 : S) ⊗ₜ[R] a) =
      Away.map (scalarInclusion (S := S) G) f a := by
  change algebraMap S _ (1 : S) * Away.map (scalarInclusion (S := S) G) f a = _
  simp

private theorem affineChartPullback {d : ℕ} {f : B} (hf : f ∈ G d) (hd : 0 < d) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Away.map (scalarInclusion (S := S) G) f)))
      (Proj.awayι (grading S G) _ ((scalarInclusion (S := S) G).map_mem hf) hd ≫
        structureMap (grading S G))
      (Proj.awayι G f hf hd ≫ structureMap G) (ringBaseMap (R := R) (S := S)) := by
  rw [chart_structure, chart_structure]
  let e := AlgEquiv.ofBijective (chartMap (S := S) G f) (chartMap_bijective G d f hd hf)
  let E := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  refine (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct R S (Away G f))).flip.of_iso'
      E (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := S)
        (B := Away G f)).toRingHom) = _ ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact chartMap_includeRight (S := S) G f a
  · change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S)
        (B := Away G f))) = _ ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    exact e.commutes s
  · simp
  · simp [ringBaseMap]

theorem isPullback : PullbackType (S := S) G := by
  let ι := scalarInclusion (S := S) G
  let h := irrelevant_le_map (S := S) G
  refine ⟨h, Scheme.isPullback_of_openCover _ _ _ _ (Proj.affineOpenCover G).openCover ?_⟩
  intro i
  change ((n : ℕ+) × G n.val) at i
  let F := Proj.map ι h
  let d : ℕ := i.1.val
  let f : B := i.2
  have hf : f ∈ G d := i.2.2
  have hd : 0 < d := i.1.2
  let j := Proj.awayι G f hf hd
  let j' := Proj.awayι (grading S G) (ι f) (ι.map_mem hf) hd
  let k := Spec.map (CommRingCat.ofHom (Away.map ι f))
  have hj : j' ≫ F = k ≫ j := Proj.awayι_comp_map ι h hd f hf
  have : IsOpenImmersion j :=
    IsOpenImmersion.comp (Proj.basicOpenIsoSpec G f hf hd).inv (Proj.basicOpen G f).ι
  have : IsOpenImmersion j' :=
    IsOpenImmersion.comp (Proj.basicOpenIsoSpec (grading S G) (ι f) (ι.map_mem hf) hd).inv
      (Proj.basicOpen (grading S G) (ι f)).ι
  have pb : IsPullback k j' j F := IsOpenImmersion.isPullback _ _ _ _ hj (by
    have hr : j.opensRange = Proj.basicOpen G f := Proj.opensRange_awayι G f hf hd
    have hr' : j'.opensRange = Proj.basicOpen (grading S G) (ι f) :=
      Proj.opensRange_awayι (grading S G) (ι f) (ι.map_mem hf) hd
    rw [hr, hr']
    exact Proj.map_preimage_basicOpen ι h f)
  let E := pb.flip.isoPullback
  exact (affineChartPullback (S := S) G hf hd).of_iso
    E (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by
      change k ≫ 𝟙 _ = E.hom ≫ pullback.snd F j
      rw [Category.comp_id]
      exact pb.flip.isoPullback_hom_snd.symm)
    (by
      change j' ≫ structureMap (grading S G) ≫ 𝟙 _ =
        E.hom ≫ pullback.fst F j ≫ structureMap (grading S G)
      rw [Category.comp_id]
      exact (pb.flip.isoPullback_hom_fst_assoc _).symm)
    (by
      change j ≫ structureMap G ≫ 𝟙 _ = 𝟙 _ ≫ j ≫ structureMap G
      rw [Category.comp_id, Category.id_comp])
    (by simp)

private theorem irrelevant_map_le {A C : Type u} [CommRing A] [CommRing C]
    {σ τ : Type u} [SetLike σ A] [SetLike τ C] [AddSubgroupClass σ A] [AddSubgroupClass τ C]
    {D : ℕ → σ} {H : ℕ → τ} [GradedRing D] [GradedRing H] (g : D →+*ᵍ H) :
    (HomogeneousIdeal.irrelevant D).map g ≤ HomogeneousIdeal.irrelevant H := by
  apply Ideal.map_le_of_le_comap
  apply (HomogeneousIdeal.toIdeal_irrelevant_le D).mpr
  intro i hi x hx
  exact HomogeneousIdeal.mem_irrelevant_of_mem H hi (g.map_mem hx)

section GradedMaps

variable {A C : Type u} [CommRing A] [CommRing C]
  {σ τ : Type u} [SetLike σ A] [SetLike τ C] [AddSubgroupClass σ A] [AddSubgroupClass τ C]
  {D : ℕ → σ} {H : ℕ → τ} [GradedRing D] [GradedRing H]

private def mapZero (g : D →+*ᵍ H) : D 0 →+* H 0 :=
  (g.toRingHom.comp (algebraMap (D 0) A)).codRestrict (SetLike.GradeZero.subring H)
    fun x => g.map_mem x.2

private theorem awayMap_fromZero (g : D →+*ᵍ H) (f : A) (x : D 0) :
    Away.map g f (fromZeroRingHom D (Submonoid.powers f) x) =
      fromZeroRingHom H (Submonoid.powers (g f)) (mapZero g x) := by
  apply val_injective
  change (Away.map g f (mk ⟨0, x, 1, one_mem _⟩)).val =
    (mk (x := Submonoid.powers (g f)) ⟨0, mapZero g x, 1, one_mem _⟩).val
  rw [HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk, val_mk, val_mk]
  congr 1
  apply Subtype.ext
  exact map_one g

private theorem map_toSpecZero (g : D →+*ᵍ H)
    (hg : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant D).map g) :
    Proj.map g hg ≫ Proj.toSpecZero D =
      Proj.toSpecZero H ≫ Spec.map (CommRingCat.ofHom (mapZero g)) := by
  apply (Proj.mapAffineOpenCover g hg).openCover.hom_ext
  intro i
  change ((n : ℕ+) × D n.val) at i
  let d : ℕ := i.1.val
  let f : A := i.2
  have hf : f ∈ D d := i.2.2
  have hd : 0 < d := i.1.2
  let j := Proj.awayι H (g f) (g.map_mem hf) hd
  change j ≫ (Proj.map g hg ≫ _) = j ≫ (_ ≫ _)
  have hj : j ≫ Proj.map g hg =
      Spec.map (CommRingCat.ofHom (Away.map g f)) ≫ Proj.awayι D f hf hd :=
    Proj.awayι_comp_map g hg hd f hf
  rw [← Category.assoc, hj, Category.assoc, Proj.awayι_toSpecZero D f hf hd, ← Spec.map_comp]
  have h' := Proj.awayι_toSpecZero_assoc H (g f) (g.map_mem hf) hd
    (Spec.map (CommRingCat.ofHom (mapZero g)))
  change _ = j ≫ Proj.toSpecZero H ≫ _
  rw [h', ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact awayMap_fromZero g f x

private theorem projMap_congr {g g' : D →+*ᵍ H} (h : g = g')
    (hg : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant D).map g)
    (hg' : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant D).map g') :
    Proj.map g hg = Proj.map g' hg' := by
  subst g'
  rfl

end GradedMaps

private theorem map_structure {C : Type u} [CommRing C] [Algebra R C]
    {H : ℕ → Submodule R C} [GradedAlgebra H] (g : G →+*ᵍ H)
    (hs : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map g)
    (hg : ∀ r, g (algebraMap R B r) = algebraMap R C r) :
    Proj.map g hs ≫ structureMap G = structureMap H := by
  change Proj.map g hs ≫ Proj.toSpecZero G ≫ _ = _
  rw [← Category.assoc, map_toSpecZero, Category.assoc, ← Spec.map_comp]
  change Proj.toSpecZero H ≫ _ = Proj.toSpecZero H ≫ _
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact Subtype.ext (hg r)


section Iterated

variable {T : Type u} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- The inverse tensor comparison preserves each degree, including after nonflat extension. -/
private def iteratedTensor : grading T G →+*ᵍ grading T (grading S G) where
  __ := (Algebra.TensorProduct.cancelBaseChange R S T T B).symm.toRingHom
  map_mem {i} {x} hx := by
    obtain ⟨y, rfl⟩ := (G i).toBaseChange_surjective' T hx
    clear hx
    induction y using TensorProduct.inductionOn with
    | tmul t b =>
      change (Algebra.TensorProduct.cancelBaseChange R S T T B).symm
          (t ⊗ₜ[R] (b : B)) ∈ (grading S G i).baseChange T
      rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem t
        (Submodule.tmul_mem_baseChange_of_mem (1 : S) b.2)
    | add a b ha hb =>
      simp only [map_add, Submodule.coe_add] at *
      exact add_mem ha hb

theorem iteratedBaseChange : IteratedType (S := S) (T := T) G := by
  let hS := irrelevant_le_map (S := S) G
  let hT := irrelevant_le_map (S := T) G
  let hST := irrelevant_le_map (S := T) (grading S G)
  let e := iteratedTensor (S := S) (T := T) G
  have heq : e.comp (scalarInclusion (S := T) G) =
      (scalarInclusion (S := T) (grading S G)).comp (scalarInclusion (S := S) G) := by
    ext b
    exact Algebra.TensorProduct.cancelBaseChange_symm_tmul R S T T B 1 b
  have he : HomogeneousIdeal.irrelevant (grading T (grading S G)) ≤
      (HomogeneousIdeal.irrelevant (grading T G)).map e := by
    have h := HomogeneousIdeal.irrelevant_le_map_comp hS hST
    rw [← heq, HomogeneousIdeal.map_comp] at h
    exact h.trans (HomogeneousIdeal.map_mono _ (irrelevant_map_le _))
  refine ⟨hS, hT, hST, e, he, fun _ => rfl, ?_, ?_⟩
  · rw [← Proj.map_comp, ← Proj.map_comp]
    exact projMap_congr heq _ _
  · apply map_structure (grading T G) e he
    intro t
    change (Algebra.TensorProduct.cancelBaseChange R S T T B).symm (t ⊗ₜ[R] (1 : B)) =
      t ⊗ₜ[S] (1 : S ⊗[R] B)
    rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.one_def]

end Iterated

private theorem irrelevant_le_map_of_degreeSurjective
    {σ τ : Type u} [SetLike σ B] [SetLike τ B] [AddSubgroupClass σ B] [AddSubgroupClass τ B]
    {D : ℕ → σ} {H : ℕ → τ} [GradedRing D] [GradedRing H] (g : D →+*ᵍ H)
    (hg : ∀ i (x : H i), ∃ y : D i, g y = (x : B)) :
    HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant D).map g := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le H).mpr
  intro i hi x hx
  obtain ⟨y, hy⟩ := hg i ⟨x, hx⟩
  change g (y : B) = x at hy
  rw [← hy]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem D hi y.2)

variable {σ : Type u} [SetLike σ B] [AddSubgroupClass σ B]
  (D : ℕ → σ) [GradedRing D] (a : R →+* D 0)

omit [Algebra R B] in
theorem originalGrading_isPullback : OriginalPullbackType (S := S) D a := by
  let _ := algebraOfZero D a
  let _ := inducedGradedRing D a
  let C := inducedGrading D a
  let j : D →+*ᵍ C := ⟨RingHom.id B, fun hx => hx⟩
  let k : C →+*ᵍ D := ⟨RingHom.id B, fun hx => hx⟩
  have hj := irrelevant_le_map_of_degreeSurjective j (fun _ x => ⟨⟨x, x.2⟩, rfl⟩)
  have hk := irrelevant_le_map_of_degreeSurjective k (fun _ x => ⟨⟨x, x.2⟩, rfl⟩)
  let E : Proj C ≅ Proj D :=
    { hom := Proj.map j hj
      inv := Proj.map k hk
      hom_inv_id := by
        rw [← Proj.map_comp, ← (Proj.map_id (𝒜 := C))]
        exact projMap_congr (GradedRingHom.ext fun _ => rfl) _ _
      inv_hom_id := by
        rw [← Proj.map_comp, ← (Proj.map_id (𝒜 := D))]
        exact projMap_congr (GradedRingHom.ext fun _ => rfl) _ _ }
  obtain ⟨hC, pb⟩ := isPullback (S := S) C
  have heq : (scalarInclusion (S := S) C).comp j = originalInclusion (S := S) D a :=
    GradedRingHom.ext fun _ => rfl
  have h := HomogeneousIdeal.irrelevant_le_map_comp hj hC
  rw [heq] at h
  refine ⟨h, pb.of_iso (Iso.refl _) E (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · change Proj.map (scalarInclusion (S := S) C) hC ≫ Proj.map j hj =
      𝟙 _ ≫ Proj.map (originalInclusion (S := S) D a) h
    rw [Category.id_comp, ← Proj.map_comp]
    exact projMap_congr heq _ _
  · simp
    rfl
  · change structureMap C ≫ 𝟙 _ = Proj.map j hj ≫ Proj.toSpecZero D ≫ _
    rw [Category.comp_id, ← Category.assoc, map_toSpecZero, Category.assoc, ← Spec.map_comp]
    rfl
  · simp

end SchemeFoundations.ProjAffineBaseChange
