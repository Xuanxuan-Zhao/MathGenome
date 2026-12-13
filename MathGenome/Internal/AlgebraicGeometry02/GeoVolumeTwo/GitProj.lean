import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.GradedAlgebra.Radical
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GIT02
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitProj
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GIT01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Veronese

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open LinearAlgebraicGroups RepTheorySurvey.Invariants.Specs
open GeoVolumeTwo.GitClosed DirectSum SetLike
open scoped DirectSum TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.GitProj
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {R : Type u} [CommRing R] [Algebra k R] (ρ : RationalAlgebraAction H R)
  (A : ℕ → AddSubgroup R) [GradedRing A]

theorem grading : Specs.GeoVolumeTwo.GitProj.grading.{u} := by
  classical
  intro k _ H R _ _ ρ A _ h
  let gm : GradedMonoid (gr ρ A) := {
    one_mem := show (1 : R) ∈ A 0 from one_mem_graded A
    mul_mem := fun {i j x y} hx hy =>
      show (x : R) * (y : R) ∈ A (i+j) from mul_mem_graded (show (x : R) ∈ A i from hx) (show (y : R) ∈ A j from hy) }
  suffices t : IsInternal (gr ρ A) from
    ⟨{ toGradedMonoid := gm, toDecomposition := t.chooseDecomposition }⟩
  let φ := (B ρ).val.toLinearMap.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom (gr ρ A))
  constructor
  · have e (x : ⨁ n, gr ρ A n) (i : ℕ) :
        (decompose A (φ x) i : R) = ((x i).val : R) := by
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => simp [decompose_add, hx, hy]
      | of j y =>
        change (decompose A ((DirectSum.coeAddMonoidHom (gr ρ A) _ : B ρ) : R) i : R) = _
        rw [DirectSum.coeAddMonoidHom_of]
        have hy : (y.val : R) ∈ A j := y.property
        by_cases hij : i = j
        · subst i
          rw [of_eq_same, decompose_of_mem_same A hy]
        · rw [of_eq_of_ne _ _ _ hij, decompose_of_mem_ne A hy (Ne.symm hij)]
          rfl
    intro x y he
    have eq : φ x = φ y := congrArg (B ρ).val he
    ext i
    exact (e x i).symm.trans (by rw [eq, e y i])
  · intro x
    have hc (n : ℕ) : (decompose A (x : R) n : R) ∈ B ρ := by
      obtain ⟨p,hp,he⟩ := h.graded n
      rw [← hp]
      apply sub_eq_zero.mpr
      change ρ.coaction (p x) = p x ⊗ₜ[k] (1 : H)
      rw [he, show ρ.coaction x = (x : R) ⊗ₜ[k] (1 : H) from sub_eq_zero.mp x.property]
      rfl
    let y (n : ℕ) : gr ρ A n :=
      ⟨⟨_,hc n⟩,(decompose A (x : R) n).property⟩
    refine ⟨∑ n ∈ (decompose A (x : R)).support, of (fun i => gr ρ A i) n (y n), ?_⟩
    apply (show Function.Injective (B ρ).val from fun _ _ he => Subtype.ext he)
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    exact sum_support_decompose A (x : R)

theorem projective : Specs.GeoVolumeTwo.GitProj.projective.{u} := by
  intro k _ H R _ _ _ ρ A _ _ h red
  constructor
  · intro x
    obtain ⟨a,ha⟩ := h.constants x.val x.property
    exact ⟨a,Subtype.ext (Subtype.ext ha)⟩
  · let := (invScalar ρ A h).toAlgebra
    let : IsScalarTower k (gr ρ A 0) (B ρ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := (GIT01.reynoldsHilbert red).1.1 ρ
    have ft : Algebra.FiniteType (gr ρ A 0) (B ρ) :=
      Algebra.FiniteType.of_restrictScalars_finiteType k _ _
    obtain ⟨d,hd,hs⟩ := Veronese.generation (gr ρ A) ft
    obtain ⟨V⟩ := Veronese.existence (gr ρ A) d hd
    obtain ⟨e,he⟩ := Veronese.comparison (gr ρ A) d hd V
    exact (Veronese.embedding (gr ρ A) ft d hd hs V e he).1

variable [GradedRing (gr ρ A)]

private lemma chartInjective {d : ℕ} {f : B ρ} (hf : f ∈ gr ρ A d) :
    Function.Injective (Away.map (inc ρ A) f) := by
  intro x y he
  obtain ⟨m,a,ha,rfl⟩ := Away.mk_surjective _ hf x
  obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective _ hf y
  apply val_injective
  replace he := congrArg HomogeneousLocalization.val he
  simp only [Away.map_mk, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_iff_eq] at he ⊢
  rw [IsLocalization.eq_iff_exists (Submonoid.powers ((inc ρ A) f))] at he
  rw [IsLocalization.eq_iff_exists (Submonoid.powers f)]
  obtain ⟨⟨_,l,rfl⟩,hl⟩ := he
  exact ⟨⟨f ^ l,l,rfl⟩, Subtype.ext hl⟩

private lemma pull_mk (f : B ρ) (a : R →ₐ[k] R ⊗[k] H)
    (ha : a f = (f : R) ⊗ₜ[k] (1 : H)) (m : ℕ) (x : R) :
    pull ρ f a ha (Localization.mk x (⟨(f : R)^m,m,rfl⟩ : Submonoid.powers (f : R))) =
      IsLocalization.mk' (Localization.Away ((f : R) ⊗ₜ[k] (1 : H))) (a x)
        (⟨((f : R) ⊗ₜ[k] (1 : H))^m,m,rfl⟩ :
          Submonoid.powers ((f : R) ⊗ₜ[k] (1 : H))) := by
  rw [pull, Localization.mk_eq_mk', IsLocalization.map_mk']
  congr 1
  exact Subtype.ext (show a ((f : R)^m) = _ by rw [map_pow,ha])

private lemma chartRange {d : ℕ} {f : B ρ} (hf : f ∈ gr ρ A d) (z : Away A (f : R)) :
    z ∈ Set.range (Away.map (inc ρ A) f) ↔ fixed ρ A f z := by
  have hf' : (f : R) ∈ A d := hf
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨m,a,ha,rfl⟩ := Away.mk_surjective _ hf y
    erw [Away.map_mk, fixed, Away.val_mk, pull_mk ρ f ρ.coaction, pull_mk ρ f (proj (H := H)) rfl]
    congr 1
    exact sub_eq_zero.mp a.property
  · obtain ⟨m,a,ha,rfl⟩ := Away.mk_surjective _ hf' z
    intro he
    erw [fixed, Away.val_mk, pull_mk ρ f ρ.coaction, pull_mk ρ f (proj (H := H)) rfl,
      IsLocalization.mk'_eq_iff_eq, IsLocalization.eq_iff_exists (Submonoid.powers ((f : R) ⊗ₜ[k] (1 : H)))] at he
    obtain ⟨⟨_,l,rfl⟩,hl⟩ := he
    have hfix : (f : R)^(l+m) * a ∈ B ρ := by
      apply sub_eq_zero.mpr
      change ρ.coaction _ = proj (k := k) (H := H) ((f : R)^(l+m) * a)
      rw [map_mul, map_pow, show ρ.coaction f = (f : R) ⊗ₜ[k] (1 : H) from
        sub_eq_zero.mp f.property, map_mul, map_pow, pow_add, mul_assoc, pow_add, mul_assoc]
      exact hl
    have hm : (⟨_,hfix⟩ : B ρ) ∈ gr ρ A ((l+m+m) • d) := by
      rw [add_smul]
      exact mul_mem_graded (pow_mem_graded (l+m) hf') ha
    refine ⟨Away.mk _ hf (l+m+m) _ hm, ?_⟩
    apply val_injective (x := Submonoid.powers (f : R)) (𝒜 := A)
    rw [Away.map_mk]
    change (Away.mk A hf' (l+m+m) _ _).val = _
    erw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq]
    apply congrArg
    change (f : R)^m * ((f : R)^(l+m) * a) = (f : R)^(l+m+m) * a
    rw [← mul_assoc, ← pow_add, add_comm m]

theorem localization : Specs.GeoVolumeTwo.GitProj.localization.{u} := by
  intro k _ H R _ _ ρ A _ _ d hd f hf
  refine ⟨chartInjective ρ A hf, chartRange ρ A hf, ?_⟩
  intro e he g hg
  refine ⟨?_, Away.isLocalization_mul _ _ _ hd.ne', Away.isLocalization_mul _ _ _ hd.ne'⟩
  unfold Away.isLocalizationElem
  rw [Away.map_mk]
  rfl

open CategoryTheory.Limits TopologicalSpace.Opens

private abbrev Index := Σ d : PNat, gr ρ A d
private abbrev elem (i : Index ρ A) : B ρ := i.2.val
omit [GradedRing A] [GradedRing (gr ρ A)] in
private theorem elem_mem (i : Index ρ A) : (elem ρ A i : R) ∈ A i.1.val := i.2.property
private abbrev incl (i : Index ρ A) :=
  Proj.awayι A (elem ρ A i : R) (elem_mem ρ A i) i.1.property
private abbrev dest (i : Index ρ A) :=
  Proj.awayι (gr ρ A) (elem ρ A i) i.2.property i.1.property
private abbrev π (f : B ρ) : Spec (.of (Away A (f : R))) ⟶ Spec (.of (Away (gr ρ A) f)) := Spec.map (CommRingCat.ofHom (Away.map (inc ρ A) f))

omit [GradedRing (gr ρ A)] in
private lemma incl_range (i : Index ρ A) :
    Set.range (incl ρ A i) = (Proj.basicOpen A (elem ρ A i : R) : Set (Proj A)) :=
  congrArg (fun U : (Proj A).Opens => (U : Set (Proj A)))
    (Proj.opensRange_awayι A _ (elem_mem ρ A i) i.1.property)

private def chart (i : Index ρ A) :=
  IsOpenImmersion.lift (ss ρ A).ι (incl ρ A i) (by
    rw [Scheme.Opens.range_ι, incl_range]
    change Proj.basicOpen A (elem ρ A i : R) ≤ ss ρ A
    exact le_iSup_of_le i.1.val (le_iSup_of_le i.1.property
      (le_iSup_of_le (elem ρ A i) (le_iSup_of_le i.2.property le_rfl))))

omit [GradedRing (gr ρ A)] in
@[reassoc] private lemma chart_fac (i : Index ρ A) :
    chart ρ A i ≫ (ss ρ A).ι = incl ρ A i := IsOpenImmersion.lift_fac ..

omit [GradedRing (gr ρ A)] in
private lemma covers (x : (ss ρ A).toScheme) : ∃ i, x ∈ Set.range (chart ρ A i) := by
  have hx : (ss ρ A).ι x ∈ ss ρ A := x.property
  simp only [ss, mem_iSup] at hx
  obtain ⟨d,hd,f,hf,hx⟩ := hx
  let i : Index ρ A := ⟨⟨d,hd⟩,f,hf⟩
  have hy : (ss ρ A).ι x ∈ Set.range (incl ρ A i) := by
    rw [incl_range]
    exact hx
  obtain ⟨y,hy⟩ := hy
  refine ⟨i,y,(ss ρ A).ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, chart_fac]
  exact hy

private def cover : (ss ρ A).toScheme.AffineOpenCover where
  I₀ := Index ρ A
  X i := CommRingCat.of (Away A (elem ρ A i : R))
  f i := chart ρ A i
  idx x := (covers ρ A x).choose
  covers x := (covers ρ A x).choose_spec
  map_prop i := by
    refine @IsOpenImmersion.of_comp _ _ _ _ (ss ρ A).ι _ ?_
    rw [chart_fac]
    have aux (f : R) (d : ℕ) (hf : f ∈ A d) (hd : 0 < d) :
        IsOpenImmersion (Proj.awayι A f hf hd) := inferInstance
    exact aux _ _ (elem_mem ρ A i) i.1.property

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private lemma transition {d e : ℕ} {f g x : B ρ}
    (hf : f ∈ gr ρ A d) (hg : g ∈ gr ρ A e) (h : x = f * g) :
    Spec.map (CommRingCat.ofHom (awayMap A (show (g : R) ∈ A e from hg)
      (show (x : R) = (f : R) * (g : R) from congrArg Subtype.val h))) ≫ π ρ A f =
    π ρ A x ≫ Spec.map (CommRingCat.ofHom (awayMap (gr ρ A) hg h)) := by
  unfold π
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨m,a,ha,rfl⟩ := Away.mk_surjective _ hf z
  change awayMap A (show (g : R) ∈ A e from hg)
    (show (x : R) = (f : R) * (g : R) from congrArg Subtype.val h) (Away.map (inc ρ A) f _) =
      Away.map (inc ρ A) x (awayMap (gr ρ A) hg h _)
  rw [Away.map_mk, awayMap_mk, awayMap_mk, Away.map_mk]
  rfl

private abbrev localMap (i : Index ρ A) := π ρ A (elem ρ A i) ≫ dest ρ A i

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
private lemma compatible (i j : Index ρ A) :
    pullback.fst (incl ρ A i) (incl ρ A j) ≫ localMap ρ A i =
    pullback.snd (incl ρ A i) (incl ρ A j) ≫ localMap ρ A j := by
  let f := elem ρ A i
  let g := elem ρ A j
  have hf : (f : R) ∈ A i.1.val := i.2.property
  have hg : (g : R) ∈ A j.1.val := j.2.property
  apply (cancel_epi (Proj.pullbackAwayιIso A hf i.1.property hg j.1.property
    (show ((f*g : B ρ) : R) = (f : R) * g from rfl)).inv).mp
  dsimp only [incl, localMap, dest]
  rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
    transition_assoc ρ A i.2.property j.2.property (show f*g = _ from rfl),
    transition_assoc ρ A j.2.property i.2.property (mul_comm f g),
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem assemble :
    ∃ p : (ss ρ A).toScheme ⟶ Proj (gr ρ A), ∀ i, chart ρ A i ≫ p = localMap ρ A i := by
  let F : ∀ i : (cover ρ A).openCover.I₀, (cover ρ A).openCover.X i ⟶ Proj (gr ρ A) :=
    fun i => localMap ρ A i
  suffices h : ∀ i j : Index ρ A, pullback.fst (chart ρ A i) (chart ρ A j) ≫ F i =
      pullback.snd (chart ρ A i) (chart ρ A j) ≫ F j from
    ⟨_, (cover ρ A).openCover.ι_glueMorphisms F h⟩
  intro i j
  have w : pullback.fst (chart ρ A i) (chart ρ A j) ≫ incl ρ A i =
      pullback.snd (chart ρ A i) (chart ρ A j) ≫ incl ρ A j := by
    rw [← chart_fac, ← chart_fac ρ A j, pullback.condition_assoc]
  have he := congrArg (fun t => pullback.lift _ _ w ≫ t) (compatible ρ A i j)
  change pullback.lift _ _ w ≫ (pullback.fst (incl ρ A i) (incl ρ A j) ≫ localMap ρ A i) = pullback.lift _ _ w ≫ (pullback.snd (incl ρ A i) (incl ρ A j) ≫ localMap ρ A j) at he
  rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc] at he
  exact he

private lemma sat (i j : Index ρ A) :
    localMap ρ A i ⁻¹ᵁ Proj.basicOpen (gr ρ A) (elem ρ A j) =
    incl ρ A i ⁻¹ᵁ Proj.basicOpen A (elem ρ A j : R) := by
  rw [localMap, Scheme.Hom.comp_preimage]
  rw [dest, incl, Proj.awayι_preimage_basicOpen _ i.2.property i.1.property
    j.2.property j.1.property, Proj.awayι_preimage_basicOpen _ (elem_mem ρ A i)
    i.1.property (elem_mem ρ A j) j.1.property, π, SpecMap_preimage_basicOpen]
  exact congrArg PrimeSpectrum.basicOpen
    (((localization ρ A _ i.1.property _ i.2.property).2.2 _ j.1.property _ j.2.property).1)

set_option backward.isDefEq.respectTransparency false in
theorem glue : Specs.GeoVolumeTwo.GitProj.glue.{u} := by
  intro k _ H R _ _ ρ A _ _ h
  obtain ⟨p,hp⟩ := assemble ρ A
  have hw : p ≫ (target ρ A h).hom = (source ρ A h).hom := by
    apply (cover ρ A).openCover.hom_ext
    intro i
    change chart ρ A i ≫ p ≫ Proj.toSpecZero (gr ρ A) ≫ _ =
      chart ρ A i ≫ (ss ρ A).ι ≫ Proj.toSpecZero A ≫ _
    rw [← Category.assoc, hp, chart_fac_assoc]
    dsimp only [localMap, dest, incl, π]
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
  refine ⟨Over.homMk p hw, ?_⟩
  intro d hd f hf
  let j : Index ρ A := ⟨⟨d,hd⟩,f,hf⟩
  refine ⟨?_,chart ρ A j,chart_fac ρ A j,hp j⟩
  change p ⁻¹ᵁ Proj.basicOpen (gr ρ A) (elem ρ A j) =
    (ss ρ A).ι ⁻¹ᵁ Proj.basicOpen A (elem ρ A j : R)
  ext x
  obtain ⟨i,y,rfl⟩ := covers ρ A x
  have he := sat ρ A i j
  rw [← hp, ← chart_fac] at he
  exact SetLike.ext_iff.mp he y


omit [GradedRing A] in
private lemma targetCover (y : Proj (gr ρ A)) :
    ∃ i : Index ρ A, y ∈ Proj.basicOpen (gr ρ A) (elem ρ A i) := by
  let i : Index ρ A := (Proj.affineOpenCover (gr ρ A)).idx y
  have hi : y ∈ Set.range (dest ρ A i) := (Proj.affineOpenCover (gr ρ A)).covers y
  have hr : Set.range (dest ρ A i) = (Proj.basicOpen (gr ρ A) (elem ρ A i) : Set (Proj (gr ρ A))) :=
    congrArg (fun U : (Proj (gr ρ A)).Opens => (U : Set (Proj (gr ρ A))))
      (Proj.opensRange_awayι (gr ρ A) _ i.2.property i.1.property)
  rw [hr] at hi
  exact ⟨i,hi⟩

section GluedProperties
variable {ρ A} {h : Linearized ρ A} {p : source ρ A h ⟶ target ρ A h}

lemma affine (hp : glued ρ A h p) : IsAffineHom p.left := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro y
  obtain ⟨i,hi⟩ := targetCover ρ A y
  refine ⟨Proj.basicOpen (gr ρ A) (elem ρ A i), hi,
    Proj.isAffineOpen_basicOpen _ _ i.2.property i.1.property, ?_⟩
  rw [(hp _ i.1.property _ i.2.property).1]
  have hc : IsOpenImmersion (chart ρ A i) := (cover ρ A).map_prop i
  suffices he : (ss ρ A).ι ⁻¹ᵁ Proj.basicOpen A (elem ρ A i : R) =
      (chart ρ A i).opensRange by
    rw [he]
    exact isAffineOpen_opensRange (chart ρ A i) (H := hc)
  ext x
  change (ss ρ A).ι x ∈ (Proj.basicOpen A (elem ρ A i : R) : Set (Proj A)) ↔
      x ∈ Set.range (chart ρ A i)
  rw [← incl_range, ← chart_fac]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,(ss ρ A).ι.isOpenEmbedding.injective hz⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,rfl⟩


private lemma proj_ext {S : Type u} [CommRing S] (D : ℕ → AddSubgroup S)
    [GradedRing D] (x y : ProjectiveSpectrum D) (d : ℕ) (hd : 0 < d)
    (f : S) (hf : f ∈ D d) (hy : f ∉ y.asHomogeneousIdeal.toIdeal)
    (he : ∀ e, 0 < e → ∀ g ∈ D e,
      g ∉ x.asHomogeneousIdeal.toIdeal ↔ g ∉ y.asHomogeneousIdeal.toIdeal) : x = y := by
  have hx := (he _ hd _ hf).mpr hy
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext
  ext a
  rw [Ideal.IsHomogeneous.mem_iff D x.asHomogeneousIdeal.isHomogeneous,
    Ideal.IsHomogeneous.mem_iff D y.asHomogeneousIdeal.isHomogeneous]
  apply forall_congr'
  intro n
  have hh := he (d+n) (Nat.add_pos_left hd n) _
    (mul_mem_graded hf (decompose D a n).property)
  simpa only [x.isPrime.mul_mem_iff_mem_or_mem, y.isPrime.mul_mem_iff_mem_or_mem,
    hx, hy, false_or, not_iff_not] using hh

lemma onto (red : rationalLinearlyReductive H) (hp : glued ρ A h p) : Surjective p.left := by
  constructor
  intro y
  change ProjectiveSpectrum (gr ρ A) at y
  obtain ⟨i,hi⟩ := targetCover ρ A y
  let f := elem ρ A i
  have hy : f ∉ y.asHomogeneousIdeal.toIdeal := hi
  obtain ⟨q,hq⟩ := (GitClosed.images ρ red).1 ⟨_,y.isPrime⟩
  have hmem (g : B ρ) : (g : R) ∈ q.asIdeal ↔ g ∈ y.asHomogeneousIdeal.toIdeal := by
    change g ∈ (quotientMap ρ q).asIdeal ↔ _
    rw [hq]
  have hn : (f : R) ∉ q.asIdeal.homogeneousCore A :=
    fun hh => hy ((hmem f).mp (Ideal.toIdeal_homogeneousCore_le A _ hh))
  let x : ProjectiveSpectrum A := ⟨q.asIdeal.homogeneousCore A, q.isPrime.homogeneousCore,
    fun le => hn (le (HomogeneousIdeal.mem_irrelevant_of_mem A i.1.property (elem_mem ρ A i)))⟩
  have hx : x ∈ ss ρ A := by
    have sub : Proj.basicOpen A (f : R) ≤ ss ρ A :=
      le_iSup_of_le i.1.val (le_iSup_of_le i.1.property
        (le_iSup_of_le f (le_iSup_of_le i.2.property le_rfl)))
    exact sub (show (show Proj A from x) ∈ Proj.basicOpen A (f : R) from hn)
  let z : (ss ρ A).toScheme := ⟨x,hx⟩
  refine ⟨z,proj_ext (gr ρ A) _ y _ i.1.property f i.2.property hy ?_⟩
  intro e he g hg
  have eq := SetLike.ext_iff.mp (hp e he g hg).1 z
  change g ∉ _ ↔ (g : R) ∉ q.asIdeal.homogeneousCore A at eq
  refine eq.trans (not_congr (Iff.trans ?_ (hmem g)))
  exact ⟨fun hm => Ideal.toIdeal_homogeneousCore_le A _ hm,
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem (show IsHomogeneousElem A (g : R) from ⟨e,hg⟩)⟩


open CartesianMonoidalCategory MonoidalCategory

private lemma emptySections (X : Scheme.{u}) [IsEmpty X] (U : X.Opens) :
    Subsingleton Γ(X,U) := by
  have hu : U = ⊥ := by ext x; exact isEmptyElim x
  subst U
  infer_instance

private lemma emptyUniversal (G : Grp (SchemeOver k)) (X Y : SchemeOver k)
    [IsEmpty X.left] [IsEmpty Y.left] (q : X ⟶ Y) :
    letI := ModObj.trivialAction G.X X
    universal G q := by
  let := ModObj.trivialAction G.X X
  have hem : IsEmpty (G.X ⊗ X).left := (snd G.X X).left.base.hom.1.isEmpty
  refine ⟨⟨⟨rfl,?_⟩,inferInstance,⟨fun y => isEmptyElim y⟩,?_,?_⟩,?_,?_⟩
  · intro U
    have := emptySections Y.left U
    have := emptySections X.left (q.left ⁻¹ᵁ U)
    have := emptySections (G.X ⊗ X).left ((leftMap G.X X).left ⁻¹ᵁ (q.left ⁻¹ᵁ U))
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ =>
      ⟨fun _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩
  · intro Z _ _
    exact isClosed_iff_clusterPt.mpr fun y _ => isEmptyElim y
  · intro Z W _ _ _ _ _
    exact Set.disjoint_left.mpr fun {y} => isEmptyElim y
  · intro Z _ _ t _
    refine ⟨Over.homMk (isInitialOfIsEmpty.to Z.left) (isInitialOfIsEmpty.hom_ext _ _),?_,?_⟩
    · exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
    · intro b _
      exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
  · intro K _ _ _ y
    exact isEmptyElim (y.left (show Spec (.of K) from ⟨⊥,inferInstance⟩))

theorem emptyQuotient (G : Grp (SchemeOver k))
    (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G)
    (red : rationalLinearlyReductive H) (hp : glued ρ A h p)
    (hx : IsEmpty (source ρ A h).left) :
    ∃ _ : ModObj G.X (source ρ A h), induced ρ A h G e ∧ universal G p := by
  have hy : IsEmpty (target ρ A h).left :=
    ⟨fun y => by obtain ⟨x,_⟩ := (onto red hp).surj y; exact isEmptyElim x⟩
  refine ⟨ModObj.trivialAction G.X _,?_,emptyUniversal G _ _ p⟩
  intro D x g d hd f hf hu
  let t := Spec.map (CommRingCat.ofHom ((Localization.awayLift x.toRingHom (f : R) hu).comp
    (algebraMap (Away A (f : R)) (Localization.Away (f : R))))) ≫
      chart ρ A ⟨⟨d,hd⟩,f,hf⟩
  have hd' : IsEmpty (Spec (.of D)) := ⟨fun z => hx.false (t z)⟩
  have hv : IsUnit (((GIT.pair (H := H) x g).comp ρ.coaction) f) := by
    rw [AlgHom.comp_apply,show ρ.coaction f = (f : R) ⊗ₜ[k] (1 : H) from sub_eq_zero.mp f.property]
    simpa [GIT.pair] using hu
  refine ⟨Over.homMk t ?_,hv,?_,?_⟩
  all_goals exact (isInitialOfIsEmpty (X := Spec (.of D))).hom_ext _ _


end GluedProperties
variable {ρ A}
section Restriction
open Algebra.TensorProduct (map)
variable {C L : Type u} [CommRing C] [CommRing L] [Algebra k C] [Algebra k L]
    (j : C →ₐ[k] L) (σ : RationalAlgebraAction H L)

private lemma tensorInj (hj : Function.Injective j) (T : Type u) [CommRing T] [Algebra k T] :
    Function.Injective (map j (AlgHom.id k T)) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := T) j.toLinearMap hj

private lemma restrictAction (hj : Function.Injective j)
    (stable : ∀ x, ∃ y, map j (AlgHom.id k H) y = σ.coaction (j x)) :
    ∃ τ : RationalAlgebraAction H C,
      ∀ x, map j (AlgHom.id k H) (τ.coaction x) = σ.coaction (j x) := by
  choose δ he using stable
  have hi := tensorInj j hj H
  let a : C →ₐ[k] C ⊗[k] H := {
    toFun := δ
    map_zero' := hi (by rw [he]; simp)
    map_one' := hi (by rw [he]; simp)
    map_add' := fun x y => hi (by rw [he, map_add, map_add, map_add, he, he])
    map_mul' := fun x y => hi (by rw [he, map_mul, map_mul, map_mul, he, he])
    commutes' := fun r => hi (by rw [he, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]) }
  let F := map j (AlgHom.id k H)
  have ha (x : C) : F (a x) = σ.coaction (j x) := he x
  refine ⟨⟨a,?_,?_⟩,he⟩
  · intro x
    have l (z : C ⊗[k] H) :
        map j (AlgHom.id k (H ⊗[k] H))
          (TensorProduct.assoc k C H H (a.toLinearMap.rTensor H z)) =
        TensorProduct.assoc k L H H (σ.coaction.toLinearMap.rTensor H (F z)) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ h1 h2 => simp only [map_add,h1,h2]
      | tmul c t =>
        change _ = TensorProduct.assoc k L H H (σ.coaction (j c) ⊗ₜ[k] t)
        rw [← ha]
        change map j (AlgHom.id k (H ⊗[k] H))
          (TensorProduct.assoc k C H H (a c ⊗ₜ[k] t)) = _
        generalize a c = v
        induction v using TensorProduct.inductionOn with
        | add _ _ h1 h2 => simp only [TensorProduct.add_tmul,map_add,h1,h2]
        | tmul => rfl
    have r (z : C ⊗[k] H) :
        map j (AlgHom.id k (H ⊗[k] H)) ((Coalgebra.comul (R := k)).lTensor C z) =
          (Coalgebra.comul (R := k)).lTensor L (F z) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ h1 h2 => simp only [map_add,h1,h2]
      | tmul => rfl
    apply tensorInj j hj (H ⊗[k] H)
    rw [l,r,ha,σ.coassoc]
  · intro x
    have c (z : C ⊗[k] H) :
        j (TensorProduct.rid k C ((Coalgebra.counit (R := k)).lTensor C z)) =
        TensorProduct.rid k L ((Coalgebra.counit (R := k)).lTensor L (F z)) := by
      induction z using TensorProduct.inductionOn with
      | add _ _ h1 h2 => simp only [map_add,h1,h2]
      | tmul x y => exact map_smul j (Coalgebra.counit (R := k) y) x
    apply hj
    rw [c, ha, σ.counit]
end Restriction

open Algebra.TensorProduct (map includeLeft)
open RationalRepresentations
section ChartAction
variable (h : Linearized ρ A) {d : ℕ} {f : B ρ} (hf : (f : R) ∈ A d)

@[instance_reducible] def chartAlgebra (t : R) : Algebra k (Away A t) :=
  ((fromZeroRingHom A (.powers t)).comp (scalar ρ A h)).toAlgebra

def inclusion (t : R) :
    letI := chartAlgebra h t
    Away A t →ₐ[k] Localization.Away t :=
  letI := chartAlgebra h t
  { __ := algebraMap (Away A t) (Localization.Away t)
    commutes' := fun a => by
      change Localization.mk (algebraMap k R a) (1 : Submonoid.powers t) = _
      rw [Localization.mk_eq_mk', IsLocalization.mk'_one]
      rfl }

private abbrev loc (t : R) := IsScalarTower.toAlgHom k R (Localization.Away t)

omit [GradedRing (gr ρ A)] in
include hf in
private lemma fraction (m : ℕ) (x : R) (hx : x ∈ A (m • d)) :
    (Away.mk A hf m x hx).val * loc (k := k) (f : R) ((f : R)^m) =
      loc (k := k) (f : R) x := by
  rw [Away.val_mk, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _

variable (σ : RationalAlgebraAction H (Localization.Away (f : R)))
    (hs : isComoduleMap (rationalToRightComodule ρ) (rationalToRightComodule σ)
      (loc (k := k) (f : R)).toLinearMap)

include hs in
private lemma onLoc (x : R) :
    σ.coaction (loc (k := k) (f : R) x) =
      map (loc (k := k) (f : R)) (AlgHom.id k H) (ρ.coaction x) :=
  (DFunLike.congr_fun hs x).symm

include hs in
private lemma onPow (m : ℕ) :
    σ.coaction (loc (k := k) (f : R) ((f : R)^m)) =
      loc (k := k) (f : R) ((f : R)^m) ⊗ₜ[k] (1 : H) := by
  have he : ρ.coaction ((f : R)^m) = ((f : R)^m) ⊗ₜ[k] (1 : H) :=
    sub_eq_zero.mp (f^m).property
  rw [onLoc σ hs,he]
  rfl

omit [GradedRing (gr ρ A)] in
include hf hs in
private lemma stableChart :
    letI := chartAlgebra h (f : R)
    ∀ z : Away A (f : R), ∃ v, map (inclusion h (f : R)) (AlgHom.id k H) v =
      σ.coaction z.val := by
  let := chartAlgebra h (f : R)
  intro z
  obtain ⟨m,x,hx,rfl⟩ := Away.mk_surjective _ hf z
  let j := loc (k := k) (f : R)
  let D := j ((f : R)^m) ⊗ₜ[k] (1 : H)
  have hu : IsUnit D :=
    (IsLocalization.map_units (Localization.Away (f : R))
      (⟨(f : R)^m,m,rfl⟩ : Submonoid.powers (f : R))).map
        (includeLeft : Localization.Away (f : R) →ₐ[k] Localization.Away (f : R) ⊗[k] H)
  obtain ⟨p,hp,he⟩ := h.graded (m • d)
  have aux (w : R ⊗[k] H) :
      ∃ v, map (inclusion h (f : R)) (AlgHom.id k H) v * D =
        map j (AlgHom.id k H) (p.rTensor H w) := by
    induction w using TensorProduct.inductionOn with
    | add _ _ h1 h2 =>
      obtain ⟨a,ha⟩ := h1
      obtain ⟨b,hb⟩ := h2
      exact ⟨a+b, by rw [map_add,add_mul,ha,hb,map_add,map_add]⟩
    | tmul a b =>
      have hm : p a ∈ A (m • d) := by rw [hp]; exact (decompose A a _).property
      refine ⟨Away.mk A hf m (p a) hm ⊗ₜ[k] b, ?_⟩
      change ((Away.mk A hf m (p a) hm).val ⊗ₜ[k] b) * (j ((f : R)^m) ⊗ₜ[k] (1 : H)) =
        j (p a) ⊗ₜ[k] b
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,fraction hf]
  obtain ⟨v,hv⟩ := aux (ρ.coaction x)
  refine ⟨v,hu.mul_left_inj.mp ?_⟩
  have px : p x = x := by rw [hp, decompose_of_mem_same A hx]
  rw [hv, ← he, px, ← onLoc σ hs]
  change _ = σ.coaction _ * (j ((f : R)^m) ⊗ₜ[k] (1 : H))
  rw [← onPow σ hs, ← map_mul, fraction hf]

omit [GradedRing (gr ρ A)] in
include hs hf in
private lemma locFixedIff (m : ℕ) (x : R) (hx : x ∈ A (m • d)) :
    (Away.mk A hf m x hx).val ∈ B σ ↔ loc (k := k) (f : R) x ∈ B σ := by
  let t := loc (k := k) (f : R) ((f : R)^m)
  let z := (Away.mk A hf m x hx).val
  have u : IsUnit t :=
    IsLocalization.map_units (Localization.Away (f : R))
      (⟨(f : R)^m,m,rfl⟩ : Submonoid.powers (f : R))
  have et : σ.coaction t = t ⊗ₜ[k] (1 : H) := onPow σ hs m
  rw [← fraction hf m x hx]
  constructor
  · intro hz
    exact (B σ).mul_mem hz (sub_eq_zero.mpr et)
  · intro hz
    apply sub_eq_zero.mpr
    have eq : σ.coaction (z*t) = (z*t) ⊗ₜ[k] (1 : H) := sub_eq_zero.mp hz
    rw [map_mul,et] at eq
    apply (u.map (includeLeft : Localization.Away (f : R) →ₐ[k]
      Localization.Away (f : R) ⊗[k] H)).mul_right_cancel
    change σ.coaction z * (t ⊗ₜ[k] (1 : H)) = (z ⊗ₜ[k] (1 : H)) * (t ⊗ₜ[k] (1 : H))
    rw [eq, Algebra.TensorProduct.tmul_mul_tmul,one_mul]

include hs h in
private lemma locInvariants (red : rationalLinearlyReductive H)
    (hb : f ∈ gr ρ A d) (z : Away A (f : R)) :
    z.val ∈ B σ ↔ z ∈ Set.range (Away.map (inc ρ A) f) := by
  have hf' : (f : R) ∈ A d := hb
  constructor
  · obtain ⟨m,x,hx,rfl⟩ := Away.mk_surjective _ hf' z
    intro hz
    have hloc := (locFixedIff hf' σ hs m x hx).mp hz
    obtain ⟨b,av,_⟩ := GitAverage.reductive red
    let P := GIT.average (rationalToRightComodule ρ) b
    obtain ⟨p,hp,he⟩ := h.graded (m • d)
    have hm : isComoduleMap (rationalToRightComodule ρ) (rationalToRightComodule ρ) p :=
      LinearMap.ext fun a => (he a).symm
    have px : p x = x := by rw [hp, decompose_of_mem_same A hx]
    have hh : P x ∈ A (m • d) := by
      have hpx : P x = p (P x) := by
        simpa only [px] using av.natural _ _ p hm x
      rw [hpx,hp]
      exact (decompose A _ _).property
    let y : B ρ := ⟨P x,av.fixed _ _⟩
    have hy : y ∈ gr ρ A (m • d) := hh
    have eq : loc (k := k) (f : R) (P x) = loc (k := k) (f : R) x :=
      (av.natural _ _ _ hs x).symm.trans (av.retract _ _ hloc)
    refine ⟨Away.mk _ hb m y hy,?_⟩
    apply val_injective (x := Submonoid.powers (f : R)) (𝒜 := A)
    rw [Away.map_mk]
    change (Away.mk A hf' m (P x) hh).val = _
    apply (IsLocalization.map_units (Localization.Away (f : R))
      (⟨(f : R)^m,m,rfl⟩ : Submonoid.powers (f : R))).mul_right_cancel
    change _ * loc (k := k) (f : R) ((f : R)^m) = _ * loc (k := k) (f : R) ((f : R)^m)
    rw [fraction hf',fraction hf',eq]
  · rintro ⟨w,rfl⟩
    obtain ⟨m,y,hy,rfl⟩ := Away.mk_surjective _ hb w
    rw [Away.map_mk]
    have hy' : (y : R) ∈ A (m • d) := hy
    apply (locFixedIff hf' σ hs m y hy').mpr
    apply sub_eq_zero.mpr
    change σ.coaction _ = loc (k := k) (f : R) y ⊗ₜ[k] (1 : H)
    rw [onLoc σ hs,show ρ.coaction y = (y : R) ⊗ₜ[k] (1 : H) from sub_eq_zero.mp y.property]
    rfl

omit [GradedRing (gr ρ A)] in
lemma chartFinite [Algebra.FiniteType k R] (t : R) (ht : t ∈ A d) :
    letI := chartAlgebra h t
    Algebra.FiniteType k (Away A t) := by
  let := chartAlgebra h t
  let := (scalar ρ A h).toAlgebra
  have : IsScalarTower k (A 0) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (A 0) (Away A t) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (A 0) R := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have ft : Algebra.FiniteType k (A 0) := by
    apply Algebra.FiniteType.of_surjective (Algebra.ofId k (A 0))
    intro x
    obtain ⟨a,ha⟩ := h.constants _ x.property
    exact ⟨a,Subtype.ext ha⟩
  exact Algebra.FiniteType.trans ft (Away.finiteType t d ht)

/-- Coaction obtained from localization on the cone. The inclusion in
the full localization is equivariant and detects the fixed functions. -/
lemma chartAction (red : rationalLinearlyReductive H) (hb : f ∈ gr ρ A d) :
    letI := chartAlgebra h (f : R)
    ∃ (τ : RationalAlgebraAction H (Away A (f : R)))
      (s : RationalAlgebraAction H (Localization.Away (f : R))),
      (∀ x, s.coaction (algebraMap R (Localization.Away (f : R)) x) =
        map (IsScalarTower.toAlgHom k R (Localization.Away (f : R))) (AlgHom.id k H)
          (ρ.coaction x)) ∧
      (∀ z, map (inclusion h (f : R)) (AlgHom.id k H) (τ.coaction z) = s.coaction z.val) ∧
      ∃ b : Away (gr ρ A) f ≃+* B τ, ∀ z, (b z : Away A (f : R)) = Away.map (inc ρ A) f z := by
  let := chartAlgebra h (f : R)
  have il : IsLocalization ((Submonoid.powers f).map (B ρ).val.toMonoidHom)
      (Localization.Away (f : R)) := by
    rw [Submonoid.map_powers]
    exact inferInstanceAs (IsLocalization (Submonoid.powers (f : R)) (Localization.Away (f : R)))
  obtain ⟨s,hs,_⟩ := (GIT01.reynoldsHilbert red).1.2.2 ρ (.powers f) (Localization.Away (f : R))
  have inj : Function.Injective (inclusion h (f : R)) := val_injective (𝒜 := A) (.powers (f : R))
  have hf' : (f : R) ∈ A d := hb
  obtain ⟨τ,ht⟩ := restrictAction (inclusion h (f : R)) s inj (stableChart h hf' s hs)
  refine ⟨τ,s,onLoc s hs,ht,?_⟩
  have eq (z : Away A (f : R)) : z ∈ B τ ↔ z ∈ Set.range (Away.map (inc ρ A) f) := by
    rw [← locInvariants (h := h) (σ := s) (hs := hs) red hb z]
    have he : z ∈ B τ ↔ τ.coaction z = z ⊗ₜ[k] (1 : H) := sub_eq_zero
    rw [he, ← (tensorInj _ inj H).eq_iff,ht]
    exact sub_eq_zero.symm
  let b : Away (gr ρ A) f →+* B τ :=
    (Away.map (inc ρ A) f).codRestrict (B τ) (fun z => (eq _).mpr ⟨z,rfl⟩)
  have bij : Function.Bijective b := by
    constructor
    · exact fun x y e => chartInjective ρ A hb (congrArg Subtype.val e)
    · intro y
      obtain ⟨z,hz⟩ := (eq _).mp y.property
      exact ⟨z,Subtype.ext hz⟩
  exact ⟨RingEquiv.ofBijective b bij,fun _ => rfl⟩
end ChartAction

section Descent
variable {h : Linearized ρ A} {p : source ρ A h ⟶ target ρ A h}

private lemma affEpi {C : Type u} [CommRing C] [Algebra k C]
    (τ : RationalAlgebraAction H C) (red : rationalLinearlyReductive H) :
    Epi (GIT02.p τ) := by
  constructor
  intro Z a b e
  apply GIT02.compatUnique τ (GIT02.p τ ≫ a) red (c := 𝟙 _)
  · intro W t x ht
    rw [Category.comp_id] at ht
    rw [ht,Category.assoc]
  · intro W t x ht
    rw [Category.comp_id] at ht
    rw [ht,Category.assoc,e]

private def fixedIso {C D : Type u} [CommRing C] [CommRing D] [Algebra k C]
    {τ : RationalAlgebraAction H C} (b : D ≃+* B τ) :
    Spec (.of (B τ)) ≅ Spec (.of D) := Scheme.Spec.mapIso b.toCommRingCatIso.op

private lemma fixedIso_fac {C D : Type u} [CommRing C] [CommRing D] [Algebra k C]
    {τ : RationalAlgebraAction H C} (b : D ≃+* B τ) (r : D →+* C)
    (he : ∀ x, (b x : C) = r x) :
    GIT02.p τ ≫ (fixedIso b).hom = Spec.map (CommRingCat.ofHom r) := by
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom b.toRingHom) = _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext he))

private lemma chartEpi (h : Linearized ρ A) (red : rationalLinearlyReductive H)
    {d : ℕ} {f : B ρ} (hf : f ∈ gr ρ A d) : Epi (π ρ A f) := by
  let := chartAlgebra h (f : R)
  obtain ⟨τ,_,_,_,b,he⟩ := chartAction h red hf
  have := affEpi τ red
  have eq := fixedIso_fac b (Away.map (inc ρ A) f) he
  have e : GIT02.p τ ≫ (fixedIso b).hom = π ρ A f := eq
  rw [← e]
  infer_instance

private lemma chart_comm (hp : glued ρ A h p) (i : Index ρ A) :
    chart ρ A i ≫ p.left = π ρ A (elem ρ A i) ≫ dest ρ A i := by
  obtain ⟨j,hj,he⟩ := (hp _ i.1.property _ i.2.property).2
  have eq : chart ρ A i = j := (cancel_mono (ss ρ A).ι).mp ((chart_fac ρ A i).trans hj.symm)
  rw [eq]
  exact he

set_option backward.isDefEq.respectTransparency false in
lemma epic (red : rationalLinearlyReductive H) (hp : glued ρ A h p) : Epi p.left := by
  constructor
  intro Z a b he
  apply (Proj.affineOpenCover (gr ρ A)).openCover.hom_ext
  intro i
  have := chartEpi h red i.2.property
  change dest ρ A i ≫ a = dest ρ A i ≫ b
  apply (cancel_epi (π ρ A (elem ρ A i))).mp
  rw [← Category.assoc, ← Category.assoc, ← chart_comm hp, Category.assoc, Category.assoc, he]

@[reassoc] private lemma chart_transition {d e : ℕ} {f g x : B ρ}
    (hd : 0 < d) (he : 0 < e) (hf : f ∈ gr ρ A d) (hg : g ∈ gr ρ A e)
    (hx : x = f * g) :
    Spec.map (CommRingCat.ofHom (awayMap A (show (g : R) ∈ A e from hg)
      (show (x : R) = (f : R) * (g : R) from congrArg Subtype.val hx))) ≫
      chart ρ A ⟨⟨d,hd⟩,f,hf⟩ =
    chart ρ A ⟨⟨d+e,by omega⟩,x,hx ▸ mul_mem_graded hf hg⟩ := by
  apply (cancel_mono (ss ρ A).ι).mp
  rw [Category.assoc,chart_fac,chart_fac,incl,incl]
  erw [Proj.SpecMap_awayMap_awayι]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma descendLocal {Z : Scheme.{u}} (q : (ss ρ A).toScheme ⟶ Z)
    (red : rationalLinearlyReductive H) (hp : glued ρ A h p)
    (hf : ∀ i : Index ρ A, ∃ t, π ρ A (elem ρ A i) ≫ t = chart ρ A i ≫ q) :
    ∃ t, p.left ≫ t = q := by
  choose t ht using hf
  let U := (Proj.affineOpenCover (gr ρ A)).openCover
  have agree (i j : Index ρ A) : pullback.fst (dest ρ A i) (dest ρ A j) ≫ t i =
      pullback.snd (dest ρ A i) (dest ρ A j) ≫ t j := by
    let f := elem ρ A i
    let g := elem ρ A j
    have hm : f*g ∈ gr ρ A (i.1.val+j.1.val) := mul_mem_graded i.2.property j.2.property
    have := chartEpi h red hm
    apply (cancel_epi (Proj.pullbackAwayιIso (gr ρ A) i.2.property i.1.property
      j.2.property j.1.property (show f*g = _ from rfl)).inv).mp
    dsimp only [dest]
    rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
    apply (cancel_epi (π ρ A (f*g))).mp
    rw [← Category.assoc,← Category.assoc,
      ← transition ρ A i.2.property j.2.property (show f*g = _ from rfl),
      ← transition ρ A j.2.property i.2.property (mul_comm f g),
      Category.assoc, Category.assoc, ht, ht]
    erw [chart_transition_assoc i.1.property j.1.property i.2.property j.2.property (show f*g = _ from rfl),
      chart_transition_assoc j.1.property i.1.property j.2.property i.2.property (mul_comm f g)]
    rfl
  let T : ∀ i : U.I₀, U.X i ⟶ Z := fun i => t i
  let v := U.glueMorphisms T agree
  refine ⟨v,?_⟩
  apply (cover ρ A).openCover.hom_ext
  intro i
  change chart ρ A i ≫ p.left ≫ v = chart ρ A i ≫ q
  rw [← Category.assoc,chart_comm hp,Category.assoc,
    show dest ρ A i ≫ v = t i from U.ι_glueMorphisms T agree i, ht]

/-- Invariance tested on the affine chart actions. -/
def chartInvariant {Z : SchemeOverRing k} (q : source ρ A h ⟶ Z) : Prop :=
  ∀ i : Index ρ A,
    letI := chartAlgebra h (elem ρ A i : R)
    ∃ (τ : RationalAlgebraAction H (Away A (elem ρ A i : R)))
      (b : Away (gr ρ A) (elem ρ A i) ≃+* B τ),
      (∀ z, (b z : Away A (elem ρ A i : R)) = Away.map (inc ρ A) (elem ρ A i) z) ∧
      GIT02.invariant τ (chart ρ A i ≫ q.left)

set_option backward.isDefEq.respectTransparency false in
lemma factor [IsAlgClosed k] [Algebra.Smooth k H] [Algebra.FiniteType k R]
    (red : rationalLinearlyReductive H) (hp : glued ρ A h p)
    {Z : SchemeOverRing k} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (q : source ρ A h ⟶ Z) (hq : chartInvariant q) :
    ∃! t : target ρ A h ⟶ Z, p ≫ t = q := by
  have := epic red hp
  have hf (i : Index ρ A) : ∃ t, π ρ A (elem ρ A i) ≫ t = chart ρ A i ≫ q.left := by
    let := chartAlgebra h (elem ρ A i : R)
    have ft := chartFinite h _ (elem_mem ρ A i)
    obtain ⟨τ,b,he,hinv⟩ := hq i
    have hw : (chart ρ A i ≫ q.left) ≫ Z.hom =
        Spec.map (CommRingCat.ofHom (algebraMap k (Away A (elem ρ A i : R)))) := by
      rw [Category.assoc, Over.w]
      change chart ρ A i ≫ (ss ρ A).ι ≫ Proj.toSpecZero A ≫ _ = _
      rw [chart_fac_assoc,incl,Proj.awayι_toSpecZero_assoc,← Spec.map_comp]
      rfl
    obtain ⟨v,⟨_,hv⟩,_⟩ := GIT02.categoricalProof τ red Z _ hw hinv
    have e : GIT02.p τ ≫ (fixedIso b).hom = π ρ A (elem ρ A i) :=
      fixedIso_fac b _ he
    refine ⟨(fixedIso b).inv ≫ v,?_⟩
    rw [← e,Category.assoc,Iso.hom_inv_id_assoc]
    exact hv
  obtain ⟨v,hv⟩ := descendLocal q.left red hp hf
  have hw : v ≫ Z.hom = (target ρ A h).hom := by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc,hv,Over.w,Over.w]
  refine ⟨Over.homMk v hw, Over.OverMorphism.ext hv, ?_⟩
  intro t ht
  apply Over.OverMorphism.ext
  apply (cancel_epi p.left).mp
  exact (congrArg (fun a : source ρ A h ⟶ Z => a.left) ht).trans hv.symm

end Descent

section Equivariance
variable (h : Linearized ρ A)

structure ChartData (f : B ρ) where
  action : letI := chartAlgebra h (f : R); RationalAlgebraAction H (Away A (f : R))
  localized : RationalAlgebraAction H (Localization.Away (f : R))
  onBase : ∀ x, localized.coaction (algebraMap R (Localization.Away (f : R)) x) =
    map (IsScalarTower.toAlgHom k R (Localization.Away (f : R))) (AlgHom.id k H) (ρ.coaction x)
  onChart : letI := chartAlgebra h (f : R); ∀ z, map (inclusion h (f : R)) (AlgHom.id k H) (action.coaction z) =
    localized.coaction z.val
  equiv : letI := chartAlgebra h (f : R); Away (gr ρ A) f ≃+* B action
  agrees : letI := chartAlgebra h (f : R); ∀ z, (equiv z : Away A (f : R)) = Away.map (inc ρ A) f z

def dataFor (red : rationalLinearlyReductive H) {d : ℕ} {f : B ρ} (hf : f ∈ gr ρ A d) :
    ChartData h f :=
  Classical.choice (by
    let := chartAlgebra h (f : R)
    obtain ⟨a,s,hb,hc,b,he⟩ := chartAction h red hf
    exact ⟨⟨a,s,hb,hc,b,he⟩⟩)

variable {h} {f g u : B ρ} {e : ℕ}
    (hg : (g : R) ∈ A e) (hu : (u : R) = (f : R) * g)

def restriction (h : Linearized ρ A) {a b c : R} (hb : b ∈ A e) (hc : c = a * b) :
    letI := chartAlgebra h a; letI := chartAlgebra h c; Away A a →ₐ[k] Away A c :=
  letI := chartAlgebra h a
  letI := chartAlgebra h c
  { __ := awayMap A hb hc
    commutes' := fun r => awayMap_fromZeroRingHom A hb hc (scalar ρ A h r) }

lemma ChartData.transition (a : ChartData h f) (b : ChartData h u)
    (hg : (g : R) ∈ A e) (hu : (u : R) = (f : R) * g) (z : Away A (f : R)) :
    letI := chartAlgebra h (f : R)
    letI := chartAlgebra h (u : R)
    b.action.coaction (restriction h hg hu z) =
      map (restriction h hg hu) (AlgHom.id k H) (a.action.coaction z) := by
  let := chartAlgebra h (f : R)
  let := chartAlgebra h (u : R)
  let v : Localization.Away (f : R) →ₐ[k] Localization.Away (u : R) :=
    IsLocalization.Away.liftAlgHom (f : R) (f := loc (k := k) (u : R))
      (isUnit_of_dvd_unit (map_dvd _ ⟨_,hu⟩) (IsLocalization.Away.algebraMap_isUnit (u : R)))
  have vloc (x : R) : v (loc (k := k) (f : R) x) = loc (k := k) (u : R) x :=
    IsLocalization.Away.lift_eq (f : R) (g := (loc (k := k) (u : R)).toRingHom)
      (isUnit_of_dvd_unit (map_dvd _ ⟨_,hu⟩) (IsLocalization.Away.algebraMap_isUnit (u : R))) x
  have he : (b.localized.coaction.comp v) =
      (map v (AlgHom.id k H)).comp a.localized.coaction := by
    apply IsLocalization.algHom_ext (.powers (f : R))
    apply AlgHom.ext
    intro x
    change b.localized.coaction (v (loc (k := k) (f : R) x)) =
      map v (AlgHom.id k H) (a.localized.coaction (algebraMap R _ x))
    rw [vloc,a.onBase]
    change b.localized.coaction (algebraMap R _ x) = _
    rw [b.onBase]
    generalize ρ.coaction x = w
    induction w using TensorProduct.inductionOn with
    | add _ _ h1 h2 => simp only [map_add,h1,h2]
    | tmul x y => exact congrArg (fun l => l ⊗ₜ[k] y) (vloc x).symm
  have hv (x : Away A (f : R)) :
      (restriction h hg hu x).val = v x.val := val_awayMap A hg hu x
  have hi : Function.Injective (inclusion h (u : R)) := val_injective (𝒜 := A) _
  apply tensorInj _ hi H
  rw [b.onChart,hv]
  have hz := DFunLike.congr_fun he z.val
  change b.localized.coaction (v z.val) = map v (AlgHom.id k H) (a.localized.coaction z.val) at hz
  rw [hz,← a.onChart]
  generalize a.action.coaction z = w
  induction w using TensorProduct.inductionOn with
  | add _ _ h1 h2 => simp only [map_add,h1,h2]
  | tmul x y => exact congrArg (fun l => l ⊗ₜ[k] y) (hv x).symm

variable {D : Type u} [CommRing D] [Algebra k D]

def evalChart (h : Linearized ρ A) (x : R →ₐ[k] D) {t : R} (hx : IsUnit (x t)) :
    letI := chartAlgebra h t
    Away A t →ₐ[k] D :=
  letI := chartAlgebra h t
  (IsLocalization.Away.liftAlgHom t (f := x) hx).comp (inclusion h t)

lemma ChartData.evaluate (a : ChartData h f) (x : R →ₐ[k] D) (g : H →ₐ[k] D)
    (hx : IsUnit (x f)) (hy : IsUnit (((GIT.pair (H := H) x g).comp ρ.coaction) f)) :
    letI := chartAlgebra h (f : R)
    (GIT.pair (H := H) (evalChart h x hx) g).comp a.action.coaction =
      evalChart h ((GIT.pair (H := H) x g).comp ρ.coaction) hy := by
  let := chartAlgebra h (f : R)
  let v : Localization.Away (f : R) →ₐ[k] D := IsLocalization.Away.liftAlgHom _ (f := x) hx
  let y := (GIT.pair (H := H) x g).comp ρ.coaction
  let w : Localization.Away (f : R) →ₐ[k] D := IsLocalization.Away.liftAlgHom _ (f := y) hy
  have hv (r : R) : v (algebraMap R _ r) = x r := IsLocalization.Away.lift_eq (f : R) (g := x.toRingHom) hx r
  have he : (GIT.pair (H := H) v g).comp a.localized.coaction = w := by
    apply IsLocalization.algHom_ext (.powers (f : R))
    apply AlgHom.ext
    intro r
    change GIT.pair (H := H) v g (a.localized.coaction (algebraMap R _ r)) = w (algebraMap R _ r)
    rw [a.onBase, show w (algebraMap R _ r) = y r from IsLocalization.Away.lift_eq (f : R) (g := y.toRingHom) hy r]
    change _ = GIT.pair (H := H) x g (ρ.coaction r)
    generalize ρ.coaction r = t
    induction t using TensorProduct.inductionOn with
    | add _ _ h1 h2 => simp only [map_add,h1,h2]
    | tmul r s => exact congrArg (fun l => l * g s) (hv r)
  apply AlgHom.ext
  intro z
  change GIT.pair (H := H) (evalChart h x hx) g (a.action.coaction z) = w z.val
  rw [← he,AlgHom.comp_apply,← a.onChart]
  generalize a.action.coaction z = t
  induction t using TensorProduct.inductionOn with
  | add _ _ h1 h2 => simp only [map_add,h1,h2]
  | tmul => rfl

end Equivariance

section Images
variable {h : Linearized ρ A} {p : source ρ A h ⟶ target ρ A h}
    (red : rationalLinearlyReductive H)

private lemma destRange (i : Index ρ A) :
    Set.range (dest ρ A i) =
      (Proj.basicOpen (gr ρ A) (elem ρ A i) : Set (Proj (gr ρ A))) :=
  congrArg (fun U : (Proj (gr ρ A)).Opens => (U : Set (Proj (gr ρ A))))
    (Proj.opensRange_awayι (gr ρ A) _ i.2.property i.1.property)

private lemma destOpen (i : Index ρ A) : IsOpenImmersion (dest ρ A i) :=
  (Proj.affineOpenCover (gr ρ A)).map_prop i

private lemma image_on_chart (hp : glued ρ A h p) (i : Index ρ A)
    (Z : Set (source ρ A h).left) :
    dest ρ A i ⁻¹' (p.left '' Z) = π ρ A (elem ρ A i) '' (chart ρ A i ⁻¹' Z) := by
  ext y
  constructor
  · rintro ⟨x,hx,he⟩
    have hy : p.left x ∈ (Proj.basicOpen (gr ρ A) (elem ρ A i) : Set (Proj (gr ρ A))) := by
      rw [he,← destRange]
      exact ⟨y,rfl⟩
    have hm := (SetLike.ext_iff.mp (hp _ i.1.property _ i.2.property).1 x).mp hy
    change (ss ρ A).ι x ∈ (Proj.basicOpen A (elem ρ A i : R) : Set (Proj A)) at hm
    rw [← incl_range,← chart_fac] at hm
    obtain ⟨z,hz⟩ := hm
    have hz' : chart ρ A i z = x := (ss ρ A).ι.isOpenEmbedding.injective hz
    have := destOpen (ρ := ρ) (A := A) i
    refine ⟨z,show chart ρ A i z ∈ Z from hz'.symm ▸ hx,(dest ρ A i).isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun t : Spec (.of (Away A (elem ρ A i : R))) ⟶ (target ρ A h).left => t z) (chart_comm hp i)).symm.trans ((congrArg p.left hz').trans he)
  · rintro ⟨z,hz,rfl⟩
    refine ⟨chart ρ A i z,hz,?_⟩
    exact congrArg (fun t : Spec (.of (Away A (elem ρ A i : R))) ⟶ (target ρ A h).left => t z) (chart_comm hp i)

def chartStable (h : Linearized ρ A) (Z : Set (source ρ A h).left) : Prop :=
  ∀ i : Index ρ A,
    letI := chartAlgebra h (elem ρ A i : R)
    stableSet (dataFor h red i.2.property).action (chart ρ A i ⁻¹' Z)

variable [IsAlgClosed k] [Algebra.Smooth k H] [Algebra.FiniteType k R]

private lemma imageRestriction (hp : glued ρ A h p) (i : Index ρ A)
    (Z : Set (source ρ A h).left) (hz : IsClosed Z) (hs : chartStable red h Z) :
    IsClosed (dest ρ A i ⁻¹' (p.left '' Z)) ∧
    ∀ W, IsClosed W → chartStable red h W → Disjoint Z W →
      Disjoint (dest ρ A i ⁻¹' (p.left '' Z)) (dest ρ A i ⁻¹' (p.left '' W)) := by
  let := chartAlgebra h (elem ρ A i : R)
  let a := dataFor h red i.2.property
  have ft := chartFinite h _ (elem_mem ρ A i)
  let j := (fixedIso a.equiv).hom
  have he : GIT02.p a.action ≫ j = π ρ A (elem ρ A i) := fixedIso_fac a.equiv _ a.agrees
  have eq (V : Set (source ρ A h).left) :
      dest ρ A i ⁻¹' (p.left '' V) =
        j '' (quotientMap a.action '' (chart ρ A i ⁻¹' V)) := by
    rw [image_on_chart hp, ← he]
    exact Set.image_comp j (quotientMap a.action) _
  have good := (GitClosed.closedSets a.action red _ (hz.preimage (chart ρ A i).continuous)
    (hs i)).2
  rw [eq]
  refine ⟨j.homeomorph.isClosedMap _ good.1,?_⟩
  intro W hw ht hd
  rw [eq]
  exact Set.disjoint_image_of_injective j.homeomorph.injective
    (good.2 _ (hw.preimage (chart ρ A i).continuous) (ht i) (hd.preimage _))

lemma closedImages (hp : glued ρ A h p)
    (Z : Set (source ρ A h).left) (hz : IsClosed Z) (hs : chartStable red h Z) :
    IsClosed (p.left '' Z) ∧ ∀ W, IsClosed W → chartStable red h W →
      Disjoint Z W → Disjoint (p.left '' Z) (p.left '' W) := by
  have coverY (y : (target ρ A h).left) : ∃ i, y ∈ Set.range (dest ρ A i) := by
    obtain ⟨i,hi⟩ := targetCover ρ A y
    exact ⟨i,by rw [destRange]; exact hi⟩
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨i,x,rfl⟩ := coverY y
    have := destOpen (ρ := ρ) (A := A) i
    have hc := (imageRestriction red hp i Z hz hs).1
    exact ⟨_,Set.image_preimage_subset (dest ρ A i) (p.left '' Z)ᶜ,
      (dest ρ A i).isOpenMap _ hc.isOpen_compl,⟨x,hy,rfl⟩⟩
  · intro W hw ht hd
    apply Set.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨i,x,rfl⟩ := coverY y
    exact Set.disjoint_left.mp ((imageRestriction red hp i Z hz hs).2 W hw ht hd)
      (show x ∈ dest ρ A i ⁻¹' (p.left '' Z) from hy) hy'

end Images
end GeoVolumeTwo.GitProj

/- Construct the action on affine test schemes and descend it along the chart cover. -/

namespace GeoVolumeTwo.GitProj
open CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {R : Type u} [CommRing R] [Algebra k R] {ρ : RationalAlgebraAction H R}
  {A : ℕ → AddSubgroup R} [GradedRing A] [GradedRing (gr ρ A)]
open Opposite WithConv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Tests
abbrev S (D : TestAlgebra k) := (testSpec k).obj (op D)
abbrev sp {C D : TestAlgebra k} (x : C →ₐ[k] D) : S D ⟶ S C :=
  (testSpec k).map (CommAlgCat.ofHom x).op
variable {X Y Z T : SchemeOver k} {C D E : TestAlgebra k}
lemma full (x : S D ⟶ S C) : ∃ a : C →ₐ[k] D, sp a = x := by
  have : (testSpec k).Full := algSpec.instFull
  obtain ⟨a,ha⟩ := (testSpec k).map_surjective x
  exact ⟨a.unop.hom,ha⟩
lemma faithful {x y : C →ₐ[k] D} (he : sp x = sp y) : x = y := by
  have : (testSpec k).Faithful := algSpec.instFaithful
  exact congrArg (fun f : op D ⟶ op C => f.unop.hom) ((testSpec k).map_injective he)
@[reassoc] lemma sp_comp (x : C →ₐ[k] D) (y : D →ₐ[k] E) : sp y ≫ sp x = sp (y.comp x) :=
  ((testSpec k).map_comp (CommAlgCat.ofHom y).op (CommAlgCat.ofHom x).op).symm
abbrev dom (X : SchemeOver k) {U : Scheme.{u}} (a : U ⟶ X.left) := Over.mk (a ≫ X.hom)
abbrev leg (X : SchemeOver k) {U : Scheme.{u}} (a : U ⟶ X.left) : dom X a ⟶ X :=
  Over.homMk a rfl

lemma ext {f g : X ⟶ Y} (h : ∀ (D : TestAlgebra k) (x : Points X D), x ≫ f = x ≫ g) :
    f = g := by
  apply Over.OverMorphism.ext
  apply X.left.affineCover.hom_ext
  intro i
  let a := X.left.affineCover.f i
  obtain ⟨D,⟨e⟩⟩ := essImage_algSpec (G := dom X a) |>.mpr (by
    change IsAffine (X.left.affineCover.X i)
    infer_instance)
  have he := h D.unop (e.hom ≫ leg X a)
  rw [Category.assoc,Category.assoc,cancel_epi] at he
  exact congrArg (fun m : dom X a ⟶ Y => m.left) he

lemma through (U : X.left.OpenCover) {f g : X ⟶ Y}
    (h : ∀ (D : TestAlgebra k) (x : Points X D) (i : U.I₀)
      (z : S D ⟶ dom X (U.f i)), z ≫ leg X (U.f i) = x → x ≫ f = x ≫ g) :
    f = g := by
  apply Over.OverMorphism.ext
  apply U.hom_ext
  intro i
  suffices leg X (U.f i) ≫ f = leg X (U.f i) ≫ g from
    congrArg (fun m : dom X (U.f i) ⟶ Y => m.left) this
  apply ext
  intro D z
  simpa only [Category.assoc] using h D _ i z rfl

/-- Gluing a partially specified natural operation. On a covering family
of affine tests the rule is defined, and wherever defined it is unique. -/
lemma realize (U : X.left.OpenCover)
    (P : ∀ D : TestAlgebra k, Points X D → Points Y D → Prop)
    (existsOn : ∀ D x i (z : S D ⟶ dom X (U.f i)), z ≫ leg X (U.f i) = x → ∃ y, P D x y)
    (unique : ∀ D x y y', P D x y → P D x y' → y = y')
    (pre : ∀ D E (t : S E ⟶ S D) x y, P D x y → P E (t ≫ x) (t ≫ y)) :
    ∃ f : X ⟶ Y, ∀ D x y, P D x y → x ≫ f = y := by
  let V := U.affineRefinement.openCover
  have localExists (i : V.I₀) :
      ∃ v : dom X (V.f i) ⟶ Y, ∀ D (t : S D ⟶ dom X (V.f i)),
        P D (t ≫ leg X (V.f i)) (t ≫ v) := by
    obtain ⟨D,⟨e⟩⟩ := essImage_algSpec (G := dom X (V.f i)) |>.mpr (by
      change IsAffine (V.X i)
      infer_instance)
    let b : dom X (V.f i) ⟶ dom X (U.f i.1) :=
      Over.homMk ((U.X i.1).affineCover.f i.2) (Category.assoc ..).symm
    obtain ⟨y,hy⟩ := existsOn D.unop (e.hom ≫ leg X (V.f i)) i.1 (e.hom ≫ b)
      (by rw [Category.assoc]; rfl)
    refine ⟨e.inv ≫ y,fun E t => ?_⟩
    simpa only [Category.assoc,Iso.inv_hom_id_assoc] using pre _ E (t ≫ e.inv) _ _ hy
  choose v hv using localExists
  let w (i : V.I₀) := (v i).left
  have agree (i j : V.I₀) :
      pullback.fst (V.f i) (V.f j) ≫ w i = pullback.snd _ _ ≫ w j := by
    let l := pullback.fst (V.f i) (V.f j)
    let r := pullback.snd (V.f i) (V.f j)
    let a := leg (dom X (V.f i)) l
    let b : dom (dom X (V.f i)) l ⟶ dom X (V.f j) :=
      Over.homMk r (pullback.condition_assoc X.hom).symm
    suffices a ≫ v i = b ≫ v j from congrArg (fun m => Over.Hom.left m) this
    apply ext
    intro D t
    have eq : a ≫ leg X (V.f i) = b ≫ leg X (V.f j) := Over.OverMorphism.ext pullback.condition
    have h1 := hv i D (t ≫ a)
    have h2 := hv j D (t ≫ b)
    rw [Category.assoc,eq,Category.assoc] at h1
    rw [Category.assoc,Category.assoc] at h2
    exact unique _ _ _ _ h1 h2
  let m := V.glueMorphisms w agree
  have hm : m ≫ Y.hom = X.hom := by
    apply V.hom_ext
    intro i
    rw [← Category.assoc,V.ι_glueMorphisms w agree]
    exact Over.w (v i)
  let f : X ⟶ Y := Over.homMk m hm
  refine ⟨f, ?_⟩
  intro D x y h
  apply through (V.pullback₁ x.left)
  intro E a i z hz
  let b : dom (S D) ((V.pullback₁ x.left).f i) ⟶ dom X (V.f i) :=
    Over.homMk (V.pullbackHom x.left i) (by
      change _ ≫ V.f i ≫ X.hom = _ ≫ (S D).hom
      rw [V.pullbackHom_map_assoc,Over.w])
  have e : b ≫ leg X (V.f i) = leg (S D) ((V.pullback₁ x.left).f i) ≫ x :=
    Over.OverMorphism.ext (V.pullbackHom_map _ _)
  have ef : leg X (V.f i) ≫ f = v i := Over.OverMorphism.ext (V.ι_glueMorphisms w agree i)
  have h1 := hv i E (z ≫ b)
  rw [Category.assoc,e,← Category.assoc,hz,← ef,← Category.assoc,Category.assoc z b,e,
    ← Category.assoc z,hz,Category.assoc] at h1
  exact unique _ _ _ _ h1 (pre D E a x y h)

open scoped CategoryTheory.Obj
open MonObj GrpObj
variable (G : Grp (SchemeOver k)) (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G)

abbrev Gr (H : HopfAlgebraCategory k) (D : TestAlgebra k) := WithConv (H →ₐ[k] D)
def gp (g : S D ⟶ G.X) : Gr H D := e.inv.app D g

lemma gp_pre (g : S D ⟶ G.X) (t : D →ₐ[k] E) :
    (gp G e (sp t ≫ g)).ofConv = t.comp (gp G e g).ofConv :=
  congrArg WithConv.ofConv
    (DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.inv.naturality (CommAlgCat.ofHom t))) g)

lemma gp_mul (g g' : S D ⟶ G.X) : gp G e (g * g') = gp G e g * gp G e g' :=
  map_mul (e.inv.app D).hom g g'
lemma gp_one : gp G e (1 : S D ⟶ G.X) = 1 := map_one (e.inv.app D).hom

def act (a : RationalAlgebraAction H C) (x : C →ₐ[k] D) (g : Gr H D) : C →ₐ[k] D :=
  (GIT.pair (H := H) x g.ofConv).comp a.coaction

lemma act_pre (a : RationalAlgebraAction H C) (x : C →ₐ[k] D) (g : S D ⟶ G.X)
    (t : D →ₐ[k] E) :
    act a (t.comp x) (gp G e (sp t ≫ g)) = t.comp (act a x (gp G e g)) := by
  unfold act
  rw [gp_pre,← AlgHom.comp_assoc]
  congr 1
  ext <;> simp [GIT.pair]

lemma act_res (a : RationalAlgebraAction H C) (b : RationalAlgebraAction H D)
    (r : C →ₐ[k] D)
    (he : ∀ z, b.coaction (r z) = Algebra.TensorProduct.map r (AlgHom.id k H) (a.coaction z))
    (x : D →ₐ[k] E) (g : Gr H E) :
    act a (x.comp r) g = (act b x g).comp r := by
  apply AlgHom.ext
  intro z
  change GIT.pair (H := H) (x.comp r) g.ofConv (a.coaction z) = GIT.pair (H := H) x g.ofConv (b.coaction (r z))
  rw [he]
  generalize a.coaction z = w
  induction w using TensorProduct.inductionOn with
  | add _ _ e f => simp only [map_add,e,f]
  | tmul => rfl

lemma act_one (a : RationalAlgebraAction H C) (x : C →ₐ[k] D) : act a x 1 = x := by
  have h : (GIT.pair (H := H) x (1 : Gr H D).ofConv).toLinearMap =
      x.toLinearMap ∘ₗ (TensorProduct.rid k C).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).lTensor C := by
    apply TensorProduct.ext'
    intro c b
    change x c * algebraMap k D (Coalgebra.counit b) = x (Coalgebra.counit (R := k) b • c)
    rw [map_smul,Algebra.smul_def,mul_comm]
  apply AlgHom.ext
  intro z
  exact (DFunLike.congr_fun h (a.coaction z)).trans (congrArg x (a.counit z))

lemma act_mul (a : RationalAlgebraAction H C) (x : C →ₐ[k] D) (g l : Gr H D) :
    act a (act a x g) l = act a x (g*l) := by
  let L := Algebra.TensorProduct.lift x (GIT.pair (H := H) g.ofConv l.ofConv)
    (fun _ _ => Commute.all _ _)
  have eq : L.toLinearMap ∘ₗ (TensorProduct.assoc k C H H).toLinearMap =
      (GIT.pair (H := H) (GIT.pair (H := H) x g.ofConv) l.ofConv).toLinearMap := by
    apply TensorProduct.ext'
    intro z t
    induction z using TensorProduct.inductionOn with
    | add _ _ e f => simp only [TensorProduct.add_tmul,map_add,e,f]
    | tmul c b =>
      change x c * (g.ofConv b * l.ofConv t) = x c * g.ofConv b * l.ofConv t
      rw [_root_.mul_assoc]
  have he (z : C ⊗[k] H) :
      L (TensorProduct.assoc k C H H (a.coaction.toLinearMap.rTensor H z)) =
      GIT.pair (H := H) (act a x g) l.ofConv z := by
    refine (DFunLike.congr_fun eq _).trans ?_
    induction z using TensorProduct.inductionOn with
    | add _ _ u v => simp only [map_add,u,v]
    | tmul => rfl
  have hr (z : C ⊗[k] H) :
      L ((Coalgebra.comul (R := k) (A := H)).lTensor C z) =
      GIT.pair (H := H) x (g*l).ofConv z := by
    induction z using TensorProduct.inductionOn with
    | add _ _ u v => simp only [map_add,u,v]
    | tmul => rfl
  exact AlgHom.ext fun c => (he _).symm.trans ((congrArg L (a.coassoc c)).trans (hr _))

end Tests

open Tests
open scoped CategoryTheory.MonObj
section GlobalAction
variable (h : Linearized ρ A) (red : rationalLinearlyReductive H)
    {D : TestAlgebra k}
private def C (i : Index ρ A) : TestAlgebra k :=
  letI := chartAlgebra h (elem ρ A i : R)
  CommAlgCat.of k (Away A (elem ρ A i : R))

private abbrev ca (i : Index ρ A) : RationalAlgebraAction H (C h i) :=
  (dataFor h red i.2.property).action

private def j (i : Index ρ A) : S (C h i) ⟶ source ρ A h :=
  Over.homMk (chart ρ A i) (by
    change chart ρ A i ≫ (ss ρ A).ι ≫ Proj.toSpecZero A ≫ _ = _
    rw [chart_fac_assoc,incl,Proj.awayι_toSpecZero_assoc,← Spec.map_comp]
    rfl)

private abbrev pt (i : Index ρ A) (x : C h i →ₐ[k] D) := sp x ≫ j h i

private lemma open_j (i : Index ρ A) : IsOpenImmersion (j h i).left :=
  (cover ρ A).map_prop i

private lemma pt_inj (i : Index ρ A) {x y : C h i →ₐ[k] D} (he : pt h i x = pt h i y) :
    x = y := by
  have := open_j h i
  apply faithful
  apply Over.OverMorphism.ext
  apply (cancel_mono (j h i).left).mp
  exact congrArg (fun t : S D ⟶ source ρ A h => t.left) he

private def prodIdx (i l : Index ρ A) : Index ρ A :=
  ⟨⟨i.1.val+l.1.val, Nat.add_pos_left i.1.property _⟩,elem ρ A i * elem ρ A l,
    mul_mem_graded i.2.property l.2.property⟩

private lemma common (i l : Index ρ A) (x : C h i →ₐ[k] D) (y : C h l →ₐ[k] D)
    (he : pt h i x = pt h l y) :
    ∃ w : C h (prodIdx i l) →ₐ[k] D, pt h (prodIdx i l) w = pt h i x := by
  let m := prodIdx i l
  let t := pt h i x
  have sub : Set.range t.left ⊆ Set.range (j h m).left := by
    rintro _ ⟨z,rfl⟩
    have ha (i : Index ρ A) (x : C h i →ₐ[k] D) :
        (ss ρ A).ι ((pt h i x).left z) ∈ Proj.basicOpen A (elem ρ A i : R) := by
      change _ ∈ (Proj.basicOpen A (elem ρ A i : R) : Set (Proj A))
      rw [← incl_range, ← chart_fac]
      exact ⟨(sp x).left z,rfl⟩
    have hm : (ss ρ A).ι (t.left z) ∈ (Proj.basicOpen A (elem ρ A m : R) : Set (Proj A)) := by
      change _ ∈ Proj.basicOpen A ((elem ρ A i : R) * (elem ρ A l : R))
      rw [Proj.basicOpen_mul]
      exact ⟨ha i x,by unfold t; rw [he]; exact ha l y⟩
    rw [← incl_range,← chart_fac] at hm
    obtain ⟨w,hw⟩ := hm
    exact ⟨w,(ss ρ A).ι.isOpenEmbedding.injective hw⟩
  have := open_j h m
  let b := IsOpenImmersion.lift (j h m).left t.left sub
  have hb : b ≫ (j h m).left = t.left := IsOpenImmersion.lift_fac ..
  have hw : b ≫ (S (C h m)).hom = (S D).hom := by
    rw [← Over.w (j h m),← Category.assoc,hb,Over.w]
  obtain ⟨w,ew⟩ := full (Over.homMk b hw : S D ⟶ S (C h m))
  exact ⟨w,by change sp w ≫ j h m = t; rw [ew]; exact Over.OverMorphism.ext hb⟩

private lemma pt_res (i l m : Index ρ A) (hm : elem ρ A m = elem ρ A i * elem ρ A l)
    (x : C h i →ₐ[k] D) (w : C h m →ₐ[k] D) (he : pt h m w = pt h i x)
    (g : Gr H D) : pt h m (act (ca h red m) w g) = pt h i (act (ca h red i) x g) := by
  let r : C h i →ₐ[k] C h m :=
    restriction h (elem_mem ρ A l) (show (elem ρ A m : R) = (elem ρ A i : R) * elem ρ A l
      from congrArg Subtype.val hm)
  have er : sp r ≫ j h i = j h m := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (ss ρ A).ι).mp
    change Spec.map (CommRingCat.ofHom r.toRingHom) ≫ chart ρ A i ≫ (ss ρ A).ι =
      chart ρ A m ≫ (ss ρ A).ι
    rw [chart_fac, chart_fac]
    dsimp only [incl,r,restriction]
    erw [Proj.SpecMap_awayMap_awayι]
    rfl
  have hx (u : C h m →ₐ[k] D) : pt h i (u.comp r) = pt h m u := by
    unfold pt
    rw [← sp_comp,Category.assoc,er]
  have ex := pt_inj h i ((hx w).trans he)
  rw [← ex, act_res (ca h red i) (ca h red m) r (ChartData.transition
    (dataFor h red i.2.property) (dataFor h red m.2.property) (g := elem ρ A l)
    (elem_mem ρ A l) (congrArg Subtype.val hm)),hx]

private abbrev atlas : (source ρ A h).left.OpenCover := (cover ρ A).openCover

private lemma onPatch {T : SchemeOver k} (a : T ⟶ source ρ A h)
    (x : Points T D) (i : ((atlas h).pullback₁ a.left).I₀)
    (z : S D ⟶ dom T (((atlas h).pullback₁ a.left).f i))
    (hz : z ≫ leg T (((atlas h).pullback₁ a.left).f i) = x) :
    ∃ u : C h i →ₐ[k] D, x ≫ a = pt h i u := by
  let b : dom T (((atlas h).pullback₁ a.left).f i) ⟶ S (C h i) :=
    Over.homMk ((atlas h).pullbackHom a.left i) (by
      rw [← Over.w (j h i)]
      change _ ≫ (atlas h).f i ≫ (source ρ A h).hom = _ ≫ T.hom
      rw [Scheme.Cover.pullbackHom_map_assoc,Over.w])
  obtain ⟨u,hu⟩ := full (z ≫ b)
  refine ⟨u,?_⟩
  rw [← hz,pt,hu,Category.assoc,Category.assoc]
  exact congrArg (z ≫ ·) (Over.OverMorphism.ext ((atlas h).pullbackHom_map _ _).symm)

private lemma detect {T Y : SchemeOver k} (a : T ⟶ source ρ A h)
    {b c : T ⟶ Y}
    (H : ∀ (D : TestAlgebra k) (x : Points T D) (i : Index ρ A) (u : C h i →ₐ[k] D),
      x ≫ a = pt h i u → x ≫ b = x ≫ c) : b = c := by
  apply through ((atlas h).pullback₁ a.left)
  intro D x i z hz
  obtain ⟨u,hu⟩ := onPatch h a x i z hz
  exact H D x i u hu

variable (G : Grp (SchemeOver k)) (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G)
private def acts (a : G.X ⊗ source ρ A h ⟶ source ρ A h) : Prop :=
  ∀ (D : TestAlgebra k) (g : S D ⟶ G.X) (i : Index ρ A) (x : C h i →ₐ[k] D),
    lift g (pt h i x) ≫ a = pt h i (act (ca h red i) x (gp G e (g⁻¹)))

private lemma makeAction : ∃ a, acts h red G e a := by
  let X := source ρ A h
  let T := G.X ⊗ X
  let s : T ⟶ X := snd _ _
  let P (D : TestAlgebra k) (t : Points T D) (y : Points X D) :=
    ∃ (i : Index ρ A) (x : C h i →ₐ[k] D), t ≫ s = pt h i x ∧
      y = pt h i (act (ca h red i) x (gp G e (t ≫ fst G.X X)⁻¹))
  have ex : ∀ D x i (z : S D ⟶ dom T (((atlas h).pullback₁ s.left).f i)),
      z ≫ leg T (((atlas h).pullback₁ s.left).f i) = x → ∃ y, P D x y := by
    intro D x i z hz
    obtain ⟨u,hu⟩ := onPatch h s x i z hz
    exact ⟨_,i,u,hu,rfl⟩
  have un : ∀ D x y y', P D x y → P D x y' → y = y' := by
    rintro D t _ _ ⟨i,x,hx,rfl⟩ ⟨l,y,hy,rfl⟩
    obtain ⟨w,hw⟩ := common h i l x y (hx.symm.trans hy)
    exact (pt_res h red i l (prodIdx i l) rfl x w hw _).symm.trans
      (pt_res h red l i (prodIdx i l) (mul_comm _ _) y w
        (hw.trans (hx.symm.trans hy)) _)
  have pre : ∀ D E (b : S E ⟶ S D) x y, P D x y → P E (b ≫ x) (b ≫ y) := by
    rintro D E b t _ ⟨i,x,hx,rfl⟩
    obtain ⟨v,rfl⟩ := full b
    refine ⟨i,v.comp x,?_,?_⟩
    · rw [Category.assoc,hx,pt,pt,sp_comp_assoc]
    · rw [Category.assoc,← GrpObj.comp_inv (sp v) (t ≫ fst G.X X),act_pre,pt,pt,sp_comp_assoc]
  obtain ⟨a,ha⟩ := realize _ P ex un pre
  refine ⟨a,?_⟩
  intro D g i x
  apply ha
  exact ⟨i,x,lift_snd ..,by rw [lift_fst]⟩

private lemma laws {a : G.X ⊗ source ρ A h ⟶ source ρ A h}
    (ha : acts h red G e a) : ∃ m : ModObj G.X (source ρ A h), letI := m; leftMap G.X (source ρ A h) = a := by
  let X := source ρ A h
  have one (D : TestAlgebra k) (i : Index ρ A) (x : C h i →ₐ[k] D) :
      lift (1 : S D ⟶ G.X) (pt h i x) ≫ a = pt h i x := by
    rw [ha,inv_one,gp_one,act_one]
  have mul (D : TestAlgebra k) (g l : S D ⟶ G.X) (i : Index ρ A) (x : C h i →ₐ[k] D) :
      lift (g*l) (pt h i x) ≫ a = lift g (lift l (pt h i x) ≫ a) ≫ a := by
    rw [ha,ha,ha,mul_inv_rev,gp_mul,act_mul]
  refine ⟨{ smul := a, one_smul := ?_, mul_smul := ?_ },rfl⟩
  · change MonObj.one (X := G.X) ▷ X ≫ a = (λ_ X).hom
    apply detect h (snd (𝟙_ (SchemeOver k)) X)
    intro D t i x hx
    rw [← lift_comp_fst_snd t] -- normalize test
    simp only [lift_whiskerRight_assoc,leftUnitor_hom]
    erw [lift_snd,hx,toUnit_unique (t ≫ fst (𝟙_ (SchemeOver k)) X) (toUnit _)]
    exact one D i x
  · change groupMul G.X ▷ X ≫ a = (α_ G.X G.X X).hom ≫ G.X ◁ a ≫ a
    apply detect h (snd (G.X ⊗ G.X) X)
    intro D t i x hx
    let g := t ≫ fst _ _ ≫ fst G.X G.X
    let l := t ≫ fst _ _ ≫ snd G.X G.X
    have eq : t = lift (lift g l) (pt h i x) := by
      dsimp [g,l]
      rw [← hx,← Category.assoc,← Category.assoc,lift_comp_fst_snd,lift_comp_fst_snd]
    rw [eq,lift_whiskerRight_assoc,lift_lift_associator_hom_assoc,lift_whiskerLeft_assoc]
    exact mul D g l i x

private lemma getAction : ∃ _ : ModObj G.X (source ρ A h),
    acts h red G e (leftMap G.X (source ρ A h)) := by
  obtain ⟨a,ha⟩ := makeAction h red G e
  obtain ⟨m,hm⟩ := laws h red G e ha
  exact ⟨m,hm.symm ▸ ha⟩

private lemma gp_inv (g : Gr H D) :
    gp G e (e.hom.app D g) = g :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.hom_inv_id_app D)) g

variable [ModObj G.X (source ρ A h)]
    (ha : acts h red G e (leftMap G.X (source ρ A h)))

include ha in
private lemma evalRight (i : Index ρ A) (x : C h i →ₐ[k] D) (g : Gr H D) :
    lift (pt h i x) (e.hom.app D g) ≫ rightMap G.X (source ρ A h) =
      pt h i (act (ca h red i) x g) := by
  rw [rightMap,comp_lift_assoc,lift_snd_assoc,lift_fst,ha]
  change pt h i (act _ x (gp G e ((show S D ⟶ G.X from e.hom.app D g)⁻¹)⁻¹)) = _
  rw [inv_inv,gp_inv]

include ha in
private lemma fromCone : induced ρ A h G e := by
  intro D x g d hd f hf hu y
  let i : Index ρ A := ⟨⟨d,hd⟩,f,hf⟩
  let := chartAlgebra h (f : R)
  have hv : IsUnit (y f) := by
    dsimp only [y,AlgHom.comp_apply]
    rw [show ρ.coaction f = (f : R) ⊗ₜ[k] (1 : H) from sub_eq_zero.mp f.property]
    simpa [GIT.pair] using hu
  have eq (z : R →ₐ[k] D) (hz : IsUnit (z f)) :
      (pt h i (evalChart h z hz)).left ≫ (ss ρ A).ι =
        conePoint A (D := D) z (f := (f : R)) hf hd hz := by
    change ((sp (C := C h i) (D := D) (evalChart h z hz)).left ≫ chart ρ A i) ≫ _ = _
    rw [Category.assoc,chart_fac]
    rfl
  refine ⟨pt h i (evalChart h x hu),hv,eq x hu,?_⟩
  have he : act (ca h red i) (D := D) (evalChart h x hu) (toConv g) = evalChart h y hv :=
    (dataFor h red hf).evaluate x g hu hv
  rw [evalRight h red G e ha,he]
  exact eq y hv

include ha in
private lemma quotientInvariant {p : source ρ A h ⟶ target ρ A h} (hp : glued ρ A h p) :
    GIT.invariantMap G.X p := by
  apply detect h (snd G.X (source ρ A h))
  intro D t i x hx
  let g := t ≫ fst G.X (source ρ A h)
  have et : t = lift g (pt h i x) := by rw [← hx]; exact (lift_comp_fst_snd _).symm
  rw [et,← Category.assoc,ha,lift_snd_assoc]
  apply Over.OverMorphism.ext
  let y := act (ca h red i) x (gp G e g⁻¹)
  have he (z : Away (gr ρ A) (elem ρ A i)) :
      y (Away.map (inc ρ A) _ z) = x (Away.map (inc ρ A) _ z) := by
    let a := dataFor h red i.2.property
    have fixedEval (w : B (ca h red i)) : y w = x w := by
      have hw : (ca h red i).coaction w = (w : C h i) ⊗ₜ[k] (1 : H) := sub_eq_zero.mp w.property
      change GIT.pair (H := H) x (gp G e g⁻¹).ofConv ((ca h red i).coaction w) = _
      rw [hw]
      simp [GIT.pair]
    rw [← a.agrees]
    exact fixedEval (a.equiv z)
  change ((sp y).left ≫ chart ρ A i) ≫ p.left = ((sp x).left ≫ chart ρ A i) ≫ p.left
  rw [Category.assoc,Category.assoc,chart_comm hp,← Category.assoc,← Category.assoc]
  congr 1
  change Spec.map (CommRingCat.ofHom y.toRingHom) ≫ Spec.map _ =
    Spec.map (CommRingCat.ofHom x.toRingHom) ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext he))

include ha in
private lemma onProduct (i : Index ρ A) :
    ∃ b : Spec (.of (C h i ⊗[k] H)) ⟶ (G.X ⊗ source ρ A h).left,
      b ≫ (leftMap G.X (source ρ A h)).left =
        Spec.map (CommRingCat.ofHom (ca h red i).coaction.toRingHom) ≫ chart ρ A i ∧
      b ≫ (snd G.X (source ρ A h)).left =
        Spec.map (CommRingCat.ofHom (proj (k := k) (A := C h i) (H := H)).toRingHom) ≫ chart ρ A i := by
  let E := CommAlgCat.of k (C h i ⊗[k] H)
  let g : Gr H E := toConv Algebra.TensorProduct.includeRight
  let x : C h i →ₐ[k] E := Algebra.TensorProduct.includeLeft
  let a : S E ⟶ G.X := e.hom.app E g
  let b := lift a⁻¹ (pt h i x)
  have eq : GIT.pair (H := H) x g.ofConv = AlgHom.id k (C h i ⊗[k] H) := by
    ext <;> simp [GIT.pair,x,g] <;> rfl
  have he : b ≫ leftMap G.X (source ρ A h) = pt h i (D := E) (ca h red i).coaction := by
    unfold b; rw [ha,inv_inv]
    have hg : gp G e a = g := gp_inv G e _
    rw [hg,act,eq]
    rfl
  exact ⟨b.left,congrArg (fun m : S E ⟶ source ρ A h => m.left) he,
    congrArg (fun m : S E ⟶ source ρ A h => m.left) (lift_snd a⁻¹ (pt h i x))⟩

include ha in
private lemma invariant_chart {Z : SchemeOver k} (q : source ρ A h ⟶ Z)
    (hq : GIT.invariantMap G.X q) : chartInvariant q := by
  intro i
  let := chartAlgebra h (elem ρ A i : R)
  let a := dataFor h red i.2.property
  refine ⟨a.action,a.equiv,a.agrees,?_⟩
  obtain ⟨b,hl,hs⟩ := onProduct h red G e ha i
  have he := congrArg (fun m : G.X ⊗ source ρ A h ⟶ Z => b ≫ m.left) hq
  change b ≫ (leftMap G.X _).left ≫ q.left = b ≫ (snd G.X _).left ≫ q.left at he
  rw [← Category.assoc,← Category.assoc,hl,hs,Category.assoc,Category.assoc] at he
  exact he

include ha in
private lemma stable_chart (Z : Set (source ρ A h).left) (hz : GIT.invariantSet G.X Z) :
    chartStable red h Z := by
  intro i
  obtain ⟨b,hl,hs⟩ := onProduct h red G e ha i
  have he : (b ≫ (leftMap G.X (source ρ A h)).left) ⁻¹' Z =
      (b ≫ (snd G.X (source ρ A h)).left) ⁻¹' Z :=
    congrArg (fun s => b ⁻¹' s) hz
  rw [hl,hs] at he
  exact he

end GlobalAction

end GeoVolumeTwo.GitProj

/- Check invariance on basic opens and glue sections over arbitrary opens. -/

namespace GeoVolumeTwo.GitProj
open CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {R : Type u} [CommRing R] [Algebra k R] {ρ : RationalAlgebraAction H R}
  {A : ℕ → AddSubgroup R} [GradedRing A] [GradedRing (gr ρ A)]
open Opposite WithConv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Sections
open TopologicalSpace.Opens
variable {X Y W : Scheme.{u}} {B C : CommRingCat.{u}}

def value (f : Spec B ⟶ X) (U : X.Opens) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    Γ(X,U) ⟶ B := f.appLE U ⊤ hf ≫ (Scheme.ΓSpecIso B).hom

lemma bij (f : Spec B ⟶ X) [IsOpenImmersion f] (U : X.Opens)
    (he : Set.range f = (U : Set X)) (hf : ⊤ ≤ f ⁻¹ᵁ U) :
    Function.Bijective (value f U hf) := by
  have : IsIso (f.app U) := f.isIso_app U (by change (U : Set X) ⊆ Set.range f; rw [he])
  have : IsIso (homOfLE hf) := ⟨⟨homOfLE le_top,Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩
  apply +allowSynthFailures ConcreteCategory.bijective_of_isIso
  unfold value Scheme.Hom.appLE
  infer_instance

lemma eval_comp (f : Spec B ⟶ X) (p : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ p ⁻¹ᵁ U) (hf : ⊤ ≤ f ⁻¹ᵁ V) (e : ⊤ ≤ (f ≫ p) ⁻¹ᵁ U) :
    p.appLE U V h ≫ value f V hf = value (f ≫ p) U e := by
  unfold value
  rw [← Category.assoc,Scheme.Hom.appLE_comp_appLE]

lemma eval_spec (r : B ⟶ C) (f : Spec B ⟶ X) (U : X.Opens)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (e : ⊤ ≤ (Spec.map r ≫ f) ⁻¹ᵁ U) :
    value (Spec.map r ≫ f) U e = value f U hf ≫ r := by
  unfold value
  rw [Category.assoc,← Scheme.ΓSpecIso_naturality,← Category.assoc]
  have he : ⊤ ≤ Spec.map r ⁻¹ᵁ (⊤ : (Spec B).Opens) := le_top
  rw [show (Spec.map r).appTop = (Spec.map r).appLE ⊤ ⊤ he from Scheme.Hom.app_eq_appLE _,
    Scheme.Hom.appLE_comp_appLE]

lemma eval_eq (f g : Spec B ⟶ X) (U : X.Opens) (hf : ⊤ ≤ f ⁻¹ᵁ U)
    (hg : ⊤ ≤ g ⁻¹ᵁ U) (e : f = g) : value f U hf = value g U hg := by subst g; rfl

lemma onSquare (p : X ⟶ Y) (V : Y.Opens) (f : Spec B ⟶ Y) (j : Spec C ⟶ X)
    (r : B ⟶ C) (w : j ≫ p = Spec.map r ≫ f)
    (hf : ⊤ ≤ f ⁻¹ᵁ V) (hj : ⊤ ≤ j ⁻¹ᵁ (p ⁻¹ᵁ V)) (s : Γ(Y,V)) :
    value j _ hj (p.app V s) = r (value f V hf s) := by
  have e : ⊤ ≤ (j ≫ p) ⁻¹ᵁ V := hj
  have e' : ⊤ ≤ (Spec.map r ≫ f) ⁻¹ᵁ V := w ▸ e
  have eq : p.app V ≫ value j _ hj = value f V hf ≫ r := by
    rw [p.app_eq_appLE,eval_comp j p V _ _ hj e,eval_eq _ _ V e e' w,eval_spec r f V hf e']
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) s

lemma test (a b : W ⟶ X) (U : X.Opens) (le : a ⁻¹ᵁ U ≤ b ⁻¹ᵁ U)
    (s : Γ(X,U)) (hs : a.app U s = b.appLE U _ le s)
    (t : Spec C ⟶ W) (j : Spec B ⟶ X) (r q : B ⟶ C)
    (ha : t ≫ a = Spec.map r ≫ j) (hb : t ≫ b = Spec.map q ≫ j)
    (hj : ⊤ ≤ j ⁻¹ᵁ U) : r (value j U hj s) = q (value j U hj s) := by
  have hr : ⊤ ≤ (Spec.map r ≫ j) ⁻¹ᵁ U := fun x _ => hj (Set.mem_univ (Spec.map r x))
  have hq : ⊤ ≤ (Spec.map q ≫ j) ⁻¹ᵁ U := fun x _ => hj (Set.mem_univ (Spec.map q x))
  have ht : ⊤ ≤ (t ≫ a) ⁻¹ᵁ U := ha.symm ▸ hr
  have ht' : ⊤ ≤ (t ≫ b) ⁻¹ᵁ U := hb.symm ▸ hq
  have hv : ⊤ ≤ t ⁻¹ᵁ (a ⁻¹ᵁ U) := ht
  have e1 : a.app U ≫ value t _ hv = value j U hj ≫ r := by
    rw [a.app_eq_appLE,eval_comp t a U _ _ hv ht,eval_eq _ _ U ht hr ha,eval_spec r j U hj hr]
  have e2 : b.appLE U _ le ≫ value t _ hv = value j U hj ≫ q := by
    rw [eval_comp t b U _ _ hv ht',eval_eq _ _ U ht' hq hb,eval_spec q j U hj hq]
  change (value j U hj ≫ r) s = (value j U hj ≫ q) s
  rw [← e1,← e2,CommRingCat.comp_apply,CommRingCat.comp_apply,hs]

lemma autoInv (p : X ⟶ Y) (a b : W ⟶ X) (e : a ≫ p = b ≫ p)
    (U : Y.Opens) (le : a ⁻¹ᵁ (p ⁻¹ᵁ U) ≤ b ⁻¹ᵁ (p ⁻¹ᵁ U)) (s : Γ(Y,U)) :
    a.app _ (p.app U s) = b.appLE _ _ le (p.app U s) := by
  have he : p.app U ≫ a.app _ = p.app U ≫ b.appLE _ _ le := by
    rw [← Scheme.Hom.comp_app,← Scheme.Hom.comp_appLE]
    have aux (f g : W ⟶ Y) (l : f ⁻¹ᵁ U ≤ g ⁻¹ᵁ U) (h : f = g) :
        f.app U = g.appLE U _ l := by subst g; exact Scheme.Hom.app_eq_appLE _
    exact aux _ _ le e
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) s


lemma restrict (p : X ⟶ Y) {V U : Y.Opens} (i : V ⟶ U) (s : Γ(Y,U)) :
    p.app V (Y.presheaf.map i.op s) = p.appLE U (p ⁻¹ᵁ V) ((TopologicalSpace.Opens.map p.base).map i).le s := by
  rw [← CommRingCat.comp_apply,p.app_eq_appLE,Scheme.Hom.map_appLE]

lemma inj (p : X ⟶ Y) (U : Y.Opens) {ι : Type u} (V : ι → Y.Opens)
    (hc : U = ⨆ i, V i) (hi : ∀ i, Function.Injective (p.app (V i))) :
    Function.Injective (p.app U) := by
  intro a b hab
  let e (i : ι) : V i ⟶ U := homOfLE ((le_iSup V i).trans_eq hc.symm)
  refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf V U e hc.le a b ?_
  intro i
  apply hi i
  change p.app _ (Y.presheaf.map (e i).op a) = p.app _ (Y.presheaf.map (e i).op b)
  rw [restrict,restrict,Scheme.Hom.appLE,CommRingCat.comp_apply,CommRingCat.comp_apply,hab]

lemma glue (p : X ⟶ Y) (U : Y.Opens) {ι : Type u} (V : ι → Y.Opens)
    (hc : U = ⨆ i, V i) (hi : ∀ W, Function.Injective (p.app W))
    (s : Γ(X,p ⁻¹ᵁ U))
    (hs : ∀ i, ∃ t, p.app (V i) t = X.presheaf.map
      ((TopologicalSpace.Opens.map p.base).map
        (homOfLE ((le_iSup V i).trans_eq hc.symm))).op s) :
    ∃ t, p.app U t = s := by
  let e (i : ι) : V i ⟶ U := homOfLE ((le_iSup V i).trans_eq hc.symm)
  let F := TopologicalSpace.Opens.map p.base
  choose t ht using hs
  have rest (i : ι) (W : Y.Opens) (a : W ⟶ V i) :
      p.app W (Y.presheaf.map a.op (t i)) =
        X.presheaf.map (F.map (a ≫ e i)).op s := by
    rw [← CommRingCat.comp_apply,p.naturality,CommRingCat.comp_apply,ht,← CommRingCat.comp_apply,
      ← Functor.map_comp]
    rfl
  have compat : TopCat.Presheaf.IsCompatible Y.presheaf V t := by
    intro i l
    apply hi
    rw [rest,rest]
    rfl
  obtain ⟨y,hy,_⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf V U e hc.le t compat
  refine ⟨y,?_⟩
  have cov : p ⁻¹ᵁ U ≤ ⨆ i, p ⁻¹ᵁ V i := by rw [hc,Scheme.Hom.preimage_iSup]
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf _ _ (fun i => F.map (e i)) cov _ _ ?_
  intro i
  change X.presheaf.map (F.map (e i)).op (p.app U y) = _
  erw [← CommRingCat.comp_apply,← p.naturality (e i).op,CommRingCat.comp_apply]
  exact (congrArg (p.app (V i)) (hy i)).trans (ht i)
end Sections

namespace Sections
variable {X Y W : Scheme.{u}} {B C : CommRingCat.{u}}
    (p : X ⟶ Y) (V : Y.Opens) (f : Spec B ⟶ Y) (j : Spec C ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion j]
    (r : B ⟶ C) (w : j ≫ p = Spec.map r ≫ f)
    (hf : Set.range f = (V : Set Y)) (hj : Set.range j = ((p ⁻¹ᵁ V) : Set X))

lemma top {U : X.Opens} (i : Spec B ⟶ X) (h : Set.range i = (U : Set X)) :
    ⊤ ≤ i ⁻¹ᵁ U := fun z _ => show i z ∈ (U : Set X) from h ▸ Set.mem_range_self z

include w hf hj in
lemma inj_basic (hi : Function.Injective r) : Function.Injective (p.app V) := by
  intro a b he
  apply (bij f V hf (top f hf)).1
  apply hi
  rw [← onSquare p V f j r w (top f hf) (top j hj),
      ← onSquare p V f j r w (top f hf) (top j hj),he]

include w hf hj in
lemma des_basic (U : Y.Opens) (s : Γ(X,p ⁻¹ᵁ U)) (i : V ⟶ U)
    (hl : ∀ h : ⊤ ≤ j ⁻¹ᵁ (p ⁻¹ᵁ U), ∃ c, r c = value j _ h s) :
    ∃ t, p.app V t = X.presheaf.map ((TopologicalSpace.Opens.map p.base).map i).op s := by
  let e := (TopologicalSpace.Opens.map p.base).map i
  have he : ⊤ ≤ j ⁻¹ᵁ (p ⁻¹ᵁ U) :=
    (top j hj).trans ((TopologicalSpace.Opens.map j.base).map e).le
  obtain ⟨c,hc⟩ := hl he
  obtain ⟨t,ht⟩ := (bij f V hf (top f hf)).2 c
  refine ⟨t,(bij j _ hj (top j hj)).1 ?_⟩
  rw [onSquare p V f j r w (top f hf) (top j hj),ht,hc,← CommRingCat.comp_apply]
  unfold value
  rw [← Category.assoc,Scheme.Hom.map_appLE]
end Sections

section SheafProof
open TopologicalSpace.Opens
variable (h : Linearized ρ A) (red : rationalLinearlyReductive H)
    (G : Grp (SchemeOver k)) (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G)
    [ModObj G.X (source ρ A h)]
    (ha : acts h red G e (leftMap G.X (source ρ A h)))
    {p : source ρ A h ⟶ target ρ A h} (hp : glued ρ A h p)

private abbrev basic (i : Index ρ A) : (target ρ A h).left.Opens :=
  Proj.basicOpen (gr ρ A) (elem ρ A i)

private lemma basicCover (U : (target ρ A h).left.Opens) :
    ∃ (ι : Type u) (v : ι → Index ρ A), U = ⨆ i, basic h (v i) := by
  let I := {i : Index ρ A // basic h i ≤ U}
  refine ⟨I,Subtype.val,le_antisymm ?_ (iSup_le fun i => i.property)⟩
  intro x hx
  obtain ⟨l,hl⟩ := targetCover ρ A x
  obtain ⟨κ,a,ha⟩ := (Proj.isBasis_basicOpen (gr ρ A)).exists_iSup_eq U
  have hh : x ∈ ⨆ i, Proj.basicOpen (gr ρ A) (a i) := ha ▸ hx
  obtain ⟨i,hi⟩ := mem_iSup.mp hh
  rw [Proj.basicOpen_eq_iSup_proj] at hi
  obtain ⟨n,hn⟩ := mem_iSup.mp hi
  let b := GradedRing.proj (gr ρ A) n (a i)
  have hb : b ∈ gr ρ A n := (decompose (gr ρ A) _ n).property
  let m : Index ρ A := ⟨⟨l.1.val+n, Nat.add_pos_left l.1.property n⟩,elem ρ A l*b,
    mul_mem_graded l.2.property hb⟩
  have hm : basic h m = basic h l ⊓ Proj.basicOpen (gr ρ A) b := Proj.basicOpen_mul ..
  have sub : basic h m ≤ U := by
    rw [hm,ha]
    apply inf_le_of_right_le
    apply le_iSup_of_le i
    rw [Proj.basicOpen_eq_iSup_proj _ (a i)]
    exact le_iSup (fun n => Proj.basicOpen (gr ρ A) (GradedRing.proj (gr ρ A) n (a i))) n
  exact mem_iSup.mpr ⟨⟨m,sub⟩,show x ∈ basic h m by rw [hm]; exact ⟨hl,hn⟩⟩

include hp in
private lemma range_chart (i : Index ρ A) :
    Set.range (chart ρ A i) = ((p.left ⁻¹ᵁ basic h i) : Set (source ρ A h).left) := by
  rw [basic,(hp _ i.1.property _ i.2.property).1]
  ext x
  change x ∈ Set.range (chart ρ A i) ↔
    (ss ρ A).ι x ∈ (Proj.basicOpen A (elem ρ A i : R) : Set (Proj A))
  rw [← incl_range,← chart_fac]
  exact (ss ρ A).ι.isOpenEmbedding.injective.mem_set_image.symm.trans (by rw [← Set.range_comp]; rfl)

include hp in
private lemma sections_inj (U : (target ρ A h).left.Opens) : Function.Injective (p.left.app U) := by
  obtain ⟨I,v,he⟩ := basicCover h U
  apply Sections.inj p.left U _ he
  intro l
  let i := v l
  have ho : IsOpenImmersion (chart ρ A i) := open_j h i
  have hd := destOpen (ρ := ρ) (A := A) i
  exact Sections.inj_basic p.left (basic h i) (dest ρ A i) (chart ρ A i)
    (CommRingCat.ofHom (Away.map (inc ρ A) (elem ρ A i))) (chart_comm hp i)
    (destRange i) (range_chart h hp i) (chartInjective ρ A i.2.property)

include ha hp in
private lemma sheaf (hi : GIT.invariantMap G.X p) : GIT.invariantSheaf G.X p hi := by
  intro U
  refine ⟨sections_inj h hp U,fun s => ⟨?_,?_⟩⟩
  · rintro ⟨t,rfl⟩
    exact Sections.autoInv p.left (leftMap G.X _).left (snd G.X _).left
      (congrArg (fun f => Over.Hom.left f) hi) U _ t
  intro hs
  obtain ⟨I,v,he⟩ := basicCover h U
  apply Sections.glue p.left U _ he (sections_inj h hp) s
  intro l
  let i := v l
  have ho : IsOpenImmersion (chart ρ A i) := open_j h i
  have hd := destOpen (ρ := ρ) (A := A) i
  refine Sections.des_basic p.left (basic h i) (dest ρ A i) (chart ρ A i)
    (CommRingCat.ofHom (Away.map (inc ρ A) (elem ρ A i))) (chart_comm hp i)
    (destRange i) (range_chart h hp i) U s (homOfLE ((le_iSup _ l).trans_eq he.symm)) ?_
  intro hj
  obtain ⟨b,hl,hr⟩ := onProduct h red G e ha i
  have eq := Sections.test (leftMap G.X _).left (snd G.X _).left (p.left ⁻¹ᵁ U)
    (show _ ≤ _ by
      change ((leftMap G.X (source ρ A h) ≫ p).left ⁻¹ᵁ U) ≤ ((snd G.X _ ≫ p).left ⁻¹ᵁ U)
      rw [show leftMap G.X _ ≫ p = _ from hi]) s hs b (chart ρ A i)
    (CommRingCat.ofHom (ca h red i).coaction.toRingHom)
    (CommRingCat.ofHom (proj (k := k) (A := C h i) (H := H)).toRingHom) hl hr hj
  let z : B (ca h red i) := ⟨Sections.value (chart ρ A i) _ hj s,sub_eq_zero.mpr eq⟩
  let a := dataFor h red i.2.property
  obtain ⟨w,hw⟩ := a.equiv.surjective z
  exact ⟨w,(a.agrees w).symm.trans (congrArg Subtype.val hw)⟩

end SheafProof

end GeoVolumeTwo.GitProj

/- Compare scheme orbits after field extension with affine orbits on saturated charts. -/

namespace GeoVolumeTwo.GitProj
open CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {R : Type u} [CommRing R] [Algebra k R] {ρ : RationalAlgebraAction H R}
  {A : ℕ → AddSubgroup R} [GradedRing A] [GradedRing (gr ρ A)]
open Opposite WithConv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Tests
open scoped CategoryTheory.MonObj

namespace Fibers
variable {X Y W T : SchemeOver k} {D E : TestAlgebra k}

lemma testSurj (p : X ⟶ Y)
    (h : ∀ (D : TestAlgebra k) (a : S D ⟶ Y), ∃ b, b ≫ p = a) :
    Function.Surjective p.left := by
  intro y
  let U := Y.left.affineCover
  obtain ⟨i,z,rfl⟩ := U.exists_eq y
  obtain ⟨D,⟨e⟩⟩ := (essImage_algSpec (G := dom Y (U.f i))).mpr (by
    change IsAffine (U.X i)
    infer_instance)
  obtain ⟨b,hb⟩ := h D.unop (e.hom ≫ leg Y (U.f i))
  have he : (e.inv ≫ b) ≫ p = leg Y (U.f i) := by rw [Category.assoc,hb,Iso.inv_hom_id_assoc]
  exact ⟨(e.inv ≫ b).left z,congrArg (fun m : dom Y (U.f i) ⟶ Y => m.left z) he⟩

abbrev change (T : SchemeOver k) (i : W ⟶ X) : T ⊗ W ⟶ T ⊗ X :=
  lift (fst T W) (snd T W ≫ i)

lemma change_open (T : SchemeOver k) (i : W ⟶ X) [IsOpenImmersion i.left] :
    IsOpenImmersion (change T i).left ∧
      Set.range (change T i).left = (snd T X).left ⁻¹' Set.range i.left := by
  let q := pullback.map T.hom W.hom T.hom X.hom (𝟙 _) i.left (𝟙 _) (by simp) (by simp)
  have he : (change T i).left = q := by
    apply pullback.hom_ext <;> simp [change,q]
  rw [he]
  refine ⟨by unfold q; infer_instance,?_⟩
  unfold q
  erw [Scheme.Pullback.range_map]
  simp


variable (G : Grp (SchemeOver k)) (e : convolutionPoints H ≅ (groupPointsFunctor k).obj G)

abbrev tensor (D E : TestAlgebra k) := CommAlgCat.of k (D ⊗[k] E)
abbrev hopf (H : HopfAlgebraCategory k) := CommAlgCat.of k H
abbrev L (D E : TestAlgebra k) : D →ₐ[k] tensor D E := Algebra.TensorProduct.includeLeft
abbrev R' (D E : TestAlgebra k) : E →ₐ[k] tensor D E := Algebra.TensorProduct.includeRight

def param (D : TestAlgebra k) :
    S (tensor D (hopf H)) ⟶ S D ⊗ G.X :=
  lift (sp (L D (hopf H)))
    (show S (tensor D (hopf H)) ⟶ G.X from
      e.hom.app _ (toConv (R' D (hopf H))))⁻¹

lemma param_surj (D : TestAlgebra k) :
    Function.Surjective (param G e D).left := by
  apply testSurj
  intro E a
  obtain ⟨x,hx⟩ := full (a ≫ fst _ _)
  let g := (a ≫ snd _ _)⁻¹
  let z := gp G e g
  let f : tensor D (hopf H) →ₐ[k] E := GIT.pair (H := H) x z.ofConv
  have hl : f.comp (L D (hopf H)) = x := by ext; simp [f,GIT.pair,L]
  have hr : f.comp (R' D (hopf H)) = z.ofConv := by ext; simp [f,GIT.pair,R']
  refine ⟨sp f,?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc,param,lift_fst,sp_comp,hl,hx]
  · rw [Category.assoc,param,lift_snd,GrpObj.comp_inv]
    apply inv_eq_iff_eq_inv.mpr
    change sp f ≫ _ = g
    have inj : Function.Injective (gp (D := E) G e) := by
      intro u v huv
      have hu (b : S E ⟶ G.X) : e.hom.app E (gp G e b) = b :=
        DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.inv_hom_id_app E)) b
      exact (hu u).symm.trans ((congrArg (e.hom.app E) huv).trans (hu v))
    apply inj
    apply WithConv.ofConv_injective
    rw [gp_pre,gp_inv]
    exact hr

def into (D : TestAlgebra k) (i : S E ⟶ X) :
    Spec (.of (D ⊗[k] E)) ⟶ (S D ⊗ X).left :=
  (pullbackSpecIso k D E).inv ≫ (change (S D) i).left

lemma into_open (D : TestAlgebra k) (i : S E ⟶ X) [IsOpenImmersion i.left] :
    IsOpenImmersion (into D i) ∧
    Set.range (into D i) = (snd (S D) X).left ⁻¹' Set.range i.left := by
  obtain ⟨ho,he⟩ := change_open (S D) i
  unfold into
  refine ⟨IsOpenImmersion.comp _ _,?_⟩
  rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
    show Set.range (pullbackSpecIso k D E).inv = Set.univ from Set.range_eq_univ.mpr (pullbackSpecIso k D E).inv.homeomorph.surjective,Set.image_univ]
  exact he

lemma into_fst (D : TestAlgebra k) (i : S E ⟶ X) :
    into D i ≫ (fst (S D) X).left = (sp (L D E)).left := by
  rw [into,Category.assoc,← Over.comp_left,change,lift_fst]
  exact pullbackSpecIso_inv_fst ..

lemma into_snd (D : TestAlgebra k) (i : S E ⟶ X) :
    into D i ≫ (snd (S D) X).left = (sp (R' D E)).left ≫ i.left := by
  rw [into,Category.assoc,← Over.comp_left,change,lift_snd,Over.comp_left,← Category.assoc]
  exact congrArg (· ≫ i.left) (pullbackSpecIso_inv_snd k D E)

variable [ModObj G.X X]
def orbitMap (x : T ⟶ X) : T ⊗ G.X ⟶ T ⊗ X :=
  lift (fst T G.X) (lift (snd T G.X) (fst T G.X ≫ x) ≫ leftMap G.X X)

lemma closedImage {L : Scheme.{u}} (b : L ⟶ (T ⊗ X).left) [IsOpenImmersion b]
    (p : X ⟶ Y) [Y.left.IsSeparated] (hp : GIT.invariantMap G.X p)
    (x : T ⟶ X)
    (hs : (snd T X).left ⁻¹' (p.left ⁻¹' Set.range (x ≫ p).left) ⊆ Set.range b)
    (Z : Set L) (ho : GIT.orbit G.X x = b '' Z) :
    IsClosed (GIT.orbit G.X x) ↔ IsClosed Z := by
  constructor
  · rw [ho]
    intro hc
    simpa only [Set.preimage_image_eq _ b.isOpenEmbedding.injective] using hc.preimage b.continuous
  intro hc
  let a := (snd T X ≫ p).left
  let d := (fst T X ≫ x ≫ p).left
  let F := Set.range (equalizer.ι a d)
  have hf : IsClosed F := (equalizer.ι a d).isClosedEmbedding.isClosed_range
  have sub : F ⊆ Set.range b := by
    apply Set.Subset.trans _ hs
    rintro _ ⟨z,rfl⟩
    exact ⟨(fst T X).left (equalizer.ι a d z),
      congrArg (fun m : equalizer a d ⟶ Y.left => m z) (equalizer.condition a d).symm⟩
  have le : GIT.orbit G.X x ⊆ F := by
    have eq : orbitMap G x ≫ snd T X ≫ p = orbitMap G x ≫ fst T X ≫ x ≫ p := by
      rw [orbitMap,lift_snd_assoc,lift_fst_assoc,Category.assoc,
        show leftMap G.X X ≫ p = _ from hp,lift_snd_assoc,Category.assoc]
    have h : (orbitMap G x).left ≫ a = (orbitMap G x).left ≫ d :=
      congrArg (fun m => Over.Hom.left m) eq
    rintro _ ⟨z,rfl⟩
    exact ⟨equalizer.lift _ h z,
      congrArg (fun m : (T ⊗ G.X).left ⟶ (T ⊗ X).left => m z) (equalizer.lift_ι _ h)⟩
  rw [ho] at le ⊢
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨z,rfl⟩ := sub (closure_minimal le hf hy)
  have hz : z ∈ b ⁻¹' closure (b '' Z) := hy
  rw [← b.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image,hc.closure_eq] at hz
  exact ⟨z,hz,rfl⟩

variable {K : Type u} [Field K] [Algebra k K]

abbrev field (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K] :=
  CommAlgCat.of k K

lemma tensor_ext {U : Scheme.{u}} {f g : U ⟶ (T ⊗ X).left}
    (h₁ : f ≫ (fst T X).left = g ≫ (fst T X).left)
    (h₂ : f ≫ (snd T X).left = g ≫ (snd T X).left) : f = g :=
  pullback.hom_ext h₁ h₂

lemma orbit_compare (i : S E ⟶ X) (a : RationalAlgebraAction H E)
    (ha : ∀ (D : TestAlgebra k) (g : S D ⟶ G.X) (u : E →ₐ[k] D),
        lift g (sp u ≫ i) ≫ leftMap G.X X = sp (act a u (gp G e g⁻¹)) ≫ i)
    (x : E →ₐ[k] K) :
    GIT.orbit G.X (sp (D := field k K) x ≫ i) =
      into (field k K) i '' GIT02.orbit a x := by
  let F := field k K
  let D := tensor F (hopf H)
  let u : E →ₐ[k] F := x
  let g : Gr H D := toConv (R' F (hopf H))
  let l : S D ⟶ G.X := e.hom.app D g
  let y := sp u ≫ i
  let m := CommRingCat.ofHom (GIT02.orbitHom a x).toRingHom
  have w : param G e F ≫ orbitMap G y =
      lift (sp (L F (hopf H))) (sp (act a ((L F (hopf H)).comp u) g) ≫ i) := by
    have hl : gp G e l = g := gp_inv G e _
    change lift (sp (L F (hopf H))) l⁻¹ ≫ _ = _
    rw [orbitMap,comp_lift,lift_fst,comp_lift_assoc,lift_snd,lift_fst_assoc]
    dsimp only [y]
    rw [sp_comp_assoc,ha,inv_inv,hl]
  have he : (param G e F).left ≫ (orbitMap G y).left = Spec.map m ≫ into F i := by
    rw [← Over.comp_left,w]
    apply tensor_ext
    · rw [← Over.comp_left,lift_fst,Category.assoc,into_fst]
      change Spec.map (CommRingCat.ofHom (L F (hopf H)).toRingHom) =
        Spec.map m ≫ Spec.map (CommRingCat.ofHom (L F E).toRingHom)
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      change c ⊗ₜ[k] (1 : H) = GIT02.orbitHom a x (c ⊗ₜ[k] (1 : E))
      simp [GIT02.orbitHom, Algebra.TensorProduct.algebraMap_apply]
    · rw [← Over.comp_left,lift_snd,Category.assoc,into_snd,Over.comp_left,← Category.assoc]
      congr 1
      let v := act a ((L F (hopf H)).comp u) g
      change Spec.map (CommRingCat.ofHom v.toRingHom) =
        Spec.map m ≫ Spec.map (CommRingCat.ofHom (R' F E).toRingHom)
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      change v c = GIT02.orbitHom a x ((1 : K) ⊗ₜ[k] c)
      have eq : GIT.pair (H := H) ((L F (hopf H)).comp u) g.ofConv =
          Algebra.TensorProduct.map x (AlgHom.id k H) := by
        ext <;> simp [GIT.pair,L,u,g,R',F]
      unfold v act
      rw [eq]
      simp [GIT02.orbitHom]
      exact (one_mul _).symm
  have hs := param_surj G e F
  change Set.range (orbitMap G y).left = into F i '' Set.range (Spec.map m)
  rw [← Set.range_comp,← TopCat.coe_comp,← Scheme.Hom.comp_base,← he,
    Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp]
  ext z
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨r,hs r,rfl⟩
  · rintro ⟨r,_,rfl⟩
    exact ⟨r,rfl⟩

lemma liftPoint (i : S E ⟶ X) [IsOpenImmersion i.left] (t : S D ⟶ X)
    (sub : Set.range t.left ⊆ Set.range i.left) : ∃ x : E →ₐ[k] D, sp x ≫ i = t := by
  let b := IsOpenImmersion.lift i.left t.left sub
  have hb : b ≫ i.left = t.left := IsOpenImmersion.lift_fac ..
  have hw : b ≫ (S E).hom = (S D).hom := by
    rw [← Over.w i,← Category.assoc,hb,Over.w]
  obtain ⟨w,ew⟩ := full (Over.homMk b hw : S D ⟶ S E)
  exact ⟨w,by rw [ew]; exact Over.OverMorphism.ext hb⟩

open GIT02 in
lemma of_chart [IsAlgClosed k] [IsAlgClosed K] [Algebra.Smooth k H] [Algebra.FiniteType k E]
    (red : rationalLinearlyReductive H) (p : X ⟶ Y) [Y.left.IsSeparated]
    (hi : GIT.invariantMap G.X p)
    (i : S E ⟶ X) [IsOpenImmersion i.left] (a : RationalAlgebraAction H E)
    (ha : ∀ (D : TestAlgebra k) (g : S D ⟶ G.X) (u : E →ₐ[k] D),
        lift g (sp u ≫ i) ≫ leftMap G.X X = sp (act a u (gp G e g⁻¹)) ≫ i)
    (J : S (CommAlgCat.of k (B a)) ⟶ Y) [IsOpenImmersion J.left]
    (w : i ≫ p = sp (C := CommAlgCat.of k (B a)) (D := E) (B a).val ≫ J)
    (sat : p.left ⁻¹' Set.range J.left ⊆ Set.range i.left)
    (y : S (field k K) ⟶ Y) (hy : Set.range y.left ⊆ Set.range J.left) :
    ∃! O : Set (S (field k K) ⊗ X).left, IsClosed O ∧
      ∃ x : S (field k K) ⟶ X, x ≫ p = y ∧ GIT.orbit G.X x = O := by
  let F := field k K
  obtain ⟨b,hb⟩ := liftPoint J y hy
  let t (x : E →ₐ[k] K) := sp (D := F) x ≫ i
  have hw (x : E →ₐ[k] K) : t x ≫ p = y ↔ x.comp (B a).val = b := by
    unfold t
    rw [Category.assoc,w,sp_comp_assoc,← hb]
    constructor
    · intro he
      apply faithful (D := F) (C := CommAlgCat.of k (B a))
      apply Over.OverMorphism.ext
      apply (cancel_mono J.left).mp
      exact congrArg (fun t : S F ⟶ Y => t.left) he
    · intro he
      rw [he]
  obtain ⟨ho,hr⟩ := into_open F i
  have hc (x : E →ₐ[k] K) (hx : t x ≫ p = y) :
      IsClosed (GIT.orbit G.X (t x)) ↔ IsClosed (GIT02.orbit a x) := by
    apply closedImage G (into F i) p hi (t x) _ _ (orbit_compare G e i a ha x)
    rw [hx,hr]
    exact fun _ hz => sat (hy hz)
  obtain ⟨_,⟨hz,x,hx,rfl⟩,hu⟩ := geometricFiber a red (K := K) b
  have hxy := (hw x).mpr hx
  refine ⟨_,⟨(hc x hxy).mpr hz,t x,hxy,rfl⟩,?_⟩
  rintro _ ⟨hd,z,hz,rfl⟩
  have sub : Set.range z.left ⊆ Set.range i.left := by
    rintro _ ⟨r,rfl⟩
    apply sat
    apply hy
    exact ⟨r,congrArg (fun f : S F ⟶ Y => f.left r) hz.symm⟩
  obtain ⟨v,rfl⟩ := liftPoint i z sub
  have he := hu _ ⟨(hc v hz).mp hd,v,(hw v).mp hz,rfl⟩
  change GIT.orbit G.X (t v) = GIT.orbit G.X (t x)
  unfold t
  rw [orbit_compare G e i a ha (K := K) v,orbit_compare G e i a ha x,he]
end Fibers

end GeoVolumeTwo.GitProj

namespace GeoVolumeTwo.GitProj
open CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
variable {k : Type u} [Field k] {H : HopfAlgebraCategory k}
  {R : Type u} [CommRing R] [Algebra k R] {ρ : RationalAlgebraAction H R}
  {A : ℕ → AddSubgroup R} [GradedRing A] [GradedRing (gr ρ A)]
open Opposite WithConv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Tests
open scoped CategoryTheory.MonObj
theorem quotient : Specs.GeoVolumeTwo.GitProj.quotient.{u} := by
  intro k _ _ H _ R _ _ _ ρ A _ _ h red G e p hp
  obtain ⟨m,ha⟩ := getAction h red G e
  have hi := quotientInvariant h red G e ha hp
  refine ⟨m,fromCone h red G e ha,⟨⟨hi,sheaf h red G e ha hp hi⟩,affine hp,onto red hp,?_,?_⟩,?_,?_⟩
  · intro Z hz hs
    exact (closedImages red hp Z hz (stable_chart h red G e ha Z hs)).1
  · intro Z W hz hs hw ht hd
    exact (closedImages red hp Z hz (stable_chart h red G e ha Z hs)).2 W hw
      (stable_chart h red G e ha W ht) hd
  · intro Z _ _ q hq
    exact factor red hp q (invariant_chart h red G e ha q hq)
  intro K _ _ _ y
  let F := Fibers.field k K
  let t : (S F).left := (⟨⊥,inferInstance⟩ : PrimeSpectrum K)
  obtain ⟨l,hl⟩ := targetCover ρ A (y.left t)
  let := chartAlgebra h (elem ρ A l : R)
  have ft : Algebra.FiniteType k (C h l) := chartFinite h _ (elem_mem ρ A l)
  let a := ca h red l
  let d := dataFor h red l.2.property
  let b := fixedIso d.equiv
  have hb : GIT02.p a ≫ b.hom = π ρ A (elem ρ A l) :=
    fixedIso_fac d.equiv _ d.agrees
  let r := sp (C := CommAlgCat.of k (B a)) (D := C h l) (B a).val
  let v := b.hom ≫ dest ρ A l
  have hw : (j h l).left ≫ p.left = r.left ≫ v := by
    change chart ρ A l ≫ p.left = GIT02.p a ≫ b.hom ≫ dest ρ A l
    rw [← Category.assoc,hb,chart_comm hp]
  have ep : Epi r.left := affEpi a red
  have hv : v ≫ (target ρ A h).hom = (S (CommAlgCat.of k (B a))).hom := by
    apply (cancel_epi r.left).mp
    rw [← Category.assoc,← hw,Category.assoc,Over.w,Over.w,Over.w]
  let J : S (CommAlgCat.of k (B a)) ⟶ target ρ A h := Over.homMk v hv
  have em := destOpen (ρ := ρ) (A := A) l
  have oj : IsOpenImmersion J.left := inferInstanceAs (IsOpenImmersion (b.hom ≫ dest ρ A l))
  have hr : Set.range J.left = (basic h l : Set (target ρ A h).left) := by
    change Set.range (b.hom ≫ dest ρ A l) = _
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
      show Set.range b.hom = Set.univ from Set.range_eq_univ.mpr b.hom.homeomorph.surjective,
      Set.image_univ]
    exact destRange l
  have := open_j h l
  have sep : (target ρ A h).left.IsSeparated := inferInstanceAs (Proj (gr ρ A)).IsSeparated
  apply Fibers.of_chart G e red p hi (j h l) a (fun D g x => ha D g l x) J
    (Over.OverMorphism.ext hw) _ (K := K) y
  · rw [hr]
    rintro _ ⟨z,rfl⟩
    have he : z = t := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [he]
    exact hl
  · rw [hr]
    exact (range_chart h hp l).symm.subset

end GeoVolumeTwo.GitProj
