import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ResolvingAnOrdinaryNode
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NodeBlowupChartAlgebra
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NodeHypersurfaceSmoothness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Div

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NodeBlowupChartAlgebra
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NodeHypersurfaceSmoothness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.ResolvingAnOrdinaryNode
open Specs.SchemeFoundations.NodeBlowupChartAlgebra
open Specs.SchemeFoundations.NodeHypersurfaceSmoothness
open Specs.SchemeFoundations.BlowupOfIdeal (chartAlgebra chartImmersion)
open Specs.SchemeFoundations.ClosedSubschemes (affineIdeal)
open Specs.SchemeFoundations.SmoothSurfaceComponents (pointIdeal exceptional)
open Specs.SchemeFoundations.PointBlowupIntersectionFormulas
  (blowupScheme projection strictTransformIdeal)
open scoped nonZeroDivisors

universe u

namespace SchemeFoundations.ResolvingAnOrdinaryNode

noncomputable section

private lemma chartFraction_spec {R : Type u} [CommRing R] (J : Ideal R) (a : R) (b : J) :
    algebraMap R (chartAlgebra J a) a * chartFraction J a b =
      algebraMap R (chartAlgebra J a) b.val := by
  apply Subtype.ext
  change algebraMap R (Localization.Away a) a * IsLocalization.mk' (Localization.Away a) b.val
    ⟨a, Submonoid.mem_powers a⟩ = algebraMap R (Localization.Away a) b.val
  rw [mul_comm]
  exact IsLocalization.mk'_spec _ _ _

private theorem dividedEquation {R B : Type*} [CommRing R] [CommRing B]
    (φ : R →+* B) {J : Ideal R} {x y f : R} {a t : B}
    (hJ : J.map φ = Ideal.span {a}) (hx : φ x = a) (hy : φ y = a * t)
    (hf : f - x * y ∈ J ^ 3) :
    ∃ g : B, φ f = a ^ 2 * g ∧
      Ideal.Quotient.mk (Ideal.span {a}) g = Ideal.Quotient.mk (Ideal.span {a}) t := by
  have hh := Ideal.mem_map_of_mem φ hf
  rw [Ideal.map_pow, hJ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hh
  obtain ⟨r, hr⟩ := hh
  rw [map_sub, map_mul, hx, hy] at hr
  refine ⟨t + a * r, ?_, ?_⟩
  · calc
      φ f = (φ f - a * (a * t)) + a * (a * t) := by ring
      _ = a ^ 2 * (t + a * r) := by rw [hr]; ring
  · have hz : Ideal.Quotient.mk (Ideal.span ({a} : Set B)) a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
    simp [hz]

private theorem cancel_divided_equation {B : Type*} [CommRing B] {a g b : B}
    (ha : a ∈ B⁰)
    (hg : Ideal.Quotient.mk (Ideal.span ({a} : Set B)) g ∈
      (B ⧸ Ideal.span ({a} : Set B))⁰)
    (h : a * b ∈ Ideal.span ({g} : Set B)) :
    b ∈ Ideal.span ({g} : Set B) := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
  let J : Ideal B := Ideal.span {a}
  let q := Ideal.Quotient.mk J
  have hqa : q a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
  have hq : q g * q r = 0 := by
    rw [← map_mul, mul_comm g r, hr, map_mul, hqa, zero_mul]
  have hqr : q r = 0 := (mem_nonZeroDivisors_iff_left.mp hg) _ hq
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqr)
  refine Ideal.mem_span_singleton'.mpr ⟨d, ?_⟩
  apply (mul_cancel_left_mem_nonZeroDivisors ha).mp
  rw [← hr, hd]
  ring

private theorem saturated_divided_equation {B : Type*} [CommRing B] {a g b : B}
    (ha : a ∈ B⁰)
    (hg : Ideal.Quotient.mk (Ideal.span ({a} : Set B)) g ∈
      (B ⧸ Ideal.span ({a} : Set B))⁰)
    (n : ℕ) (h : a ^ n * b ∈ Ideal.span ({g} : Set B)) :
    b ∈ Ideal.span ({g} : Set B) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    exact ih (cancel_divided_equation ha hg h)

private theorem span_divided_equation_contracts {B : Type*} [CommRing B] {a g : B}
    (ha : a ∈ B⁰)
    (hg : Ideal.Quotient.mk (Ideal.span ({a} : Set B)) g ∈
      (B ⧸ Ideal.span ({a} : Set B))⁰) :
    ((Ideal.span ({a ^ 2 * g} : Set B)).map (algebraMap B (Localization.Away a))).comap
      (algebraMap B (Localization.Away a)) = Ideal.span {g} := by
  let φ := algebraMap B (Localization.Away a)
  have hu : IsUnit (φ a) := IsLocalization.Away.algebraMap_isUnit a
  have heq :
      (Ideal.span ({a ^ 2 * g} : Set B)).map φ = (Ideal.span ({g} : Set B)).map φ := by
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_mul, map_pow]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact (Ideal.unit_mul_mem_iff_mem _ (hu.pow 2)).mp (Ideal.mem_span_singleton_self _)
  rw [heq]
  apply le_antisymm
  · intro b hb
    obtain ⟨s, ⟨n, rfl⟩, hs⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers a) (Localization.Away a) _ b).mp hb
    exact saturated_divided_equation ha hg n hs
  · exact Ideal.le_comap_map

set_option backward.isDefEq.respectTransparency false in
private theorem comap_to_affine_chart
    {X : Scheme.{u}} {A : CommRingCat.{u}} (U : X.affineOpens)
    (r : Γ(X, U.1) ⟶ A) (I : X.IdealSheafData) :
    I.comap (Spec.map r ≫ U.2.fromSpec) = affineIdeal A ((I.ideal U).map r.hom) := by
  let V : (Spec A).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let f := Spec.map r ≫ U.2.fromSpec
  have H : V.1 ≤ f ⁻¹ᵁ U.1 := by
    intro z _
    change (Spec.map r ≫ U.2.fromSpec) z ∈ U.1
    rw [Scheme.Hom.comp_apply]
    exact U.2.range_fromSpec.le (Set.mem_range_self _)
  have he :
      f.appLE U.1 V.1 H ≫ (Scheme.ΓSpecIso A).hom = r := by
    have eq :
      (Spec Γ(X, U.1)).presheaf.map (eqToHom U.2.fromSpec_preimage_self).op ≫
        (Spec.map r).appLE (U.2.fromSpec ⁻¹ᵁ U.1) ⊤ H = (Spec.map r).appTop :=
      ((Spec.map r).map_appLE H (eqToHom U.2.fromSpec_preimage_self).op).trans
      (Spec.map r).app_eq_appLE.symm
    dsimp only [f, V]
    rw [Scheme.Hom.comp_appLE, U.2.fromSpec_app_self, Category.assoc, Category.assoc,
      ← Category.assoc ((Spec Γ(X, U.1)).presheaf.map _) _ _, eq]
    simp
  apply Scheme.IdealSheafData.ext_of_isAffine
  change (Specs.SchemeFoundations.BlowupOfIdeal.imageIdeal I f).ideal V = _
  rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections I f U V H]
  have he' : f.appLE U.1 V.1 H = r ≫ (Scheme.ΓSpecIso A).inv := by
    rw [Iso.eq_comp_inv]
    exact he
  rw [he', CommRingCat.hom_comp, ← Ideal.map_map, affineIdeal,
    Scheme.IdealSheafData.ofIdealTop_ideal]
  rw [show (homOfLE (le_top : (⊤ : (Spec A).Opens) ≤ ⊤)).op = 𝟙 (op ⊤) from rfl,
    (Spec A).presheaf.map_id, CommRingCat.hom_id, Ideal.map_id]

open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.RelativeProj (Gluing)
open HomogeneousLocalization

set_option backward.isDefEq.respectTransparency false in
private theorem ratio_mem_iff_numerator {X : Scheme.{u}} {I : X.IdealSheafData}
    (M : ReesModel I) (U : X.affineOpens) (a : I.ideal U) (e : ChartRingEquiv M U a)
    (he : ChartFractionFormula M U a e)
    (b : I.ideal U) (z : Spec (.of (chartAlgebra (I.ideal U) a.val))) :
    chartFraction (I.ideal U) a.val b ∈
        (z : PrimeSpectrum (chartAlgebra (I.ideal U) a.val)).asIdeal ↔
      (M.generator U b : M.algebra.ring U.1) ∈
        (chartImmersion M U a e z : ProjectiveSpectrum (M.algebra.grading U.1)).asHomogeneousIdeal := by
  let 𝒜 := M.algebra.grading U.1
  let f := (M.generator U a : M.algebra.ring U.1)
  let g := (M.generator U b : M.algebra.ring U.1)
  let hg : g ∈ 𝒜 1 := (M.generator U b).property
  let hf : f ∈ 𝒜 1 := (M.generator U a).property
  let n : NumDenSameDeg 𝒜 (Submonoid.powers f) := ⟨1, ⟨g, hg⟩, ⟨f, hf⟩, Submonoid.mem_powers f⟩
  let m : CommRingCat.of (Away 𝒜 f) ⟶ CommRingCat.of (chartAlgebra (I.ideal U) a.val) :=
    CommRingCat.ofHom e.toRingEquiv.toRingHom
  let q := Spec.map m z
  let w := (Proj.basicOpenIsoSpec 𝒜 f hf Nat.zero_lt_one).inv q
  have hw : (ProjectiveSpectrum.Proj.toSpec 𝒜 f).base w = q := by
    change (Proj.basicOpenToSpec 𝒜 f) w = q
    rw [← Proj.basicOpenIsoSpec_hom 𝒜 f hf Nat.zero_lt_one]
    exact congrArg (fun F : Spec (.of (Away 𝒜 f)) ⟶ Spec (.of (Away 𝒜 f)) => F q)
      (Proj.basicOpenIsoSpec 𝒜 f hf Nat.zero_lt_one).inv_hom_id
  have hv := ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 w n
  rw [hw] at hv
  change e (HomogeneousLocalization.mk n) ∈
    (z : PrimeSpectrum (chartAlgebra (I.ideal U) a.val)).asIdeal ↔
    g ∈ (w.1 : ProjectiveSpectrum 𝒜).asHomogeneousIdeal at hv
  have hh : e (HomogeneousLocalization.mk n) = chartFraction (I.ideal U) a.val b := by
    apply Subtype.ext
    let b' : (I.ideal U ^ 1 : Ideal Γ(X, U.1)) := ⟨b.val, by simpa only [pow_one] using b.property⟩
    have H := he 1 b'
    convert H using 1
    · apply congrArg (fun q : Away 𝒜 f => (e q : Localization.Away a.val))
      apply HomogeneousLocalization.val_injective
      simp [n, f, g, b', HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk]
    · exact congrArg (IsLocalization.mk' (Localization.Away a.val) b.val) (Subtype.ext (by simp))
  rw [← hh]
  change _ ↔ g ∈ (w.1 : ProjectiveSpectrum 𝒜).asHomogeneousIdeal
  exact hv

set_option backward.isDefEq.respectTransparency false in
private theorem ratio_avoids_prime_on_overlap {X : Scheme.{u}} {I : X.IdealSheafData}
    (M : ReesModel I) (G : Gluing M.algebra (blowup X I)) (U : X.affineOpens)
    (a b : I.ideal U) (e : ChartRingEquiv M U a) (e' : ChartRingEquiv M U b)
    (he : ChartFractionFormula M U a e)
    (z : Spec (.of (chartAlgebra (I.ideal U) a.val)))
    (hz : (chartImmersion M U a e ≫ G.ι.app U) z ∈
      Set.range (chartImmersion M U b e' ≫ G.ι.app U)) :
    chartFraction (I.ideal U) a.val b ∉
      (z : PrimeSpectrum (chartAlgebra (I.ideal U) a.val)).asIdeal := by
  let 𝒜 := M.algebra.grading U.1
  let g := (M.generator U b : M.algebra.ring U.1)
  have hG : IsOpenImmersion (G.ι.app U) :=
    MorphismProperty.of_isPullback (G.isPullback U) inferInstance
  obtain ⟨w, hw⟩ := hz
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hw
  have hw' := (G.ι.app U).isEmbedding.injective hw
  have hmem : chartImmersion M U a e z ∈ Set.range (chartImmersion M U b e') :=
    ⟨w, hw'⟩
  have hB : Set.range (chartImmersion M U b e') = (Proj.basicOpen 𝒜 g : Set (Proj 𝒜)) := by
    let m : CommRingCat.of (Away 𝒜 g) ⟶
        CommRingCat.of (chartAlgebra (I.ideal U) b.val) := CommRingCat.ofHom e'.toRingEquiv.toRingHom
    have hm : IsIso m := (ConcreteCategory.isIso_iff_bijective m).mpr e'.bijective
    have hi : IsIso (Spec.map m) := inferInstance
    change Set.range (Spec.map m ≫ Proj.awayι 𝒜 g (M.generator U b).property Nat.zero_lt_one) = _
    rw [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
  rw [hB] at hmem
  exact fun h => ((Proj.mem_basicOpen 𝒜 g _).mp hmem)
    ((ratio_mem_iff_numerator M U a e he b z).mp h)


set_option backward.isDefEq.respectTransparency false in
private theorem actualReesCharts {k : Type u} [Field k] {X : Scheme.{u}}
    {s : X ⟶ Spec (.of k)} {p : X} {I : X.IdealSheafData}
    (C : TangentCoordinates s p I) :
    ∃ j : ∀ i : Fin 2, Spec (.of (NodeChart C i)) ⟶ blowupScheme p,
      (∀ z : blowupScheme p, projection p z ∈ C.U.1 → ∃ i, z ∈ Set.range (j i)) ∧
      (∀ i (z : Spec (.of (NodeChart C i))), j i z ∈ Set.range (j (1-i)) →
        chartFraction ((pointIdeal p).ideal C.U) (C.x i)
          ⟨C.x (1-i), C.center.symm ▸ Ideal.subset_span ⟨1-i, rfl⟩⟩ ∉
          (z : PrimeSpectrum (NodeChart C i)).asIdeal) ∧
      ∀ i,
        let B := NodeChart C i
        let R := Γ(X, C.U.1)
        let a := exceptionalCoordinate C i
        IsOpenImmersion (j i) ∧
        j i ≫ projection p =
          Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ C.U.2.fromSpec ∧
        (exceptional p).comap (j i) = affineIdeal (.of B) (Ideal.span {a}) ∧
        (I.comap (projection p)).comap (j i) =
          affineIdeal (.of B) (Ideal.span {algebraMap R B C.equation}) := by
  let J := pointIdeal p
  let x (i : Fin 2) : J.ideal C.U := ⟨C.x i, C.center.symm ▸ Ideal.subset_span ⟨i, rfl⟩⟩
  obtain ⟨M, G, e, he, charts, _⟩ := SchemeFoundations.BlowupOfIdeal.charts X J
  let j (i : Fin 2) := chartImmersion M C.U (x i) (e C.U (x i)) ≫ G.ι.app C.U
  refine ⟨j, ?_, ?_, ?_⟩
  · exact SchemeFoundations.SmoothCenterBlowupCharts.generatingChartsCover M G C.U x
      C.center.symm (fun i => e C.U (x i))
  · intro i z hz
    exact ratio_avoids_prime_on_overlap M G C.U (x i) (x (1-i))
      (e C.U (x i)) (e C.U (x (1-i))) (he C.U (x i)) z hz
  · intro i
    obtain ⟨hj, hw⟩ := charts C.U (x i)
    change j i ≫ projection p =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, C.U.1) (NodeChart C i))) ≫
        C.U.2.fromSpec at hw
    refine ⟨hj, hw, ?_, ?_⟩
    · change (J.comap (projection p)).comap (j i) = _
      rw [← Scheme.IdealSheafData.comap_comp, hw, comap_to_affine_chart]
      exact congrArg (affineIdeal _) (SchemeFoundations.BlowupOfIdeal.chart_imageIdeal
        (J.ideal C.U) (x i)).1
    · rw [← Scheme.IdealSheafData.comap_comp, hw, comap_to_affine_chart, C.curve,
        Ideal.map_span, Set.image_singleton, CommRingCat.hom_ofHom]

set_option backward.isDefEq.respectTransparency false in
private theorem residueOnAffine {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (p : X) (hp : IsClosed ({p} : Set X)) (U : X.affineOpens) (hU : p ∈ U.1) :
    letI := sectionsAlgebra s U
    ∃ q : Γ(X, U.1) →ₐ[k] k, RingHom.ker q.toRingHom = (pointIdeal p).ideal U := by
  letI := sectionsAlgebra s U
  let f := pointOfClosedPoint s p hp
  let X₀ := Spec (CommRingCat.of k)
  have h : (⊤ : X₀.Opens) ≤ f ⁻¹ᵁ U.1 := fun z _ => by
    change f z ∈ U.1
    simpa [f] using hU
  let q : Γ(X, U.1) ⟶ CommRingCat.of k :=
    f.appLE U.1 ⊤ h ≫ (Scheme.ΓSpecIso (.of k)).hom
  have hq : q.hom.comp (algebraMap k Γ(X, U.1)) = RingHom.id k := by
    have he : (Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U.1 le_top ≫ q = 𝟙 _ := by
      dsimp only [q]
      rw [← Category.assoc (s.appLE _ _ _) (f.appLE _ _ _) _,
        Scheme.Hom.appLE_comp_appLE]
      have hfs : f ≫ s = 𝟙 _ := pointOfClosedPoint_comp s p hp
      rw [hfs]
      have hid : (𝟙 X₀ : X₀ ⟶ X₀).appLE (⊤ : X₀.Opens) ⊤ (by simp) = 𝟙 _ := by
        simp [Scheme.Hom.appLE]
      rw [hid, Category.id_comp]
      exact (Scheme.ΓSpecIso (.of k)).inv_hom_id
    exact congrArg CommRingCat.Hom.hom (by simpa only [Category.assoc] using he)
  refine ⟨⟨q.hom, DFunLike.congr_fun hq⟩, ?_⟩
  change RingHom.ker q.hom = (pointIdeal p).ideal U
  have hf : f.ker = pointIdeal p := by
    change (Spec.map (residueFieldIsoBase s p hp).hom ≫ X.fromSpecResidueField p).ker = _
    rw [Scheme.Hom.ker_comp_of_isIso]
  have hqc : QuasiCompact f := by
    haveI : IsClosedImmersion (X.fromSpecResidueField p) :=
      isClosed_singleton_iff_isClosedImmersion.mp hp
    change QuasiCompact (Spec.map (residueFieldIsoBase s p hp).hom ≫ X.fromSpecResidueField p)
    infer_instance
  rw [← hf, Scheme.Hom.ker_apply]
  have hIso : IsIso (homOfLE h) := homOfLE_isIso_of_eq _ (top_unique h).symm
  have he : IsIso ((Spec (.of k)).presheaf.map (homOfLE h).op ≫ (Scheme.ΓSpecIso (.of k)).hom) :=
    inferInstance
  change RingHom.ker ((f.appLE U.1 ⊤ h ≫ (Scheme.ΓSpecIso (.of k)).hom).hom) = _
  rw [Scheme.Hom.appLE, Category.assoc, CommRingCat.hom_comp, RingHom.ker_comp_of_injective]
  exact (ConcreteCategory.bijective_of_isIso _).injective


set_option backward.isDefEq.respectTransparency false in
private theorem ker_pullback_open {X Y U V : Scheme.{u}}
    (f : X ⟶ Y) (f' : U ⟶ V) (iU : U ⟶ X) (iV : V ⟶ Y)
    [IsOpenImmersion iV] [QuasiCompact f] (H : IsPullback f' iU iV f) :
    f'.ker = f.ker.comap iV := by
  ext W : 2
  rw [Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f f' iU iV H,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictClosure {Y V : Scheme.{u}} (J : Y.IdealSheafData)
    (W : Y.Opens) (j : V ⟶ Y) [IsOpenImmersion j] [QuasiCompact W.ι] :
    ((J.comap W.ι).map W.ι).comap j =
      ((J.comap j).comap (j ⁻¹ᵁ W).ι).map (j ⁻¹ᵁ W).ι := by
  let K := J.comap W.ι
  let v := j ∣_ W
  have hK : K.comap v = (J.comap j).comap (j ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  rw [← hK]
  change (K.subschemeι ≫ W.ι).ker.comap j =
    ((K.comap v).subschemeι ≫ (j ⁻¹ᵁ W).ι).ker
  have H := ((IsPullback.of_hasPullback v K.subschemeι).flip.paste_vert
    (isPullback_morphismRestrict j W)).flip
  rw [← ker_pullback_open _ _ _ _ H]
  rw [← Scheme.IdealSheafData.comapIso_inv_subschemeι, Category.assoc]
  exact Scheme.Hom.ker_comp_of_isIso (K.comapIso v).inv _

set_option backward.isDefEq.respectTransparency false in
private theorem specMap_ker {R S : CommRingCat.{u}} (φ : R ⟶ S) [QuasiCompact (Spec.map φ)] :
    (Spec.map φ).ker = affineIdeal R (RingHom.ker φ.hom) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply, affineIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]
  rw [show (homOfLE (le_top : (⊤ : (Spec R).Opens) ≤ ⊤)).op = 𝟙 (op ⊤) from rfl,
    (Spec R).presheaf.map_id, CommRingCat.hom_id, Ideal.map_id]
  have hφ : (Spec.map φ).appTop = (Scheme.ΓSpecIso R).hom ≫ φ ≫ (Scheme.ΓSpecIso S).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality φ, Iso.hom_inv_id_assoc]
  change RingHom.ker (Spec.map φ).appTop.hom = _
  rw [hφ]
  let e := (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv.symm
  change RingHom.ker (e.toRingHom.comp (φ.hom.comp (Scheme.ΓSpecIso R).hom.hom)) = _
  rw [RingHom.ker_equiv_comp, ← RingHom.comap_ker]
  exact Ideal.comap_symm (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm

private theorem affineIdeal_map_spec {R S : CommRingCat.{u}}
    (φ : R ⟶ S) (J : Ideal S) :
    (affineIdeal S J).map (Spec.map φ) = affineIdeal R (J.comap φ.hom) := by
  let q : S ⟶ CommRingCat.of (S ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have hclosed : IsClosedImmersion (Spec.map q) := inferInstance
  have he : (Spec.map q).ker = affineIdeal S J := by rw [specMap_ker]; exact congrArg _ Ideal.mk_ker
  rw [← he, Scheme.IdealSheafData.map_ker, ← Spec.map_comp, specMap_ker]
  change affineIdeal R (RingHom.ker ((Ideal.Quotient.mk J).comp φ.hom)) = _
  rw [← RingHom.comap_ker, Ideal.mk_ker]

/-- The exceptional affine line with its ratio coordinate and ground-field map. -/
private def ExceptionalChartRingStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    {s : X ⟶ Spec (.of k)} [Smooth s] {p : X} {I : X.IdealSheafData} (_hp : IsClosed ({p} : Set X))
    (C : TangentCoordinates s p I) (i : Fin 2),
    let R := Γ(X, C.U.1)
    let B := NodeChart C i
    let a := exceptionalCoordinate C i
    let t := chartFraction ((pointIdeal p).ideal C.U) (C.x i)
      ⟨C.x (1-i), C.center.symm ▸ Ideal.subset_span ⟨1-i, rfl⟩⟩
    let J : Ideal B := Ideal.span {a}
    ∃ e : B ⧸ J ≃+* Polynomial k,
      e (Ideal.Quotient.mk J t) = Polynomial.X ∧
      ∀ c : k, e (Ideal.Quotient.mk J (algebraMap R B ((sectionsAlgebra s C.U).algebraMap c))) =
        Polynomial.C c

set_option backward.isDefEq.respectTransparency false in
private theorem exceptionalChartRing_of_quotient
    (hquotient : exceptionalChartQuotientType.{u}) : ExceptionalChartRingStatement.{u} := by
  intro k _ _ X s _ p I hp C i
  letI := sectionsAlgebra s C.U
  obtain ⟨q, hq⟩ := residueOnAffine s p hp C.U C.mem_U
  exact hquotient C.x ((pointIdeal p).ideal C.U) C.center q hq C.etale i

set_option backward.isDefEq.respectTransparency false in
private theorem affineIdeal_comap_spec {R S : CommRingCat.{u}}
    (φ : R ⟶ S) (J : Ideal R) :
    (affineIdeal R J).comap (Spec.map φ) = affineIdeal S (J.map φ.hom) := by
  let U : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have h := comap_to_affine_chart U ((Scheme.ΓSpecIso R).hom ≫ φ) (affineIdeal R J)
  have he : Spec.map ((Scheme.ΓSpecIso R).hom ≫ φ) ≫ U.2.fromSpec = Spec.map φ := by
    simp [U, Spec.map_comp, IsAffineOpen.fromSpec_top]
  rw [he] at h
  have hU : (affineIdeal R J).ideal U = J.map (Scheme.ΓSpecIso R).inv.hom := by
    rw [affineIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]
    rw [show (homOfLE (le_top : (⊤ : (Spec R).Opens) ≤ ⊤)).op = 𝟙 (op ⊤) from rfl,
      (Spec R).presheaf.map_id, CommRingCat.hom_id, Ideal.map_id]
  rw [hU] at h
  rw [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id_assoc] at h
  exact h

private theorem support_affineIdeal {R : CommRingCat.{u}} (J : Ideal R) :
    ((affineIdeal R J).support : Set (Spec R)) = PrimeSpectrum.zeroLocus J := by
  let q : R ⟶ CommRingCat.of (R ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  have hq : IsClosedImmersion (Spec.map q) := inferInstance
  have he : (Spec.map q).ker = affineIdeal R J := by rw [specMap_ker]; exact congrArg _ Ideal.mk_ker
  rw [← he, Scheme.Hom.support_ker,
    hq.isClosedEmbedding.isClosed_range.closure_eq]
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]

set_option backward.isDefEq.respectTransparency false in
private theorem closure_on_chart {Y : Scheme.{u}} {B : CommRingCat.{u}}
    (E I : Y.IdealSheafData) (j : Spec B ⟶ Y) [IsOpenImmersion j]
    [QuasiCompact (Scheme.Opens.ι (E.support.compl : Y.Opens))]
    (a f : B) (hE : E.comap j = affineIdeal B (Ideal.span {a}))
    (hI : I.comap j = affineIdeal B (Ideal.span {f})) :
    (((I.comap (Scheme.Opens.ι (E.support.compl : Y.Opens))).map (Scheme.Opens.ι (E.support.compl : Y.Opens))).comap j) =
      affineIdeal B
        (((Ideal.span {f}).map (algebraMap B (Localization.Away a))).comap
          (algebraMap B (Localization.Away a))) := by
  rw [restrictClosure I E.support.compl j]
  let U := j ⁻¹ᵁ E.support.compl
  let ℓ := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away a)))
  have hU : U = PrimeSpectrum.basicOpen a := by
    ext z
    change j z ∉ E.support ↔ _
    change z ∉ (E.support.preimage j.continuous) ↔ _
    rw [← Scheme.IdealSheafData.support_comap, hE, ← SetLike.mem_coe,
      support_affineIdeal]
    change (z : PrimeSpectrum B) ∉ PrimeSpectrum.zeroLocus (Ideal.span {a} : Ideal B) ↔
      a ∉ (z : PrimeSpectrum B).asIdeal
    rw [PrimeSpectrum.mem_zeroLocus]
    change ¬ (Ideal.span {a} : Ideal B) ≤ z.asIdeal ↔ _
    rw [Ideal.span_singleton_le_iff_mem]
  have hh : Set.range ℓ = Set.range U.ι := by
    rw [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_localizationAway,
      Scheme.Opens.range_ι, hU]
  let e := IsOpenImmersion.isoOfRangeEq ℓ U.ι hh
  have hw : e.hom ≫ U.ι = ℓ := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  change ((I.comap j).comap U.ι).map U.ι = _
  have hm : ((I.comap j).comap ℓ).map ℓ = ((I.comap j).comap U.ι).map U.ι := by
    rw [← hw, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.map_comp]
    congr 1
    let K := (I.comap j).comap U.ι
    apply le_antisymm _ (Scheme.IdealSheafData.le_map_comap K e.hom)
    have hle := Scheme.IdealSheafData.comap_mono (f := e.inv)
      (Scheme.IdealSheafData.comap_map_le (K.comap e.hom) e.hom)
    simpa only [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id] using hle
  rw [← hm, hI, affineIdeal_comap_spec, affineIdeal_map_spec, CommRingCat.hom_ofHom]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem quasiCompact_open_of_locallyNoetherian {X : Scheme.{u}} [IsLocallyNoetherian X]
    (W : X.Opens) : QuasiCompact W.ι := by
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro U hU
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let : NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  apply W.ι.isEmbedding.isCompact_iff.mpr
  change IsCompact (W.ι '' (W.ι ⁻¹' (U : Set X)))
  rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_comm,
    ← U.range_ι, ← Set.image_preimage_eq_inter_range]
  exact (NoetherianSpace.isCompact _).image U.ι.continuous

set_option backward.isDefEq.respectTransparency false in
private theorem quasiCompact_exceptionalComplement {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (p : X) :
    QuasiCompact (Scheme.Opens.ι ((exceptional p).support.compl : (blowupScheme p).Opens)) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  let W := (pointIdeal p).support.compl
  have hW : (exceptional p).support.compl = projection p ⁻¹ᵁ W := by
    change ((pointIdeal p).comap (projection p)).support.compl = _
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  rw [hW]
  exact MorphismProperty.of_isPullback (isPullback_morphismRestrict (projection p) W)
    (quasiCompact_open_of_locallyNoetherian W)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem nodeChartData (exceptionalChartRing : ExceptionalChartRingStatement.{u})
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s]
    (p : X) (hp : IsClosed ({p} : Set X)) (I : X.IdealSheafData)
    (C : TangentCoordinates s p I) :
    ∃ j : ∀ i : Fin 2, Spec (.of (NodeChart C i)) ⟶ blowupScheme p,
      (∀ z : blowupScheme p, projection p z ∈ C.U.1 → ∃ i, z ∈ Set.range (j i)) ∧
      (∀ i (z : Spec (.of (NodeChart C i))), j i z ∈ Set.range (j (1-i)) →
        chartFraction ((pointIdeal p).ideal C.U) (C.x i)
          ⟨C.x (1-i), C.center.symm ▸ Ideal.subset_span ⟨1-i, rfl⟩⟩ ∉
          (z : PrimeSpectrum (NodeChart C i)).asIdeal) ∧
      ∀ i : Fin 2,
        let B := NodeChart C i
        let a := exceptionalCoordinate C i
        let R := Γ(X, C.U.1)
        let J : Ideal B := Ideal.span {a}
        IsOpenImmersion (j i) ∧
        j i ≫ projection p =
          Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ C.U.2.fromSpec ∧
        (exceptional p).comap (j i) = affineIdeal (.of B) J ∧
        ∃ (t g : B) (e : B ⧸ J ≃+* Polynomial k),
          a * t = algebraMap R B (C.x (1 - i)) ∧
          e (Ideal.Quotient.mk J t) = Polynomial.X ∧
          (∀ c : k, e (Ideal.Quotient.mk J (algebraMap R B ((sectionsAlgebra s C.U).algebraMap c))) =
            Polynomial.C c) ∧
          algebraMap R B C.equation = a ^ 2 * g ∧
          (strictTransformIdeal p I).comap (j i) = affineIdeal (.of B) (Ideal.span {g}) ∧
          e (Ideal.Quotient.mk J g) = Polynomial.X ∧
          (e (Ideal.Quotient.mk J g)).derivative.eval 0 ≠ 0 := by
  obtain ⟨j, hj, hov, hcharts⟩ := actualReesCharts C
  refine ⟨j, hj, hov, ?_⟩
  intro i
  obtain ⟨ho, hw, he, hI⟩ := hcharts i
  let B := NodeChart C i
  let R := Γ(X, C.U.1)
  let a := exceptionalCoordinate C i
  let J : Ideal B := Ideal.span {a}
  let K := (pointIdeal p).ideal C.U
  have hx (l : Fin 2) : C.x l ∈ K := by
    change C.x l ∈ (pointIdeal p).ideal C.U
    rw [C.center]
    exact Ideal.subset_span ⟨l, rfl⟩
  let t : B := chartFraction K (C.x i) ⟨C.x (1-i), hx _⟩
  have ht : a * t = algebraMap R B (C.x (1-i)) :=
    chartFraction_spec K (C.x i) ⟨C.x (1-i), hx _⟩
  have hi : K.map (algebraMap R B) = J ∧ a ∈ B⁰ :=
    SchemeFoundations.BlowupOfIdeal.chart_imageIdeal K ⟨C.x i, hx _⟩
  have hv : C.equation - C.x i * C.x (1-i) ∈ K ^ 3 := by
    fin_cases i
    · exact C.initial
    · rw [mul_comm]
      exact C.initial
  obtain ⟨g, hg, hq⟩ := dividedEquation (algebraMap R B) hi.1 rfl ht.symm hv
  obtain ⟨e, het, hec⟩ := exceptionalChartRing (s := s) (p := p) (I := I) hp C i
  have hge : e (Ideal.Quotient.mk J g) = Polynomial.X := (congrArg e hq).trans het
  have hr : Ideal.Quotient.mk J g ∈ (B ⧸ J)⁰ := by
    apply mem_nonZeroDivisors_of_injective e.injective
    rw [hge, mem_nonZeroDivisors_iff_ne_zero]
    exact Polynomial.X_ne_zero
  have hT : (strictTransformIdeal p I).comap (j i) = affineIdeal (.of B) (Ideal.span {g}) := by
    have : IsOpenImmersion (j i) := ho
    have : QuasiCompact (Scheme.Opens.ι ((exceptional p).support.compl : (blowupScheme p).Opens)) :=
      quasiCompact_exceptionalComplement s p
    have H := closure_on_chart (B := CommRingCat.of B) (exceptional p)
      (I.comap (projection p)) (j i) a (algebraMap R B C.equation) he hI
    let f := algebraMap R B C.equation
    let φ := algebraMap B (Localization.Away a)
    change (strictTransformIdeal p I).comap (j i) = _ at H
    have hJ : ((Ideal.span {f}).map φ).comap φ = Ideal.span {g} := by
      change ((Ideal.span {algebraMap R B C.equation}).map φ).comap φ = _
      rw [hg]
      exact span_divided_equation_contracts hi.2 hr
    exact H.trans (congrArg (affineIdeal (.of B)) hJ)
  refine ⟨ho, hw, he, t, g, e, ht, ?_, ?_, hg, hT, hge, ?_⟩
  · exact het
  · exact hec
  · change ((e (Ideal.Quotient.mk J g)).derivative.eval 0 ≠ 0)
    simp [hge]

private theorem unique_exceptional_root {k B : Type u} [Field k] [CommRing B]
    (a g : B) (e : B ⧸ Ideal.span ({a} : Set B) ≃+* Polynomial k)
    (hg : e (Ideal.Quotient.mk (Ideal.span ({a} : Set B)) g) = Polynomial.X) :
    ∃! q : PrimeSpectrum B, a ∈ q.asIdeal ∧ g ∈ q.asIdeal := by
  let J : Ideal B := Ideal.span {a}
  let f : B →+* Polynomial k := e.toRingHom.comp (Ideal.Quotient.mk J)
  have hf : Function.Surjective f := e.surjective.comp Ideal.Quotient.mk_surjective
  have hfa : f a = 0 := by
    change e (Ideal.Quotient.mk J a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a), map_zero]
  have hfg : f g = Polynomial.X := hg
  let z := RingHom.ker (Polynomial.evalRingHom (0 : k))
  have hz : z = Ideal.span {Polynomial.X} := by
    ext b
    change Polynomial.eval 0 b = 0 ↔ b ∈ Ideal.span {Polynomial.X}
    rw [← Polynomial.coeff_zero_eq_eval_zero, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
  have hev : Function.Surjective (Polynomial.evalRingHom (0 : k)) := fun c =>
    ⟨Polynomial.C c, Polynomial.eval_C⟩
  let z' : PrimeSpectrum (Polynomial k) :=
    PrimeSpectrum.comap (Polynomial.evalRingHom 0) (IsLocalRing.closedPoint k)
  have hZ : z'.asIdeal = z := by
    apply Ideal.ext
    intro b
    change Polynomial.eval 0 b ∈ IsLocalRing.maximalIdeal k ↔ Polynomial.eval 0 b = 0
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  refine ⟨PrimeSpectrum.comap f z', ⟨by change f a ∈ z'.asIdeal; rw [hfa]; exact zero_mem _,
    by change f g ∈ z'.asIdeal; rw [hfg, hZ, hz]; exact Ideal.mem_span_singleton_self _⟩, ?_⟩
  intro q hq
  have hq₀ : RingHom.ker f ≤ q.asIdeal := by
    have hker : RingHom.ker f = J := by
      change RingHom.ker (e.toRingHom.comp (Ideal.Quotient.mk J)) = J
      rw [RingHom.ker_equiv_comp, Ideal.mk_ker]
    rw [hker]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hq.1
  obtain ⟨q', hq'⟩ := (show q ∈ Set.range (PrimeSpectrum.comap f) by
    rw [range_comap_of_surjective _ _ hf]
    exact hq₀)
  have hqg : Polynomial.X ∈ q'.asIdeal := by
    rw [← hfg]
    change g ∈ (PrimeSpectrum.comap f q').asIdeal
    rw [hq']
    exact hq.2
  obtain ⟨w, hw⟩ := (show q' ∈ Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : k))) by
    rw [range_comap_of_surjective _ _ hev]
    change z ≤ q'.asIdeal
    rw [hz]
    exact (Ideal.span_singleton_le_iff_mem _).mpr hqg)
  rw [← hq', ← hw, Subsingleton.elim w (IsLocalRing.closedPoint k)]

set_option backward.isDefEq.respectTransparency false in
private theorem mem_exceptional_support_iff {X : Scheme.{u}} (p : X)
    (hp : IsClosed ({p} : Set X)) (x : blowupScheme p) :
    x ∈ (exceptional p).support ↔ projection p x = p := by
  have hi : IsClosedImmersion (X.fromSpecResidueField p) :=
    isClosed_singleton_iff_isClosedImmersion.mp hp
  have h : ((pointIdeal p).support : Set X) = {p} := by
    change ((X.fromSpecResidueField p).ker.support : Set X) = _
    rw [Scheme.Hom.support_ker]
    have hf : Set.range (X.fromSpecResidueField p) = {p} := by
      ext z
      constructor
      · rintro ⟨a, rfl⟩
        exact X.fromSpecResidueField_apply p a
      · intro hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        exact ⟨IsLocalRing.closedPoint _, X.fromSpecResidueField_apply p _⟩
    rw [hf, hp.closure_eq]
  change x ∈ ((pointIdeal p).comap (projection p)).support ↔ _
  rw [Scheme.IdealSheafData.support_comap]
  change projection p x ∈ ((pointIdeal p).support : Set X) ↔ _
  rw [h, Set.mem_singleton_iff]


set_option backward.isDefEq.respectTransparency false in
private theorem separateChartRoots {Y : Scheme.{u}} (T E : Y.IdealSheafData)
    (B : Fin 2 → CommRingCat.{u}) (j : ∀ i, Spec (B i) ⟶ Y)
    (cover : ∀ z ∈ E.support, ∃ i, z ∈ Set.range (j i))
    (roots : ∀ i, ∃! z : Spec (B i), j i z ∈ E.support ∧ j i z ∈ T.support)
    (off_overlap : ∀ i (z : Spec (B i)), j i z ∈ E.support → j i z ∈ T.support →
      j i z ∉ Set.range (j (1-i))) :
    ∃ b : Fin 2 → T.subscheme, Function.Injective b ∧
      ∀ z : T.subscheme, T.subschemeι z ∈ E.support ↔ z ∈ Set.range b := by
  classical
  choose r hr huniq using roots
  have hb₀ (i : Fin 2) : ∃ b : T.subscheme, T.subschemeι b = j i (r i) := by
    have h := (hr i).2
    change j i (r i) ∈ (T.support : Set Y) at h
    rw [← Scheme.IdealSheafData.range_subschemeι] at h
    exact h
  choose b hb using hb₀
  refine ⟨b, ?_, ?_⟩
  · intro i l heq
    by_contra hn
    have hl : l = 1-i := by fin_cases i <;> fin_cases l <;> first | rfl | contradiction
    apply off_overlap i (r i) (hr i).1 (hr i).2
    rw [← hl]
    exact ⟨r l, (hb l).symm.trans ((congrArg T.subschemeι heq).symm.trans (hb i))⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨i, q, hq⟩ := cover (T.subschemeι z) hz
      have hqT : j i q ∈ T.support := by
        rw [hq]
        change T.subschemeι z ∈ (T.support : Set Y)
        rw [← Scheme.IdealSheafData.range_subschemeι]
        exact Set.mem_range_self _
      have h := huniq i q ⟨hq ▸ hz, hqT⟩
      refine ⟨i, T.subschemeι.isEmbedding.injective ?_⟩
      exact (hb i).trans ((congrArg (j i) h).symm.trans hq)
    · rintro ⟨i, rfl⟩
      rw [hb]
      exact (hr i).1


set_option backward.isDefEq.respectTransparency false in
private theorem mem_support_chart {Y : Scheme.{u}} {B : CommRingCat.{u}}
    (I : Y.IdealSheafData) (j : Spec B ⟶ Y) (b : B)
    (h : I.comap j = affineIdeal B (Ideal.span {b})) (z : Spec B) :
    j z ∈ I.support ↔ b ∈ (z : PrimeSpectrum B).asIdeal := by
  change z ∈ I.support.preimage j.continuous ↔ _
  rw [← Scheme.IdealSheafData.support_comap, h, ← SetLike.mem_coe, support_affineIdeal]
  change (z : PrimeSpectrum B) ∈ PrimeSpectrum.zeroLocus (Ideal.span {b} : Ideal B) ↔ _
  rw [PrimeSpectrum.mem_zeroLocus]
  change (Ideal.span {b} : Ideal B) ≤ z.asIdeal ↔ _
  exact Ideal.span_singleton_le_iff_mem _

set_option backward.isDefEq.respectTransparency false in
private theorem uniqueRootInChart {k : Type u} [Field k] {B : CommRingCat.{u}} {Y : Scheme.{u}}
    (T E : Y.IdealSheafData) (j : Spec B ⟶ Y) (a g : B)
    (hT : T.comap j = affineIdeal B (Ideal.span {g}))
    (hE : E.comap j = affineIdeal B (Ideal.span {a}))
    (e : B ⧸ Ideal.span ({a} : Set B) ≃+* Polynomial k)
    (hg : e (Ideal.Quotient.mk (Ideal.span ({a} : Set B)) g) = Polynomial.X) :
    ∃! z : Spec B, j z ∈ E.support ∧ j z ∈ T.support := by
  exact (existsUnique_congr fun z => (mem_support_chart E j a hE z).and (mem_support_chart T j g hT z)).mpr
    (unique_exceptional_root a g e hg)

private theorem closedSubschemeChart {A X Y : Scheme.{u}}
    (i : A ⟶ X) [IsClosedImmersion i] (j : X ⟶ Y) [IsOpenImmersion j]
    (T : Y.IdealSheafData) (hT : T.comap j = i.ker) :
    ∃ l : A ⟶ T.subscheme, IsOpenImmersion l ∧
      l ≫ T.subschemeι = i ≫ j ∧ Set.range l = T.subschemeι ⁻¹' Set.range j := by
  let q := pullback.fst j T.subschemeι
  have hq : q.ker = i.ker := hT
  let m := IsClosedImmersion.lift q i hq.le
  let : IsIso m := IsClosedImmersion.isIso_lift q i hq
  let n := pullback.snd j T.subschemeι
  refine ⟨m ≫ n, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, show n ≫ T.subschemeι = q ≫ j from pullback.condition.symm, ← Category.assoc]
    change (IsClosedImmersion.lift q i hq.le ≫ q) ≫ j = _
    rw [IsClosedImmersion.lift_fac]
  · have hm : Function.Surjective m := (Scheme.homeoOfIso (asIso m)).surjective
    change Set.range (m ≫ n) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hm.range_eq,
      Set.image_univ, Scheme.Pullback.range_snd]

private theorem smoothOpenOfChart {A Y S : Scheme.{u}} (l : A ⟶ Y) [IsOpenImmersion l]
    (f : Y ⟶ S) (W : A.Opens) {x : A} (hx : x ∈ W) (hW : Smooth (W.ι ≫ l ≫ f)) :
    ∃ V : Y.Opens, l x ∈ V ∧ Smooth (V.ι ≫ f) := by
  let m := W.ι ≫ l
  let : IsOpenImmersion m := inferInstance
  refine ⟨m.opensRange, ?_, ?_⟩
  · exact ⟨⟨x, hx⟩, rfl⟩
  · have hm : Smooth (m ≫ f) := by simpa only [m, Category.assoc] using hW
    rw [← m.isoOpensRange_inv_comp, Category.assoc]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem smoothNodeChart
    (hDirection : chartDirectionType.{u})
    (hReduction : directionalReductionType.{u})
    (hSmoothOpen : smoothDirectionOpenType.{u})
    {k : Type u} [Field k] {X : Scheme.{u}}
    {s : X ⟶ Spec (.of k)} {p : X} {I : X.IdealSheafData}
    (C : TangentCoordinates s p I) (i : Fin 2) (g : NodeChart C i) :
    let R := Γ(X, C.U.1)
    let B := NodeChart C i
    let a := exceptionalCoordinate C i
    let t := chartFraction ((pointIdeal p).ideal C.U) (C.x i)
      ⟨C.x (1 - i), C.center.symm ▸ Ideal.subset_span ⟨1 - i, rfl⟩⟩
    let H := Hypersurface g
    let q : B →+* H := Ideal.Quotient.mk (Ideal.span {g})
    let φ : k →+* H := q.comp ((algebraMap R B).comp (sectionsAlgebra s C.U).algebraMap)
    Ideal.Quotient.mk (Ideal.span {a}) g = Ideal.Quotient.mk (Ideal.span {a}) t →
    ∀ z : Spec (.of H), q a ∈ z.asIdeal →
      ∃ V : (Spec (.of H)).Opens, z ∈ V ∧
        Smooth (V.ι ≫ Spec.map (CommRingCat.ofHom φ)) := by
  dsimp only
  intro hg z hz
  let R := Γ(X, C.U.1)
  let B := NodeChart C i
  let a := exceptionalCoordinate C i
  let t := chartFraction ((pointIdeal p).ideal C.U) (C.x i)
    ⟨C.x (1 - i), C.center.symm ▸ Ideal.subset_span ⟨1 - i, rfl⟩⟩
  let H := Hypersurface g
  let q : B →+* H := Ideal.Quotient.mk (Ideal.span {g})
  let : Algebra k R := sectionsAlgebra s C.U
  obtain ⟨hB, d, ha, ht⟩ := hDirection C.x _ C.center C.etale i
  let : Algebra.Smooth k B := hB
  have hmem := (hReduction d a t g ha ht hg).2 z hz
  have hV := (hSmoothOpen d g).1
  have hφ : algebraMap k H = q.comp ((algebraMap R B).comp (sectionsAlgebra s C.U).algebraMap) := by
    rw [IsScalarTower.algebraMap_eq k B H, IsScalarTower.algebraMap_eq k R B]
    rfl
  refine ⟨directionOpen d g, hmem, ?_⟩
  rw [← hφ]
  exact hV

set_option backward.isDefEq.respectTransparency false in
private theorem nodeChartGroundMap {k : Type u} [Field k] {X : Scheme.{u}}
    {s : X ⟶ Spec (.of k)} {p : X} {I : X.IdealSheafData}
    (C : TangentCoordinates s p I) (i : Fin 2)
    {H : Type u} [CommRing H] (q : NodeChart C i →+* H) :
    let R := Γ(X, C.U.1)
    let B := NodeChart C i
    Spec.map (CommRingCat.ofHom
        (q.comp ((algebraMap R B).comp (sectionsAlgebra s C.U).algebraMap))) =
      Spec.map (CommRingCat.ofHom q) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ C.U.2.fromSpec ≫ s := by
  dsimp only
  change Spec.map (((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ C.U.1 le_top) ≫
      CommRingCat.ofHom (algebraMap Γ(X, C.U.1) (NodeChart C i)) ≫
      CommRingCat.ofHom q) = _
  rw [Spec.map_comp, Spec.map_comp, Spec.map_comp, Category.assoc]
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec s (isAffineOpen_top _) C.U.2
    (le_top : C.U.1 ≤ s ⁻¹ᵁ ⊤), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]


set_option backward.isDefEq.respectTransparency false in
private theorem smoothAtNodeChart
    (hDirection : chartDirectionType.{u})
    (hReduction : directionalReductionType.{u})
    (hSmoothOpen : smoothDirectionOpenType.{u})
    {k : Type u} [Field k] {X : Scheme.{u}}
    {s : X ⟶ Spec (.of k)} {p : X} {I : X.IdealSheafData}
    (C : TangentCoordinates s p I) (i : Fin 2)
    (j : Spec (.of (NodeChart C i)) ⟶ blowupScheme p) [IsOpenImmersion j]
    (hj : j ≫ projection p =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, C.U.1) (NodeChart C i))) ≫ C.U.2.fromSpec)
    (hE : (exceptional p).comap j =
      affineIdeal (.of (NodeChart C i)) (Ideal.span {exceptionalCoordinate C i}))
    (g : NodeChart C i)
    (hT : (strictTransformIdeal p I).comap j =
      affineIdeal (.of (NodeChart C i)) (Ideal.span {g}))
    (hg : let J : Ideal (NodeChart C i) := Ideal.span {exceptionalCoordinate C i}
      Ideal.Quotient.mk J g =
        Ideal.Quotient.mk J (chartFraction ((pointIdeal p).ideal C.U) (C.x i)
          ⟨C.x (1 - i), C.center.symm ▸ Ideal.subset_span ⟨1 - i, rfl⟩⟩))
    (z : (strictTransformIdeal p I).subscheme)
    (hz : (strictTransformIdeal p I).subschemeι z ∈ (exceptional p).support)
    (hzj : (strictTransformIdeal p I).subschemeι z ∈ Set.range j) :
    ∃ V : (strictTransformIdeal p I).subscheme.Opens, z ∈ V ∧
      Smooth (V.ι ≫ strictTransformStructure s p I) := by
  let T := strictTransformIdeal p I
  let B := NodeChart C i
  let a := exceptionalCoordinate C i
  let N : Ideal B := Ideal.span {g}
  let H := B ⧸ N
  let q : B →+* H := Ideal.Quotient.mk N
  let iQ : Spec (.of H) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom q)
  let : IsClosedImmersion iQ := IsClosedImmersion.spec_of_quotient_mk (R := .of B) N
  have hk : iQ.ker = affineIdeal (.of B) N := by
    rw [specMap_ker]
    exact congrArg _ Ideal.mk_ker
  obtain ⟨l, hl, hlι, hlrange⟩ := closedSubschemeChart iQ j T (hT.trans hk.symm)
  let : IsOpenImmersion l := hl
  obtain ⟨w, hw⟩ := (show z ∈ Set.range l by rw [hlrange]; exact hzj)
  have hmem : j (iQ w) ∈ (exceptional p).support := by
    have h := congrArg (fun F : Spec (.of H) ⟶ blowupScheme p => F w) hlι
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hw] at h
    rwa [← h]
  have ha : q a ∈ w.asIdeal :=
    (mem_support_chart (exceptional p) j a hE (iQ w)).mp hmem
  obtain ⟨V, hwV, hV⟩ := smoothNodeChart hDirection hReduction hSmoothOpen C i g hg w ha
  have hmap : l ≫ strictTransformStructure s p I =
      Spec.map (CommRingCat.ofHom
        (q.comp ((algebraMap Γ(X, C.U.1) B).comp (sectionsAlgebra s C.U).algebraMap))) := by
    rw [nodeChartGroundMap C i (H := H) q]
    change l ≫ T.subschemeι ≫ projection p ≫ s = iQ ≫ _
    rw [← Category.assoc l, hlι, Category.assoc, ← Category.assoc j, hj, Category.assoc]
  rw [← hmap] at hV
  rw [← hw]
  exact smoothOpenOfChart l (strictTransformStructure s p I) V hwV hV

set_option backward.isDefEq.respectTransparency false in
/-- One point on each branch, with smooth neighborhoods in the strict transform. -/
theorem resolvesOrdinaryNode_conditional
    (hDirection : chartDirectionType.{u})
    (hQuotient : exceptionalChartQuotientType.{u})
    (hReduction : directionalReductionType.{u})
    (hSmoothOpen : smoothDirectionOpenType.{u}) : resolvesOrdinaryNodeType.{u} := by
  rintro k _ _ X s _ _ p hp I ⟨C⟩
  let T := strictTransformIdeal p I
  let E := exceptional p
  let J := (pointIdeal p).ideal C.U
  let B (i : Fin 2) : CommRingCat.{u} := .of (NodeChart C i)
  have hx (l : Fin 2) : C.x l ∈ J := by
    change C.x l ∈ (pointIdeal p).ideal C.U
    rw [C.center]
    exact Ideal.subset_span ⟨l, rfl⟩
  obtain ⟨j, hj, hov, hdata⟩ := nodeChartData (exceptionalChartRing_of_quotient hQuotient) s p hp I C
  have cover : ∀ z ∈ E.support, ∃ i, z ∈ Set.range (j i) := by
    intro z hz
    apply hj
    rw [(mem_exceptional_support_iff p hp z).mp hz]
    exact C.mem_U
  have roots (i : Fin 2) : ∃! z : Spec (B i), j i z ∈ E.support ∧ j i z ∈ T.support := by
    obtain ⟨_, _, hE, t, g, e, _, _, _, _, hT, hG, _⟩ := hdata i
    exact uniqueRootInChart T E (j i) (exceptionalCoordinate C i) g hT hE e hG
  have off (i : Fin 2) (z : Spec (B i)) (hE : j i z ∈ E.support) (hT : j i z ∈ T.support) :
      j i z ∉ Set.range (j (1-i)) := by
    obtain ⟨_, _, he, t, g, e, ht, hte, _, _, hq, hge, _⟩ := hdata i
    let a := exceptionalCoordinate C i
    let t' := chartFraction J (C.x i) ⟨C.x (1-i), hx _⟩
    have hag : a ∈ (z : PrimeSpectrum (B i)).asIdeal ∧ g ∈ (z : PrimeSpectrum (B i)).asIdeal := by
      exact ⟨(mem_support_chart E (j i) a he z).mp hE, (mem_support_chart T (j i) g hq z).mp hT⟩
    let H : Ideal (B i) := Ideal.span {a}
    have hgt : g - t ∈ H := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, sub_eq_zero]
      exact e.injective (hge.trans hte.symm)
    have htprime : t ∈ (z : PrimeSpectrum (B i)).asIdeal := by
      have hm := ((Ideal.span_singleton_le_iff_mem _).mpr hag.1) hgt
      exact (sub_sub_cancel g t) ▸ Ideal.sub_mem _ hag.2 hm
    have hreg : a ∈ (B i)⁰ := (SchemeFoundations.BlowupOfIdeal.chart_imageIdeal J ⟨C.x i, hx _⟩).2
    have hsame : t = t' := (mul_cancel_left_mem_nonZeroDivisors hreg).mp
      (ht.trans (chartFraction_spec J (C.x i) ⟨C.x (1-i), hx _⟩).symm)
    intro hbad
    have ht' : t' ∈ (z : PrimeSpectrum (B i)).asIdeal := hsame ▸ htprime
    exact hov i z hbad ht'
  obtain ⟨b, hinj, hb⟩ := separateChartRoots T E B j cover roots off
  refine ⟨b, hinj, fun z =>
    (mem_exceptional_support_iff p hp (T.subschemeι z)).symm.trans (hb z), ?_⟩
  intro l
  have hz := (hb (b l)).mpr (Set.mem_range_self l)
  obtain ⟨i, hi⟩ := cover (T.subschemeι (b l)) hz
  obtain ⟨ho, hw, he, t, g, e, ht, hte, _, _, hT, hge, _⟩ := hdata i
  let : IsOpenImmersion (j i) := ho
  let a := exceptionalCoordinate C i
  let t' := chartFraction J (C.x i) ⟨C.x (1-i), hx _⟩
  have hreg : a ∈ (B i)⁰ :=
    (SchemeFoundations.BlowupOfIdeal.chart_imageIdeal J ⟨C.x i, hx _⟩).2
  have hsame : t = t' := (mul_cancel_left_mem_nonZeroDivisors hreg).mp
    (ht.trans (chartFraction_spec J (C.x i) ⟨C.x (1-i), hx _⟩).symm)
  have hg : Ideal.Quotient.mk (Ideal.span {a}) g = Ideal.Quotient.mk (Ideal.span {a}) t' :=
    (e.injective (hge.trans hte.symm)).trans (congrArg _ hsame)
  obtain ⟨V, hV, hSmooth⟩ :=
    smoothAtNodeChart hDirection hReduction hSmoothOpen C i (j i) hw he g hT hg (b l) hz hi
  exact ⟨V, hV, hSmooth⟩

/-- Affine equations on the two Rees charts, given the exceptional chart quotient. -/
theorem nodeChartEquations_conditional
    (hquotient : exceptionalChartQuotientType.{u}) : nodeChartEquationsType.{u} := by
  intro k _ _ X s _ _ p hp I C
  obtain ⟨j, hcover, _, hdata⟩ :=
    nodeChartData (exceptionalChartRing_of_quotient hquotient) s p hp I C
  exact ⟨j, hcover, hdata⟩

end

end SchemeFoundations.ResolvingAnOrdinaryNode

universe v8_closure_f5888a9f3c591bf0_u0
theorem _root_.«SchemeFoundations».«ResolvingAnOrdinaryNode».«nodeChartEquations» : _root_.«Specs».«SchemeFoundations».«ResolvingAnOrdinaryNode».«nodeChartEquationsType».{v8_closure_f5888a9f3c591bf0_u0} :=
  @_root_.«SchemeFoundations».«ResolvingAnOrdinaryNode».«nodeChartEquations_conditional».{v8_closure_f5888a9f3c591bf0_u0} (@_root_.«SchemeFoundations».«NodeBlowupChartAlgebra».«exceptionalChartQuotient».{v8_closure_f5888a9f3c591bf0_u0})
theorem _root_.«SchemeFoundations».«ResolvingAnOrdinaryNode».«resolvesOrdinaryNode» : _root_.«Specs».«SchemeFoundations».«ResolvingAnOrdinaryNode».«resolvesOrdinaryNodeType».{v8_closure_f5888a9f3c591bf0_u0} :=
  @_root_.«SchemeFoundations».«ResolvingAnOrdinaryNode».«resolvesOrdinaryNode_conditional».{v8_closure_f5888a9f3c591bf0_u0} (@_root_.«SchemeFoundations».«NodeBlowupChartAlgebra».«chartDirection».{v8_closure_f5888a9f3c591bf0_u0}) (@_root_.«SchemeFoundations».«NodeBlowupChartAlgebra».«exceptionalChartQuotient».{v8_closure_f5888a9f3c591bf0_u0}) (@_root_.«SchemeFoundations».«NodeHypersurfaceSmoothness».«directionalReduction».{v8_closure_f5888a9f3c591bf0_u0}) (@_root_.«SchemeFoundations».«NodeHypersurfaceSmoothness».«smoothDirectionOpen».{v8_closure_f5888a9f3c591bf0_u0})
