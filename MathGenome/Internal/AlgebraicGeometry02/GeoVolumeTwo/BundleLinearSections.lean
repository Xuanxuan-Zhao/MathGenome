import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BundleLinearSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule restrictRing)
open SchemeFoundations.LineBundleSpecs (nonvanishing)
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

universe u
noncomputable section
namespace GeoVolumeTwo.BundleLinearSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private unitExponent laurentMonomial laurentMonomial_add isUnit_laurentMonomial
  standardOpen_antitone from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
open private absoluteRingEquiv_ratio from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
open private chart_affineRatio gluing_chart_range from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open private frameEquiv frameEquiv_apply cover_of_generates from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private restrictModule_comp restrictModule_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

variable {n : ℕ}
local notation "I" => Fin (n + 1)
section
variable {R : Type u} [CommRing R]

/-- A degree-one exponent allowed on every chart is a coordinate vector.
The sum condition alone handles the case of a single chart. -/
private theorem only_unit {e : I → ℤ} (h : ∀ i : I, AllowedExponent {i} 1 e) :
    ∃ i, e = unitExponent i := by
  have hs := (h 0).1
  have hn : ∀ i, 0 ≤ e i := by
    intro i
    by_cases hi : ∃ j, i ≠ j
    · obtain ⟨j, hj⟩ := hi
      exact (h j).2 i (by simpa)
    · rw [Finset.sum_eq_single i (fun j _ hj => (hi ⟨j, Ne.symm hj⟩).elim)
        (by simp)] at hs
      omega
  obtain ⟨i, hi⟩ : ∃ i, 0 < e i := by
    by_contra! hf
    exact (show (1 : ℤ) ≤ 0 by rw [← hs]; exact Finset.sum_nonpos fun j _ => hf j).not_gt one_pos
  have hb := Finset.single_le_sum (f := e) (fun j _ => hn j) (Finset.mem_univ i)
  have he : e i = 1 := by omega
  have hz := Finset.sum_erase_add _ e (Finset.mem_univ i)
  have hz' : ∑ j ∈ Finset.univ.erase i, e j = 0 := by omega
  refine ⟨i, funext fun j => ?_⟩
  by_cases hj : j = i
  · simp [hj, unitExponent, he]
  · simp [unitExponent, hj,
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hn k)).mp hz' j (by simp [hj])]

private def lin (a : I → R) : LaurentPolynomial R I :=
  ∑ i, a i • laurentMonomial (unitExponent i)

private theorem unit_inj : Function.Injective (fun i : I => unitExponent i) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [unitExponent, hij] at this

private theorem coeff_lin (a : I → R) (i : I) :
    (lin a).coeff (unitExponent i) = a i := by
  simp [lin, laurentMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, unit_inj.eq_iff]

private theorem expand (x : LaurentPolynomial R I) (hx : ∀ i : I, HasAllowedExponents {i} 1 x) :
    lin (fun i => x.coeff (unitExponent i)) = x := by
  ext e
  by_cases he : ∃ i, e = unitExponent i
  · obtain ⟨i, rfl⟩ := he
    exact coeff_lin _ _
  have hz : x.coeff e = 0 := by
    by_contra h
    exact he (only_unit fun i => hx i e h)
  simp [lin, laurentMonomial, AddMonoidAlgebra.coeff_single, hz, not_exists.mp he]
end

private abbrev Abs (A : CommRingCat.{u}) (d : ℕ) :=
  LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace A d

section
variable {X : Scheme.{u}} {A : CommRingCat.{u}} (g : (Abs A n).left ⟶ X)
local notation "L" => LaurentPolynomial A I
private def readAt {V : X.Opens} {s : Finset I} (hs : s.Nonempty)
    (h : standardOpen A n s ≤ g ⁻¹ᵁ V) : Γ(X, V) →+* L :=
  (laurentChartRing A s).val.toRingHom.comp
    ((projectiveChartRingEquiv A n hs).toRingHom.comp (g.appLE V _ h).hom)

private theorem readAt_res {V W : X.Opens} {s t : Finset I} (hs : s.Nonempty)
    (ht : t.Nonempty) (hst : s ⊆ t) (h : standardOpen A n s ≤ g ⁻¹ᵁ V)
    (hw : standardOpen A n t ≤ g ⁻¹ᵁ W) (k : W ≤ V) (x : Γ(X, V)) :
    readAt g ht hw (restrictRing k x) = readAt g hs h x := by
  have eq : X.presheaf.map (homOfLE k).op ≫ g.appLE W _ hw =
      g.appLE V _ h ≫ (Abs A n).left.presheaf.map
        (homOfLE (standardOpen_antitone A n hst)).op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have e := congrArg (fun f : Γ(X, V) ⟶ Γ((Abs A n).left, standardOpen A n t) => f x) eq
  change (projectiveChartRingEquiv A n ht ((X.presheaf.map (homOfLE k).op ≫ g.appLE W _ hw) x)).val = _
  rw [e, CommRingCat.comp_apply, projectiveChartRingEquiv_restrict A n hst hs]
  rfl

private theorem readAt_inj [IsOpenImmersion g] {V : X.Opens} {s : Finset I} (hs : s.Nonempty)
    (h : standardOpen A n s ≤ g ⁻¹ᵁ V) (hv : g ''ᵁ standardOpen A n s = V) :
    Function.Injective (readAt g hs h) := by
  subst V
  intro x y he
  have he' := (projectiveChartRingEquiv A n hs).injective (Subtype.ext he)
  rw [← g.appIso_hom'] at he'
  exact (ConcreteCategory.bijective_of_isIso _).1 he'

private theorem constant_read {s : Finset I} (hs : s.Nonempty) (a : A) :
    projectiveChartRingEquiv A n hs
      (LinearAlgebraicGroups.Specs.FlagCohomology.groundRingHomOpen
        (Abs A n) (standardOpen A n s) a) = algebraMap A (laurentChartRing A s) a := by
  rw [← projectiveChartScalar_const]
  exact (projectiveChartRingEquiv A n hs).apply_symm_apply _
end
section
variable {S X : Scheme.{u}} {U : S.affineOpens} {p : X ⟶ S} {t : Tuple X n}

/-- The absolute Proj over an affine open of the base, with the ratios
read in the Laurent ring of the homogeneous coordinates. -/
private structure ChartData (U : S.affineOpens) (p : X ⟶ S) (t : Tuple X n) where
  g : (Abs Γ(S, U.1) n).left ⟶ X
  immersion : IsOpenImmersion g
  range_eq : Set.range g = (p ⁻¹ᵁ U.1 : Set X)
  base_eq : g ≫ p = (Abs Γ(S, U.1) n).hom ≫ U.2.fromSpec
  pre (i : I) : standardOpen Γ(S, U.1) n {i} = g ⁻¹ᵁ nonvanishing (t.sectionAt i)
  ratio (i j : I) : ∃ r : Γ(X, nonvanishing (t.sectionAt i)),
    restrictModule le_top (t.sectionAt j) = r • restrictModule (V := nonvanishing (t.sectionAt i)) le_top (t.sectionAt i) ∧
    readAt g (Finset.singleton_nonempty i) (pre i).le r =
      laurentMonomial (unitExponent j - unitExponent i)
attribute [instance] ChartData.immersion

variable (D : ChartData U p t)
private theorem ChartData.into : ⊤ ≤ D.g ⁻¹ᵁ (p ⁻¹ᵁ U.1) :=
  fun x _ => D.range_eq.le ⟨x, rfl⟩

private theorem ChartData.scalar (i : I) (a : Γ(S, U.1)) :
    readAt D.g (Finset.singleton_nonempty i) (le_top.trans D.into) (p.app U.1 a) =
      algebraMap Γ(S, U.1) (LaurentPolynomial Γ(S, U.1) I) a := by
  let B := Abs Γ(S, U.1) n
  have h : U.2.fromSpec.appLE U.1 ⊤ U.2.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(S, U.1)).inv := by
    rw [Scheme.Hom.appLE, U.2.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    simp
  have eq : p.app U.1 ≫ D.g.appLE (p ⁻¹ᵁ U.1) (standardOpen Γ(S, U.1) n {i}) (le_top.trans D.into) =
      (Scheme.ΓSpecIso Γ(S, U.1)).inv ≫ B.hom.appTop ≫ B.left.presheaf.map (homOfLE le_top).op := by
    rw [← Scheme.Hom.appLE_eq_app p, Scheme.Hom.appLE_comp_appLE ]
    simp only [D.base_eq]
    rw [
      ← Scheme.Hom.appLE_comp_appLE B.hom U.2.fromSpec _ ⊤ _ U.2.fromSpec_preimage_self.ge
        (by simp), h]
    rfl
  change (projectiveChartRingEquiv Γ(S, U.1) n (Finset.singleton_nonempty i)
    ((p.app U.1 ≫ D.g.appLE (p ⁻¹ᵁ U.1) (standardOpen Γ(S, U.1) n {i}) (le_top.trans D.into)) a)).val = _
  rw [eq]
  exact congrArg Subtype.val (constant_read (A := Γ(S, U.1)) (Finset.singleton_nonempty i) a)

private def ChartData.chart (D : ChartData U p t) (i : I) : Γ(X, (p ⁻¹ᵁ U.1) ⊓ (nonvanishing (t.sectionAt i))) →+* (LaurentPolynomial Γ(S, U.1) I) :=
  readAt D.g (Finset.singleton_nonempty i) (by
    rw [Scheme.Hom.preimage_inf, ← D.pre]
    exact le_inf (le_top.trans D.into) le_rfl)

private theorem ChartData.chart_inj (i : I) : Function.Injective (D.chart i) := by
  apply readAt_inj
  rw [D.pre]
  ext x
  change (∃ y, D.g y ∈ (nonvanishing (t.sectionAt i)) ∧ D.g y = x) ↔ x ∈ (p ⁻¹ᵁ U.1) ∧ x ∈ (nonvanishing (t.sectionAt i))
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨D.into trivial,hy⟩
  · rintro ⟨hx,hv⟩
    obtain ⟨y,rfl⟩ := D.range_eq.ge hx
    exact ⟨y,hv,rfl⟩

private def coeffAt (t : Tuple X n) (Z : X.Opens) (i : I) (s : Γ(t.line.val, Z)) :
    Γ(X, Z ⊓ nonvanishing (t.sectionAt i)) :=
  (frameEquiv t i inf_le_right).symm (restrictModule inf_le_left s)

private theorem coeffAt_spec (i : I) (s : Γ(t.line.val, (p ⁻¹ᵁ U.1))) :
    coeffAt t (p ⁻¹ᵁ U.1) i s • restrictModule (V := (p ⁻¹ᵁ U.1) ⊓ nonvanishing (t.sectionAt i)) le_top (t.sectionAt i) =
      restrictModule inf_le_left s :=
  (frameEquiv t i inf_le_right).apply_symm_apply _

private def ChartData.value (D : ChartData U p t) (i : I) : Γ(t.line.val, (p ⁻¹ᵁ U.1)) →+ (LaurentPolynomial Γ(S, U.1) I) where
  toFun s := D.chart i (coeffAt t (p ⁻¹ᵁ U.1) i s) * laurentMonomial (unitExponent i)
  map_zero' := by simp [coeffAt, restrictModule]
  map_add' := by intros; simp [coeffAt, restrictModule, add_mul]

private theorem ChartData.allowed (i : I) (s : Γ(t.line.val, (p ⁻¹ᵁ U.1))) :
    HasAllowedExponents {i} 1 (D.value i s) := by
  let a : laurentChartRing Γ(S, U.1) {i} :=
    ⟨D.chart i (coeffAt t (p ⁻¹ᵁ U.1) i s), (projectiveChartRingEquiv Γ(S, U.1) n
      (Finset.singleton_nonempty i) (D.g.appLE _ _ (by
        rw [Scheme.Hom.preimage_inf, ← D.pre]
        exact le_inf (le_top.trans D.into) le_rfl) (coeffAt t (p ⁻¹ᵁ U.1) i s))).property⟩
  have e := (a • twistGenerator (A := (Γ(S, U.1) : Type u)) (Finset.mem_singleton_self i) 1).property
  change HasAllowedExponents {i} 1 (a.val * laurentMonomial ((1 : ℤ) • unitExponent i)) at e
  rw [one_smul] at e
  exact e

/-- On the intersection of all charts, changing frame from i to j
multiplies the coefficient by the inverse of the change in the monomial. -/
private theorem ChartData.agree (i j : I) (s : Γ(t.line.val, p ⁻¹ᵁ U.1)) :
    D.value i s = D.value j s := by
  let Z := p ⁻¹ᵁ U.1
  let B (k : I) := Z ⊓ nonvanishing (t.sectionAt k)
  let T := B i ⊓ B j
  let hi : T ≤ B i := inf_le_left
  let hj : T ≤ B j := inf_le_right
  let hri := hi.trans (show B i ≤ nonvanishing (t.sectionAt i) from inf_le_right)
  obtain ⟨r,hr,er⟩ := D.ratio i j
  have hcoeff : restrictRing hi (coeffAt t Z i s) =
      restrictRing hj (coeffAt t Z j s) * restrictRing hri r := by
    apply (frameEquiv t i hri).injective
    rw [frameEquiv_apply, frameEquiv_apply, mul_smul]
    have hr' := congrArg (restrictModule hri) hr
    simp only [restrictModule_smul, restrictModule_comp] at hr'
    rw [← hr']
    have aux (k : I) (hk : T ≤ B k) := congrArg (restrictModule hk)
      (coeffAt_spec (p := p) (U := U) (t := t) k s)
    have ai := aux i hi
    have aj := aux j hj
    simp only [restrictModule_smul, restrictModule_comp] at ai aj
    exact ai.trans aj.symm
  have hb (k : I) : standardOpen Γ(S, U.1) n {k} ≤ D.g ⁻¹ᵁ B k := by
    unfold B
    rw [Scheme.Hom.preimage_inf, ← D.pre]
    exact le_inf (le_top.trans D.into) le_rfl
  have ht : standardOpen Γ(S, U.1) n Finset.univ ≤ D.g ⁻¹ᵁ T := by
    unfold T
    rw [Scheme.Hom.preimage_inf]
    exact le_inf ((standardOpen_antitone _ _ (Finset.subset_univ _)).trans (hb i))
      ((standardOpen_antitone _ _ (Finset.subset_univ _)).trans (hb j))
  have he := congrArg (readAt D.g Finset.univ_nonempty ht) hcoeff
  rw [map_mul, readAt_res D.g (Finset.singleton_nonempty i) _ (Finset.subset_univ _) (hb i),
    readAt_res D.g (Finset.singleton_nonempty j) _ (Finset.subset_univ _) (hb j),
    readAt_res D.g (Finset.singleton_nonempty i) _ (Finset.subset_univ _) (D.pre i).le, er] at he
  change D.chart i (coeffAt t Z i s) = D.chart j (coeffAt t Z j s) * _ at he
  change D.chart i (coeffAt t Z i s) * laurentMonomial (unitExponent i) =
    D.chart j (coeffAt t Z j s) * laurentMonomial (unitExponent j)
  rw [he, mul_assoc, ← laurentMonomial_add, sub_add_cancel]

private theorem ChartData.injective (i : I) : Function.Injective (D.value i) := by
  intro s s' he
  let F : TopCat.Sheaf Ab (X : TopCat.{u}) := ⟨t.line.val.presheaf, t.line.val.isSheaf⟩
  apply F.eq_of_locally_eq' (fun j => (p ⁻¹ᵁ U.1) ⊓ nonvanishing (t.sectionAt j))
    _ (fun _ => homOfLE inf_le_left)
  · rw [← inf_iSup_eq, cover_of_generates, inf_top_eq]
  intro j
  have h := (D.agree j i s).trans (he.trans (D.agree i j s'))
  exact (frameEquiv t j inf_le_right).symm.injective
    (D.chart_inj j ((isUnit_laurentMonomial (unitExponent j)).mul_left_inj.mp h))

private theorem ChartData.on_basis (i j : I) (a : Γ(S, U.1)) :
    D.value i (p.app U.1 a • restrictModule (V := p ⁻¹ᵁ U.1) le_top (t.sectionAt j)) =
      a • laurentMonomial (unitExponent j) := by
  rw [D.agree i j]
  let Z := p ⁻¹ᵁ U.1
  let h : Z ⊓ nonvanishing (t.sectionAt j) ≤ Z := inf_le_left
  have he : coeffAt t Z j (p.app U.1 a • restrictModule le_top (t.sectionAt j)) =
      restrictRing h (p.app U.1 a) := by
    apply (frameEquiv t j inf_le_right).injective
    unfold coeffAt
    rw [LinearEquiv.apply_symm_apply, frameEquiv_apply, restrictModule_smul, restrictModule_comp]
  change D.chart j (coeffAt t Z j _) * laurentMonomial (unitExponent j) = _
  rw [he, Algebra.smul_def]
  unfold chart
  rw [readAt_res D.g (Finset.singleton_nonempty j) _ (le_refl _) (le_top.trans D.into), D.scalar]

include D in
private theorem ChartData.basis :
    Function.Bijective (fun a : I → Γ(S, U.1) =>
      ∑ i, p.app U.1 (a i) • restrictModule (V := p ⁻¹ᵁ U.1) le_top (t.sectionAt i)) := by
  have key (a : I → Γ(S, U.1)) :
      D.value 0 (∑ i, p.app U.1 (a i) • restrictModule (V := p ⁻¹ᵁ U.1) le_top (t.sectionAt i)) =
        lin a := by rw [map_sum]; simp only [on_basis, lin]
  constructor
  · intro a b h
    have he := (key a).symm.trans ((congrArg (D.value 0) h).trans (key b))
    funext i
    rw [← coeff_lin a i, he, coeff_lin]
  · intro s
    refine ⟨fun i => (D.value 0 s).coeff (unitExponent i), D.injective 0 ?_⟩
    rw [key]
    apply expand
    intro i
    rw [D.agree 0 i]
    exact D.allowed i s
end

attribute [local instance] MvPolynomial.gradedAlgebra
open private projIsoOfGradedInverse map_structureMap map_fractionSection from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
/-- The two polynomial gradings use different scalar instances. The identity
on polynomials gives an isomorphism preserving the structure map and all ratios. -/
private def chartDataOfIso {S : Scheme.{u}} (U : S.affineOpens) (P : Over S)
    (C : StandardCharts S n) (e : P ≅ projectiveSpace S n) (t : Tuple P.left n)
    (ht : HasChartCoordinates C t e.hom) : ChartData U P.hom t := by
  let B := (Classical.choice C.pieces).algebra
  letI := B.graded U.1
  let H := Specs.SchemeFoundations.RelativeProjectiveSpace.grading Γ(S, U.1) n
  let f : B.grading U.1 →+*ᵍ H := { __ := RingHom.id _, map_mem := fun h => h }
  let b : H →+*ᵍ B.grading U.1 := { __ := RingHom.id _, map_mem := fun h => h }
  let z := projIsoOfGradedInverse f b (fun _ => rfl) (fun _ => rfl)
  let m : (Abs Γ(S, U.1) n).left ⟶ (projectiveSpace S n).left := z.hom ≫ C.gluing.ι.app U
  haveI : IsOpenImmersion m := by unfold m; infer_instance
  let g := m ≫ e.inv.left
  have hg : g ≫ e.hom.left = m := by simp [g]
  have hz (i : I) : Proj.basicOpen H (MvPolynomial.X i) =
      z.hom ⁻¹ᵁ Proj.basicOpen (B.grading U.1) (MvPolynomial.X i) := by
    dsimp only [z, projIsoOfGradedInverse]
    rw [Proj.map_preimage_basicOpen]
    rfl
  have hO (i : I) : standardOpen Γ(S, U.1) n {i} = Proj.basicOpen H (MvPolynomial.X i) := by
    simp only [standardOpen, chartProduct, Finset.prod_singleton]
    rfl
  have hpre (i : I) : standardOpen Γ(S, U.1) n {i} = g ⁻¹ᵁ nonvanishing (t.sectionAt i) := by
    obtain ⟨h,_⟩ := ht i
    rw [h, ← Scheme.Hom.comp_preimage, hg]
    unfold m
    rw [Scheme.Hom.comp_preimage, C.localOpen, ← hz, hO]
  refine ⟨g, inferInstance, ?_, ?_, hpre, ?_⟩
  · have hr : Set.range m = ((projectiveSpace S n).hom ⁻¹ᵁ U.1 : Set _) := by
      change Set.range ((C.gluing.ι.app U : _ → _) ∘ z.hom) = _
      rw [Set.range_comp, Set.range_eq_univ.mpr (show Function.Surjective z.hom from z.hom.homeomorph.surjective), Set.image_univ]
      exact gluing_chart_range C.gluing U
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change P.hom (e.inv.left (m y)) ∈ U.1
      rw [← Scheme.Hom.comp_apply, Over.w]
      exact hr.le ⟨y,rfl⟩
    · intro hx
      have hm : e.hom.left x ∈ Set.range m := by
        apply hr.ge
        change (projectiveSpace S n).hom (e.hom.left x) ∈ U.1
        rw [← Scheme.Hom.comp_apply, Over.w]
        exact hx
      obtain ⟨y,hy⟩ := hm
      refine ⟨y, ?_⟩
      change e.inv.left (m y) = x
      rw [hy, ← Scheme.Hom.comp_apply]
      simp
  · change m ≫ e.inv.left ≫ P.hom = _
    rw [Over.w]
    unfold m
    rw [Category.assoc, ← (C.gluing.isPullback U).w,
      Specs.SchemeFoundations.RelativeProj.QCGradedAlgebra.chartBase,
      Category.assoc, ← IsAffineOpen.fromSpec, ← Category.assoc]
    dsimp only [z, projIsoOfGradedInverse]
    rw [map_structureMap _ _ (RingHom.id Γ(S, U.1)) (fun _ => rfl)]
    erw [show CommRingCat.ofHom (RingHom.id Γ(S, U.1)) = 𝟙 Γ(S, U.1) from rfl, Spec.map_id, Category.comp_id]
    rfl
  · intro i j
    obtain ⟨h,hj⟩ := ht i
    refine ⟨_, hj j, ?_⟩
    have hm : standardOpen Γ(S, U.1) n {i} ≤ m ⁻¹ᵁ C.opens i := by
      unfold m
      rw [Scheme.Hom.comp_preimage, C.localOpen, ← hz, hO]
    have eq : e.hom.left.appLE (C.opens i) _ h.le ≫ g.appLE _ _ (hpre i).le =
        m.appLE _ _ hm := by
      rw [Scheme.Hom.appLE_comp_appLE]
      simp only [hg]
    change (projectiveChartRingEquiv Γ(S, U.1) n (Finset.singleton_nonempty i)
      ((e.hom.left.appLE (C.opens i) _ h.le ≫ g.appLE _ _ (hpre i).le) (C.coord i j))).val = _
    rw [eq]
    unfold m
    erw [← Scheme.Hom.appLE_comp_appLE z.hom (C.gluing.ι.app U) _ _ _ (C.localOpen U i).ge
      ((hO i).le.trans (hz i).le), CommRingCat.comp_apply, chart_affineRatio C U i j,
      ← Scheme.Hom.appLE_map z.hom (hz i).le (homOfLE (hO i).le).op, CommRingCat.comp_apply]
    dsimp only [z, projIsoOfGradedInverse]
    erw [map_fractionSection f _ _ _ (show f (MvPolynomial.X i) = MvPolynomial.X i from rfl)
      (show f (MvPolynomial.X j) = MvPolynomial.X j from rfl)
      (MvPolynomial.isHomogeneous_X _ i) (MvPolynomial.isHomogeneous_X _ j)]
    exact congrArg Subtype.val (absoluteRingEquiv_ratio (A := Γ(S, U.1)) i j)

section
open SchemeFoundations.LineBundleSpecs (unit)
open private moduleHom_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
variable {S : Scheme.{u}}
private abbrev Free (S : Scheme.{u}) (n : ℕ) : S.Modules :=
  SheafOfModules.free (R := S.ringCatSheaf) (ULift.{u} (Fin (n + 1)))
private abbrev inc (S : Scheme.{u}) (i : (Fin (n + 1))) : unit S ⟶ Free S n :=
  SheafOfModules.ιFree (ULift.up i)
private def proj (S : Scheme.{u}) (i : (Fin (n + 1))) : Free S n ⟶ unit S :=
  Sigma.desc (fun j : ULift.{u} (Fin (n + 1)) => if j.down = i then 𝟙 _ else 0)

/-- The finite coproduct identity lets us expand sections of the free sheaf on any open. -/
private theorem resolution (S : Scheme.{u}) (n : ℕ) :
    ∑ i : (Fin (n + 1)), proj S i ≫ inc S i = 𝟙 (Free S n) := by
  apply (SheafOfModules.isColimitFreeCofan (R := S.ringCatSheaf) (ULift.{u} (Fin (n + 1)))).hom_ext
  rintro ⟨⟨j⟩⟩
  change inc S j ≫ _ = inc S j ≫ _
  rw [Preadditive.comp_sum, Category.comp_id]
  have h (i : (Fin (n + 1))) : inc S j ≫ proj S i = if j = i then 𝟙 _ else 0 :=
    Sigma.ι_comp_desc _ _
  simp only [← Category.assoc, h, ite_comp, Category.id_comp, zero_comp]
  simp

private def evalAt {M N : S.Modules} {U : S.Opens} (x : Γ(M,U)) :
    (M ⟶ N) →+ Γ(N,U) where
  toFun f := f.app U x
  map_zero' := rfl
  map_add' _ _ := rfl

private def assemble (n : ℕ) (U : S.Opens) (a : (Fin (n + 1)) → Γ(S, U)) : Γ(Free S n, U) :=
  ∑ i, (inc S i).app U (a i)

private theorem assemble_surj (n : ℕ) (U : S.Opens) : Function.Surjective (assemble n U) := by
  intro x
  refine ⟨fun i => (proj S i).app U x, ?_⟩
  have h := congrArg (evalAt (M := Free S n) (N := Free S n) (U := U) x) (resolution S n)
  rw [map_sum] at h
  exact h

private theorem on_inc {N : S.Modules} (f : Free S n ⟶ N) (i : (Fin (n + 1))) (U : S.Opens) (a : Γ(S, U)) :
    f.app U ((inc S i).app U a) =
      a • restrictModule le_top ((N.freeHomEquiv f (ULift.up i)).val (op ⊤)) := by
  let q := inc S i ≫ f
  change q.app U a = a • restrictModule (V := U) le_top (q.app ⊤ (1 : Γ(S, ⊤)))
  rw [moduleHom_naturality]
  change q.app U a = a • q.app U (S.presheaf.map (homOfLE le_top).op 1)
  rw [map_one, ← q.app_smul]
  exact congrArg (fun r : Γ(S, U) => q.app U r) (mul_one a).symm
end

theorem linearSections : Specs.GeoVolumeTwo.BundleLinearSections.linearSections.{u} := by
  intro S n P C e v t _ _ ht f hf
  change Free S n ⟶ (Scheme.Modules.pushforward P.hom).obj t.line.val at f
  change IsIso (show Free S n ⟶ (Scheme.Modules.pushforward P.hom).obj t.line.val from f)
  let F : S.Modules ⥤ TopCat.Sheaf Ab S := SheafOfModules.toSheaf _
  have he : IsIso (F.map f) := by
    have hb : TopologicalSpace.Opens.IsBasis (Set.range (Subtype.val : S.affineOpens → S.Opens)) := by
      rw [Subtype.range_coe_subtype]
      exact S.isBasis_affineOpens
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).2
    change Function.Bijective (f.app U.1)
    have h : Function.Bijective ((f.app U.1) ∘ assemble n U.1) := by
      have eq : (f.app U.1) ∘ assemble n U.1 = fun a : (Fin (n + 1)) → Γ(S, U.1) =>
          ∑ i, P.hom.app U.1 (a i) • restrictModule (V := P.hom ⁻¹ᵁ U.1) le_top (t.sectionAt i) := by
        funext a
        unfold Function.comp assemble
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [on_inc, hf]
        rfl
      rw [eq]
      exact (chartDataOfIso U P C e t ht).basis
    refine ⟨?_, h.2.of_comp⟩
    intro x y hxy
    obtain ⟨a,rfl⟩ := assemble_surj n U.1 x
    obtain ⟨b,rfl⟩ := assemble_surj n U.1 y
    exact congrArg _ (h.1 hxy)
  have : IsIso ((Scheme.Modules.toPresheaf S).map f) :=
    Functor.map_isIso (TopCat.Sheaf.forget Ab S) (F.map f)
  exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf S)

end GeoVolumeTwo.BundleLinearSections
