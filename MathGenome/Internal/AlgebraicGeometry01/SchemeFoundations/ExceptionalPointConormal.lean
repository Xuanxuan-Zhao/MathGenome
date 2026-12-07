import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ExceptionalPointConormal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.ExceptionalPointConormal

open Specs.SchemeFoundations.ExceptionalPointConormal
open Specs.SchemeFoundations.ClosedSubschemes (idealSections)
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RelativeProj (Gluing relativeProj)
open Specs.SchemeFoundations.ProjTwistingLine
open DivisorSpecs (IsEffectiveCartier)
open LineBundleSpecs (sectionMap)
open private structureMap_kernel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes
open private restrictRing_comp restrictRing_mul restrictModule_comp restrictModule_smul restrictModule_add
  pullback_frame_bijective pullbackSection_restrict homEquiv_app
    from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

noncomputable section

set_option backward.isDefEq.respectTransparency false

def idealPresheaf : idealPresheafType.{u} :=
  Specs.SchemeFoundations.ExceptionalPointConormal.idealPresheaf

def conormal : conormalType.{u} :=
  Specs.SchemeFoundations.ExceptionalPointConormal.conormal

theorem idealPresheaf_isSheaf : IdealPresheafIsSheaf.{u} := by
  intro Z J
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U s hs
  let V := ⨆ i, U i
  let j := J.subschemeι
  let Q := (TopCat.Sheaf.pushforward CommRingCat j.base).obj J.subscheme.sheaf
  have hker (W : Z.Opens) : RingHom.ker (j.app W).hom = idealSections J W :=
    (structureMap_kernel j W).trans (congrArg (idealSections · W) J.ker_subschemeι)
  have hcompat : TopCat.Presheaf.IsCompatible Z.presheaf U (fun i => (s i).1) := by
    intro a b
    exact congrArg Subtype.val (hs a b)
  obtain ⟨r, hr, huniq⟩ := Z.sheaf.existsUnique_gluing U _ hcompat
  have hmem : r ∈ idealSections J V := by
    rw [← hker]
    change j.app V r = 0
    apply Q.eq_of_locally_eq U
    intro i
    change J.subscheme.presheaf.map (((Opens.map j.base).map (Opens.leSupr U i)).op) (j.app V r) =
      J.subscheme.presheaf.map (((Opens.map j.base).map (Opens.leSupr U i)).op) 0
    rw [map_zero]
    have hn := j.c.naturality_apply (Opens.leSupr U i).op r
    change j.app (U i) (Z.presheaf.map (Opens.leSupr U i).op r) =
      J.subscheme.presheaf.map ((Opens.map j.base).map (Opens.leSupr U i)).op (j.app V r) at hn
    have hri : Z.presheaf.map (Opens.leSupr U i).op r = (s i).1 := hr i
    exact hn.symm.trans (congrArg (j.app (U i)) hri |>.trans ((hker (U i)).ge (s i).2))
  refine ⟨⟨r, hmem⟩, fun i => Subtype.ext (hr i), ?_⟩
  intro a ha
  exact Subtype.ext (huniq a.1 (fun i => congrArg Subtype.val (ha i)))

open private isIso_sectionMap_iff isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private theorem regular_restriction {Z : Scheme.{u}} {U V : Z.affineOpens}
    (h : V.1 ≤ U.1) {a : Γ(Z, U.1)} (ha : a ∈ nonZeroDivisors Γ(Z, U.1)) :
    restrictRing h a ∈ nonZeroDivisors Γ(Z, V.1) := by
  let : Algebra Γ(Z, U.1) Γ(Z, V.1) := (Z.presheaf.map (homOfLE h).op).hom.toAlgebra
  have hf : (Z.presheaf.map (homOfLE h).op).hom.Flat := by
    simpa [Scheme.Hom.appLE] using
      (Scheme.Hom.flat_appLE (𝟙 Z) U.2 V.2 (show V.1 ≤ (𝟙 Z) ⁻¹ᵁ U.1 by simpa using h))
  let : Module.Flat Γ(Z, U.1) Γ(Z, V.1) := hf
  apply mem_nonZeroDivisors_iff_left.mpr
  have hr := (isRegular_iff_mem_nonZeroDivisors.mpr ha).left
  have hr' : IsSMulRegular Γ(Z, U.1) a := hr
  have hv := hr'.of_flat (S := Γ(Z, V.1))
  intro b hb
  apply hv
  change restrictRing h a * b = restrictRing h a * 0
  rwa [mul_zero]

private theorem generator_restriction {Z : Scheme.{u}} {J : Z.IdealSheafData}
    {U V : Z.affineOpens} (h : V.1 ≤ U.1) {a : Γ(Z, U.1)}
    (ha : J.ideal U = Ideal.span {a}) :
    J.ideal V = Ideal.span {restrictRing h a} := by
  rw [← J.map_ideal (show V ≤ U from h), ha, Ideal.map_span, Set.image_singleton]
  rfl

private theorem affine_generator_regular {Z : Scheme.{u}} {J : Z.IdealSheafData}
    (hJ : IsEffectiveCartier J) (U : Z.affineOpens) (a : Γ(Z, U.1))
    (ha : J.ideal U = Ideal.span {a}) : a ∈ nonZeroDivisors Γ(Z, U.1) := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro r hr
  apply Z.IsSheaf.section_ext
  intro x hx
  obtain ⟨V, hxV, b, hb, hV⟩ := hJ x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ U.1 ⊓ V.1 from ⟨hx, hxV⟩)
      (U.1 ⊓ V.1).2
  let W' : Z.affineOpens := ⟨W, hW⟩
  have h₁ : W'.1 ≤ U.1 := hWU.trans inf_le_left
  have h₂ : W'.1 ≤ V.1 := hWU.trans inf_le_right
  have heq := (generator_restriction (V := W') h₁ ha).symm.trans
    (generator_restriction (V := W') h₂ hV)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
    (heq.ge (Ideal.mem_span_singleton_self (restrictRing h₂ b)))
  have hz : restrictRing h₁ r * restrictRing h₁ a = 0 := by
    simpa only [restrictRing, map_mul, map_zero] using
      congrArg (restrictRing h₁) hr
  have hz' : restrictRing h₁ r * restrictRing h₂ b = 0 := by
    rw [← hc, mul_left_comm, hz, mul_zero]
  have h0 := (mem_nonZeroDivisors_iff_right.mp (regular_restriction (V := W') h₂ hb)) _ hz'
  exact ⟨W, h₁, hxW, h0.trans (map_zero _).symm⟩

private theorem ideal_generator_frame {Z : Scheme.{u}} {J : Z.IdealSheafData}
    (hJ : IsEffectiveCartier J) (h : IdealSheafCondition J) (U : Z.affineOpens)
    (a : Γ(idealModule J h, U.1))
    (ha : J.ideal U = Ideal.span ({a.1} : Set Γ(Z, U.1))) :
    IsIso (sectionMap a) := by
  apply (isIso_sectionMap_iff a).mpr
  intro W hW
  change Function.Bijective (fun r : Γ(Z, W) => r • restrictModule hW a)
  let ι := {V : Z.affineOpens // V.1 ≤ W}
  let O (i : ι) := i.1.1
  let l (i : ι) : O i ≤ W := i.2
  have hc : W ≤ ⨆ i, O i := by
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVW⟩, hxV⟩
  let d : Γ(Z, W) := (restrictModule hW a).1
  have hd (i : ι) : restrictRing (l i) d = restrictRing ((l i).trans hW) a.1 :=
    restrictRing_comp _ _ _
  have hreg {V : Z.affineOpens} (hV : V.1 ≤ W) :
      restrictRing hV d ∈ nonZeroDivisors Γ(Z, V.1) := by
    change restrictRing hV (restrictRing hW a.1) ∈ _
    rw [restrictRing_comp]
    exact regular_restriction (V := V) (hV.trans hW) (affine_generator_regular hJ U a.1 ha)
  have inj {V : Z.Opens} (hV : V ≤ W) :
      Function.Injective (fun r : Γ(Z, V) => r * restrictRing hV d) := by
    intro p q hpq
    apply Z.IsSheaf.section_ext
    intro x hx
    obtain ⟨_, ⟨T, hT, rfl⟩, hxT, hTV⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
    have hpq' := congrArg (restrictRing hTV) hpq
    change restrictRing hTV (p * restrictRing hV d) = _ at hpq'
    rw [restrictRing_mul, restrictRing_mul, restrictRing_comp] at hpq'
    have eq := (isRegular_iff_mem_nonZeroDivisors.mpr
      (hreg (V := ⟨T, hT⟩) (hTV.trans hV))).right hpq'
    exact ⟨T, hTV, hxT, eq⟩
  constructor
  · intro r t e
    apply inj (le_refl W)
    have eq : restrictRing (le_refl W) d = d := by simp [restrictRing]
    rw [eq]
    exact congrArg Subtype.val e
  · intro p
    have hp (i : ι) : ∃ r : Γ(Z, O i), r * restrictRing (l i) d = restrictRing (l i) p.1 := by
      have hm := (restrictModule (l i) p).2
      change restrictRing (l i) p.1 ∈ idealSections J (O i) at hm
      rw [ClosedSubschemes.ideal_sections_on_affine J i.1, generator_restriction ((l i).trans hW) ha,
        ← hd] at hm
      exact Ideal.mem_span_singleton'.mp hm
    choose r hr using hp
    obtain ⟨q, hq, -⟩ := Z.sheaf.existsUnique_gluing' O W (fun i => homOfLE (l i)) hc r (by
      intro i j
      let T := O i ⊓ O j
      have a₁ : T ≤ O i := inf_le_left
      have a₂ : T ≤ O j := inf_le_right
      change restrictRing a₁ (r i) = restrictRing a₂ (r j)
      apply inj (a₁.trans (l i))
      have e₁ := congrArg (restrictRing a₁) (hr i)
      have e₂ := congrArg (restrictRing a₂) (hr j)
      change restrictRing a₁ (r i * restrictRing (l i) d) = _ at e₁
      change restrictRing a₂ (r j * restrictRing (l j) d) = _ at e₂
      rw [restrictRing_mul, restrictRing_comp, restrictRing_comp] at e₁ e₂
      exact e₁.trans e₂.symm)
    let q' : Γ(Z, W) := q
    refine ⟨q', Subtype.ext ?_⟩
    change q' * d = p.1
    apply Z.sheaf.eq_of_locally_eq' O W (fun i => homOfLE (l i)) hc
    intro i
    change restrictRing (l i) (q' * d) = _
    rw [restrictRing_mul]
    exact (congrArg (· * restrictRing (l i) d) (hq i)).trans (hr i)

open private projectiveSpace_eq chart_affineRatio fractionSection gluing_chart_range
  appLE_of_hom_eq restricted_appTop from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace

private def transportCharts {S : Scheme.{u}} {n : ℕ}
    (C : StandardCharts S n) (H : Gluing (Classical.choice C.pieces).algebra (projectiveSpace S n))
    (e : projectiveSpace S n ≅ projectiveSpace S n)
    (he : ∀ U, H.ι.app U ≫ e.hom.left = C.gluing.ι.app U) : StandardCharts S n := by
  let P := projectiveSpace S n
  let f := e.hom.left
  letI : IsIso f := Functor.map_isIso (Over.forget S) e.hom
  let W (i : Fin (n + 1)) := f ⁻¹ᵁ C.opens i
  let d (i : Fin (n + 1)) := asIso (f ∣_ C.opens i)
  let c (i j : Fin (n + 1)) := f.app (C.opens i) (C.coord i j)
  have hw (U : S.affineOpens) (i : Fin (n + 1)) :
      H.ι.app U ⁻¹ᵁ W i = C.gluing.ι.app U ⁻¹ᵁ C.opens i := by
    change (H.ι.app U ≫ f) ⁻¹ᵁ C.opens i = _
    rw [he]
  have natural {U V : P.left.Opens} (h : V ≤ U) (a : Γ(P.left, U)) :
      restrictRing (f.preimage_mono h) (f.app U a) = f.app V (restrictRing h a) :=
    (f.c.naturality_apply (homOfLE h).op a).symm
  refine {
    pieces := C.pieces
    gluing := H
    opens := W
    cover := f.iSup_preimage_eq_top C.cover
    affineIso := fun i => d i ≪≫ C.affineIso i
    over := ?_
    coord := c
    self := fun i => by simp [c, C.self i]
    affineCoordinates := ?_
    localOpen := fun U i => (hw U i).trans (C.localOpen U i)
    localCoord := ?_
    overlapUnit := ?_
    overlap := ?_
  }
  · intro i
    change ((f ∣_ C.opens i) ≫ (C.affineIso i).hom) ≫ _ = _
    rw [Category.assoc, C.over, morphismRestrict_ι_assoc]
    rw [show f ≫ P.hom = P.hom from Over.w e.hom]
  · intro i
    obtain ⟨g, hg, hk⟩ := C.affineCoordinates i
    refine ⟨g, hg, fun j => ?_⟩
    change (W i).topIso.hom (((f ∣_ C.opens i) ≫ (C.affineIso i).hom ≫ g.hom).appTop _) = c i j
    rw [Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply, Category.assoc, restricted_appTop, CommRingCat.comp_apply]
    exact congrArg (f.app (C.opens i)) (hk j)
  · intro U i j
    obtain ⟨h, hj⟩ := C.localCoord U i j
    have hh : localChartInclusion H U i ≫ f = localChartInclusion C.gluing U i := by
      simp only [localChartInclusion, Category.assoc]
      exact congrArg (_ ≫ ·) (he U)
    have h' : ⊤ ≤ localChartInclusion H U i ⁻¹ᵁ W i := by
      change ⊤ ≤ (localChartInclusion H U i ≫ f) ⁻¹ᵁ C.opens i
      rwa [hh]
    refine ⟨h', ?_⟩
    change (localChartInclusion H U i).appLE _ _ h' (f.app _ (C.coord i j)) = _
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appLE,
      appLE_of_hom_eq hh h' h]
    exact hj
  · intro i j
    change IsUnit (restrictRing (f.preimage_mono inf_le_left) (f.app _ (C.coord i j)))
    rw [natural inf_le_left]
    exact (C.overlapUnit i j).map (f.app (C.opens i ⊓ C.opens j)).hom
  · intro i j l
    change restrictRing (f.preimage_mono inf_le_right) (f.app _ (C.coord j l)) *
      restrictRing (f.preimage_mono inf_le_left) (f.app _ (C.coord i j)) =
        restrictRing (f.preimage_mono inf_le_left) (f.app _ (C.coord i l))
    rw [natural inf_le_right, natural inf_le_left, natural inf_le_left, ← map_mul]
    exact congrArg (f.app (C.opens i ⊓ C.opens j)) (C.overlap i j l)

private theorem cast_gluing_ι {S : Scheme.{u}} {B : Specs.SchemeFoundations.RelativeProj.QCGradedAlgebra S}
    {P Q : Over S} (eq : P = Q) (G : Gluing B Q) (U : S.affineOpens) :
    (eq.symm ▸ G : Gluing B P).ι.app U ≫ eqToHom (congrArg Over.left eq) = G.ι.app U := by
  subst Q
  simp

private theorem standardOpen_preimage {S : Scheme.{u}} {B : Specs.SchemeFoundations.RelativeProj.QCGradedAlgebra S}
    (G : Gluing B (relativeProj S B)) (U : S.affineOpens) (a : LocalDegreeOne B U) :
    G.ι.app U ⁻¹ᵁ standardOpen G U a = Proj.basicOpen (B.grading U.1) (a : B.ring U.1) :=
  (G.ι.app U).preimage_image_eq _

private theorem polynomial_generated {S : Scheme.{u}} {n : ℕ} (D : PolynomialPieces S n) :
    GeneratedInDegreeOne D.algebra := by
  intro U
  let B := D.algebra
  let A := Algebra.adjoin (B.grading U.1 0) (Set.range (fun z : B.grading U.1 1 => (z : B.ring U.1)))
  apply top_unique
  intro p hp
  clear hp
  change p ∈ A
  change MvPolynomial (Fin (n + 1)) Γ(S, U.1) at p
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact A.algebraMap_mem ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ _⟩
  | add p q hp hq => exact A.add_mem hp hq
  | mul_X p j hp =>
    exact A.mul_mem hp (Algebra.subset_adjoin ⟨⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X _ _⟩, rfl⟩)

theorem compatibleProjectiveLineCharts : CompatibleProjectiveLineCharts.{u} := by
  intro k _
  let S := base k
  let P := projectiveSpace S 1
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts S 1
  let D := Classical.choice C.pieces
  let B := D.algebra
  let Q := relativeProj S B
  have ep : P = Q := projectiveSpace_eq C.pieces
  obtain ⟨_, G, hG, _⟩ := ProjTwistingLine.construction S B (polynomial_generated D)
  obtain ⟨e, he, _⟩ := RelativeProj.uniqueGluing S B P G C.gluing
  let H : Gluing B P := ep.symm ▸ G
  let a : P ≅ P := eqToIso ep ≪≫ e
  have ha (U : S.affineOpens) : H.ι.app U ≫ a.hom.left = C.gluing.ι.app U := by
    change H.ι.app U ≫ ((eqToHom ep).left ≫ e.hom.left) = _
    rw [← Category.assoc, Over.eqToHom_left,
      cast_gluing_ι ep G U, he U]
  let K := transportCharts C H a ha
  let U := topAffine k
  let f : P.left ⟶ Q.left := eqToHom (congrArg Over.left ep)
  have hf : H.ι.app U ≫ f = G.ι.app U := cast_gluing_ι ep G U
  let m : B.chart U ⟶ P.left := H.ι.app U
  let m' : B.chart U ⟶ Q.left := G.ι.app U
  let hmOpen : IsOpenImmersion m := MorphismProperty.of_isPullback (H.isPullback U) inferInstance
  have hs : Function.Surjective m := by
    apply Set.range_eq_univ.mp
    change Set.range (H.ι.app U) = _
    rw [gluing_chart_range]
    simp [U, topAffine]
  have hV (i : Fin 2) : K.opens i = f ⁻¹ᵁ standardOpen G U (coordinate K i) := by
    apply Opens.ext
    apply hs.preimage_injective
    change (m ⁻¹ᵁ K.opens i : Set (B.chart U)) =
      ((m ≫ f) ⁻¹ᵁ standardOpen G U (coordinate K i) : Set (B.chart U))
    have hm : m ≫ f = m' := hf
    rw [hm]
    exact congrArg (fun O : (B.chart U).Opens => (O : Set (B.chart U)))
      ((K.localOpen U i).trans (standardOpen_preimage G U (coordinate K i)).symm)
  refine ⟨⟨K, congrArg Over.left ep, G, hG, hV, ?_⟩⟩
  intro i j
  let V : (B.chart U).Opens := Proj.basicOpen (B.grading U.1) (MvPolynomial.X i)
  have hOpen : m ⁻¹ᵁ K.opens i = V := K.localOpen U i
  have hO : V ≤ m ⁻¹ᵁ K.opens i := hOpen.ge
  have htop : @Scheme.Hom.opensRange (B.chart U) P.left m hmOpen = (⊤ : P.left.Opens) :=
    Opens.ext (Set.range_eq_univ.mpr hs)
  have hIso : IsIso (m.appLE (K.opens i) V hO) := by
    let : IsIso (m.app (K.opens i)) :=
      @Scheme.Hom.isIso_app (B.chart U) P.left m hmOpen (K.opens i) (htop.symm ▸ le_top)
    unfold Scheme.Hom.appLE
    rw [show homOfLE hO = eqToHom hOpen.symm from Subsingleton.elim _ _]
    infer_instance
  apply (ConcreteCategory.bijective_of_isIso ((m).appLE (K.opens i) V hO)).injective
  let O := standardOpen G U (coordinate K i)
  let r := chartRatio G U (coordinate K i) (coordinate K j)
  change m.appLE (K.opens i) V hO (f.appLE O (K.opens i) (hV i).le r) = _
  have hCoord : m.appLE (K.opens i) V hO (K.coord i j) =
      fractionSection (G := B.grading U.1) (MvPolynomial.isHomogeneous_X _ i)
        (MvPolynomial.isHomogeneous_X _ j) := chart_affineRatio K U i j hO
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
    appLE_of_hom_eq hf _ ((standardOpen_preimage G U (coordinate K i)).ge)]
  refine Eq.trans ?_ hCoord.symm
  change (G.ι.app U).appLE ((G.ι.app U) ''ᵁ V) V _ (((G.ι.app U).appIso V).inv _) = _
  rw [← Scheme.Hom.appIso_hom', CommRingCat.hom_inv_apply]
  rfl

section FrameGluing

variable {Y : Scheme.{u}} {M N : Y.Modules} {V : Bool → Y.Opens}
  (s : ∀ b, Γ(M, V b)) (t : ∀ b, Γ(N, V b))
  (hs : ∀ b, IsIso (sectionMap (s b))) (ht : ∀ b, IsIso (sectionMap (t b)))

private def frameEquiv {M : Y.Modules} {U W : Y.Opens} (s : Γ(M, U))
    (hs : IsIso (sectionMap s)) (h : W ≤ U) : Γ(Y, W) ≃ₗ[Γ(Y, W)] Γ(M, W) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (restrictModule h s))
    ((isIso_sectionMap_iff s).mp hs W h)

private def localFrameMap (b : Bool) {W : Y.Opens} (h : W ≤ V b) :
    Γ(M, W) ≃ₗ[Γ(Y, W)] Γ(N, W) :=
  (frameEquiv (s b) (hs b) h).symm.trans (frameEquiv (t b) (ht b) h)

private theorem localFrameMap_apply (b : Bool) {W : Y.Opens} (h : W ≤ V b) (r : Γ(Y, W)) :
    localFrameMap s t hs ht b h (r • restrictModule h (s b)) =
      r • restrictModule h (t b) :=
  by
    change frameEquiv (t b) (ht b) h
      ((frameEquiv (s b) (hs b) h).symm (frameEquiv (s b) (hs b) h r)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl

private theorem localFrameMap_restrict (b : Bool) {W W' : Y.Opens} (h : W ≤ V b)
    (h' : W' ≤ W) (p : Γ(M, W)) :
    restrictModule h' (localFrameMap s t hs ht b h p) =
      localFrameMap s t hs ht b (h'.trans h) (restrictModule h' p) := by
  obtain ⟨r, eq⟩ := (isIso_sectionMap_iff (s b)).mp (hs b) W h |>.surjective p
  change r • restrictModule h (s b) = p at eq
  subst p
  rw [localFrameMap_apply, restrictModule_smul, restrictModule_smul, restrictModule_comp,
    restrictModule_comp, localFrameMap_apply]

variable {c : Γ(Y, V false ⊓ V true)}
  (es : restrictModule (V := V false ⊓ V true) inf_le_right (s true) =
    c • restrictModule (V := V false ⊓ V true) inf_le_left (s false))
  (et : restrictModule (V := V false ⊓ V true) inf_le_right (t true) =
    c • restrictModule (V := V false ⊓ V true) inf_le_left (t false))

include es et in
private theorem localFrameMap_overlap {W : Y.Opens} (h₀ : W ≤ V false) (h₁ : W ≤ V true)
    (p : Γ(M, W)) :
    localFrameMap s t hs ht false h₀ p = localFrameMap s t hs ht true h₁ p := by
  have h := le_inf h₀ h₁
  have e₀ := congrArg (restrictModule h) es
  have e₁ := congrArg (restrictModule h) et
  rw [restrictModule_smul, restrictModule_comp, restrictModule_comp] at e₀ e₁
  obtain ⟨r, eq⟩ := (isIso_sectionMap_iff (s true)).mp (hs true) W h₁ |>.surjective p
  change r • restrictModule h₁ (s true) = p at eq
  subst p
  rw [localFrameMap_apply, e₀, ← mul_smul, localFrameMap_apply, mul_smul, ← e₁]

variable (cover : (⨆ b, V b) = ⊤)

include cover in
private theorem frame_cover (W : Y.Opens) : W ≤ ⨆ b, W ⊓ V b := by
  rw [← inf_iSup_eq, cover, inf_top_eq]

include es et cover in
private theorem glued_frame_exists (W : Y.Opens) (p : Γ(M, W)) :
    ∃! q : Γ(N, W), ∀ b, restrictModule (V := W ⊓ V b) inf_le_left q =
      localFrameMap s t hs ht b inf_le_right
        (restrictModule (V := W ⊓ V b) inf_le_left p) := by
  let F : TopCat.Sheaf Ab (Y : TopCat.{u}) := ⟨N.presheaf, N.isSheaf⟩
  let O (b : Bool) := W ⊓ V b
  refine F.existsUnique_gluing' O W (fun _ => homOfLE inf_le_left) (frame_cover cover W) _ ?_
  intro a b
  let T := O a ⊓ O b
  let l : T ≤ O a := inf_le_left
  let r : T ≤ O b := inf_le_right
  change restrictModule l (localFrameMap s t hs ht a inf_le_right (restrictModule inf_le_left p)) =
    restrictModule r (localFrameMap s t hs ht b inf_le_right (restrictModule inf_le_left p))
  rw [localFrameMap_restrict, localFrameMap_restrict, restrictModule_comp, restrictModule_comp]
  cases a <;> cases b
  · rfl
  · exact localFrameMap_overlap s t hs ht es et _ _ _
  · exact (localFrameMap_overlap s t hs ht es et _ _ _).symm
  · rfl

private def gluedFrame (W : Y.Opens) (p : Γ(M, W)) : Γ(N, W) :=
  Classical.choose (glued_frame_exists s t hs ht es et cover W p).exists

private theorem gluedFrame_spec {W W' : Y.Opens} (w : W' ≤ W) (b : Bool)
    (h : W' ≤ V b) (p : Γ(M, W)) :
    restrictModule w (gluedFrame s t hs ht es et cover W p) =
      localFrameMap s t hs ht b h (restrictModule w p) := by
  have e : restrictModule (V := W ⊓ V b) inf_le_left
      (gluedFrame s t hs ht es et cover W p) =
      localFrameMap s t hs ht b inf_le_right
        (restrictModule (V := W ⊓ V b) inf_le_left p) :=
    Classical.choose_spec (glued_frame_exists s t hs ht es et cover W p).exists b
  have e' := congrArg (restrictModule (le_inf w h)) e
  simpa only [restrictModule_comp, localFrameMap_restrict] using e'

include cover in
private theorem gluedFrame_ext {W : Y.Opens} {p q : Γ(N, W)}
    (h : ∀ b, restrictModule (V := W ⊓ V b) inf_le_left p =
      restrictModule inf_le_left q) : p = q :=
  (show TopCat.Sheaf Ab (Y : TopCat.{u}) from ⟨N.presheaf, N.isSheaf⟩).eq_of_locally_eq'
    (fun b => W ⊓ V b) W (fun _ => homOfLE inf_le_left) (frame_cover cover W) p q h

private def gluedFrameHom : M ⟶ N where
  val := {
    app W := ModuleCat.ofHom {
      toFun := gluedFrame s t hs ht es et cover W.unop
      map_add' := by
        intro p q
        change gluedFrame s t hs ht es et cover W.unop (p + q) = _
        apply gluedFrame_ext cover
        intro b
        rw [restrictModule_add, gluedFrame_spec _ _ _ _ _ _ _ _ b inf_le_right,
          gluedFrame_spec _ _ _ _ _ _ _ _ b inf_le_right,
          gluedFrame_spec _ _ _ _ _ _ _ _ b inf_le_right, restrictModule_add, map_add]
      map_smul' := by
        intro r p
        let r' : Γ(Y, W.unop) := r
        change gluedFrame s t hs ht es et cover W.unop (r' • p) =
          r' • gluedFrame s t hs ht es et cover W.unop p
        apply gluedFrame_ext cover
        intro b
        rw [restrictModule_smul, gluedFrame_spec _ _ _ _ _ _ _ _ b inf_le_right,
          gluedFrame_spec _ _ _ _ _ _ _ _ b inf_le_right, restrictModule_smul, map_smul] }
    naturality := by
      intro W W' a
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      change gluedFrame s t hs ht es et cover W'.unop (restrictModule a.unop.le p) =
        restrictModule a.unop.le (gluedFrame s t hs ht es et cover W.unop p)
      apply gluedFrame_ext cover
      intro b
      rw [gluedFrame_spec _ _ _ _ _ _ _ _ b inf_le_right,
        restrictModule_comp, restrictModule_comp,
        gluedFrame_spec _ _ _ _ _ _ _ _ b inf_le_right] }

private theorem gluedFrameHom_app {W : Y.Opens} (b : Bool) (h : W ≤ V b) (p : Γ(M, W)) :
    (gluedFrameHom s t hs ht es et cover).app W p = localFrameMap s t hs ht b h p := by
  change gluedFrame s t hs ht es et cover W p = _
  simpa [restrictModule] using gluedFrame_spec s t hs ht es et cover (le_refl W) b h p

include hs ht es et cover in
private theorem isoOfMatchingFrames :
    ∃ φ : M ≅ N, ∀ b, φ.hom.app (V b) (s b) = t b := by
  let φ := gluedFrameHom s t hs ht es et cover
  have hφ : IsIso φ := by
    apply isIso_of_locally_app
    intro y
    have hy : y ∈ ⨆ b, V b := cover.symm ▸ (show y ∈ (⊤ : Y.Opens) from trivial)
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hy
    refine ⟨V b, hb, fun W h => (ConcreteCategory.isIso_iff_bijective (φ.app W)).mpr ?_⟩
    change Function.Bijective (fun p : Γ(M, W) => φ.app W p)
    rw [show (fun p : Γ(M, W) => φ.app W p) = localFrameMap s t hs ht b h from
      funext (gluedFrameHom_app s t hs ht es et cover b h)]
    exact (localFrameMap s t hs ht b h).bijective
  refine ⟨asIso φ, fun b => ?_⟩
  change φ.app _ _ = _
  rw [gluedFrameHom_app s t hs ht es et cover b le_rfl]
  simpa [restrictModule] using localFrameMap_apply s t hs ht b (le_refl (V b)) 1

end FrameGluing

private theorem pullbackSection_smul {Y Z : Scheme.{u}} (f : Y ⟶ Z) {M : Z.Modules}
    {W : Z.Opens} (a : Γ(Z, W)) (s : Γ(M, W)) :
    LineBundles.pullbackSection f (a • s) = f.app W a • LineBundles.pullbackSection f s := by
  exact ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app_smul a s

private theorem pulled_frame_transition {Y Z : Scheme.{u}} (f : Y ⟶ Z) {M : Z.Modules}
    {U V : Z.Opens} (s : Γ(M, U)) (t : Γ(M, V)) (a : Γ(Z, U ⊓ V))
    (eq : restrictModule (V := U ⊓ V) inf_le_right t = a • restrictModule inf_le_left s)
    {D E : Y.Opens} (hD : D ≤ f ⁻¹ᵁ U) (hE : E ≤ f ⁻¹ᵁ V) :
    restrictModule (V := D ⊓ E) inf_le_right (restrictModule hE (LineBundles.pullbackSection f t)) =
      f.appLE (U ⊓ V) (D ⊓ E) (le_inf (inf_le_left.trans hD) (inf_le_right.trans hE)) a •
        restrictModule (V := D ⊓ E) inf_le_left (restrictModule hD (LineBundles.pullbackSection f s)) := by
  let h : D ⊓ E ≤ f ⁻¹ᵁ (U ⊓ V) := le_inf (inf_le_left.trans hD) (inf_le_right.trans hE)
  have e := congrArg (fun p => restrictModule h (LineBundles.pullbackSection f p)) eq
  rw [pullbackSection_smul, restrictModule_smul, pullbackSection_restrict,
    pullbackSection_restrict, restrictModule_comp, restrictModule_comp] at e
  rw [restrictModule_comp, restrictModule_comp]
  exact e

private theorem pullSection_id {Y Z : Scheme.{u}} (f : Y ⟶ Z) {M : Z.Modules}
    {W : Z.Opens} (s : Γ(M, W)) :
    pullSection (𝟙 ((Scheme.Modules.pullback f).obj M)) s = LineBundles.pullbackSection f s := by
  unfold pullSection
  rw [homEquiv_app]
  rfl

theorem conormalFrameComparison : ConormalFrameComparison.{u} := by
  intro k _ C Z J hJ e U h s hs i hU t ht ht'
  let A := topAffine k
  let a (b : Bool) := coordinate C.charts (lineIndex b)
  let V (b : Bool) := C.openFor b
  let E (b : Bool) := i ⁻¹ᵁ V b
  let j := J.subschemeι
  obtain ⟨_, G, hG, ⟨F⟩⟩ := ProjTwistingLine.construction (base k) C.B
    (polynomial_generated (Classical.choice C.charts.pieces))
  have eqG : G = C.gluing := Option.some.inj (hG.symm.trans C.chosen)
  subst G
  let M := twisting (base k) C.B
  let q (b : Bool) : Γ(M, V b) :=
    restrictModule (standardOpen_le C.gluing A (a b)) (F.sections A (a b))
  let r (b : Bool) := LineBundles.pullbackSection i (q b)
  let p (b : Bool) := restrictModule (hU b).le (LineBundles.pullbackSection j (s b))
  have hr (b : Bool) : IsIso (sectionMap (r b)) := by
    apply (isIso_sectionMap_iff (r b)).mpr
    intro W hW
    exact pullback_frame_bijective i (q b) (F.isFrame A (a b)) hW
  have hp (b : Bool) : IsIso (sectionMap (p b)) := by
    apply (isIso_sectionMap_iff (p b)).mpr
    intro W hW
    change Function.Bijective (fun z : Γ(J.subscheme, W) => z • restrictModule hW (p b))
    simp only [p, restrictModule_comp]
    exact pullback_frame_bijective j (s b) (ideal_generator_frame hJ h (U b) (s b) (hs b))
      (hW.trans (hU b).le)
  have coverV : (⨆ b, V b) = ⊤ := by
    suffices hV : (⨆ b, C.charts.opens (lineIndex b)) = ⊤ by
      have hV' : (⨆ b, (eqToHom C.eqProj) ⁻¹ᵁ V b) = ⊤ := by
        simpa only [C.sameOpen] using hV
      apply top_unique
      intro x _
      obtain ⟨y, rfl⟩ := (eqToHom C.eqProj : (projectiveSpace (base k) 1).left ⟶
        X C.B).homeomorph.surjective x
      have hy : y ∈ ⨆ b, (eqToHom C.eqProj) ⁻¹ᵁ V b := hV'.symm ▸ (show y ∈ ⊤ from trivial)
      obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hy
      exact Opens.mem_iSup.mpr ⟨b, hb⟩
    rw [← C.charts.cover]
    apply le_antisymm
    · exact iSup_le fun b => le_iSup C.charts.opens (lineIndex b)
    · apply iSup_le
      intro a
      fin_cases a
      · exact le_iSup (fun b => C.charts.opens (lineIndex b)) false
      · exact le_iSup (fun b => C.charts.opens (lineIndex b)) true
  have cover : (⨆ b, E b) = ⊤ := i.iSup_preimage_eq_top coverV
  let hV : E false ⊓ E true ≤ i ⁻¹ᵁ V false := inf_le_left
  let c : Γ(J.subscheme, E false ⊓ E true) := i.appLE (V false) _ hV C.ratio
  have eqTwist : restrictModule (V := V false ⊓ V true) inf_le_right (q true) =
      restrictRing (V := V false ⊓ V true) inf_le_left C.ratio •
        restrictModule (V := V false ⊓ V true) inf_le_left (q false) := by
    have he := congrArg (restrictModule (V := V false ⊓ V true) inf_le_left) (F.value A (a false) (a true))
    rw [restrictModule_smul, restrictModule_comp, restrictModule_comp] at he
    simpa only [q, restrictModule_comp] using he
  have er : restrictModule (V := E false ⊓ E true) inf_le_right (r true) =
      c • restrictModule (V := E false ⊓ E true) inf_le_left (r false) := by
    have he := pulled_frame_transition i (q false) (q true) _ eqTwist
      (le_refl (E false)) (le_refl (E true))
    have hc : i.appLE (V false ⊓ V true) (E false ⊓ E true) (le_refl _)
        (restrictRing (V := V false ⊓ V true) inf_le_left C.ratio) = c := by
      rw [restrictRing, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    simpa only [hc, restrictModule_comp] using he
  have ep : restrictModule (V := E false ⊓ E true) inf_le_right (p true) =
      c • restrictModule (V := E false ⊓ E true) inf_le_left (p false) := by
    have he := pulled_frame_transition j (s false) (s true) t ht (hU false).le (hU true).le
    let hl : E false ⊓ E true ≤ j ⁻¹ᵁ ((U false).1 ⊓ (U true).1) :=
      le_inf (inf_le_left.trans (hU false).le) (inf_le_right.trans (hU true).le)
    have hc : j.appLE ((U false).1 ⊓ (U true).1) (E false ⊓ E true) hl t = c := by
      unfold Scheme.Hom.appLE
      rw [CommRingCat.comp_apply, ht', ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    change restrictModule (V := E false ⊓ E true) inf_le_right (p true) =
      j.appLE ((U false).1 ⊓ (U true).1) (E false ⊓ E true) hl t •
        restrictModule (V := E false ⊓ E true) inf_le_left (p false) at he
    exact he.trans (congrArg (· • restrictModule (V := E false ⊓ E true) inf_le_left (p false)) hc)
  obtain ⟨φ, hφ⟩ := isoOfMatchingFrames r p hr hp er ep cover
  refine ⟨F, φ, fun b => ?_⟩
  have hb : restrictModule (hU b).le (pullSection
      (𝟙 ((Scheme.Modules.pullback j).obj (idealModule J h))) (s b)) = p b :=
    congrArg (restrictModule (hU b).le) (pullSection_id j (s b))
  refine ⟨hb.symm ▸ hp b, ?_⟩
  exact (homEquiv_app i φ.hom (V b) (q b)).trans ((hφ b).trans hb.symm)

end

end SchemeFoundations.ExceptionalPointConormal
