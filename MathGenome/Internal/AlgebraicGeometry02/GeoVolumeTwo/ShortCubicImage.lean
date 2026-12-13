import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ShortCubicImage
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

open AlgebraicGeometry CategoryTheory GeoVolumeTwo.Elliptic MvPolynomial
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts CoordinateIndices)
open scoped CategoryTheory.Obj
universe u
noncomputable section
namespace GeoVolumeTwo.ShortCubicImage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {B : Scheme.{u}} (C : StandardCharts B 2)
    {a b : Γ(B, ⊤)} {W : Over B} (q : W ⟶ projectiveSpace B 2)

abbrev plane (B : Scheme.{u}) := projectiveSpace B 2

lemma scalar_comp (j : Fin 3) :
    (plane B).hom.appLE ⊤ (C.opens j) (by simp) ≫ q.left.app (C.opens j) =
      W.hom.appLE ⊤ _ (by simp) := by
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Over.w]

abbrev baseMap (j : Fin 3) := ((plane B).hom.appLE ⊤ (C.opens j) (by simp)).hom
abbrev vars (z : Bool) : ULift.{u} Bool → Γ((plane B).left,C.opens (index z)) :=
  fun k => if k.down then C.coord (index z) 0 else C.coord (index z) (index (!z))

lemma eval_app (z : Bool) (P : MvPolynomial (ULift.{u} Bool) Γ(B, ⊤)) :
    (q.left.app (C.opens (index z))).hom
      (eval₂Hom (baseMap C (index z)) (vars C z) P) =
      eval₂Hom (scalar C q z) (pair C q z) P := by
  rw [map_eval₂Hom]
  have h := congrArg CommRingCat.Hom.hom (scalar_comp C q (index z))
  rw [CommRingCat.hom_comp] at h
  unfold baseMap
  rw [h]
  congr 2
  funext k
  rcases k with ⟨_ | _⟩ <;> rfl

variable [IsAffine B]

lemma affine (j : Fin 3) : IsAffineOpen (C.opens j) := by
  obtain ⟨e,_,_⟩ := C.affineCoordinates j
  exact IsAffine.of_isIso ((C.affineIso j ≪≫ e ≪≫ AffineSpace.isoOfIsAffine _ B).hom)

omit [IsAffine B] in
lemma top_scalar {X : Scheme.{u}} (f : X ⟶ B) (V : X.Opens) :
    f.appLE ⊤ V (by simp) ≫ V.topIso.inv = (V.ι ≫ f).appTop := by
  have eq : V.ι.appLE V ⊤ V.ι_preimage_self.ge = V.topIso.inv := by
    rw [Scheme.Opens.ι_appLE]; rfl
  rw [← eq, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

lemma generates (z : Bool) :
    Function.Surjective (eval₂Hom (baseMap C (index z)) (vars C z)) := by
  let j := index z
  obtain ⟨e,he,hc⟩ := C.affineCoordinates j
  let d := C.affineIso j ≪≫ e
  let N := ULift.{u} (CoordinateIndices j)
  let L := d ≪≫ AffineSpace.isoOfIsAffine N B
  let V := C.opens j
  let m := d.hom.appTop ≫ V.topIso.hom
  have hm : (AffineSpace N B ↘ B).appTop ≫ m =
      (plane B).hom.appLE ⊤ V (by simp) := by
    apply (cancel_mono V.topIso.inv).mp
    unfold m
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← Scheme.Hom.comp_appTop, top_scalar]
    simp only [d, Iso.trans_hom, Category.assoc, he, C.over, V, plane, N]
  let k : N → ULift.{u} Bool := fun i => ⟨decide (i.down.val = 0)⟩
  have hk : (fun i : N => m.hom (AffineSpace.coord B i)) = vars C z ∘ k := by
    funext i
    change (C.opens j).topIso.hom (((C.affineIso j).hom ≫ e.hom).appTop
      (AffineSpace.coord B (ULift.up i.down))) = _
    rw [hc]
    rcases i with ⟨⟨l,hl⟩⟩
    change l ≠ index z at hl
    change C.coord (index z) l = if decide (l = 0) then _ else _
    cases z <;> fin_cases l <;> first | rfl | exact (hl rfl).elim
  intro s
  obtain ⟨w,hw⟩ := (ConcreteCategory.isIso_iff_bijective
    (L.hom.appTop ≫ V.topIso.hom)).mp (by infer_instance) |>.2 s
  refine ⟨rename k ((Scheme.ΓSpecIso _).hom w), ?_⟩
  change ((d.hom ≫ (AffineSpace.isoOfIsAffine N B).hom).appTop ≫ V.topIso.hom) w = s at hw
  rw [Scheme.Hom.comp_appTop, AffineSpace.isoOfIsAffine_hom_appTop,
    Category.assoc, Category.assoc, CommRingCat.comp_apply, CommRingCat.comp_apply] at hw
  rw [eval₂Hom_rename, ← hk]
  have hh := congrArg CommRingCat.Hom.hom hm
  rw [CommRingCat.hom_comp] at hh
  change m.hom (eval₂Hom _ (AffineSpace.coord B) ((Scheme.ΓSpecIso _).hom w)) = s at hw
  rw [map_eval₂Hom, hh] at hw
  exact hw

lemma affine_factor {X Y Z : Scheme.{u}} [IsAffine X] [IsAffine Z] (i : X ⟶ Z)
    (p : Y ⟶ Z) (φ : Γ(X,⊤) ⟶ Γ(Y,⊤)) (h : i.appTop ≫ φ = p.appTop) :
    ∃ g : Y ⟶ X, g ≫ i = p := by
  refine ⟨Y.toSpecΓ ≫ Spec.map φ ≫ X.isoSpec.inv, ?_⟩
  rw [Category.assoc, Category.assoc, ← Scheme.isoSpec_inv_naturality,
    ← Spec.map_comp_assoc, h, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
  change (p ≫ Z.isoSpec.hom) ≫ _ = _
  simp

lemma local_factor {X Y Z : Scheme.{u}} (i : X ⟶ Z) [IsClosedImmersion i]
    (p : Y ⟶ Z) (V : Z.Opens) (hv : IsAffineOpen V)
    (h : RingHom.ker (i.app V).hom ≤ RingHom.ker (p.app V).hom) :
    ∃ g : (p ⁻¹ᵁ V).toScheme ⟶ X, g ≫ i = (p ⁻¹ᵁ V).ι ≫ p := by
  let φ := RingHom.liftOfSurjective (i.app V).hom (i.app_surjective V hv) ⟨_,h⟩
  have hh : i.app V ≫ CommRingCat.ofHom φ = p.app V :=
    CommRingCat.hom_ext (RingHom.liftOfSurjective_comp _ _ _)
  have : IsAffine V.toScheme := hv
  have : IsAffine (i ⁻¹ᵁ V).toScheme := hv.preimage i
  obtain ⟨g,hg⟩ := affine_factor (i.resLE V _ le_rfl) (p.resLE V _ le_rfl)
    ((i ⁻¹ᵁ V).topIso.hom ≫ CommRingCat.ofHom φ ≫ (p ⁻¹ᵁ V).topIso.inv) (by
      simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Scheme.Hom.appLE_eq_app,
        Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hh])
  exact ⟨g ≫ (i ⁻¹ᵁ V).ι, by rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι i le_rfl,
    ← Category.assoc, hg, Scheme.Hom.resLE_comp_ι]⟩

omit [IsAffine B] in
lemma cover (h : OnEquation C a b q) (y : W.left) :
    ∃ z : Bool, y ∈ domain C q z := by
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (C.cover.ge (show q.left y ∈ (⊤ : (plane B).left.Opens) by simp))
  fin_cases j
  · let V := q.left ⁻¹ᵁ C.opens 0
    let f := W.hom.appLE ⊤ V (by simp)
    let c := fun k => q.left.app (C.opens 0) (C.coord 0 k)
    have he := h 0
    change equation (f a) (f b) (c 0) (c 1) (c 2) at he
    have hc : c 0 = 1 := by simp [c, C.self]
    rw [hc, equation] at he
    have e : (1 : Γ(W.left,V)) = (c 1 ^ 2 - f a * c 2 - f b * c 2 ^ 2) * c 2 := by
      linear_combination -he
    have le : V ≤ W.left.basicOpen (c 2) := by
      calc
        V = W.left.basicOpen (1 : Γ(W.left,V)) := (W.left.basicOpen_one).symm
        _ ≤ _ := by rw [e, Scheme.basicOpen_mul]; exact inf_le_right
    have hy := le (show y ∈ V from hj)
    unfold c at hy
    rw [← Scheme.preimage_basicOpen,
      SchemeFoundations.RelativeProjectiveSpace.standardCharts_overlapOpen] at hy
    exact ⟨true,hy.2⟩
  · exact ⟨false,hj⟩
  · exact ⟨true,hj⟩

omit [IsAffine B] in
lemma precomp (h : OnEquation C a b q) {D : Over B} (l : D ⟶ W) :
    OnEquation C a b (l ≫ q) := by
  intro j
  have he := h j
  dsimp only [equation] at he ⊢
  have hh := congrArg (l.left.app (q.left ⁻¹ᵁ C.opens j)) he
  have e : W.hom.appLE ⊤ (q.left ⁻¹ᵁ C.opens j) (by simp) ≫
      l.left.app (q.left ⁻¹ᵁ C.opens j) =
      D.hom.appLE ⊤ _ (by simp) := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Over.w]
  simp only [map_mul,map_pow,map_add,← CommRingCat.comp_apply,e,← Scheme.Hom.comp_app] at hh
  exact hh

variable {F : Family B} (i : Over.mk F.π ⟶ projectiveSpace B 2) [IsClosedImmersion i.left]

omit [IsClosedImmersion i.left] in
lemma compare (tr : Transfer C a b i) (h : OnEquation C a b q) (z : Bool) :
    RingHom.ker (i.left.app (C.opens (index z))).hom ≤
      RingHom.ker (q.left.app (C.opens (index z))).hom := by
  intro s hs
  obtain ⟨P,rfl⟩ := generates C z s
  rw [RingHom.mem_ker, eval_app] at hs ⊢
  specialize tr z P hs _ (scalar C q z) (coord C q z 0) (coord C q z (index (!z)))
  apply tr
  cases z
  · have he := h 1
    simp only [C.self, map_one] at he
    exact he
  · have he := h 2
    simp only [C.self, map_one] at he
    exact he

lemma inclusion (tr : Transfer C a b i) (h : OnEquation C a b q) :
    i.left.ker ≤ q.left.ker := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U s hs => ?_
  change q.left.app U.1 s = 0
  apply W.left.IsSheaf.section_ext
  intro y hy
  obtain ⟨z,hz⟩ := cover C q h y
  obtain ⟨g,hg⟩ := local_factor i.left q.left _ (affine C (index z)) (compare C q i tr h z)
  have le : i.left.ker ≤ ((domain C q z).ι ≫ q.left).ker := by
    rw [← hg]
    exact g.le_ker_comp _
  have hv := ((domain C q z).ι ≫ q.left).ideal_ker_le U (le U hs)
  simp only [homOfLE_leOfHom,map_zero,exists_and_left]
  exact ⟨(domain C q z).ι ''ᵁ (domain C q z).ι ⁻¹ᵁ q.left ⁻¹ᵁ U.1,
    ⟨⟨y,hz⟩,hy,rfl⟩,Set.image_preimage_subset (domain C q z).ι (q.left ⁻¹ᵁ U.1),hv⟩

lemma chart (tr : Transfer C a b i) : ChartConclusion C a b i := by
  constructor
  · have : SmoothOfRelativeDimension 1 F.π := F.smooth
    have : Smooth F.π := SmoothOfRelativeDimension.smooth 1 F.π
    exact F.π.smooth_appLE (isAffineOpen_top B) ((affine C (index true)).preimage i.left) (by simp)
  intro T _ h x t he
  let f := eval₂Hom (scalar C i true) (pair C i true)
  let g := eval₂Hom h (fun k : ULift.{u} Bool => if k.down then x else t)
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨s,rfl⟩ := i.left.app_surjective _ (affine C (index true)) y
    obtain ⟨P,rfl⟩ := generates C true s
    exact ⟨P,(eval_app C i true P).symm⟩
  have ker : RingHom.ker f ≤ RingHom.ker g :=
    fun P hp => tr true P hp T h x t he
  let φ := RingHom.liftOfSurjective f surj ⟨g,ker⟩
  have comp : φ.comp f = g := RingHom.liftOfSurjective_comp _ _ _
  have val (k : ULift.{u} Bool) : φ (pair C i true k) = if k.down then x else t := by
    simpa [f,g] using DFunLike.congr_fun comp (X k)
  refine ⟨φ, ?_, val ⟨true⟩, val ⟨false⟩⟩
  ext r
  simpa [f,g] using DFunLike.congr_fun comp (MvPolynomial.C r)

theorem image : Specs.GeoVolumeTwo.ShortCubicImage.imageStatement.{u} := by
  intro B _ F C i _ a b hi tr
  refine ⟨?_, chart C i tr⟩
  intro W q
  constructor
  · intro h
    have H := inclusion C q i tr h
    let g := IsClosedImmersion.lift i.left q.left H
    have hg : g ≫ i.left = q.left := IsClosedImmersion.lift_fac _ _ H
    have hw : g ≫ (Over.mk F.π).hom = W.hom := by
      rw [← Over.w i, ← Category.assoc, hg, Over.w]
    refine ⟨Over.homMk g hw, Over.OverMorphism.ext hg, ?_⟩
    intro l hl
    apply Over.OverMorphism.ext
    apply (cancel_mono i.left).mp
    exact (congrArg Over.Hom.left hl).trans hg.symm
  · rintro ⟨l,rfl,_⟩
    exact precomp C i hi l

end GeoVolumeTwo.ShortCubicImage
