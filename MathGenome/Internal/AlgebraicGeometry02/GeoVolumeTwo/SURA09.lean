import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA09
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.NormModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FormFactors
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ChowLemma
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ResolvingSurfaceMapToProjectiveTarget
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.BlowupOfIdeal (blowup imageIdeal)
open Specs.SchemeFoundations.NormalSchemes
open scoped AlgebraicGeometry Classical
universe u
noncomputable section
namespace GeoVolumeTwo.SURA09
open SchemeFoundations.PrincipalizingRegularSurfaceIdeals
open SchemeFoundations.DivisorSpecs (functionFieldPullback generic_image)
open Specs.SchemeFoundations.ClosedSubschemes (idealStalk)
open Specs.SchemeFoundations.IntegralSchemeNormalization (genericPointMorphism)
open private blowup_isProper from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
open private isIso_stalkMap_of_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private generic_coordinates chartValue chartValue_comp chartValue_appLE baseIdeal
  baseIdeal_stalk_top_of_local_map toStalk toStalk_fromSpecStalk projective_isSeparated
  generic_mem baseIdeal_stalk ratios_of_principal_baseIdeal functionFieldPullback_comp_stalk
  functionFieldPullback_fromSpecStalk local_map_of_ratios glue_generic_extensions
  factors_through_closedImmersion generic_stalk_dominant
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ResolvingSurfaceMapToProjectiveTarget
open private exists_chart_hom chart_hom_ext from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X Y W : Scheme.{u}} {n : ℕ}

lemma fieldIso [IsIntegral W] [IsIntegral X] (f : W ⟶ X) [IsDominant f]
    [IsIso (f.stalkMap (genericPoint W))] :
    IsIso (CommRingCat.ofHom (functionFieldPullback f)) := by
  change IsIso ((X.presheaf.stalkCongr (Inseparable.of_eq (generic_image f).symm)).hom ≫
    f.stalkMap (genericPoint W))
  infer_instance

lemma resolvePoint [IsIntegral X] [IsLocallyNoetherian X] (q : Spec X.functionField ⟶ (projectiveSpace X n).left)
    (hq : q ≫ (projectiveSpace X n).hom = genericPointMorphism X) :
    ∃ I : X.IdealSheafData, let B := blowup X I
    ∃ (_h : IsIntegral B.left) (_d : IsDominant B.hom)
      (h : B.left ⟶ (projectiveSpace X n).left),
      IsProper B.hom ∧ IsIso (B.hom.stalkMap (genericPoint B.left)) ∧
      h ≫ (projectiveSpace X n).hom = B.hom ∧
      genericPointMorphism B.left ≫ h = Spec.map (CommRingCat.ofHom (functionFieldPullback B.hom)) ≫ q := by
  let P := projectiveSpace X n
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts X n
  have : IsSeparated P.hom := projective_isSeparated C
  obtain ⟨a, _, _, ha, hav⟩ := generic_coordinates C q
  let I := baseIdeal a
  have ht : idealStalk I (genericPoint X) = ⊤ := by
    apply baseIdeal_stalk_top_of_local_map C _ q a ha hav q
    have e : toStalk (genericPoint X) = 𝟙 _ := by
      rw [← cancel_mono (genericPointMorphism X), Category.id_comp]
      exact toStalk_fromSpecStalk _
    rw [e, Category.id_comp]
  have hI : I.support ≠ ⊤ := by
    intro h
    rw [Scheme.IdealSheafData.support_eq_top_iff.mp h] at ht
    obtain ⟨A,hA,hη,_⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
    rw [idealStalk_eq_map _ ⟨A,hA⟩ hη] at ht
    simp at ht
  let B := blowup X I
  let W := B.left
  let f := B.hom
  obtain ⟨hint,hdom⟩ := SchemeFoundations.SmoothSurfaceComponents.integralBlowup I hI
  have : IsIso (f ∣_ I.support.compl) := Blowup.universal.2.1 X I
  have hs : IsIso (f.stalkMap (genericPoint W)) := by
    apply isIso_stalkMap_of_restrict f I.support.compl
    rw [generic_image f]
    intro h
    apply hI
    apply top_unique
    intro x _
    exact (genericPoint_specializes x).mem_closed I.support.isClosed h
  have hCartier := Blowup.exceptional.1 X I
  let j := CommRingCat.ofHom (functionFieldPullback f)
  let qW := Spec.map j ≫ q
  have hqW : qW ≫ P.hom = W.fromSpecStalk (genericPoint W) ≫ f := by
    rw [Category.assoc, hq]
    exact functionFieldPullback_fromSpecStalk f
  have hlocal (w : W) : ∃ (V : W.Opens) (hw : w ∈ V)
      (k : V.toScheme ⟶ P.left), k ≫ P.hom = V.ι ≫ f ∧
        V.fromSpecStalkOfMem (genericPoint W) (generic_mem hw) ≫ k = qW := by
    obtain ⟨A, hw, c, hc, he⟩ := hCartier w
    have he' := idealStalk_eq_map (imageIdeal I f) A hw
    rw [he, Ideal.map_span, Set.image_singleton, idealStalk_image, baseIdeal_stalk,
      Ideal.map_iSup] at he'
    have : Nonempty A.1 := ⟨⟨w, hw⟩⟩
    have hcn : W.presheaf.germ A.1 w hw c ≠ 0 :=
      fun hn ↦ nonZeroDivisors.ne_zero hc
        ((germ_injective_of_isIntegral W w hw) (hn.trans (map_zero _).symm))
    obtain ⟨k, hk, hb⟩ := ratios_of_principal_baseIdeal (f.stalkMap w).hom j.hom
      (algebraMap (W.presheaf.stalk w) W.functionField)
      (functionFieldPullback_comp_stalk f w)
      (IsFractionRing.injective _ _) a hcn he'
    have hqk := (ha k).mp hk
    choose b hb using hb
    obtain ⟨hwk, _⟩ := chartValue_comp C j q hqk k
    apply local_map_of_ratios C w f qW hqW hwk b
    intro t
    exact (hb t).trans ((chartValue_comp C j q hqk t).choose_spec.trans
      (congrArg j (hav k hqk t))).symm
  obtain ⟨h,hover,hgen⟩ := glue_generic_extensions f P.hom qW hlocal
  exact ⟨I,hint,hdom,h,blowup_isProper X I,hs,hover,hgen⟩

variable {K L : Type u} [Field K] [Field L]
local notation:max "𝕊" R:max => Spec (CommRingCat.of R)

lemma pointDominant [IsIntegral X] (p : 𝕊 K ⟶ X) (t : 𝕊 K)
    (h : p t = genericPoint X) : IsDominant p := by
  refine ⟨(show Dense {genericPoint X} from dense_iff_closure_eq.mpr (genericPoint_closure X)).mono ?_⟩
  exact Set.singleton_subset_iff.mpr ⟨t,h⟩

lemma genericIso [IsIntegral X] (p : 𝕊 K ⟶ X) [IsDominant p] [IsPreimmersion p] :
    ∃ j : X.functionField ⟶ CommRingCat.of K, IsIso j ∧ Spec.map j ≫ genericPointMorphism X = p := by
  let t := IsLocalRing.closedPoint K
  have ht : p t = genericPoint X := (congrArg p (Subsingleton.elim t (genericPoint (𝕊 K)))).trans
    (generic_image p)
  let e := X.presheaf.stalkCongr (Inseparable.of_eq ht.symm)
  let j := e.hom ≫ Scheme.stalkClosedPointTo p
  refine ⟨j, (ConcreteCategory.isIso_iff_bijective _).mpr ⟨j.hom.injective, ?_⟩, ?_⟩
  · exact (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (CommRingCat.of K)).hom).2.comp
      ((p.stalkMap_surjective t).comp (ConcreteCategory.bijective_of_isIso e.hom).2)
  · unfold j
    rw [Spec.map_comp, Category.assoc]
    simp only [e, TopCat.Presheaf.stalkCongr_hom, X.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk p

lemma liftBirational [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f]
    [IsIso (f.stalkMap (genericPoint Y))] (p : 𝕊 L ⟶ X) [IsDominant p] [IsPreimmersion p] :
    ∃ q : 𝕊 L ⟶ Y, q ≫ f = p := by
  obtain ⟨j,_,hj⟩ := genericIso p
  let i := CommRingCat.ofHom (functionFieldPullback f)
  have : IsIso i := fieldIso f
  refine ⟨Spec.map (inv i ≫ j) ≫ genericPointMorphism Y, ?_⟩
  rw [Category.assoc, ← functionFieldPullback_fromSpecStalk f, ← Spec.map_comp_assoc]
  change Spec.map (i ≫ inv i ≫ j) ≫ _ = _
  simpa using hj

lemma birationalOfLift [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    (p : 𝕊 L ⟶ X) [IsDominant p] [IsPreimmersion p] (q : 𝕊 L ⟶ Y) [IsDominant q]
    (e : q ≫ f = p) :
    f (genericPoint Y) = genericPoint X ∧ IsIso (f.stalkMap (genericPoint Y)) := by
  subst p
  have := IsDominant.of_comp q f
  refine ⟨generic_image f, ?_⟩
  rw [← generic_image q]
  let t := genericPoint (𝕊 L)
  have hinj : Function.Injective (q.stalkMap t) := by
    have : IsSimpleRing (Y.presheaf.stalk (q t)) := by
      rw [show q t = genericPoint Y from generic_image q]
      exact inferInstanceAs (IsSimpleRing Y.functionField)
    exact (q.stalkMap t).hom.injective
  have hs := (q ≫ f).stalkMap_surjective t
  rw [Scheme.Hom.stalkMap_comp] at hs
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · have : IsSimpleRing (X.presheaf.stalk (f (q t))) := by
      rw [show q t = genericPoint Y from generic_image q, generic_image f]
      exact inferInstanceAs (IsSimpleRing X.functionField)
    exact (f.stalkMap (q t)).hom.injective
  · intro b
    obtain ⟨a,ha⟩ := hs (q.stalkMap t b)
    exact ⟨a,hinj ha⟩

open FormFactors Specs.SchemeFoundations.SegreClosedImmersion
open Specs.SchemeFoundations.RepresentableProjectivePoints
open private pullTuple coefficient_injective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private restrictModule_refl from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

section
open MvPolynomial
variable {d : ℕ}
lemma productCoeff (a : Row n → L) (Q : MvPolynomial (Fin (n+1)) L)
    (k : Col (dim n (d+1))) :
    (NormModel.linear a * Q).coeff (ex n (d+1) k) =
      collect n d (fun z => a z.1 * Q.coeff (ex n d z.2)) k := by
  let b := fun j => Q.coeff (ex n d j)
  have hlin : NormModel.linear a = poly (linExp n) a := by
    simp only [zero_add, mul_one, NormModel.linear, poly, linExp, C_apply, X, monomial_mul_monomial]
  have e := read_coeff (ex_inj (n := n) (d := d+1))
    (collect n d (fun z => a z.1 * b z.2)) k
  rw [← poly_mul, ← hlin] at e
  refine Eq.trans ?_ e
  simp only [NormModel.linear, Finset.sum_mul, coeff_sum, mul_assoc, coeff_C_mul, coeff_X_mul']
  apply Finset.sum_congr rfl
  intro i _
  split
  · rename_i hi
    have hl : Finsupp.single i 1 ≤ ex n (d+1) k :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    let m := ex n (d+1) k - Finsupp.single i 1
    have hm : m.degree = d := by
      have hh := congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
      rw [map_add, Finsupp.degree_single, show (ex n (d+1) k).degree = d+1 from
        (exponent n (d+1) k).property] at hh
      exact Nat.add_right_cancel hh
    obtain ⟨j,hj⟩ := (exponent n d).surjective ⟨m,hm⟩
    have he : ex n d j = m := congrArg Subtype.val hj
    change a i * Q.coeff m = a i * (poly _ b).coeff m
    rw [← he, read_coeff ex_inj]
  · rfl

lemma normTuple (K : Type u) [Field K] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (a : Row n → L) (ha : a ≠ 0) :
    ∃ (d : ℕ) (b : Col (dim n d) → L) (c : Col (dim n (d+1)) → K),
      b ≠ 0 ∧ ∀ k, collect n d (fun z => a z.1 * b z.2) k = algebraMap K L (c k) := by
  obtain ⟨F,hF,hh,_,⟨Q,hQ⟩,_⟩ := NormModel.norm K L n a ha
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := K) (M := L)).ne'
  rw [hd] at hh
  let b := fun j => Q.coeff (ex n d j)
  let c := fun j => F.coeff (ex n (d+1) j)
  have eq (k) : collect n d (fun z => a z.1 * b z.2) k = algebraMap K L (c k) := by
    unfold b c
    rw [← productCoeff, ← hQ, coeff_map]
  refine ⟨d,b,c,?_,eq⟩
  intro hz
  obtain ⟨m,hm⟩ := MvPolynomial.ne_zero_iff.mp hF
  have hdeg : m.degree = d+1 := by_contra fun h => hm (hh.coeff_eq_zero h)
  obtain ⟨j,hj⟩ := (exponent n (d+1)).surjective ⟨m,hdeg⟩
  have he : ex n (d+1) j = m := congrArg Subtype.val hj
  apply hm
  apply (algebraMap K L).injective
  rw [← he, map_zero, ← show _ = algebraMap K L (F.coeff _) from eq j]
  simp [hz,collect]
end

variable {d : ℕ}

lemma multiplication {C : StandardCharts X n} {D : StandardCharts X (dim n d)}
    {E : StandardCharts X (dimension n (dim n d))}
    {F : StandardCharts X (dim n (d+1))}
    {g : product X n (dim n d) ⟶ projectiveSpace X (dimension n (dim n d))}
    {c : Tuple (product X n (dim n d)).left (dimension n (dim n d))}
    {f : product X n (dim n d) ⟶ projectiveSpace X (dim n (d+1))}
    (hg : HasSegreCharts C D E g) (hc : HasChartCoordinates E c g)
    {gen} (hf : HasChartCoordinates F ⟨c.line, sections n d c, gen⟩ f)
    (w : 𝕊 L ⟶ (product X n (dim n d)).left)
    (i : Row n) (j : Col (dim n d))
    (ha : ⊤ ≤ (w ≫ pr₁ X n (dim n d)) ⁻¹ᵁ C.opens i)
    (hb : ⊤ ≤ (w ≫ pr₂ X n (dim n d)) ⁻¹ᵁ D.opens j)
    (l : Col (dim n (d+1))) (hl : ⊤ ≤ (w ≫ f.left) ⁻¹ᵁ F.opens l) :
    let φ := (Scheme.ΓSpecIso (CommRingCat.of L)).hom
    let v := fun q : Row n × Col (dim n d) =>
      φ (coords C _ _ ha q.1) * φ (coords D _ _ hb q.2)
    ∀ k, collect n d v k = φ (coords F _ _ hl k) * collect n d v l := by
  intro φ v k
  obtain ⟨ht,h⟩ := segre_pull hg hc w (i,j) ha hb
  let u := fun q : Row n × Col (dim n d) => coords C _ _ ha q.1 * coords D _ _ hb q.2
  have e := pull_collect w c u h
  have hrel : collect n d u k = coords F _ _ hl k * collect n d u l := by
    apply coefficient_injective (pullTuple w c) (index n (dim n d) (i,j)) ht
    have h' : pullTop w (sections n d c k) =
        coords F _ _ hl k • pullTop w (sections n d c l) := pull_coords hf w l hl k
    rw [e, e, ← mul_smul] at h'
    simp only [restrictModule_refl]
    exact h'
  simpa only [collect, v, u, map_mul, map_sum] using congrArg φ.hom hrel

lemma makePoint {m : ℕ} (D : StandardCharts X m) (s : 𝕊 L ⟶ X)
    (b : Fin (m+1) → L) (j : Fin (m+1)) (hj : b j ≠ 0) :
    ∃ (y : 𝕊 L ⟶ (projectiveSpace X m).left) (hy : ⊤ ≤ y ⁻¹ᵁ D.opens j),
      y ≫ (projectiveSpace X m).hom = s ∧
      ∀ k, (Scheme.ΓSpecIso (CommRingCat.of L)).hom (coords D y j hy k) = b k / b j := by
  let e := Scheme.ΓSpecIso (CommRingCat.of L)
  obtain ⟨y,hy,hb,hc⟩ := exists_chart_hom D j s (fun k => e.inv (b k / b j))
    (by rw [div_self hj,map_one])
  exact ⟨y,hy,hb,fun k => by rw [coords,hc]; exact CommRingCat.hom_inv_apply e _⟩

lemma descendPoint {m : ℕ} [Algebra K L] (F : StandardCharts X m) (s : 𝕊 K ⟶ X)
    (y : 𝕊 L ⟶ (projectiveSpace X m).left)
    (hy : y ≫ (projectiveSpace X m).hom = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ s)
    (l : Fin (m+1)) (hl : ⊤ ≤ y ⁻¹ᵁ F.opens l) (c : Fin (m+1) → K) (hc : c l ≠ 0)
    (he : ∀ k, algebraMap K L (c k) =
      (Scheme.ΓSpecIso (CommRingCat.of L)).hom (coords F y l hl k) * algebraMap K L (c l)) :
    ∃ q : 𝕊 K ⟶ (projectiveSpace X m).left, q ≫ (projectiveSpace X m).hom = s ∧
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ q = y := by
  obtain ⟨q,hq,hqs,hqc⟩ := makePoint F s c l hc
  let φ := CommRingCat.ofHom (algebraMap K L)
  have h : ⊤ ≤ (Spec.map φ ≫ q) ⁻¹ᵁ F.opens l := fun x _ => hq trivial
  refine ⟨q,hqs,chart_hom_ext F l h hl (by rw [Category.assoc,hqs,hy]) ?_⟩
  intro k
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of L)).hom).1
  obtain ⟨hi,hi'⟩ := chartValue_comp F φ q (hq trivial) k
  rw [← chartValue_appLE F _ hi h, hi', chartValue_appLE F _ _ hq]
  change algebraMap K L ((Scheme.ΓSpecIso (CommRingCat.of K)).hom (coords F q l hq k)) = _
  rw [hqc, map_div₀]
  exact (div_eq_iff ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc)).mpr (he k)

lemma finiteFactor [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (s : 𝕊 K ⟶ X) (x : 𝕊 L ⟶ (projectiveSpace X n).left)
    (hx : x ≫ (projectiveSpace X n).hom = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ s) :
    ∃ (m : ℕ) (W : Scheme.{u}) (f : W ⟶ (projectiveSpace X m).left)
      (r : W ⟶ (projectiveSpace X n).left) (w : 𝕊 L ⟶ W)
      (q : 𝕊 K ⟶ (projectiveSpace X m).left),
      IsFinite f ∧ r ≫ (projectiveSpace X n).hom = f ≫ (projectiveSpace X m).hom ∧
      w ≫ r = x ∧ q ≫ (projectiveSpace X m).hom = s ∧
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ q = w ≫ f := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts X n
  obtain ⟨a,i,hi,ha,hac⟩ := generic_coordinates C x
  have hai := (ha i).mp (hi ▸ one_ne_zero : a i ≠ 0)
  have hxi : ⊤ ≤ x ⁻¹ᵁ C.opens i := (Scheme.preimage_eq_top_of_closedPoint_mem x hai).ge
  obtain ⟨d,b,c,hb,he⟩ := normTuple K a (fun h => one_ne_zero (hi.symm.trans (congrFun h i)))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
  change b j ≠ 0 at hj
  obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts X (dim n d)
  obtain ⟨E⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts X (dimension n (dim n d))
  obtain ⟨F⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts X (dim n (d+1))
  obtain ⟨g,t,f,hg,ht,gen,hf,hfin⟩ := finiteMultiplication X n d C D E F
  obtain ⟨y,hy,ey,byc⟩ := makePoint D (x ≫ (projectiveSpace X n).hom) b j hj
  let w : 𝕊 L ⟶ (product X n (dim n d)).left := pullback.lift x y ey.symm
  have e₁ : w ≫ pr₁ X n (dim n d) = x := pullback.lift_fst _ _ _
  have e₂ : w ≫ pr₂ X n (dim n d) = y := pullback.lift_snd _ _ _
  have hw₁ : ⊤ ≤ (w ≫ pr₁ X n (dim n d)) ⁻¹ᵁ C.opens i := by rw [e₁]; exact hxi
  have hw₂ : ⊤ ≤ (w ≫ pr₂ X n (dim n d)) ⁻¹ᵁ D.opens j := by rw [e₂]; exact hy
  obtain ⟨l,hl⟩ := pick_chart F (w ≫ f.left)
  let φ := (Scheme.ΓSpecIso (CommRingCat.of L)).hom
  let v := fun z : Row n × Col (dim n d) =>
    φ (coords C _ _ hw₁ z.1) * φ (coords D _ _ hw₂ z.2)
  have hv (k) : collect n d v k * b j = algebraMap K L (c k) := by
    rw [← he, collect, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    have ex : φ (coords C x i hxi z.1) = a z.1 := by
      rw [coords, ← chartValue_appLE C x hai hxi, hac, hi, div_one]
    unfold v
    rw [coords_congr C i hw₁ hxi e₁, coords_congr D j hw₂ hy e₂, ex, byc,
      mul_assoc, div_mul_cancel₀ _ hj]
  have rel (k) : algebraMap K L (c k) =
      φ (coords F _ _ hl k) * algebraMap K L (c l) := by
    rw [← hv, ← hv, ← mul_assoc]
    exact congrArg (· * b j) (multiplication hg ht hf w i j hw₁ hw₂ l hl k)
  have hcl : c l ≠ 0 := by
    intro hz
    have hk₁ : φ (coords C _ _ hw₁ i) = 1 := by rw [coords_self,map_one]
    have hk₂ : φ (coords D _ _ hw₂ j) = 1 := by rw [coords_self,map_one]
    obtain ⟨k,hk⟩ := collect_ne (n := n) (d := d) (p := (i,j))
      (a := fun u => φ (coords C _ _ hw₁ u)) (b := fun u => φ (coords D _ _ hw₂ u)) hk₁ hk₂
    exact mul_ne_zero hk hj ((hv k).trans ((rel k).trans (by rw [hz,map_zero,mul_zero])))
  have hw : (w ≫ f.left) ≫ (projectiveSpace X (dim n (d+1))).hom =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ s := by
    rw [Category.assoc, Over.w]
    exact (Category.assoc w (pr₁ X n (dim n d)) _).symm.trans (by rw [e₁,hx])
  obtain ⟨q,hq,hq'⟩ := descendPoint F s _ hw l hl c hcl rel
  exact ⟨_,_,f.left,pr₁ X n (dim n d),w,q,hfin,(Over.w f).symm,e₁,hq,hq'⟩

lemma resolveOverField [IsIntegral X] [IsLocallyNoetherian X]
    (s : 𝕊 K ⟶ X) [IsPreimmersion s] [IsDominant s]
    (q : 𝕊 K ⟶ (projectiveSpace X n).left) (hq : q ≫ (projectiveSpace X n).hom = s) :
    ∃ I : X.IdealSheafData, let B := blowup X I
    ∃ (_h : IsIntegral B.left) (_d : IsDominant B.hom)
      (h : B.left ⟶ (projectiveSpace X n).left) (j : B.left.functionField ⟶ CommRingCat.of K),
      IsProper B.hom ∧ IsIso (B.hom.stalkMap (genericPoint B.left)) ∧ IsIso j ∧
      h ≫ (projectiveSpace X n).hom = B.hom ∧
      Spec.map j ≫ genericPointMorphism B.left ≫ h = q := by
  obtain ⟨i,hi,ei⟩ := genericIso s
  obtain ⟨I,hB,hd,h,hp,his,eh,eg⟩ := resolvePoint (Spec.map (inv i) ≫ q)
    (by rw [Category.assoc, hq, ← ei, ← Spec.map_comp_assoc]; simp)
  let B := blowup X I
  let u := CommRingCat.ofHom (functionFieldPullback B.hom)
  have : IsIso u := fieldIso B.hom
  refine ⟨I,hB,hd,h,inv u ≫ i,hp,his, inferInstance,eh,?_⟩
  rw [eg, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  change Spec.map (inv i ≫ u ≫ inv u ≫ i) ≫ q = q
  simp

lemma finiteLift {P : Scheme.{u}} (f : W ⟶ P) [IsFinite f] (h : X ⟶ P)
    (p : 𝕊 L ⟶ X) [QuasiCompact p] [QuasiSeparated p] (w : 𝕊 L ⟶ W)
    (e : p ≫ h = w ≫ f) :
    ∃ g : p.normalization ⟶ W, p.toNormalization ≫ g = w ∧
      g ≫ f = p.fromNormalization ≫ h := by
  let a := pullback.lift p w e
  let b := pullback.fst h f
  have hab : p = a ≫ b := (pullback.lift_fst _ _ _).symm
  refine ⟨p.normalizationDesc a b hab ≫ pullback.snd h f, ?_, ?_⟩
  · rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc]
    exact pullback.lift_snd _ _ _
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      Scheme.Hom.normalizationDesc_comp]

lemma genericFiber [IsIntegral X] [IsIntegral Y] (s : 𝕊 K ⟶ X)
    [IsDominant s] [IsPreimmersion s] (p : 𝕊 L ⟶ Y) (f : Y ⟶ X) (a : 𝕊 L ⟶ 𝕊 K)
    (sq : IsPullback p a f s) : IsDominant p ∧ IsPreimmersion p := by
  have : IsDominant a := pointDominant a (genericPoint (𝕊 L)) (Subsingleton.elim _ _)
  have : IsDominant (p ≫ f) := by rw [sq.w]; infer_instance
  have := IsDominant.of_comp p f
  obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := s)
    (genericPoint Y) (genericPoint (𝕊 K)) ((generic_image f).trans (generic_image s).symm)
  refine ⟨pointDominant p (sq.isoPullback.inv z) ?_,
    MorphismProperty.of_isPullback (P := @IsPreimmersion) sq.flip inferInstance⟩
  change (sq.isoPullback.inv ≫ p) z = _
  rw [sq.isoPullback_inv_fst,hz]

lemma fractionDominant {R : Type u} [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  apply pointDominant _ (⊥ : PrimeSpectrum K)
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  ext x
  change algebraMap R K x ∈ (⊥ : Ideal K) ↔ x ∈ (⊥ : Ideal R)
  rw [Ideal.mem_bot,Ideal.mem_bot,map_eq_zero_iff _ (IsFractionRing.injective R K)]

lemma normalizeFactor {R : Type u} [CommRing R] [IsIntegral X]
    (fin : Specs.GeoVolumeTwo.SURA05.schemes R)
    (s : X ⟶ 𝕊 R) [IsProper s] (hd : schemeDimension X ≤ 2)
    [Algebra K L] [FiniteDimensional K L]
    (j : X.functionField ⟶ CommRingCat.of K) [IsIso j]
    {P : Scheme.{u}} (f : W ⟶ P) [IsFinite f] (h : X ⟶ P) (w : 𝕊 L ⟶ W)
    (e : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ Spec.map j ≫
      genericPointMorphism X ≫ h = w ≫ f) :
    let ν := extensionPoint X X.functionField
    ∃ (Z : Scheme.{u}) (_h : IsIntegral Z) (g : Z ⟶ ν.normalization) (v : Z ⟶ W)
      (t : 𝕊 L ⟶ Z), isNormal Z ∧ IsFinite g ∧ IsProper (g ≫ ν.fromNormalization ≫ s) ∧
      IsDominant t ∧ t ≫ v = w ∧ v ≫ f = g ≫ ν.fromNormalization ≫ h := by
  intro ν
  let : Algebra X.functionField L := ((algebraMap K L).comp j.hom).toAlgebra
  have : Module.Finite X.functionField L := RingHom.finite_algebraMap.mp
    ((RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite K L)).comp
      (RingHom.Finite.of_surjective j.hom (ConcreteCategory.bijective_of_isIso j).2))
  let p := extensionPoint X L
  have hfin : IsFinite p.fromNormalization := fin X s hd L
  have hn : isNormal p.normalization := (Normalization.extension X L).2.1
  have eh : p ≫ h = w ≫ f := by
    rw [← e, ← Spec.map_comp_assoc, ← Category.assoc]
    rfl
  obtain ⟨v,hv,hvf⟩ := finiteLift f h p w eh
  let a := Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫ ν.toNormalization
  have ea : p = a ≫ ν.fromNormalization := by
    rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
    have en : ν = genericPointMorphism X := by
      change Spec.map (𝟙 X.functionField) ≫ _ = _
      simp
    rw [en]
  let g := p.normalizationDesc a ν.fromNormalization ea
  have eg : g ≫ ν.fromNormalization = p.fromNormalization :=
    p.normalizationDesc_comp a ν.fromNormalization ea
  have : IsFinite (g ≫ ν.fromNormalization) := by rw [eg]; exact hfin
  refine ⟨_,inferInstance,g,v,p.toNormalization,hn,IsFinite.of_comp g ν.fromNormalization,
    ?_,inferInstance,hv,?_⟩
  · rw [← Category.assoc,eg]
    infer_instance
  · rw [← Category.assoc,eg,hvf]

/-- The normalization in L maps both to the ordinary normalization of the
blowup and to the finite factor scheme. The first projection of the factor
pair then extends the generic lift to the Chow modification. -/
theorem finiteModels : Specs.GeoVolumeTwo.SURA09.finiteModels.{u} := by
  unfold Specs.GeoVolumeTwo.SURA09.finiteModels
  intro k _ _ R S K L _ _ _ _ _ _ _ Y _ f _ p sq
  have : IsDomain R := NoZeroDivisors.to_isDomain _
  let s := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let a := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : IsDominant s := fractionDominant
  have : IsPreimmersion s := IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  obtain ⟨hp,hpi⟩ := genericFiber s p f a sq
  obtain ⟨V,hV,π,U,n,i,hπ,hs,_,_,_,ei,ci,_,hiso⟩ :=
    ChowLemma.integralModification (CommRingCat.of R) f
  have : IsClosedImmersion i := ci inferInstance
  obtain ⟨x,hx⟩ := liftBirational π p
  have ex : (x ≫ i) ≫ (projectiveSpace S n).hom = a ≫ s := by
    rw [Category.assoc,ei,← Category.assoc,hx]
    exact sq.w
  obtain ⟨m,W,b,r,w,q,hb,er,ew,eq,ewq⟩ := finiteFactor s (x ≫ i) ex
  obtain ⟨I,hB,hdom,h,j,hprop,hst,hj,eh,ej⟩ := resolveOverField s q eq
  let B := blowup S I
  have hd := ModelDimension.birational B.hom
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).le.trans (ModelDimension.powerSeries k))
    (generic_image B.hom) (ConcreteCategory.bijective_of_isIso _)
  obtain ⟨Z,hZ,g,v,t,hn,hg,hpr,ht,et,ev⟩ := normalizeFactor
    (GeoVolumeTwo.SURA05.seriesBase.{u,u,u,u} k).2.2 B.hom hd (L := L) j b h w
    (by rw [ej,ewq])
  obtain ⟨z,ez⟩ := factors_through_closedImmersion (v ≫ r) i t x
    (by rw [← Category.assoc,et,ew])
  have etz : t ≫ z = x := by
    rw [← cancel_mono i,Category.assoc,ez,← Category.assoc,et,ew]
  let ν := extensionPoint B.left B.left.functionField
  have hover : (z ≫ π) ≫ f = g ≫ ν.fromNormalization ≫ B.hom := by
    rw [Category.assoc, ← ei, ← Category.assoc,ez,Category.assoc,er,
      ← Category.assoc,ev, Category.assoc, Category.assoc,eh]
  have : IsProper ((z ≫ π) ≫ f) := by rw [hover]; exact hpr
  exact ⟨I,hB,Z,hZ,g,z ≫ π,hn,hg,IsProper.of_comp _ f,hover,
    birationalOfLift (z ≫ π) p t (by rw [← Category.assoc,etz,hx])⟩

end GeoVolumeTwo.SURA09
