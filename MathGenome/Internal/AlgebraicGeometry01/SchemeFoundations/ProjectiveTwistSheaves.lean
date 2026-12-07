import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.ProjectiveTwistSheaves

open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjTwistingLine
  (TwistingData twisting standardOpen standardOpen_le chartRatio restrictRing restrictModule)
open SchemeFoundations.LineBundleSpecs
open LinearAlgebraicGroups.Cohomology
open ArithmeticProjectiveFiniteness
open MvPolynomial (X)
open HomogeneousLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

def twist : TwistType.{u} := Specs.SchemeFoundations.ProjectiveTwistSheaves.twist

def embeddedTwist : EmbeddedTwistType.{u} :=
  Specs.SchemeFoundations.ProjectiveTwistSheaves.embeddedTwist

theorem twistLocalization : LocalizationStatement.{u} := fun _ _ d =>
  ChartModules.twist_isLocalizing d

section AffineCoordinates

attribute [local instance] MvPolynomial.gradedAlgebra

open private affineProjFromTop affineProjFromTop_over projIsoOfGradedInverse map_fractionSection fractionSection
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open private standardOpen_antitone projectiveChartAwayIso homogeneousToLaurent homogeneousToLaurent_mk
  polynomialToLaurent_X chartExponent unitExponent laurentMonomial laurentMonomial_add chartProduct_mem
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

variable {A : CommRingCat.{u}} {n : ℕ} {p : Pieces A n} (G : Gluing p)

local notation "I" => Fin (n + 1)
local notation "U" => topAffine A
local notation "B" => polynomialAlgebra p
private abbrev Absolute (A : CommRingCat.{u}) (n : ℕ) :=
  (LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace A n).left
local notation "Pabs" => Absolute A n

private abbrev topChartMap := G.ι.app U

private def comparison : Pabs ≅ P p := by
  haveI : IsIso U.1.ι := inferInstanceAs (IsIso (Scheme.topIso (Spec A)).hom)
  haveI : IsIso (topChartMap G) := (G.isPullback U).isIso_snd_of_isIso
  exact affineProjFromTop (Classical.choice p) ≪≫ asIso (topChartMap G)

private theorem comparison_preimage (s : Finset I) :
    (comparison G).hom ⁻¹ᵁ chart G s = ArithmeticProjectiveFiniteness.standardOpen A n s := by
  let := (B).graded (U).1
  change (_ ≫ topChartMap G) ⁻¹ᵁ (topChartMap G ''ᵁ Proj.basicOpen _ _) = _
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq]
  dsimp only [affineProjFromTop, projIsoOfGradedInverse]
  rw [Proj.map_preimage_basicOpen]
  congr 1
  change MvPolynomial.map (Scheme.ΓSpecIso A).hom.hom (chartProduct Γ(Spec A, ⊤) s) =
    chartProduct A s
  simp only [chartProduct, map_prod, MvPolynomial.map_X]

private theorem preimage_injective :
    Function.Injective (fun V : (P p).Opens => (comparison G).hom ⁻¹ᵁ V) := by
  intro V W h
  have e := congrArg (fun T => (comparison G).inv ⁻¹ᵁ T) h
  simpa only [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage] using e

private theorem chartAntitone : Antitone (chart G) := by
  intro s t h
  have e := standardOpen_antitone A n h
  rw [← comparison_preimage G s, ← comparison_preimage G t] at e
  have e' := (comparison G).inv.preimage_mono e
  simpa only [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage] using e'

private theorem chartCover : (⨆ i : I, chart G {i}) = ⊤ := by
  apply preimage_injective G
  change (comparison G).hom ⁻¹ᵁ (⨆ i : I, chart G {i}) = (comparison G).hom ⁻¹ᵁ ⊤
  rw [Scheme.Hom.preimage_iSup, Scheme.Hom.preimage_top]
  simp only [comparison_preimage, ArithmeticProjectiveFiniteness.standardOpen, chartProduct,
    Finset.prod_singleton]
  exact iSup_coordinateOpen A n

private lemma pullRing_iso {Y Y' : Scheme.{u}} (f : Y ⟶ Y') [IsIso f]
    (V : Y'.Opens) (W : Y.Opens) (h : f ⁻¹ᵁ V = W) :
    IsIso (f.appLE V W h.ge) := by
  subst W
  rw [Scheme.Hom.appLE_eq_app]
  infer_instance

private def chartRingEquiv {s : Finset I} (hs : s.Nonempty) :
    Γ(P p, chart G s) ≃+* RingOn A s := by
  letI := pullRing_iso (comparison G).hom _ _ (comparison_preimage G s)
  exact (asIso ((comparison G).hom.appLE _ _ (comparison_preimage G s).ge)).commRingCatIsoToRingEquiv.trans
    (projectiveChartRingEquiv A n hs)

private theorem chartRingEquiv_restrict {s t : Finset I} (hst : s ⊆ t) (hs : s.Nonempty)
    (r : Γ(P p, chart G s)) :
    chartRingEquiv G (hs.mono hst) (restrictRing (chartAntitone G hst) r) =
      laurentChartRestrict hst (chartRingEquiv G hs r) := by
  let f := (comparison G).hom
  let V := ArithmeticProjectiveFiniteness.standardOpen A n s
  let W := ArithmeticProjectiveFiniteness.standardOpen A n t
  have h : (P p).presheaf.map (homOfLE (chartAntitone G hst)).op ≫
      f.appLE (chart G t) W (comparison_preimage G t).ge =
      f.appLE (chart G s) V (comparison_preimage G s).ge ≫
        (Pabs).presheaf.map (homOfLE (standardOpen_antitone A n hst)).op := by
    rw [Scheme.Hom.map_appLE]
    symm
    exact Scheme.Hom.appLE_map f _ _
  have hr := congrArg (fun k : Γ(P p, chart G s) ⟶ Γ(Pabs, W) => k r) h
  change projectiveChartRingEquiv A n (hs.mono hst)
    (((P p).presheaf.map (homOfLE (chartAntitone G hst)).op ≫
      f.appLE (chart G t) W (comparison_preimage G t).ge) r) = _
  rw [hr]
  exact projectiveChartRingEquiv_restrict A n hst hs _

private theorem absoluteRingEquiv_ratio (i j : I) :
    projectiveChartRingEquiv A n (Finset.singleton_nonempty i)
      ((Pabs).presheaf.map (homOfLE (show ArithmeticProjectiveFiniteness.standardOpen A n {i} ≤
        coordinateOpen A n i by simp [ArithmeticProjectiveFiniteness.standardOpen, chartProduct])).op
        (fractionSection (MvPolynomial.isHomogeneous_X A i) (MvPolynomial.isHomogeneous_X A j))) =
      coordinateRatio j i (Finset.mem_singleton_self i) := by
  let GR := Specs.SchemeFoundations.RelativeProjectiveSpace.grading A n
  let prod := chartProduct A ({i} : Finset I)
  let hp : prod ∈ GR 1 := chartProduct_mem _
  let hx : (X i : MvPolynomial I A) ∈ GR 1 := MvPolynomial.isHomogeneous_X _ _
  let hy : (X j : MvPolynomial I A) ∈ GR 1 := MvPolynomial.isHomogeneous_X _ _
  have hp' : prod = (X i : MvPolynomial I A) := by simp [prod, chartProduct]
  have aux (f : MvPolynomial I A) (hf : f ∈ GR 1) (e : f = X i) :
      Proj.awayToSection GR f (Away.mk GR hf 1 (X j) hy) =
        (Pabs).presheaf.map (homOfLE (show Proj.basicOpen GR f ≤ coordinateOpen A n i by rw [e])).op
          (fractionSection hx hy) := by
    subst f
    change _ = (Pabs).presheaf.map ((𝟙 (coordinateOpen A n i)).op) (fractionSection hx hy)
    simp only [op_id]
    rfl
  rw [← aux prod hp hp']
  let a := projectiveChartAwayIso A n (Finset.singleton_nonempty i)
  change homogeneousChartRingEquiv _ (a.inv (a.hom _)) = _
  rw [Iso.hom_inv_id_apply]
  apply Subtype.ext
  change homogeneousToLaurent {i} (Away.mk GR hp 1 (X j) hy) =
    laurentMonomial (unitExponent j - unitExponent i)
  rw [homogeneousToLaurent_mk, polynomialToLaurent_X, ← laurentMonomial_add]
  simp only [one_smul, chartExponent, Finset.sum_singleton, sub_eq_add_neg]

private theorem chartRingEquiv_ratio (i j : I) :
    chartRingEquiv G (Finset.singleton_nonempty i)
      (restrictRing (singleton_chart G i).le (chartRatio G U (coord p i) (coord p j))) =
      coordinateRatio j i (Finset.mem_singleton_self i) := by
  let := (B).graded (U).1
  let f : Pabs ⟶ (B).chart U := (affineProjFromTop (Classical.choice p)).hom
  let g : (B).chart U ⟶ P p := topChartMap G
  let W := ArithmeticProjectiveFiniteness.standardOpen A n {i}
  let W' := coordinateOpen A n i
  let V := Proj.basicOpen ((B).grading (U).1) (X i)
  let hi : (X i : (B).ring (U).1) ∈ (B).grading (U).1 1 := (coord p i).property
  let hj : (X j : (B).ring (U).1) ∈ (B).grading (U).1 1 := (coord p j).property
  have he : f ⁻¹ᵁ V = W' := by
    dsimp only [f, affineProjFromTop, projIsoOfGradedInverse, V, W', coordinateOpen]
    rw [Proj.map_preimage_basicOpen]
    congr 1
    exact MvPolynomial.map_X _ i
  have hW : W ≤ W' := by simp [W, W', ArithmeticProjectiveFiniteness.standardOpen, chartProduct]
  have hV : V ≤ g ⁻¹ᵁ standardOpen G U (coord p i) :=
    (g.preimage_image_eq V).ge
  have e : (f ≫ g).appLE (chart G {i}) W (comparison_preimage G {i}).ge
      (restrictRing (singleton_chart G i).le (chartRatio G U (coord p i) (coord p j))) =
        (Pabs).presheaf.map (homOfLE hW).op (fractionSection (MvPolynomial.isHomogeneous_X A i)
          (MvPolynomial.isHomogeneous_X A j)) := by
    change (((P p).presheaf.map (homOfLE (singleton_chart G i).le).op) ≫
      (f ≫ g).appLE (chart G {i}) W (comparison_preimage G {i}).ge)
        (chartRatio G U (coord p i) (coord p j)) = _
    rw [Scheme.Hom.map_appLE]
    rw [← Scheme.Hom.appLE_comp_appLE f g _ V W hV (hW.trans he.ge), CommRingCat.comp_apply]
    change f.appLE V W (hW.trans he.ge)
      (g.appLE (g ''ᵁ V) V (g.preimage_image_eq V).ge
        ((g.appIso V).inv (fractionSection hi hj))) = _
    rw [← g.appIso_hom' V]
    rw [Iso.inv_hom_id_apply, ← Scheme.Hom.appLE_map f he.ge (homOfLE hW).op, CommRingCat.comp_apply]
    congr 1
    dsimp only [f, affineProjFromTop, projIsoOfGradedInverse, V, W', coordinateOpen]
    exact map_fractionSection _ _ hi hj (MvPolynomial.map_X _ _) (MvPolynomial.map_X _ _)
      (MvPolynomial.isHomogeneous_X A i) (MvPolynomial.isHomogeneous_X A j) _
  change projectiveChartRingEquiv A n (Finset.singleton_nonempty i)
    ((f ≫ g).appLE (chart G {i}) W (comparison_preimage G {i}).ge
      (restrictRing (singleton_chart G i).le (chartRatio G U (coord p i) (coord p j)))) = _
  rw [e]
  exact absoluteRingEquiv_ratio (A := A) i j

private def coordinates : ChartCoordinates G where
  compare := comparison G
  over_base := by
    change ((affineProjFromTop (Classical.choice p)).hom ≫ topChartMap G) ≫ (Model p).hom = _
    rw [Category.assoc, ← (G.isPullback U).w]
    exact affineProjFromTop_over (Classical.choice p)
  preimage := comparison_preimage G
  antitone := chartAntitone G
  cover := chartCover G
  ringEquiv := chartRingEquiv G
  ringEquiv_apply _ _ := rfl
  ratio := chartRingEquiv_ratio G
  restrict := chartRingEquiv_restrict G

end AffineCoordinates

section FramedSections

open private isIso_sectionMap_iff tensor_frame tensorSection_smul homPresheafIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private restrictModule_comp restrictModule_smul restrictModule_add restrictRing_comp
  restrictModule_refl from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

variable {Y : Scheme.{u}} {M N : Y.Modules} {U V W : Y.Opens}

/-- A section trivializing a module on an open. -/
private structure Frame (M : Y.Modules) (U : Y.Opens) where
  sec : Γ(M, U)
  isFrame : IsIso (sectionMap sec)

private def Frame.linear (a : Frame M U) (h : V ≤ U) : Γ(Y, V) ≃ₗ[Γ(Y, V)] Γ(M, V) :=
  LinearEquiv.ofBijective
    { toFun := fun r => r • restrictModule h a.sec
      map_add' := fun r s => add_smul r s _
      map_smul' := fun r s => mul_smul r s _ }
    ((isIso_sectionMap_iff a.sec).mp a.isFrame V h)

private theorem Frame.linear_apply (a : Frame M U) (h : V ≤ U) (r : Γ(Y, V)) :
    a.linear h r = r • restrictModule h a.sec := rfl

private theorem Frame.coord_restrict (a : Frame M U) (h : V ≤ U) (k : W ≤ V) (m : Γ(M, V)) :
    (a.linear (k.trans h)).symm (restrictModule k m) =
      restrictRing k ((a.linear h).symm m) := by
  apply (a.linear (k.trans h)).injective
  rw [LinearEquiv.apply_symm_apply, a.linear_apply]
  have e := congrArg (restrictModule k) ((a.linear h).apply_symm_apply m)
  rw [a.linear_apply, restrictModule_smul, restrictModule_comp] at e
  exact e.symm

private def Frame.restrict (a : Frame M U) (h : V ≤ U) : Frame M V where
  sec := restrictModule h a.sec
  isFrame := (isIso_sectionMap_iff _).mpr fun T k => by
    change Function.Bijective (fun r : Γ(Y, T) => r • restrictModule k (restrictModule h a.sec))
    rw [show (fun r : Γ(Y, T) => r • restrictModule k (restrictModule h a.sec)) =
      (a.linear (k.trans h)) from funext fun r => by
        rw [restrictModule_comp, a.linear_apply]]
    exact (a.linear (k.trans h)).bijective

private def unitFrame (U : Y.Opens) : Frame (unit Y) U where
  sec := (1 : Γ(Y, U))
  isFrame := (isIso_sectionMap_iff _).mpr fun V h => by
    change Function.Bijective (fun r : Γ(Y, V) => r * restrictRing h 1)
    have e : restrictRing h (1 : Γ(Y, U)) = 1 := map_one ((Y.presheaf.map (homOfLE h).op).hom)
    rw [e]
    exact ⟨fun r s h => (mul_one r).symm.trans (h.trans (mul_one s)), fun r => ⟨r, mul_one r⟩⟩

private def Frame.tensor (a : Frame M U) (b : Frame N U) : Frame (tensor M N) U :=
  ⟨tensorSection M N U a.sec b.sec, tensor_frame a.isFrame b.isFrame⟩

private def Frame.dualMap (a : Frame M U) : HomOn M (unit Y) U :=
  ⟨{ app := fun T => ((a.linear T.unop.hom.le).symm.toLinearMap).toAddMonoidHom |> AddCommGrpCat.ofHom
     naturality := by
       intro T T' f
       apply AddCommGrpCat.ext
       intro m
       have e := a.coord_restrict T.unop.hom.le f.unop.left.le m
       exact e },
    fun T r m => (a.linear T.hom.le).symm.map_smul r m⟩

private theorem Frame.dual_value (a : Frame M U) :
    a.dualMap.val.apply (Over.mk (𝟙 U)) a.sec = (1 : Γ(Y, U)) := by
  change (a.linear (le_refl U)).symm a.sec = _
  apply (a.linear (le_refl U)).injective
  rw [LinearEquiv.apply_symm_apply, a.linear_apply, one_smul, restrictModule_refl]

private theorem homOn_determined (a : Frame M U) (f g : HomOn M (unit Y) U)
    (h : f.val.apply (Over.mk (𝟙 U)) a.sec = g.val.apply (Over.mk (𝟙 U)) a.sec) : f = g := by
  apply Subtype.ext
  apply NatTrans.ext
  funext T
  apply AddCommGrpCat.ext
  intro m
  obtain ⟨r, rfl⟩ := (a.linear T.unop.hom.le).surjective m
  let k : T.unop ⟶ Over.mk (𝟙 U) := Over.homMk T.unop.hom
  have hf := congr($(f.val.naturality k.op) a.sec)
  have hg := congr($(g.val.naturality k.op) a.sec)
  change f.val.apply T.unop (a.linear T.unop.hom.le r) =
    g.val.apply T.unop (a.linear T.unop.hom.le r)
  rw [a.linear_apply, f.map_smul, g.map_smul]
  congr 1
  change f.val.apply T.unop (restrictModule T.unop.hom.le a.sec) =
    restrictModule T.unop.hom.le (f.val.apply (Over.mk (𝟙 U)) a.sec) at hf
  change g.val.apply T.unop (restrictModule T.unop.hom.le a.sec) =
    restrictModule T.unop.hom.le (g.val.apply (Over.mk (𝟙 U)) a.sec) at hg
  exact hf.trans ((congrArg (restrictModule T.unop.hom.le) h).trans hg.symm)

private def Frame.dualSection (a : Frame M U) : Γ(dual M, U) :=
  (homToSheaf _ _).app (op U) a.dualMap

private theorem Frame.restrict_dualSection (a : Frame M U) (h : V ≤ U) :
    restrictModule h a.dualSection = (a.restrict h).dualSection := by
  refine (PresheafOfModules.naturality_apply (homToSheaf M (unit Y)) (homOfLE h).op
    a.dualMap).symm.trans ?_
  change (homToSheaf M (unit Y)).app (op V) (HomOn.restrict (homOfLE h) a.dualMap) =
    (homToSheaf M (unit Y)).app (op V) (a.restrict h).dualMap
  congr 1
  apply homOn_determined (a.restrict h)
  rw [Frame.dual_value]
  change (a.linear h).symm (restrictModule h a.sec) = _
  apply (a.linear h).injective
  rw [LinearEquiv.apply_symm_apply, a.linear_apply, one_smul]

private theorem Frame.dual_bijective (a : Frame M U) :
    Function.Bijective (fun r : Γ(Y, U) => r • a.dualSection) := by
  let J := homPresheafIso M (unit Y)
  let f : HomOn M (unit Y) U → Γ(dual M, U) := fun b => (homToSheaf M (unit Y)).app (op U) b
  let g : Γ(dual M, U) → HomOn M (unit Y) U := fun b => J.inv.app (op U) b
  have E : Function.Bijective f := by
    refine ⟨Function.LeftInverse.injective (g := g) (fun b => ?_), fun b => ⟨g b, ?_⟩⟩
    · exact congr($(J.hom_inv_id).app (op U) b)
    · exact congr($(J.inv_hom_id).app (op U) b)
  have hEval (r : Γ(Y, U)) :
      (r • a.dualMap).val.apply (Over.mk (𝟙 U)) a.sec = r := by
    have er : Y.presheaf.map (𝟙 (op U)) r = r := by simp
    change Y.presheaf.map (𝟙 (op U)) r *
      (show Γ(Y, U) from a.dualMap.val.apply (Over.mk (𝟙 U)) a.sec) = r
    rw [er, Frame.dual_value, mul_one]
  have h (r : Γ(Y, U)) : r • a.dualSection = f (r • a.dualMap) :=
    (((homToSheaf M (unit Y)).app (op U)).hom.map_smul r a.dualMap).symm
  constructor
  · intro r s e
    change r • a.dualSection = s • a.dualSection at e
    rw [h, h] at e
    rw [← hEval r, ← hEval s, E.1 e]
  · intro m
    obtain ⟨b, rfl⟩ := E.2 m
    refine ⟨b.val.apply (Over.mk (𝟙 U)) a.sec, ?_⟩
    change _ • a.dualSection = f b
    rw [h]
    exact congrArg f (homOn_determined a _ _ (hEval _))

private def Frame.dual (a : Frame M U) : Frame (dual M) U where
  sec := a.dualSection
  isFrame := (isIso_sectionMap_iff _).mpr fun V h => by
    change Function.Bijective (fun r : Γ(Y, V) => r • restrictModule h a.dualSection)
    rw [a.restrict_dualSection]
    exact (a.restrict h).dual_bijective

private def Frame.tensorPower (a : Frame M U) :
    (k : ℕ) → Frame (LineBundleSpecs.tensorPower M k) U
  | 0 => unitFrame U
  | k + 1 => (a.tensorPower k).tensor a

private theorem Frame.tensorPower_sec (a : Frame M U) (k : ℕ) :
    (a.tensorPower k).sec = tensorFrame a.sec k := by
  induction k with
  | zero => rfl
  | succ k hk => exact congrArg (fun m => tensorSection _ _ U m a.sec) hk

private def Frame.power (a : Frame M U) : (d : ℤ) → Frame (intPower M d) U
  | .ofNat k => a.tensorPower k
  | .negSucc k => a.dual.tensorPower (k + 1)

private theorem Frame.power_sec (a : Frame M U) (d : ℤ) :
    (a.power d).sec = signedFrame a.sec a.dualSection d := by
  cases d with
  | ofNat k => exact a.tensorPower_sec k
  | negSucc k => exact a.dual.tensorPower_sec (k + 1)

private theorem Frame.dualMap_smul_apply (a : Frame M U) (r : Γ(Y, U)) (m : Γ(M, U)) :
    (r • a.dualMap).val.apply (Over.mk (𝟙 U)) m =
      r * (show Γ(Y, U) from a.dualMap.val.apply (Over.mk (𝟙 U)) m) := by
  have er : Y.presheaf.map (𝟙 (op U)) r = r := by simp
  change Y.presheaf.map (𝟙 (op U)) r *
    (show Γ(Y, U) from a.dualMap.val.apply (Over.mk (𝟙 U)) m) = _
  rw [er]

private theorem Frame.dual_change (a b : Frame M U) (r : Γ(Y, U)ˣ)
    (h : b.sec = (r : Γ(Y, U)) • a.sec) :
    b.dualSection = (↑r⁻¹ : Γ(Y, U)) • a.dualSection := by
  change (homToSheaf M (unit Y)).app (op U) b.dualMap =
    (↑r⁻¹ : Γ(Y, U)) • (homToSheaf M (unit Y)).app (op U) a.dualMap
  rw [← ((homToSheaf M (unit Y)).app (op U)).hom.map_smul]
  congr 1
  apply homOn_determined b
  rw [b.dual_value, a.dualMap_smul_apply, h, HomOn.map_smul, a.dual_value]
  change (1 : Γ(Y, U)) = ↑r⁻¹ * (↑r * 1)
  rw [mul_one, Units.inv_mul]

private theorem Frame.restrict_tensorPower (a : Frame M U) (h : V ≤ U) (k : ℕ) :
    restrictModule h (a.tensorPower k).sec = ((a.restrict h).tensorPower k).sec := by
  induction k with
  | zero =>
    change restrictRing h (1 : Γ(Y, U)) = 1
    exact map_one ((Y.presheaf.map (homOfLE h).op).hom)
  | succ k hk =>
    change restrictSection _ (tensorSection _ _ U _ _) = tensorSection _ _ V _ _
    refine (LineBundles.restrictSection_tensorSection (homOfLE h)
      (a.tensorPower k).sec a.sec).trans ?_
    change tensorSection _ _ V (restrictModule h (a.tensorPower k).sec)
      (restrictModule h a.sec) = _
    rw [hk]
    rfl

private theorem Frame.restrict_power (a : Frame M U) (h : V ≤ U) (d : ℤ) :
    restrictModule h (a.power d).sec = ((a.restrict h).power d).sec := by
  cases d with
  | ofNat k => exact a.restrict_tensorPower h k
  | negSucc k =>
    change restrictModule h (a.dual.tensorPower (k + 1)).sec =
      ((a.restrict h).dual.tensorPower (k + 1)).sec
    rw [a.dual.restrict_tensorPower, Frame.tensorPower_sec, Frame.tensorPower_sec]
    exact congrArg (fun s => tensorFrame s (k + 1)) (a.restrict_dualSection h)

private theorem Frame.tensorPower_change (a b : Frame M U) (r : Γ(Y, U))
    (h : b.sec = r • a.sec) (k : ℕ) :
    (b.tensorPower k).sec = r ^ k • (a.tensorPower k).sec := by
  induction k with
  | zero => simp only [Frame.tensorPower, pow_zero, one_smul]
  | succ k hk =>
    change tensorSection _ M U (b.tensorPower k).sec b.sec =
      r ^ (k + 1) • tensorSection _ M U (a.tensorPower k).sec a.sec
    rw [hk, h, pow_succ]
    exact tensorSection_smul U (r ^ k) r (a.tensorPower k).sec a.sec

private theorem Frame.power_change (a b : Frame M U) (r : Γ(Y, U)ˣ)
    (h : b.sec = (r : Γ(Y, U)) • a.sec) (d : ℤ) :
    (b.power d).sec = (↑(r ^ d) : Γ(Y, U)) • (a.power d).sec := by
  cases d with
  | ofNat k =>
    change (b.tensorPower k).sec = (↑(r ^ (k : ℤ)) : Γ(Y, U)) • (a.tensorPower k).sec
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact a.tensorPower_change b r h k
  | negSucc k =>
    change (b.dual.tensorPower (k + 1)).sec =
      (↑(r ^ Int.negSucc k) : Γ(Y, U)) • (a.dual.tensorPower (k + 1)).sec
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact a.dual.tensorPower_change b.dual (↑r⁻¹) (a.dual_change b r h) (k + 1)

end FramedSections

section GluingFrames

open private restrictModule_comp restrictModule_smul restrictModule_add restrictModule_refl
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable {Y : Scheme.{u}} {M N : Y.Modules} {ι : Type} {U : ι → Y.Opens}
variable (a : ∀ i, Frame M (U i)) (b : ∀ i, Frame N (U i))

private def FrameTransition : Prop :=
  ∀ (i j : ι) (W : Y.Opens) (hi : W ≤ U i) (hj : W ≤ U j),
    ∃ r : Γ(Y, W),
      restrictModule hj (a j).sec = r • restrictModule hi (a i).sec ∧
      restrictModule hj (b j).sec = r • restrictModule hi (b i).sec

private def localTransfer (i : ι) {W : Y.Opens} (h : W ≤ U i) :
    Γ(M, W) ≃ₗ[Γ(Y, W)] Γ(N, W) :=
  ((a i).linear h).symm.trans ((b i).linear h)

private theorem localTransfer_restrict (i : ι) {W V : Y.Opens} (h : W ≤ U i)
    (k : V ≤ W) (x : Γ(M, W)) :
    restrictModule k (localTransfer a b i h x) =
      localTransfer a b i (k.trans h) (restrictModule k x) := by
  change restrictModule k ((b i).linear h (((a i).linear h).symm x)) = _
  rw [(b i).linear_apply, restrictModule_smul, restrictModule_comp,
    ← (a i).coord_restrict h k x]
  rfl

private theorem localTransfer_agree (h : FrameTransition a b) (i j : ι)
    {W : Y.Opens} (hi : W ≤ U i) (hj : W ≤ U j) (x : Γ(M, W)) :
    localTransfer a b i hi x = localTransfer a b j hj x := by
  obtain ⟨r, ha, hb⟩ := h i j W hi hj
  obtain ⟨s, rfl⟩ := ((a j).linear hj).surjective x
  have ea : (a j).linear hj s = (a i).linear hi (s * r) := by
    rw [(a j).linear_apply, (a i).linear_apply, ha, smul_smul]
  have eb : (b j).linear hj s = (b i).linear hi (s * r) := by
    rw [(b j).linear_apply, (b i).linear_apply, hb, smul_smul]
  calc
    _ = localTransfer a b i hi ((a i).linear hi (s * r)) := congrArg _ ea
    _ = (b i).linear hi (s * r) := by
      change (b i).linear hi (((a i).linear hi).symm ((a i).linear hi (s * r))) = _
      rw [LinearEquiv.symm_apply_apply]
    _ = (b j).linear hj s := eb.symm
    _ = _ := by
      change _ = (b j).linear hj (((a j).linear hj).symm ((a j).linear hj s))
      rw [LinearEquiv.symm_apply_apply]

private theorem interCover (hU : (⨆ i, U i) = ⊤) (W : Y.Opens) :
    W ≤ ⨆ i, W ⊓ U i := by
  rw [← inf_iSup_eq, hU, inf_top_eq]

private theorem frames_glue (hU : (⨆ i, U i) = ⊤) (h : FrameTransition a b)
    (W : Y.Opens) (x : Γ(M, W)) :
    ∃! y : Γ(N, W), ∀ i : ι,
      restrictModule (V := W ⊓ U i) inf_le_left y =
        localTransfer a b i inf_le_right (restrictModule inf_le_left x) := by
  let Q : TopCat.Sheaf Ab (Y : TopCat.{u}) := ⟨N.presheaf, N.isSheaf⟩
  refine Q.existsUnique_gluing' (fun i => W ⊓ U i) W (fun _ => homOfLE inf_le_left)
    (interCover hU W) _ ?_
  intro i j
  change restrictModule inf_le_left (localTransfer a b i inf_le_right (restrictModule inf_le_left x)) =
    restrictModule inf_le_right (localTransfer a b j inf_le_right (restrictModule inf_le_left x))
  rw [localTransfer_restrict, localTransfer_restrict, restrictModule_comp, restrictModule_comp]
  exact localTransfer_agree a b h i j _ _ _

private def transferSections (hU : (⨆ i, U i) = ⊤) (h : FrameTransition a b)
    (W : Y.Opens) (x : Γ(M, W)) : Γ(N, W) :=
  Classical.choose (frames_glue a b hU h W x).exists

private theorem transferSections_spec (hU : (⨆ i, U i) = ⊤) (h : FrameTransition a b)
    (W : Y.Opens) (x : Γ(M, W)) (i : ι) :
    restrictModule (V := W ⊓ U i) inf_le_left (transferSections a b hU h W x) =
      localTransfer a b i inf_le_right (restrictModule inf_le_left x) :=
  Classical.choose_spec (frames_glue a b hU h W x).exists i

private theorem cover_ext (hU : (⨆ i, U i) = ⊤) {W : Y.Opens} {x y : Γ(N, W)}
    (h : ∀ i : ι, restrictModule (V := W ⊓ U i) inf_le_left x = restrictModule inf_le_left y) :
    x = y := by
  let Q : TopCat.Sheaf Ab (Y : TopCat.{u}) := ⟨N.presheaf, N.isSheaf⟩
  exact Q.eq_of_locally_eq' _ W (fun i => homOfLE inf_le_left) (interCover hU W) x y h

private def transfer (hU : (⨆ i, U i) = ⊤) (h : FrameTransition a b) : M ⟶ N where
  val :=
    { app := fun W => ModuleCat.ofHom
        { toFun := transferSections a b hU h W.unop
          map_add' := by
            intro x y
            apply cover_ext hU
            intro i
            rw [restrictModule_add, transferSections_spec, transferSections_spec, transferSections_spec,
              restrictModule_add, map_add]
          map_smul' := by
            intro (r : Γ(Y, W.unop)) (x : Γ(M, W.unop))
            apply cover_ext hU
            intro i
            change restrictModule inf_le_left (transferSections a b hU h W.unop ((r : Γ(Y, W.unop)) • x)) =
              restrictModule inf_le_left ((r : Γ(Y, W.unop)) • transferSections a b hU h W.unop x)
            rw [restrictModule_smul, transferSections_spec, transferSections_spec, restrictModule_smul,
              map_smul] }
      naturality := by
        intro V W k
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro (x : Γ(M, V.unop))
        let e : W.unop ≤ V.unop := k.unop.le
        change transferSections a b hU h W.unop (restrictModule e x) =
          restrictModule e (transferSections a b hU h V.unop x)
        apply cover_ext hU
        intro i
        have l := transferSections_spec a b hU h W.unop (restrictModule e x) i
        have r := congrArg (restrictModule (inf_le_inf_right (U i) e))
          (transferSections_spec a b hU h V.unop x i)
        rw [restrictModule_comp] at l
        rw [restrictModule_comp, localTransfer_restrict, restrictModule_comp] at r
        rw [restrictModule_comp]
        exact l.trans r.symm }


private theorem transfer_local (hU : (⨆ i, U i) = ⊤) (h : FrameTransition a b)
    (i : ι) {W : Y.Opens} (hW : W ≤ U i) (x : Γ(M, W)) :
    (transfer a b hU h).app W x = localTransfer a b i hW x := by
  have aux (V : Y.Opens) (hV : V ≤ W) (hi : V ≤ U i) (heq : V = W)
      (e : restrictModule hV (transferSections a b hU h W x) =
        localTransfer a b i hi (restrictModule hV x)) :
      transferSections a b hU h W x = localTransfer a b i hW x := by
    subst V
    simpa only [restrictModule_refl] using e
  exact aux _ inf_le_left inf_le_right (inf_eq_left.mpr hW)
    (transferSections_spec a b hU h W x i)

private def transferIso (hU : (⨆ i, U i) = ⊤) (h : FrameTransition a b) : M ≅ N := by
  have isIsoTransfer : IsIso (transfer a b hU h) := by
    apply isIso_of_locally_app
    intro x
    have hx : x ∈ (⨆ i, U i) := hU ▸ (show x ∈ (⊤ : Y.Opens) from trivial)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    refine ⟨U i, hi, fun W hW => ?_⟩
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have e : (fun x : Γ(M, W) => (transfer a b hU h).app W x) = localTransfer a b i hW :=
      funext (transfer_local a b hU h i hW)
    change Function.Bijective (fun x : Γ(M, W) => (transfer a b hU h).app W x)
    rw [e]
    exact (localTransfer a b i hW).bijective
  exact asIso (transfer a b hU h)

end GluingFrames

section SignedTwists

open private restrictModule_comp restrictModule_smul restrictRing_comp
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private isIso_sectionMap_iff tensorSection_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private unitExponent laurentMonomial laurentMonomial_add
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

variable {A : CommRingCat.{u}} {n : ℕ} {p : Pieces A n} {G : Gluing p}
local notation "I" => Fin (n + 1)
local notation "B" => polynomialAlgebra p
local notation "U" => topAffine A
private abbrev baseLine (p : Pieces A n) := twisting (Spec A) (polynomialAlgebra p)

variable (D : TwistingData G (baseLine p))

private def initialFrame (i : I) : Frame (baseLine p) (chart G {i}) where
  sec := frameOne D i
  isFrame := by
    let a : Frame (baseLine p) (standardOpen G U (coord p i)) :=
      ⟨restrictModule (standardOpen_le G U (coord p i)) (D.sections U (coord p i)),
        D.isFrame U (coord p i)⟩
    have e := (a.restrict (singleton_chart G i).le).isFrame
    rw [show (a.restrict (singleton_chart G i).le).sec = frameOne D i from restrictModule_comp _ _ _] at e
    exact e

private abbrev twistFrame (d : ℤ) (i : I) : Frame (modelTwist p d) (chart G {i}) :=
  (initialFrame D i).power d

private def transitionUnit (i j : I) {W : (P p).Opens} (hi : W ≤ chart G {i})
    (hj : W ≤ chart G {j}) : Γ(P p, W)ˣ := by
  have hi' := hi.trans (singleton_chart G i).le
  have hj' := hj.trans (singleton_chart G j).le
  have h := (SchemeFoundations.ProjTwistingLine.transitions (Spec A) B G U
    (coord p i) (coord p j) (coord p j)).1
  have e := h.map ((P p).presheaf.map (homOfLE (le_inf hi' hj')).op).hom
  change IsUnit (restrictRing (le_inf hi' hj')
    (restrictRing inf_le_left (chartRatio G U (coord p i) (coord p j)))) at e
  rw [restrictRing_comp] at e
  exact e.unit

private theorem transitionUnit_spec (i j : I) {W : (P p).Opens} (hi : W ≤ chart G {i})
    (hj : W ≤ chart G {j}) :
    (transitionUnit i j hi hj : Γ(P p, W)) =
      restrictRing (hi.trans (singleton_chart G i).le) (chartRatio G U (coord p i) (coord p j)) := by
  unfold transitionUnit
  exact IsUnit.unit_spec _

private theorem frameOne_change (i j : I) {W : (P p).Opens} (hi : W ≤ chart G {i})
    (hj : W ≤ chart G {j}) :
    restrictModule hj (initialFrame D j).sec =
      (transitionUnit i j hi hj : Γ(P p, W)) • restrictModule hi (initialFrame D i).sec := by
  rw [transitionUnit_spec]
  change restrictModule hj (frameOne D j) =
    restrictRing _ (chartRatio G U (coord p i) (coord p j)) • restrictModule hi (frameOne D i)
  unfold frameOne
  rw [restrictModule_comp, restrictModule_comp]
  have e := congrArg (restrictModule (hi.trans (singleton_chart G i).le))
    (D.value U (coord p i) (coord p j))
  rw [restrictModule_smul, restrictModule_comp, restrictModule_comp] at e
  exact e

private theorem twistFrame_change (d : ℤ) (i j : I) {W : (P p).Opens}
    (hi : W ≤ chart G {i}) (hj : W ≤ chart G {j}) :
    restrictModule hj (twistFrame D d j).sec =
      (↑(transitionUnit i j hi hj ^ d) : Γ(P p, W)) •
        restrictModule hi (twistFrame D d i).sec := by
  rw [(initialFrame D j).restrict_power, (initialFrame D i).restrict_power]
  exact ((initialFrame D i).restrict hi).power_change ((initialFrame D j).restrict hj)
    (transitionUnit i j hi hj) (frameOne_change D i j hi hj) d

private def monomialUnits (R : Type u) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    Multiplicative (ι → ℤ) →* (LaurentPolynomial R ι)ˣ where
  toFun x :=
    { val := laurentMonomial x.toAdd
      inv := laurentMonomial (-x.toAdd)
      val_inv := by rw [← laurentMonomial_add, add_neg_cancel]; rfl
      inv_val := by rw [← laurentMonomial_add, neg_add_cancel]; rfl }
  map_one' := by ext1; rfl
  map_mul' x y := by
    apply Units.ext
    exact laurentMonomial_add x.toAdd y.toAdd

private theorem laurentFrame_change {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∈ s)
    (r : (RingOn A s)ˣ) (hr : (r : RingOn A s) = coordinateRatio j i hi) (d : ℤ) :
    (↑(r ^ d) : RingOn A s).val * (twistGenerator (A := A) hi d).val =
      (twistGenerator (A := A) hj d).val := by
  let f := (laurentChartRing A s).val.toMonoidHom
  have e : Units.map f r = monomialUnits A I (Multiplicative.ofAdd (unitExponent j - unitExponent i)) := by
    apply Units.ext
    exact congrArg Subtype.val hr
  change (↑(Units.map f (r ^ d)) : LaurentPolynomial A I) *
    laurentMonomial (d • unitExponent i) = laurentMonomial (d • unitExponent j)
  rw [map_zpow, e, ← map_zpow]
  change laurentMonomial (d • (unitExponent j - unitExponent i)) *
    laurentMonomial (d • unitExponent i) = laurentMonomial (d • unitExponent j)
  rw [← laurentMonomial_add, smul_sub, sub_add_cancel]

variable (C : ChartCoordinates G)

private abbrev chartIncl {s : Finset I} {i : I} (hi : i ∈ s) : chart G s ≤ chart G {i} :=
  C.antitone (Finset.singleton_subset_iff.mpr hi)

private theorem changeUnit_coordinate {s : Finset I} {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    C.ringEquiv ⟨i, hi⟩ (transitionUnit i j (chartIncl C hi) (chartIncl C hj) : Γ(P p, chart G s)) =
      coordinateRatio j i hi := by
  rw [transitionUnit_spec, ← restrictRing_comp (chartIncl C hi) (singleton_chart G i).le]
  rw [C.restrict (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i), C.ratio]
  exact laurentChartRestrict_coordinateRatio _ _ _ _

private def sectionsEquiv (d : ℤ) {s : Finset I} (hs : s.Nonempty) :
    ChartLinearEquiv (C.ringEquiv hs) (Γ(modelTwist p d, chart G s)) (ModuleOn A s d) := by
  let i := hs.choose
  let hi : i ∈ s := hs.choose_spec
  let e := ((twistFrame D d i).linear (chartIncl C hi)).symm
  let f := C.ringEquiv hs
  let t := twistTrivialization (A := A) hi d
  exact
    { toLinearMap := {
        toFun := fun m => t (f (e m))
        map_add' := fun m x => by simp only [map_add]
        map_smul' := by
          intro (r : Γ(P p, chart G s)) (m : Γ(modelTwist p d, chart G s))
          have h : f (e (r • m)) = f r * f (e m) := by
            rw [e.map_smul]
            exact f.map_mul _ _
          exact (congrArg t h).trans (t.map_smul (f r) (f (e m))) }
      bijective := t.bijective.comp (f.bijective.comp e.bijective) }

private theorem sectionsEquiv_chosen (d : ℤ) {s : Finset I} (hs : s.Nonempty) :
    (sectionsEquiv D C d hs).toLinearMap
      (restrictModule (chartIncl C hs.choose_spec) (twistFrame D d hs.choose).sec) =
        twistGenerator hs.choose_spec d := by
  let f := (twistFrame D d hs.choose).linear (chartIncl C hs.choose_spec)
  have e : f 1 = restrictModule (chartIncl C hs.choose_spec) (twistFrame D d hs.choose).sec :=
    by rw [Frame.linear_apply, one_smul]
  change twistTrivialization (A := A) hs.choose_spec d
    (C.ringEquiv hs (f.symm _)) = _
  rw [← e, LinearEquiv.symm_apply_apply, map_one, twistTrivialization_apply, one_smul]

private theorem sectionsEquiv_frame (d : ℤ) {s : Finset I} (hs : s.Nonempty) {j : I} (hj : j ∈ s) :
    (sectionsEquiv D C d hs).toLinearMap
      (restrictModule (chartIncl C hj) (twistFrame D d j).sec) = twistGenerator hj d := by
  let r := transitionUnit hs.choose j (chartIncl C hs.choose_spec) (chartIncl C hj)
  have e := twistFrame_change D d hs.choose j (chartIncl C hs.choose_spec) (chartIncl C hj)
  rw [e, LinearMap.map_smulₛₗ, sectionsEquiv_chosen]
  let T := Units.map (C.ringEquiv hs).toRingHom.toMonoidHom r
  have hT : (T : RingOn A s) = coordinateRatio j hs.choose hs.choose_spec :=
    changeUnit_coordinate C hs.choose_spec hj
  have hV : (C.ringEquiv hs) (↑(r ^ d) : Γ(P p, chart G s)) = (↑(T ^ d) : RingOn A s) := by
    exact congrArg Units.val (map_zpow (Units.map (C.ringEquiv hs).toRingHom.toMonoidHom) r d)
  apply Subtype.ext
  change ((C.ringEquiv hs) (↑(r ^ d) : Γ(P p, chart G s))).val *
    (twistGenerator (A := A) hs.choose_spec d).val = (twistGenerator (A := A) hj d).val
  rw [hV]
  exact laurentFrame_change hs.choose_spec hj T hT d

private theorem sectionsEquiv_restrict (d : ℤ) {s t : Finset I} (hst : s ⊆ t)
    (hs : s.Nonempty) (m : Γ(modelTwist p d, chart G s)) :
    (sectionsEquiv D C d (hs.mono hst)).toLinearMap (restrictModule (C.antitone hst) m) =
      (ChartModules.twist (A := A) d).res hst ((sectionsEquiv D C d hs).toLinearMap m) := by
  let i := hs.choose
  let hi : i ∈ s := hs.choose_spec
  obtain ⟨r, rfl⟩ := ((twistFrame D d i).linear (chartIncl C hi)).surjective m
  rw [Frame.linear_apply, restrictModule_smul, restrictModule_comp, LinearMap.map_smulₛₗ,
    LinearMap.map_smulₛₗ, sectionsEquiv_frame D C d (hs.mono hst) (hst hi), sectionsEquiv_frame D C d hs hi]
  have h := C.restrict hst hs r
  change (C.ringEquiv (hs.mono hst)).toRingHom (restrictRing (C.antitone hst) r) =
    (laurentChartRestrict hst) (C.ringEquiv hs r) at h
  rw [h, ChartModules.res_smul, ChartModules.twist_res_generator]
  rfl

private theorem mulFrameTransition (d e : ℤ) :
    FrameTransition (fun i => (twistFrame D d i).tensor (twistFrame D e i))
      (fun i => twistFrame D (d + e) i) := by
  intro i j W hi hj
  let r := transitionUnit i j hi hj
  refine ⟨(↑(r ^ (d + e)) : Γ(P p, W)), ?_, twistFrame_change D (d + e) i j hi hj⟩
  change restrictSection (homOfLE hj) (tensorSection _ _ _ _ _) =
    (↑(r ^ (d + e)) : Γ(P p, W)) • restrictSection (homOfLE hi) (tensorSection _ _ _ _ _)
  have ej := LineBundles.restrictSection_tensorSection (homOfLE hj)
    (twistFrame D d j).sec (twistFrame D e j).sec
  have ei := LineBundles.restrictSection_tensorSection (homOfLE hi)
    (twistFrame D d i).sec (twistFrame D e i).sec
  refine ej.trans (?_ : _ = _)
  refine Eq.trans ?_ (congrArg (fun z => (↑(r ^ (d + e)) : Γ(P p, W)) • z) ei.symm)
  change tensorSection _ _ W (restrictModule hj (twistFrame D d j).sec)
    (restrictModule hj (twistFrame D e j).sec) = _
  rw [twistFrame_change D d i j hi hj, twistFrame_change D e i j hi hj]
  refine (tensorSection_smul W _ _ _ _).trans ?_
  rw [zpow_add, Units.val_mul]
  rfl

private def twistMul (d e : ℤ) :
    tensor (modelTwist p d) (modelTwist p e) ≅ modelTwist p (d + e) :=
  transferIso (fun i => (twistFrame D d i).tensor (twistFrame D e i))
    (fun i => twistFrame D (d + e) i) C.cover (mulFrameTransition D d e)

private theorem sectionsEquiv_linear_val (d : ℤ) {s : Finset I} (hs : s.Nonempty) {i : I}
    (hi : i ∈ s) (r : Γ(P p, chart G s)) :
    ((sectionsEquiv D C d hs).toLinearMap ((twistFrame D d i).linear (chartIncl C hi) r)).val =
      (C.ringEquiv hs r).val * laurentMonomial (d • unitExponent i) := by
  rw [Frame.linear_apply, LinearMap.map_smulₛₗ, sectionsEquiv_frame D C d hs hi]
  rfl

private theorem twistMul_on_frames (d e : ℤ) {s : Finset I} {i : I} (hi : i ∈ s)
    (r t : Γ(P p, chart G s)) :
    (twistMul D C d e).hom.app (chart G s)
      (tensorSection _ _ _ ((twistFrame D d i).linear (chartIncl C hi) r)
        ((twistFrame D e i).linear (chartIncl C hi) t)) =
      (twistFrame D (d + e) i).linear (chartIncl C hi) (r * t) := by
  let h := chartIncl C hi
  let a := twistFrame D d i
  let b := twistFrame D e i
  let c := twistFrame D (d + e) i
  have hxy : tensorSection _ _ (chart G s) (a.linear h r) (b.linear h t) =
      (a.tensor b).linear h (r * t) := by
    rw [a.linear_apply, b.linear_apply, Frame.linear_apply]
    refine (tensorSection_smul (chart G s) r t _ _).trans ?_
    exact congrArg (fun z => (r * t) • z)
      (LineBundles.restrictSection_tensorSection (homOfLE h) a.sec b.sec).symm
  let φ := (twistMul D C d e).hom.app (chart G s)
  change φ (tensorSection _ _ _ (a.linear h r) (b.linear h t)) = c.linear h (r * t)
  refine (congrArg (fun z => φ z) hxy).trans ?_
  have E := transfer_local (fun j => (twistFrame D d j).tensor (twistFrame D e j))
    (fun j => twistFrame D (d + e) j) C.cover (mulFrameTransition D d e) i h
    ((a.tensor b).linear h (r * t))
  refine E.trans ?_
  change c.linear h (((a.tensor b).linear h).symm ((a.tensor b).linear h (r * t))) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem twistMul_monomials (d e : ℤ) {s : Finset I} (hs : s.Nonempty)
    (x : Γ(modelTwist p d, chart G s)) (y : Γ(modelTwist p e, chart G s)) :
    ((sectionsEquiv D C (d + e) hs).toLinearMap
      ((twistMul D C d e).hom.app (chart G s) (tensorSection _ _ _ x y))).val =
      ((sectionsEquiv D C d hs).toLinearMap x).val * ((sectionsEquiv D C e hs).toLinearMap y).val := by
  let i := hs.choose
  let hi : i ∈ s := hs.choose_spec
  obtain ⟨r, rfl⟩ := ((twistFrame D d i).linear (chartIncl C hi)).surjective x
  obtain ⟨t, rfl⟩ := ((twistFrame D e i).linear (chartIncl C hi)).surjective y
  rw [twistMul_on_frames D C d e hi r t, sectionsEquiv_linear_val D C (d + e) hs hi,
    sectionsEquiv_linear_val D C d hs hi, sectionsEquiv_linear_val D C e hs hi,
    map_mul, add_smul, laurentMonomial_add]
  exact mul_mul_mul_comm _ _ _ _

private def allTwistCoordinates : TwistCoordinates C D where
  dualMap i := (initialFrame D i).dualMap
  dualMap_value i := (initialFrame D i).dual_value
  isFrame i d :=
    Eq.mp (congrArg (fun z => IsIso (sectionMap z)) ((initialFrame D i).power_sec d))
      (twistFrame D d i).isFrame
  sections := sectionsEquiv D C
  frame := by
    intro d s i hi
    let a := initialFrame D i
    have e := a.power_sec d
    exact (congrArg (fun z => (sectionsEquiv D C d (s := s) ⟨i, hi⟩).toLinearMap
      (restrictModule (chartIncl C hi) z)) e.symm).trans (sectionsEquiv_frame D C d _ hi)
  restrict := sectionsEquiv_restrict D C
  mulIso := twistMul D C
  mul := twistMul_monomials D C

end SignedTwists

private theorem polynomialGenerated {A : CommRingCat.{u}} {n : ℕ} (p : Pieces A n) :
    Specs.SchemeFoundations.ProjTwistingLine.GeneratedInDegreeOne (polynomialAlgebra p) := by
  intro U
  rw [eq_top_iff]
  intro f hf
  clear hf
  change MvPolynomial (Fin (n + 1)) Γ(Spec A, U.1) at f
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩ :
      (polynomialAlgebra p).grading U.1 0)
  | add x y hx hy => exact add_mem hx hy
  | mul_X x i hx =>
    exact mul_mem hx (Algebra.subset_adjoin ⟨⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X _ _⟩, rfl⟩)

theorem twistCoordinates : TwistStatement.{u} := by
  intro A n p
  obtain ⟨hL, G, hG, ⟨D⟩⟩ :=
    SchemeFoundations.ProjTwistingLine.construction (Spec A) (polynomialAlgebra p)
      (polynomialGenerated p)
  exact ⟨fun d => SchemeFoundations.LineBundles.powerIsLineBundle _ _ hL d,
    G, hG, D, coordinates G, ⟨allTwistCoordinates D (coordinates G)⟩⟩

private theorem singleIndexConstants_bijective (A : CommRingCat.{u}) :
    Function.Bijective (algebraMap A (RingOn A ({0} : Finset (Fin 1)))) := by
  classical
  constructor
  · intro a b h
    have e := congrArg (fun z : RingOn A ({0} : Finset (Fin 1)) => z.val.coeff 0) h
    change (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) a).coeff 0 =
      (AddMonoidAlgebra.single (0 : Fin 1 → ℤ) b).coeff 0 at e
    simpa only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using e
  · intro z
    refine ⟨z.val.coeff 0, Subtype.ext ?_⟩
    change AddMonoidAlgebra.single (0 : Fin 1 → ℤ) (z.val.coeff 0) = z.val
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro v
    by_cases h : v = 0
    · subst v
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · have hv : z.val.coeff v = 0 := by
        by_contra hn
        have e := (z.property v hn).1
        rw [Fin.sum_univ_one] at e
        exact h (funext fun j => by rw [Subsingleton.elim j 0]; exact e)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h, hv]

open private restrictModule_refl from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

theorem dimensionZero : DimensionZeroStatement.{u} := by
  intro A p G
  have h : (⨆ i : Fin 1, chart G {i}) = chart G {0} := by
    apply le_antisymm
    · exact iSup_le fun i => (Subsingleton.elim i (0 : Fin 1)) ▸ le_rfl
    · exact le_iSup (fun i : Fin 1 => chart G {i}) 0
  let e := RingEquiv.ofBijective _ (singleIndexConstants_bijective A)
  refine ⟨h.symm.trans (chartCover G), e.symm, e.symm_apply_apply, ?_⟩
  intro C D T d
  let h0 : (0 : Fin 1) ∈ ({0} : Finset (Fin 1)) := Finset.mem_singleton_self 0
  let hs : ({0} : Finset (Fin 1)).Nonempty := Finset.singleton_nonempty 0
  let E := (T.sections d hs).toLinearMap
  let F := twistTrivialization (A := A) h0 d
  refine ⟨{ toLinearMap := {
              toFun := fun m => e.symm (F.symm (E m))
              map_add' := fun x y => by simp only [map_add]
              map_smul' := by
                intro (r : Γ(P p, chart G {0})) (m : Γ(modelTwist p d, chart G {0}))
                have he := E.map_smulₛₗ r m
                have hf := F.symm.map_smul (C.ringEquiv hs r) (E m)
                exact (congrArg (fun z => e.symm (F.symm z)) he).trans
                  ((congrArg e.symm hf).trans (e.symm.map_mul _ _)) }
            bijective := e.symm.bijective.comp (F.symm.bijective.comp (T.sections d hs).bijective) }, ?_⟩
  have hf := T.frame d h0
  let z : Γ(modelTwist p d, chart G {0}) := signedFrame (frameOne D 0)
    ((homToSheaf _ _).app (op (chart G {0})) (T.dualMap 0)) d
  change E (restrictModule (le_refl _) z) = twistGenerator h0 d at hf
  rw [restrictModule_refl] at hf
  change e.symm (F.symm (E z)) = 1
  have hg : F 1 = twistGenerator (A := A) h0 d := by simp [F]
  rw [hf, ← hg, LinearEquiv.symm_apply_apply, map_one]

end
end SchemeFoundations.ProjectiveTwistSheaves
