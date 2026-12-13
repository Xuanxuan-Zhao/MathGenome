import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingDualizingSheaf
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineDegreeAndTwists
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DegreeOfCurvePullback
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory
open SchemeFoundations
open SchemeFoundations.LineBundleSpecs (unit IsLineBundle)
open SchemeFoundations.Specs.IntegralCurves (NormalProperCurve genericStalkMap)
open Specs.SchemeFoundations.AffineCoverCohomology (sectionCohomologyIso)
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.CurveDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private lineBundle_quasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
open private degree_eq_cartierDegree cartierDegree_eq_cycleDegree from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VeryAmpleDegreeOnCurves

variable {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}

theorem normalComparison (C : NormalProperCurve k) (L : LineBundle C.scheme)
    (D : CartierDiv C.scheme) (e : associatedModule D ≅ L.val) :
    lineBundleDegree C.structureMap L = cartierDegree C.structureMap D :=
  degree_eq_cartierDegree C L D e

theorem normalAdditive (C : NormalProperCurve k) (L M : LineBundle C.scheme)
    (h : IsLineBundle (tensor L.val M.val)) :
    lineBundleDegree C.structureMap ⟨_, h⟩ =
      lineBundleDegree C.structureMap L + lineBundleDegree C.structureMap M := by
  obtain ⟨G, _, ht, d, hd, _⟩ := CurveDivisorDegree.picardDegree C
  let := G
  exact (hd ⟨_, h⟩).symm.trans (by
    rw [← ht L M h, ofMul_mul, map_add, hd, hd]
    rfl)

private theorem extendRank [Algebra k K] (V : ModuleCat.{u} k) :
    Module.finrank K ((ModuleCat.extendScalars.{u} (algebraMap k K)).obj V) =
      Module.finrank k V := by
  let := (algebraMap k K).toAlgebra
  change Module.finrank K (K ⊗[k] V) = _
  exact Module.finrank_baseChange ..

theorem dimensionExtension [Algebra k K] (p : X ⟶ Spec (.of k)) [IsProper p]
    (F : X.Modules) (hF : F.IsQuasicoherent) (i : ℕ) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    cohomologyDimension (structureMap (Over.mk p) g)
      ((moduleBaseChange (Over.mk p) g).obj F) i = cohomologyDimension p F i := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let : IsSeparated (Over.mk p).hom := inferInstanceAs (IsSeparated p)
  let : CompactSpace (Over.mk p).left := QuasiCompact.compactSpace_of_compactSpace p
  have hf : (algebraMap k K).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  obtain ⟨e, _⟩ := SeparatedCohomologyLocalization.flatBaseChange
    (algebraMap k K) hf (Over.mk p) F hF i
  let a := (sectionCohomologyIso p i).app F
  let b := (sectionCohomologyIso (structureMap (Over.mk p) g) i).app
    ((moduleBaseChange (Over.mk p) g).obj F)
  exact (e ≪≫ b).toLinearEquiv.finrank_eq.symm.trans
    ((extendRank (K := K) _).trans a.toLinearEquiv.finrank_eq)

theorem fieldExtension : Specs.GeoVolumeTwo.CurveDegree.fieldExtension.{u} := by
  intro k K _ _ _ X p _ L g h
  apply congrArg₂ (· - · : ℤ → ℤ → ℤ)
  · apply finsum_congr
    intro i
    exact congrArg (fun n : ℕ => (-1 : ℤ)^i * (n : ℤ))
      (dimensionExtension (K := K) p L.val (lineBundle_quasicoherent L.property) i)
  · apply finsum_congr
    intro i
    obtain ⟨e⟩ := LineBundles.pullbackUnit (projection (Over.mk p) g)
    let a := (baseCohomology (structureMap (Over.mk p) g) ⊤ i).mapIso e
    exact congrArg (fun n : ℕ => (-1 : ℤ)^i * (n : ℤ))
      (a.toLinearEquiv.finrank_eq.symm.trans (dimensionExtension (K := K) p (unit X)
        (lineBundle_quasicoherent (LineBundles.unitIsLineBundle X)) i))

theorem normalPullback (C B : NormalProperCurve k) (f : C.scheme ⟶ B.scheme)
    [IsDominant f] (hf : f ≫ B.structureMap = C.structureMap)
    (L : LineBundle B.scheme) (h : IsLineBundle ((modulePullback f).obj L.val)) :
    letI := (genericStalkMap f).hom.toAlgebra
    lineBundleDegree C.structureMap ⟨_, h⟩ =
      (Module.finrank B.scheme.functionField C.scheme.functionField : ℤ) *
        lineBundleDegree B.structureMap L := by
  obtain ⟨D, ⟨e⟩⟩ := CartierPicard.representsLineBundles B.scheme L
  obtain ⟨p, hp, he⟩ := CartierAndWeilDivisors.cartierPullback f
  obtain ⟨_, q, hq, hd⟩ := DegreeOfCurvePullback.divisorPullback C B f hf
    ((IntegralCurves.dominant_iff_nonconstant C B f hf).mp inferInstance)
  have eq : p D = q D := by
    apply Additive.toMul.injective
    apply Subtype.ext
    funext x
    obtain ⟨U, hx, a, ha⟩ := CartierAndWeilDivisors.exists_equation D (f x.val)
    exact (hp D U a ha ⟨x.val, hx⟩).trans (hq D U a ha ⟨x.val, hx⟩).symm
  have ep := (he D).some.symm ≪≫ (modulePullback f).mapIso e
  rw [eq] at ep
  rw [normalComparison B L D e, normalComparison C _ _ ep,
    GeoVolumeTwo.cartierDegree, cartierDegree_eq_cycleDegree C, GeoVolumeTwo.cartierDegree, cartierDegree_eq_cycleDegree B]
  exact ((hd D _ (fun _ _ ha => CartierWeilComparison.toWeil_equation ha)).2 _
    (fun _ _ ha => CartierWeilComparison.toWeil_equation ha)).2

open private normalization_dimension normalization_fibreOrders residueDegree_comp
  finsum_eq_finsum_fibres from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private fiberOrder fiberOrder_equation from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
open Specs.SchemeFoundations.IntegralSchemeNormalization (normalization fromNormalization)
open SchemeFoundations.DivisorSpecs (weilCoefficient HasEquation)
open SchemeFoundations.CartierWeilComparison (toWeil toWeil_equation)

theorem weightedDegree [IsIntegral X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (.of k)) (D : CartierDiv X) :
    cartierDegree p D = ∑ᶠ x : X, (p.residueDegree x : ℤ) * weilCoefficient (toWeil X D) x := by
  apply finsum_congr
  intro x
  rw [nsmul_eq_mul]
  congr 1
  let a := D.toMul.val ⟨x, trivial⟩
  change Scheme.ord a.out.val x = (fiberOrder x a).toAdd
  rw [← fiberOrder_equation x a.out, show DivisorSpecs.equationClass x a.out = a from
    Quotient.out_eq a]

theorem normalizedComparison [IsIntegral X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (.of k)) [IsProper p] (hc : IsIntegralCurve p)
    (D : CartierDiv X) (L : LineBundle X) (e : associatedModule D ≅ L.val)
    (h : IsLineBundle ((modulePullback (fromNormalization X)).obj L.val)) :
    lineBundleDegree (fromNormalization X ≫ p) ⟨_, h⟩ = cartierDegree p D := by
  let ν := fromNormalization X
  let N := normalization X
  obtain ⟨hn, hi, hf, hs, _⟩ := FiniteNormalizationTheorem.finiteNormalization k X p
  let : IsIntegral N := hi
  let : IsFinite ν := hf
  let : IsDominant ν := ⟨hs.denseRange⟩
  let : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ p)
  let : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace (ν ≫ p)
  have hd : topologicalKrullDim N = 1 := (normalization_dimension p hs).trans hc.2.2.2
  let C : NormalProperCurve k :=
    { scheme := N, structureMap := ν ≫ p, isCurve := ⟨hi, inferInstance, inferInstance, hd⟩, normal := hn }
  obtain ⟨q, hq, he⟩ := CartierAndWeilDivisors.cartierPullback ν
  refine (normalComparison C ⟨_, h⟩ (q D)
    ((he D).some.symm ≪≫ (modulePullback ν).mapIso e)).trans ?_
  change cartierDegree (ν ≫ p) (q D) = _
  rw [weightedDegree, weightedDegree]
  have hv := (toWeil N (q D)).val.finite_support
  rw [finsum_eq_finsum_fibres ν (fun x => ((ν ≫ p).residueDegree x : ℤ) * weilCoefficient (toWeil N (q D)) x) (hv.subset (fun x hx hz => hx (mul_eq_zero_of_right _ hz)))]
  apply finsum_congr
  intro y
  obtain ⟨U, hy, a, ha⟩ := CartierAndWeilDivisors.exists_equation D y
  rw [toWeil_equation ha ⟨y, hy⟩, normalization_fibreOrders p hc.2.2.2 hd a y]
  have hlocal (x : {x : N // ν x = y}) :
      weilCoefficient (toWeil N (q D)) x.val =
        Scheme.ord (genericStalkMap ν a.val) x.val :=
    toWeil_equation (hq D U a ha) ⟨x.val, show ν x.val ∈ U from x.property.symm ▸ hy⟩
  rw [mul_finsum']
  · apply finsum_congr
    intro x
    rw [hlocal, residueDegree_comp, Nat.cast_mul, mul_assoc, x.property]
  · apply (hv.preimage Subtype.val_injective.injOn).subset
    intro x hx hz
    exact hx (mul_eq_zero_of_right _ ((hlocal x).symm.trans hz))

open private map_apply_eq_finsum pointDim_eq_iff_coheight_eq from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private generic_of_map_generic coheight_eq_one_of_ne_generic order_generic_eq_zero ord_pow from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open SchemeFoundations.ChowCycleSpecs (pointDim)
open TopologicalSpace

variable {Y : Scheme.{u}}

theorem orderSum [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (p : Y ⟶ Spec (.of k)) [IsProper p] (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (hx : topologicalKrullDim X = 1) (hy : topologicalKrullDim Y = 1)
    (a : Y.functionFieldˣ) (y : Y) :
    letI := (genericStalkMap f).hom.toAlgebra
    (∑ᶠ x : {x : X // f x = y}, (f.residueDegree x.val : ℤ) *
      Scheme.ord (genericStalkMap f a.val) x.val) =
      (Module.finrank Y.functionField X.functionField : ℤ) * Scheme.ord a.val y := by
  classical
  let := (genericStalkMap f).hom.toAlgebra
  have hd := hx.trans hy.symm
  obtain ⟨hfin, hn⟩ := ProperPushforwardOnChow.pushPrincipalNorm p f hd
  let b := Units.map (genericStalkMap f).hom.toMonoidHom a
  let D := CartierAndWeilDivisors.principalWeil X (Additive.ofMul b)
  have H := hn b D (fun _ => rfl) y
  rw [map_apply_eq_finsum, show b.val = algebraMap Y.functionField X.functionField a.val from rfl,
    Algebra.norm_algebraMap, ord_pow] at H
  refine Eq.trans ?_ H
  apply finsum_congr
  intro x
  change _ = (AlgebraicCycle.mapCoeff f pointDim pointDim x.val : ℤ) *
    Scheme.ord (genericStalkMap f a.val) x.val
  by_cases he : x.val = genericPoint X
  · rw [he, order_generic_eq_zero, mul_zero, mul_zero]
  have hdim : pointDim x.val = pointDim (f x.val) :=
    (pointDim_eq_iff_coheight_eq p f hd x.val).2
      ((coheight_eq_one_of_ne_generic hx he).trans
        (coheight_eq_one_of_ne_generic hy (mt (generic_of_map_generic hx hy f x.val) he)).symm)
  simp only [AlgebraicCycle.mapCoeff, hdim, ite_true]

theorem cartierPullbackDegree [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (p : Y ⟶ Spec (.of k)) [IsProper p] (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (hx : topologicalKrullDim X = 1) (hy : topologicalKrullDim Y = 1)
    (D : CartierDiv Y) (E : CartierDiv X)
    (he : ∀ U a, HasEquation D U a → HasEquation E (f ⁻¹ᵁ U)
      (Units.map (DivisorSpecs.functionFieldPullback f).toMonoidHom a)) :
    letI := (genericStalkMap f).hom.toAlgebra
    cartierDegree (f ≫ p) E =
      (Module.finrank Y.functionField X.functionField : ℤ) * cartierDegree p D := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ p)
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have hv := (toWeil X E).val.finite_support
  rw [weightedDegree, weightedDegree, mul_finsum',
    finsum_eq_finsum_fibres f (fun x => ((f ≫ p).residueDegree x : ℤ) *
      weilCoefficient (toWeil X E) x) (hv.subset (fun x hx hz => hx (mul_eq_zero_of_right _ hz)))]
  · apply finsum_congr
    intro y
    obtain ⟨U, hu, a, ha⟩ := CartierAndWeilDivisors.exists_equation D y
    rw [toWeil_equation ha ⟨y, hu⟩, mul_left_comm, ← orderSum p f hx hy a y]
    have hlocal (x : {x : X // f x = y}) :
        weilCoefficient (toWeil X E) x.val = Scheme.ord (genericStalkMap f a.val) x.val :=
      toWeil_equation (he U a ha) ⟨x.val, show f x.val ∈ U from x.property.symm ▸ hu⟩
    rw [mul_finsum']
    · apply finsum_congr
      intro x
      rw [hlocal, residueDegree_comp, Nat.cast_mul, mul_assoc, x.property]
    · apply (hv.preimage Subtype.val_injective.injOn).subset
      intro x hx hz
      exact hx (mul_eq_zero_of_right _ ((hlocal x).symm.trans hz))
  · exact (toWeil Y D).val.finite_support.subset fun _ hx hz => hx (mul_eq_zero_of_right _ hz)

theorem cartierDegreeAdd [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (p : X ⟶ Spec (.of k)) (D E : CartierDiv X) :
    cartierDegree p (D + E) = cartierDegree p D + cartierDegree p E := by
  have h (A : CartierDiv X) :
      cartierDegree p A = AlgebraicCycle.degree p (toWeil X A).val := by
    rw [weightedDegree, AlgebraicCycle.degree_apply]
    exact finsum_congr fun _ => (nsmul_eq_mul _ _).symm
  rw [h, h, h, map_add]
  exact map_add (AlgebraicCycle.degree p) _ _

namespace Reduction
open Specs.GeoVolumeTwo.CurveDegree

theorem comparison_iff_normalization :
    comparison.{u} ↔ Specs.GeoVolumeTwo.CurveDegree.normalization.{u} := by
  constructor
  · intro H k _ X _ p _ hc L h
    let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    obtain ⟨D, ⟨e⟩⟩ := CartierPicard.representsLineBundles X L
    exact (normalizedComparison p hc D L e h).trans (H p hc D L ⟨e⟩).symm
  · intro H k _ X _ _ p _ hc D L he
    have h := LineBundles.pullbackIsLineBundle (fromNormalization X) _ L.property
    exact (H p hc L h).symm.trans (normalizedComparison p hc D L he.some h)

theorem additive_of_comparison (H : comparison.{u}) : additive.{u} := by
  intro k _ X p _ hc L M h
  let : IsIntegral X := hc.1
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨D, ⟨e⟩⟩ := CartierPicard.representsLineBundles X L
  obtain ⟨E, ⟨d⟩⟩ := CartierPicard.representsLineBundles X M
  obtain ⟨i, _⟩ := CartierAndWeilDivisors.associatedTensor X D E
  rw [H p hc (D + E) ⟨_, h⟩ ⟨i.symm ≪≫ LineBundles.tensorIso e d⟩,
    H p hc D L ⟨e⟩, H p hc E M ⟨d⟩, cartierDegreeAdd]

theorem finitePullback_of_comparison (H : comparison.{u}) : finitePullback.{u} := by
  intro k _ X Y _ _ p _ q _ hp hq f _ _ hf L h
  subst p
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ q)
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  obtain ⟨D, ⟨e⟩⟩ := CartierPicard.representsLineBundles Y L
  obtain ⟨t, ht, he⟩ := CartierAndWeilDivisors.cartierPullback f
  rw [H q hq D L ⟨e⟩, H (f ≫ q) hp (t D) ⟨_, h⟩
    ⟨(he D).some.symm ≪≫ (modulePullback f).mapIso e⟩]
  exact cartierPullbackDegree q f hp.2.2.2 hq.2.2.2 D (t D) (ht D)

end Reduction

open private cohomologyPushforward pushforwardEquiv lowerEquiv from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineDegreeAndTwists
open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model modelTwist)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison Upper Lower)

private def χ (p : X ⟶ Spec (.of k)) (F : X.Modules) : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ)^i * (cohomologyDimension p F i : ℤ)

private theorem chiPullback (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    (f : X ≅ Y) (hf : f.hom ≫ q = p) (F : X.Modules) (G : Y.Modules)
    (e : (modulePullback f.hom).obj G ≅ F) : χ q G = χ p F := by
  subst p
  let P := Scheme.Modules.pushforward f.hom
  let : P.IsEquivalence := (pushforwardEquiv f).isEquivalence_functor
  let a := (Scheme.Modules.pullbackPushforwardAdjunction f.hom).unit.app G
  let b : G ≅ P.obj F := asIso a ≪≫ P.mapIso e
  apply finsum_congr
  intro i
  let c := (baseCohomology q ⊤ i).mapIso b ≪≫ (cohomologyPushforward f q F i).symm
  exact congrArg (fun n : ℕ => (-1 : ℤ)^i * (n : ℤ)) c.toLinearEquiv.finrank_eq

private theorem chiTwist (M : ProjectiveComparison (CommRingCat.of k) 1) (d : ℕ) :
    χ (Model M.p).hom (modelTwist M.p d) = (d : ℤ) + 1 := by
  let := Fintype.ofEquiv (Fin (d + 1)) (lowerEquiv d).symm
  have hr : cohomologyDimension (Model M.p).hom (modelTwist M.p d) 0 = d + 1 := by
    unfold cohomologyDimension
    exact (M.lower d).finrank_eq.trans (by
      rw [Module.finrank_finsupp_self, Fintype.card_congr (lowerEquiv d), Fintype.card_fin])
  have hz (i : ℕ) (hi : i ≠ 0) :
      cohomologyDimension (Model M.p).hom (modelTwist M.p d) i = 0 := by
    have h : Limits.IsZero (Specs.SchemeFoundations.ProjectiveTwistCohomology.H M.p d i) := by
      by_cases he : i = 1
      · subst i
        let : IsEmpty (Upper 1 d) := ⟨fun a => by
          have ha := a.property.resolve_left (by decide)
          have h₀ := ha 0
          have h₁ := ha 1
          have hs := a.val.property
          rw [Fin.sum_univ_two] at hs
          omega⟩
        let : Subsingleton (Upper 1 d →₀ k) :=
          ⟨fun _ _ => Finsupp.ext fun i => isEmptyElim i⟩
        exact ModuleCat.isZero_iff_subsingleton.mpr (M.upper d).injective.subsingleton
      · exact M.vanishes i d hi he
    let := ModuleCat.isZero_iff_subsingleton.mp h
    exact Module.finrank_zero_of_subsingleton
  unfold χ
  rw [finsum_eq_single _ 0 (fun i hi => by simp [hz i hi]), hr]
  simp

theorem projectiveLine : Specs.GeoVolumeTwo.CurveDegree.projectiveLine.{u} := by
  intro k _ C q h
  obtain ⟨M⟩ := ProjectiveTwistCohomology.projectiveComparison (CommRingCat.of k) 1
  obtain ⟨_, _, _, e, _, a, _⟩ := h
  let f := (Over.forget _).mapIso e
  let p := (Model M.p).hom
  let r := (projectiveSpace (Spec (.of k)) 1).hom
  have hf : f.hom ≫ r = p := Over.w e.hom
  have b : (modulePullback f.hom).obj q.line.val ≅ modelTwist M.p (1 : ℕ) :=
    a ≪≫ (LineBundles.tensorUnitLeft _).symm
  change χ r q.line.val - χ r (unit _) = 1
  refine (congrArg₂ (· - · : ℤ → ℤ → ℤ) ((chiPullback p r f hf _ _ b).trans (chiTwist M 1))
    ((chiPullback p r f hf (modelTwist M.p (0 : ℕ)) _
      (LineBundles.pullbackUnitIso f.hom)).trans (chiTwist M 0))).trans ?_
  norm_num

open CategoryTheory.Limits Scheme.Modules
open private exists_homOn_of_restrictIso exists_gluedIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingDualizingSheaf
open private restrict_preservesFiniteLimits from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RankOneDevissage
open private pushforwardSquare pushforwardSquare_isIso pullbackSquare local_unit_isIso
  coherent_of_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private line_coherent euler_shortExact euler_congr from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SurfaceRiemannRoch
open Specs.SchemeFoundations.CoherentModules (IsCoherent)
open scoped AlgebraicGeometry

private theorem finiteComplement [IsIntegral X] [NoetherianSpace X]
    (hd : topologicalKrullDim X = 1) (U : X.Opens) (hu : genericPoint X ∈ U) :
    ((U : Set X)ᶜ).Finite := by
  obtain ⟨S, hs, hc, hi, he⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible U.isOpen.isClosed_compl
  rw [he]
  apply hs.sUnion
  intro Z hz
  let x := (hi Z hz).genericPoint
  have hx : IsGenericPoint x Z := (hi Z hz).isGenericPoint_genericPoint (hc Z hz)
  have hne : x ≠ genericPoint X := by
    have h : x ∈ (U : Set X)ᶜ := he ▸ Set.mem_sUnion_of_mem hx.mem hz
    exact fun e => h (e.symm ▸ hu)
  rw [← hx.def, (IntegralCurves.isClosed_singleton_of_ne_genericPoint hd hne).closure_eq]
  exact Set.finite_singleton _

private theorem glueFinite [IsIntegral X] [NoetherianSpace X]
    (hd : topologicalKrullDim X = 1) (U : X.Opens) (hu : genericPoint X ∈ U)
    (A B : X.Modules) (hz : IsZero (B.restrict U.ι))
    (hl : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ Nonempty (A.restrict W.ι ≅ B.restrict W.ι)) :
    Nonempty (A ≅ B) := by
  classical
  have aux (x : X) : ∃ W : X.Opens, x ∈ W ∧ (∀ y ∈ W, y ∉ U → y = x) ∧
      Nonempty (A.restrict W.ι ≅ B.restrict W.ι) := by
    obtain ⟨W, hw, ⟨e⟩⟩ := hl x
    let S := (U : Set X)ᶜ \ {x}
    have hs : IsClosed S := by
      have hS : S.Finite := (finiteComplement hd U hu).sdiff
      simpa using hS.isClosed_biUnion (fun y hy => IntegralCurves.isClosed_singleton_of_ne_genericPoint hd
        (show y ≠ genericPoint X from fun h => hy.1 (h.symm ▸ hu)))
    let V := W ⊓ (⟨Sᶜ, hs.isOpen_compl⟩ : X.Opens)
    refine ⟨V, ⟨hw, fun h => h.2 rfl⟩, fun y hy hn => by
      by_contra h
      exact hy.2 ⟨hn, h⟩, ?_⟩
    let i := X.homOfLE (show V ≤ W from inf_le_left)
    have hi : i ≫ W.ι = V.ι := by simp [i]
    let t := (restrictFunctorComp i W.ι).symm ≪≫ restrictFunctorCongr hi
    exact ⟨(t.app A).symm ≪≫ (restrictFunctor i).mapIso e ≪≫ t.app B⟩
  choose W hw hs he using aux
  choose a b hab hba _ using fun x =>
    exists_homOn_of_restrictIso (W x).ι (he x).some (W x) (W x).ι_image_top
  obtain ⟨e, _⟩ := exists_gluedIso W hw a b hab hba (by
    intro x y V hx hy s
    by_cases h : x = y
    · subst y
      rfl
    have hv : V ≤ U := by
      intro z hz
      by_contra hn
      exact h ((hs x z (hx hz) hn).symm.trans (hs y z (hy hz) hn))
    let T := U.ι ⁻¹ᵁ V
    have ht : U.ι ''ᵁ T = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
      simp [inf_eq_right.mpr hv]
    have hzero : Subsingleton Γ(B, U.ι ''ᵁ T) := by
      have h := (DerivedSchemeSections.sections T).map_isZero hz
      exact (show Subsingleton Γ(B.restrict U.ι, T) from ModuleCat.isZero_iff_subsingleton.mp h)
    have : Subsingleton Γ(B, V) := ht ▸ hzero
    exact @Subsingleton.elim Γ(B, V) this _ _)
  exact ⟨e⟩

private abbrev η (f : Y ⟶ X) (F : X.Modules) :=
  (pullbackPushforwardAdjunction f).unit.app F

private def restrictTargetIso (f : Y ⟶ X) (U : X.Opens) (F : X.Modules) :
    (restrictFunctor U.ι).obj ((pushforward f).obj ((modulePullback f).obj F)) ≅
      (pushforward (f ∣_ U)).obj ((modulePullback (f ∣_ U)).obj (F.restrict U.ι)) := by
  let sq := isPullback_morphismRestrict f U
  let e := restrictFunctorIsoPullback U.ι
  let b := (pushforwardSquare sq.w).app ((modulePullback f).obj F)
  have : IsIso b := pushforwardSquare_isIso sq _
  exact e.app _ ≪≫ asIso b ≪≫ (pushforward (f ∣_ U)).mapIso
    (((pullbackSquare sq.w).app F).symm ≪≫ (modulePullback (f ∣_ U)).mapIso (e.app F).symm)

private theorem restrictTargetIso_comm (f : Y ⟶ X) (U : X.Opens) (F : X.Modules) :
    (restrictFunctor U.ι).map (η f F) ≫ (restrictTargetIso f U F).hom =
      η (f ∣_ U) (F.restrict U.ι) := by
  let sq := isPullback_morphismRestrict f U
  let e := restrictFunctorIsoPullback U.ι
  let j := f ∣_ U
  have hw := unit_mateEquiv (pullbackPushforwardAdjunction f)
    (pullbackPushforwardAdjunction j) (pullbackSquare sq.w).hom F
  change (modulePullback U.ι).map (η f F) ≫
      (pushforwardSquare sq.w).app ((modulePullback f).obj F) =
    η j _ ≫ (pushforward j).map ((pullbackSquare sq.w).hom.app F) at hw
  change _ ≫ e.hom.app _ ≫ (pushforwardSquare sq.w).app _ ≫
    (pushforward j).map ((pullbackSquare sq.w).inv.app F ≫
      (modulePullback j).map (e.inv.app F)) = _
  have he : (restrictFunctor U.ι).map (η f F) ≫ e.hom.app ((pushforward f).obj ((Scheme.Modules.pullback f).obj F)) =
      e.hom.app F ≫ (modulePullback U.ι).map (η f F) := e.hom.naturality _
  have hnat : η j ((modulePullback U.ι).obj F) ≫
      (pushforward j).map ((modulePullback j).map (e.inv.app F)) =
      e.inv.app F ≫ η j (F.restrict U.ι) :=
    ((pullbackPushforwardAdjunction j).unit.naturality (e.inv.app F)).symm
  let v := (pushforward j).mapIso ((pullbackSquare sq.w).app F)
  let z := (pushforward j).map ((modulePullback j).map (e.inv.app F))
  let w := (pushforwardSquare sq.w).app ((modulePullback f).obj F)
  have hcomp : (modulePullback U.ι).map (η f F) ≫ w = η j ((modulePullback U.ι).obj F) ≫ v.hom := hw
  rw [Functor.map_comp]
  change (restrictFunctor U.ι).map (η f F) ≫ e.hom.app ((pushforward f).obj ((Scheme.Modules.pullback f).obj F)) ≫
    w ≫ v.inv ≫ z = η j (F.restrict U.ι)
  rw [← Category.assoc, he, Category.assoc, ← Category.assoc _ w, hcomp,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact (congrArg (e.hom.app F ≫ ·) hnat).trans (e.hom_inv_id_app_assoc F _)

private theorem localDefects (f : Y ⟶ X) (U : X.Opens) (A B : X.Modules)
    (e : A.restrict U.ι ≅ B.restrict U.ι) :
    Nonempty ((kernel (η f A)).restrict U.ι ≅ (kernel (η f B)).restrict U.ι) ∧
    Nonempty ((cokernel (η f A)).restrict U.ι ≅ (cokernel (η f B)).restrict U.ι) := by
  let R := restrictFunctor U.ι
  let : PreservesFiniteLimits R := restrict_preservesFiniteLimits U.ι
  let j := f ∣_ U
  let a := restrictTargetIso f U A
  let b := restrictTargetIso f U B
  let c := ((pullbackPushforwardAdjunction j).unit)
  let d := (modulePullback j ⋙ pushforward j).mapIso e
  let t := a ≪≫ d ≪≫ b.symm
  have ht : R.map (η f A) ≫ t.hom = e.hom ≫ R.map (η f B) := by
    apply (cancel_mono b.hom).mp
    rw [Category.assoc, Category.assoc, show t.hom ≫ b.hom = a.hom ≫ d.hom by simp [t],
      ← Category.assoc]
    have ha : R.map (η f A) ≫ a.hom = c.app (A.restrict U.ι) := restrictTargetIso_comm ..
    have hb : R.map (η f B) ≫ b.hom = c.app (B.restrict U.ι) := restrictTargetIso_comm ..
    rw [ha, hb]
    exact (c.naturality e.hom).symm
  exact ⟨⟨PreservesKernel.iso R _ ≪≫ kernel.mapIso _ _ e t ht ≪≫ (PreservesKernel.iso R _).symm⟩,
    ⟨PreservesCokernel.iso R _ ≪≫ cokernel.mapIso _ _ e t ht ≪≫ (PreservesCokernel.iso R _).symm⟩⟩

private theorem defectsIso [IsIntegral X] [NoetherianSpace X]
    (hd : topologicalKrullDim X = 1) (U : X.Opens) (hu : genericPoint X ∈ U)
    (f : Y ⟶ X) [IsIso (f ∣_ U)] (L : LineBundle X) :
    Nonempty (kernel (η f L.val) ≅ kernel (η f (unit X))) ∧
    Nonempty (cokernel (η f L.val) ≅ cokernel (η f (unit X))) := by
  let j := f ∣_ U
  let : (pushforward j).IsEquivalence := (pushforwardEquiv (asIso j)).isEquivalence_functor
  let R := restrictFunctor U.ι
  let : PreservesFiniteLimits R := restrict_preservesFiniteLimits U.ι
  let m := η f (unit X)
  have he : IsIso (R.map m ≫ (restrictTargetIso f U (unit X)).hom) := by
    rw [show R.map m ≫ _ = η j ((unit X).restrict U.ι) from restrictTargetIso_comm ..]
    unfold η
    infer_instance
  let : IsIso (R.map m) := IsIso.of_isIso_comp_right _ (restrictTargetIso f U (unit X)).hom
  constructor
  · apply glueFinite hd U hu _ _ ((isZero_kernel_of_mono (R.map m)).of_iso
      (PreservesKernel.iso R m))
    intro x
    obtain ⟨W, hx, ⟨e⟩⟩ := L.property x
    exact ⟨W, hx, (localDefects f W L.val _ (e ≪≫ (restrictUnitIso W.ι).symm)).1⟩
  · apply glueFinite hd U hu _ _ ((isZero_cokernel_of_epi (R.map m)).of_iso
      (PreservesCokernel.iso R m))
    intro x
    obtain ⟨W, hx, ⟨e⟩⟩ := L.property x
    exact ⟨W, hx, (localDefects f W L.val _ (e ≪≫ (restrictUnitIso W.ι).symm)).2⟩

private theorem difference {C : Type*} [Category* C] [Abelian C]
    (P : C → Prop) (c : C → ℤ)
    (hkern : ∀ {A B : C} (m : A ⟶ B), P A → P B → P (kernel m) ∧ P (cokernel m))
    (he : ∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃ →
      c S.X₂ = c S.X₁ + c S.X₃)
    (hi : ∀ {A B : C}, (A ≅ B) → c A = c B)
    {A B : C} (m : A ⟶ B) (ha : P A) (hb : P B) :
    c B - c A = c (cokernel m) - c (kernel m) := by
  obtain ⟨hk, hc⟩ := hkern m ha hb
  have h₁ : c A = c (kernel m) + c (Abelian.coimage m) :=
    he _ (.mk' ((ShortComplex.exact_iff_exact_coimage_π _).mp
      (ShortComplex.exact_kernel m)) inferInstance inferInstance) hk ha
      (hkern (kernel.ι m) hk ha).2
  have h₂ : c B = c (Abelian.image m) + c (cokernel m) :=
    he _ (.mk' ((ShortComplex.exact_iff_exact_image_ι _).mp
      (ShortComplex.exact_cokernel m)) inferInstance inferInstance)
      (hkern (cokernel.π m) hb hc).1 hb hc
  have h₃ : c (Abelian.coimage m) = c (Abelian.image m) :=
    hi (asIso (Abelian.coimageImageComparison m))
  rw [h₁, h₂, h₃, add_comm (c (kernel m)), add_sub_add_left_eq_sub]

private theorem chiDifference [IsLocallyNoetherian X] (p : X ⟶ Spec (.of k)) [IsProper p]
    {A B : X.Modules} (m : A ⟶ B) (ha : IsCoherent A) (hb : IsCoherent B) :
    χ p B - χ p A = χ p (cokernel m) - χ p (kernel m) := by
  exact difference IsCoherent (χ p) (fun f => CoherentModules.coherent_kernel_cokernel f)
    (fun S => euler_shortExact p S) (fun e => euler_congr p e) m ha hb

open private appLE_top_eq_appTop from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness
open DerivedSchemeSections (baseScalars inverseImageScalars)

private theorem chiAffine (f : Y ⟶ X) [IsAffineHom f] (p : X ⟶ Spec (.of k))
    (M : Y.Modules) (hM : M.IsQuasicoherent) :
    χ p ((pushforward f).obj M) = χ (f ≫ p) M := by
  obtain ⟨L, _, hrow, _⟩ := AcyclicPushforwardCohomology.leray f ⊤
  let T := baseScalars p ⊤
  let H := inverseImageScalars f ⊤
  have t : Nonempty (H ⋙ T ≅ baseScalars (f ≫ p) ⊤) := by
    refine ⟨(ModuleCat.restrictScalarsComp' _ _ _ ?_).symm⟩
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ p).appLE ⊤ ⊤ le_top).hom =
      (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ le_top) ≫ f.appTop).hom
    rw [appLE_top_eq_appTop, appLE_top_eq_appTop, Scheme.Hom.comp_appTop, Category.assoc]
  apply finsum_congr
  intro i
  have := hrow M (fun n hn => AffineAcyclicity.affinePushforwardAcyclicity f M n hn) i
  let a := asIso ((Specs.SchemeFoundations.AcyclicPushforwardCohomology.rowEdgeValue f ⊤ L i).app M)
  exact congrArg (fun n : ℕ => (-1 : ℤ)^i * (n : ℤ))
    (T.mapIso a ≪≫ t.some.app _).toLinearEquiv.finrank_eq

private theorem lineCorrection [IsLocallyNoetherian X] (f : Y ⟶ X) [IsFinite f]
    (p : X ⟶ Spec (.of k)) [IsProper p] (M : X.Modules) (h : IsLineBundle M) :
    χ (f ≫ p) ((modulePullback f).obj M) - χ p M =
      χ p (cokernel (η f M)) - χ p (kernel (η f M)) := by
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hp := LineBundles.pullbackIsLineBundle f M h
  rw [← chiAffine f p _ (lineBundle_quasicoherent hp)]
  obtain ⟨e, _⟩ := DerivedSchemeSections.degreeZero.2 f
  exact chiDifference p (η f M) (line_coherent h) (coherent_of_iso (e.app _)
    (ProperCohomologyFiniteness.coherentHigherDirectImage f _ (line_coherent hp) 0))

theorem normalizationInvariant : Specs.GeoVolumeTwo.CurveDegree.normalization.{u} := by
  intro k _ X _ p _ hc L h
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := ⟨⟩
  let f := fromNormalization X
  let : IsFinite f := (FiniteNormalizationTheorem.finiteNormalization k X p).2.2.1
  let U : X.Opens := ⟨X.normalLocus, NormalizationOnNormalLocus.isOpen_normalLocus k X p⟩
  let : IsIso (f ∣_ U) := NormalizationOnNormalLocus.isIso_restrict_normalLocus k X p U rfl
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := defectsIso hc.2.2.2 U
    (NormalizationOnNormalLocus.genericPoint_mem_normalLocus X) f L
  have ha : χ p (kernel (η f L.val)) = χ p (kernel (η f (unit X))) := euler_congr p a
  have hb : χ p (cokernel (η f L.val)) = χ p (cokernel (η f (unit X))) := euler_congr p b
  have ho : χ (f ≫ p) ((modulePullback f).obj (unit X)) = χ (f ≫ p) (unit _) :=
    euler_congr _ (LineBundles.pullbackUnitIso f)
  have hL := lineCorrection f p L.val L.property
  have hO := lineCorrection f p (unit X) (LineBundles.unitIsLineBundle X)
  rw [ha, hb, ← hO, ho] at hL
  change χ (f ≫ p) ((modulePullback f).obj L.val) - χ (f ≫ p) (unit _) =
    χ p L.val - χ p (unit X)
  omega

theorem comparison : Specs.GeoVolumeTwo.CurveDegree.comparison.{u} :=
  Reduction.comparison_iff_normalization.mpr normalizationInvariant

theorem additive : Specs.GeoVolumeTwo.CurveDegree.additive.{u} :=
  Reduction.additive_of_comparison comparison

theorem finitePullback : Specs.GeoVolumeTwo.CurveDegree.finitePullback.{u} :=
  Reduction.finitePullback_of_comparison comparison

open private genericPoint_not_mem_effectiveCartier from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
open private shortExact_of_basis from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierDivisorRestrictionSequences
open Specs.GeoVolumeTwo.LineMaps (RegularSection Defines)

theorem finiteZeroScheme (p : X ⟶ Spec (.of k)) [IsProper p] (hc : IsIntegralCurve p)
    (D : EffectiveCartier X) : IsFinite (D.val.subschemeι ≫ p) := by
  let : IsIntegral X := hc.1
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := ⟨⟩
  let U : X.Opens := ⟨(D.val.support : Set X)ᶜ, D.val.support.isClosed.isOpen_compl⟩
  have h : (Set.range D.val.subschemeι).Finite := by
    rw [D.val.range_subschemeι]
    simpa only [U, Opens.coe_mk, compl_compl] using
      finiteComplement hc.2.2.2 U (genericPoint_not_mem_effectiveCartier D)
  let : Finite D.val.subscheme := (Set.finite_range_iff D.val.subschemeι.isClosedEmbedding.injective).mp h
  let : LocallyQuasiFinite (D.val.subschemeι ≫ p) :=
    locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun _ => Set.toFinite _
  exact isFinite_of_isProper_of_locallyQuasiFinite _

private theorem regularExact (s : RegularSection X) (D : EffectiveCartier X)
    (hs : Defines s D) :
    ∃ g : unit X ⟶ (pushforward D.val.subschemeι).obj (unit D.val.subscheme),
      ∃ w : s.eval ≫ g = 0, (ShortComplex.mk s.eval g w).ShortExact := by
  let i := D.val.subschemeι
  let g : unit X ⟶ (pushforward i).obj (unit D.val.subscheme) :=
    SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
  have h (U : X.Opens) (hU : IsAffineOpen U) :
      Function.Injective (s.eval.app U) ∧ Function.Exact (s.eval.app U) (g.app U) ∧
        Function.Surjective (g.app U) := by
    refine ⟨s.inj U, ?_, i.app_surjective U hU⟩
    intro a
    change a ∈ RingHom.ker (D.val.subschemeι.app U).hom ↔ ∃ m, s.eval.app U m = a
    rw [← D.val.subschemeι.ker_apply ⟨U, hU⟩, D.val.ker_subschemeι]
    exact hs ⟨U, hU⟩ a
  exact ⟨g, shortExact_of_basis s.eval g X.isBasis_affineOpens h⟩

private theorem chiSES (p : X ⟶ Spec (.of k)) [IsProper p] {A B C : X.Modules}
    (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0) (hw : (ShortComplex.mk f g w).ShortExact)
    (ha : IsCoherent A) (hb : IsCoherent B) (hc : IsCoherent C) :
    χ p B = χ p A + χ p C :=
  euler_shortExact p (ShortComplex.mk f g w) hw ha hb hc

private theorem chiQuotient (p : X ⟶ Spec (.of k)) [IsProper p]
    (s : RegularSection X) (D : EffectiveCartier X) (hs : Defines s D) :
    χ p (unit X) = χ p s.M.val + χ (D.val.subschemeι ≫ p) (unit D.val.subscheme) := by
  let i := D.val.subschemeι
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : IsLocallyNoetherian D.val.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨g, w, hw⟩ := regularExact s D hs
  have ho := LineBundles.unitIsLineBundle D.val.subscheme
  rw [← chiAffine i p _ (lineBundle_quasicoherent ho)]
  exact chiSES p s.eval g w hw (line_coherent s.M.property)
    (line_coherent (LineBundles.unitIsLineBundle X))
    (CoherentModules.closed_pushforward_coherent i _ (line_coherent ho))

private theorem chiAffineUnit (p : X ⟶ Spec (.of k)) [IsFinite p] :
    χ p (unit X) = (cohomologyDimension p (unit X) 0 : ℤ) := by
  let : IsAffine X := isAffine_of_isAffineHom p
  let := lineBundle_quasicoherent (LineBundles.unitIsLineBundle X)
  unfold χ
  rw [finsum_eq_single _ 0]
  · simp
  · intro i hi
    have h := AffineAcyclicity.affineAcyclicity X (unit X) i (Nat.pos_of_ne_zero hi)
    let : Subsingleton ((baseCohomology p ⊤ i).obj (unit X)) :=
      (ModuleCat.isZero_iff_subsingleton.mp h : Subsingleton ((cohomology ⊤ i).obj (unit X)))
    have hz : cohomologyDimension p (unit X) i = 0 := Module.finrank_zero_of_subsingleton
    rw [hz, Nat.cast_zero, mul_zero]

theorem sectionLength : Specs.GeoVolumeTwo.CurveDegree.sectionLength.{u} := by
  intro k _ X p _ hc s D hs h
  have hf := finiteZeroScheme p hc D
  refine ⟨hf, ?_⟩
  have hq := chiQuotient p s D hs
  rw [chiAffineUnit (D.val.subschemeι ≫ p)] at hq
  obtain ⟨v, _, hv⟩ := LineBundles.dualEvaluation X _ s.M.property
  have ht := LineBundles.tensorIsLineBundle X _ _ h s.M.property
  have he : χ p (tensor (dual s.M.val) s.M.val) = χ p (unit X) := euler_congr p (asIso v)
  have ha := additive p hc ⟨_, h⟩ s.M ht
  change χ p (tensor (dual s.M.val) s.M.val) - χ p (unit X) =
    lineBundleDegree p ⟨_, h⟩ + (χ p s.M.val - χ p (unit X)) at ha
  rw [he, sub_self] at ha
  omega

theorem normalization : Specs.GeoVolumeTwo.CurveDegree.normalization.{u} := normalizationInvariant

end GeoVolumeTwo.CurveDegree
