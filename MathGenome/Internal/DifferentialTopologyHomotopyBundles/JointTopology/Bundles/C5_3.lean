import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInduced
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.Curvature
open SmoothManifolds ModelData FormData FormRules ConnectionCharts
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open private W lieLaws from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFormRules
open private smooth_orbit smooth_rightAction castTangent from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
open private actionDifferential_split intrinsicId intrinsicConst from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private chain from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
open Geo0702SpinConnection
open private curvature_eval evaluate_wedge_one lieCoordinates_expand from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LiftConnection
open private adOne thetaOne smId from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
universe u
local notation "TS" => TangentData.TangentSpace
variable {n m d : ℕ} {M N G P : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace G] [Group G] [TopologicalSpace P]
  {S : Manifold n .euclidean M} {T : Manifold m .euclidean N}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  {B : SmoothPrincipalBundle S L H P}

theorem induced : inducedType.{u} := ⟨Induced.curvature, Induced.square⟩

private theorem cancel {V : Type*} [AddCommGroup V] [Module ℝ V] (a b c e : V)
    (h : a = -b) (j : c = e + -c) (s : e = -c) :
    (1/2 : ℝ) • (a + -b) + (b + (1/2 : ℝ) • c) = 0 := by
  rw [s] at j
  rw [h, show c = 0 by linear_combination (norm := module) (1/3 : ℝ) • j]
  module

theorem bianchi : bianchiType.{u} := by
  intro n d M G _ _ _ S L H A
  funext i
  have skew (C : LieForm S L 2) : formBracket H C A i = -formBracket H A C i := by
    have h := (graded S H C A i).1
    norm_num [shift] at h
    exact h
  have j := jacobi S H A A A i
  have h := (graded S H A A i).2
  norm_num [shift,neg_smul] at j h
  have e : formBracket H A (localCurvature H A) i =
      formBracket H A (vectorDerivative A) i +
      (1/2 : ℝ) • formBracket H A (formBracket H A A) i := by
    have aux (x y : smoothFormValue S 1) (z : smoothFormValue S 2) (r : ℝ) :
        wedgeValue x (exteriorDerivativeValue S 1 y + r • z) =
          wedgeValue x (exteriorDerivativeValue S 1 y) + r • wedgeValue x z := by
      exact (map_add (W S 1 2 x) _ _).trans (congrArg (_ + ·) (map_smul (W S 1 2 x) r z))
    simp only [formBracket, localCurvature, vectorDerivative, aux, smul_add, Finset.sum_add_distrib]
    simp only [
      Finset.smul_sum, smul_comm _ (1/2 : ℝ)]
  change exteriorDerivativeValue S 2 (exteriorDerivativeValue S 1 (A i) +
    (1/2 : ℝ) • formBracket H A A i) + formBracket H A (localCurvature H A) i = 0
  rw [e, map_add, map_smul, show exteriorDerivativeValue S 2 (exteriorDerivativeValue S 1 (A i)) = 0 from Specs.Geo06.DeRhamComplex.square (canonicalCalculusValue S).val 1 (A i), zero_add]
  change (1/2 : ℝ) • vectorDerivative (formBracket H A A) i + _ = _
  rw [h]
  exact cancel (V := smoothFormValue S 3) (formBracket H (vectorDerivative A) A i)
    (formBracket H A (vectorDerivative A) i) (formBracket H A (formBracket H A A) i)
    (formBracket H (formBracket H A A) A i) (skew (vectorDerivative A)) j (skew (formBracket H A A))

theorem naturalCurvature (H : LieStructure L) {f : N → M} (hf : IsSmooth T S f)
    (A : LieForm S L 1) :
    localCurvature H (vectorPullback f hf A) = vectorPullback f hf (localCurvature H A) := by
  obtain ⟨_,hd,hb⟩ := natural T S H f hf A A A
  funext i
  change vectorDerivative (vectorPullback f hf A) i + (1/2 : ℝ) •
    formBracket H (vectorPullback f hf A) (vectorPullback f hf A) i = _
  rw [← hd, ← hb]
  exact ((map_add (pullbackValue f hf 2) _ _).trans
    (congrArg (_ + ·) (map_smul (pullbackValue f hf 2) (1/2 : ℝ) _))).symm

theorem pullback : Curvature.pullType.{u} := by
  intro n d M G P _ _ _ _ S L H B m N Q _ _ T D f hf he ω
  obtain ⟨η,hη⟩ := ConnectionCharts.pull B D f hf he ω
  refine ⟨η,hη,?_⟩
  change localCurvature H η.form = _
  rw [hη]
  exact naturalCurvature H hf ω.form

theorem evalPull {f : N → M} (hf : IsSmooth T S f) (A : LieForm S L 2)
    (x : N) (v w : TS T x) :
    eval₂ (L := L) (vectorPullback f hf A) x v w =
      eval₂ (L := L) A (f x) (differential T S f hf x v) (differential T S f hf x w) := by
  apply congrArg (principalLieCoordinates L).symm
  funext i
  refine (FormPullbackResults.pullback_apply T S f (differential T S f hf) 2 (A i).val x ![v,w]).trans ?_
  apply congrArg (ExteriorData.evaluate _ 2 _)
  funext j
  fin_cases j <;> rfl

private theorem altAdd {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (v w z : V) :
    a ![v+w,z] = a ![v,z] + a ![w,z] := by
  have eq (t : V) : Function.update ![v,z] (0 : Fin 2) t = ![t,z] := by
    funext i
    fin_cases i <;> simp
  simpa only [eq] using a.map_update_add ![v,z] (0 : Fin 2) v w

private theorem altSkew {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (v w : V) :
    a ![v,w] = -a ![w,v] := by
  have e : ![w,v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v,w] := by
    funext j
    fin_cases j <;> simp
  rw [← e]
  exact a.map_swap _ (by decide : (0 : Fin 2) ≠ 1)

variable (A : LieForm S L 2) (x : M) (v w z : TS S x)
private theorem addLeft : eval₂ (L := L) A x (v+w) z =
    eval₂ (L := L) A x v z + eval₂ (L := L) A x w z := by
  unfold eval₂
  rw [← map_add]
  apply congrArg (principalLieCoordinates L).symm
  funext i
  exact altAdd (ExteriorData.evaluate _ 2 ((A i).val x)) v w z

private theorem skew : eval₂ (L := L) A x v w = -eval₂ (L := L) A x w v := by
  unfold eval₂
  refine Eq.trans ?_ (map_neg (principalLieCoordinates L).symm _)
  apply congrArg (principalLieCoordinates L).symm
  funext i
  exact altSkew (ExteriorData.evaluate _ 2 ((A i).val x)) v w

private theorem addRight : eval₂ (L := L) A x z (v+w) =
    eval₂ (L := L) A x z v + eval₂ (L := L) A x z w := by
  rw [skew (L := L) A x z, addLeft, skew (L := L) A x z v, skew (L := L) A x z w]
  exact neg_add (eval₂ (L := L) A x v z) (eval₂ (L := L) A x w z)

private theorem zeroLeft : eval₂ (L := L) A x 0 w = 0 := by
  have h := addLeft (L := L) A x 0 0 w
  rw [zero_add] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

private theorem zeroRight : eval₂ (L := L) A x v 0 = 0 := by
  rw [skew, zeroLeft]
  exact @neg_zero (PrincipalLieAlgebra L) _

open LieBrackets LieBracketData VectorFieldData TangentData
open private tangentEval_const from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrincipalDifferential
variable (B) (ω : PrincipalConnection B)

private theorem structureEq (p : P) (v w : TS B.totalManifold p) :
    eval₂ (L := L) (principalCurvature B ω) p v w =
      eval₂ (L := L) (vectorDerivative ω.form) p v w +
        principalLieBracket H (principalOneForm B ω.form p v) (principalOneForm B ω.form p w) := by
  refine (curvature_eval ω p ![v,w]).trans ?_
  congr 1
  change (1/2 : ℝ) • (principalLieBracket H (principalOneForm B ω.form p v)
    (principalOneForm B ω.form p w) - principalLieBracket H (principalOneForm B ω.form p w)
    (principalOneForm B ω.form p v)) = _
  rw [(lieLaws H).2.1 (principalOneForm B ω.form p w)]
  module

private theorem dPull {f : N → P} (hf : IsSmooth T B.totalManifold f)
    (x : N) (v w : TS T x) :
    eval₂ (L := L) (vectorDerivative (vectorPullback f hf ω.form)) x v w =
    eval₂ (L := L) (vectorDerivative ω.form) (f x) (differential T _ f hf x v)
      (differential T _ f hf x w) := by
  rw [← (natural T B.totalManifold H f hf ω.form ω.form ω.form).2.1]
  exact evalPull hf _ x v w

private theorem castEval (A : LieForm S L 2) {x y : M} (h : x = y) (v w : TS S x) :
    eval₂ (L := L) A x v w =
      eval₂ (L := L) A y (castTangent (T := S) h v) (castTangent (T := S) h w) := by
  cases h
  rfl

open private theta_cast from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts

private theorem constGerm (a : M → ℝ) (c : ℝ)
    (hs : PartitionData.ScalarSmooth S.smoothStructure.val a)
    (h : ∀ y, a y = c) (x : M) (v : TS S x) :
    v.val (CovectorData.functionGerm S a hs x) = 0 := by
  have he : CovectorData.functionGerm S a hs x =
      globalToGerm S x (algebraMap ℝ (TangentData.GlobalSmooth S) c) := by
    apply Subtype.ext
    have eq : a = fun _ => c := funext h
    subst a
    rfl
  rw [he]
  exact tangentEval_const v c

private theorem constantFields (A : LieForm S L 1)
    (X Y : SmoothField (cotangentValue S).tangent)
    (b : SmoothField (cotangentValue S).tangent → SmoothField (cotangentValue S).tangent →
      SmoothField (cotangentValue S).tangent) (hb : BracketOperation b)
    (ξ η : PrincipalLieAlgebra L)
    (hx : ∀ y, ev (L := L) A y (X.val y) = ξ) (hy : ∀ y, ev (L := L) A y (Y.val y) = η)
    (x : M) :
    eval₂ (L := L) (vectorDerivative A) x (X.val x) (Y.val x) =
      - ev (L := L) A x ((b X Y).val x) := by
  apply (principalLieCoordinates L).injective
  funext i
  have coord (g : M) (v : TS S g) :
      ExteriorData.evaluate _ 1 ((A i).val g) (fun _ => v) =
      principalLieCoordinates L (ev (L := L) A g v) i :=
    by
      symm
      exact congrFun ((principalLieCoordinates L).apply_symm_apply _) i
  obtain ⟨f,g,hf,hg,ef,eg,h⟩ := fields S A X Y b i hb
  have hh := h x
  have h1 := constGerm (S := S) f (principalLieCoordinates L ξ i) hf
    (fun y => by rw [ef,coord,hx]) x (Y.val x)
  have h2 := constGerm (S := S) g (principalLieCoordinates L η i) hg
    (fun y => by rw [eg,coord,hy]) x (X.val x)
  rw [h1,h2,sub_zero,zero_sub,coord] at hh
  have en (z : PrincipalLieAlgebra L) : principalLieCoordinates L (-z) = -principalLieCoordinates L z :=
    map_neg (principalLieCoordinates L) z
  rw [en,Pi.neg_apply]
  refine Eq.trans ?_ hh
  exact congrFun ((principalLieCoordinates L).apply_symm_apply _) i

private theorem maurerDerivative (H : LieStructure L) (A : LieForm L L 1)
    (ha : ∀ (g : G) (v : TS L g), ev (L := L) A g v = theta H g v)
    (ξ η : PrincipalLieAlgebra L) :
    eval₂ (L := L) (vectorDerivative A) 1 ξ η = -principalLieBracket H ξ η := by
  let T := (cotangentValue L).tangent
  let e := (leftInvariant_correspondence L T H).choose
  have he : LeftInvariantEquivalence e := (leftInvariant_correspondence L T H).choose_spec
  let b := (bracket_exists L T).exists.choose
  have hb : BracketOperation b := (bracket_exists L T).exists.choose_spec
  have atOne (z : PrincipalLieAlgebra L) : (e z).val.val 1 = z :=
    (he.1 (e z)).symm.trans (e.symm_apply_apply z)
  have hv (z : PrincipalLieAlgebra L) (g : G) :
      ev (L := L) A g ((e z).val.val g) = z := by
    rw [ha, theta_cast, (e z).property g⁻¹ g _
      (differential_spec L L _ (left_translation_smooth H g⁻¹) g)]
    have aux {a c : G} (h : a = c) :
        castTangent (T := L) h ((e z).val.val a) = (e z).val.val c := by cases h; rfl
    exact (aux _).trans (atOne z)
  have h := constantFields A (e ξ).val (e η).val b hb ξ η (hv ξ) (hv η) 1
  rw [atOne,atOne,ha,thetaOne] at h
  exact h

private theorem orbitDerivative (p : P) (ξ η : PrincipalLieAlgebra L) :
    eval₂ (L := L) (vectorDerivative ω.form) p
      (principalFundamental B p ξ) (principalFundamental B p η) =
      -principalLieBracket H ξ η := by
  let A := vectorPullback _ (smooth_orbit B p) ω.form
  have hp := (dPull B ω (smooth_orbit B p) 1 ξ η).trans
    (castEval (L := L) _ (B.action.act_one p) _ _)
  refine hp.symm.trans ?_
  have ha (g : G) (v : TS L g) : ev (L := L) A g v = theta H g v := by
    refine (ev_pull (L := L) (smooth_orbit B p) ω.form g v).trans ?_
    rw [orbit]
    exact ω.reproduces _ _
  exact maurerDerivative H A ha ξ η

section GaugeCalculation
open GeoEleven GeoEleven.GenomeAtlas
open scoped Manifold ContDiff
open Induced
open private scalarSmooth_iff from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeAffine
open private atVec scalar_act from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInduced
set_option linter.overlappingInstances false

private def atPair (x : M) (v w : TS S x) : smoothFormValue S 2 →ₗ[ℝ] ℝ where
  toFun a := ExteriorData.evaluate (TS S x) 2 (a.val x) ![v,w]
  map_add' a b := by
    change ExteriorData.evaluate (TS S x) 2 (a.val x + b.val x) _ = _
    rw [map_add]
    rfl
  map_smul' c a := by
    change ExteriorData.evaluate (TS S x) 2 (c • a.val x) _ = _
    rw [map_smul]
    rfl

private def valZero (f : smoothFormValue S 0) (x : M) :=
  exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TS S x)) (f.val x)

private theorem adjSmooth (H : LieStructure L) {g : M → G} (hg : IsSmooth S L g)
    (ξ : PrincipalLieAlgebra L) (i : Fin d) :
    ∃ q : smoothFormValue S 0, ∀ x, valZero q x =
      principalLieCoordinates L (principalAdjoint H (g x)⁻¹ ξ) i := by
  let a := ContinuousLinearEquiv.refl ℝ (ModelData.Euclidean d)
  let b := ContinuousLinearEquiv.refl ℝ (ModelData.Euclidean n)
  obtain ⟨_,_,c,im,lg,ha,_⟩ := GenomeGroup.fromGenome a L H
  obtain ⟨c',im',hb⟩ := GenomeAtlas.fromGenome b S
  obtain ⟨K,hk,_⟩ := GenomeTangent.fiberComparison a L ha
  obtain ⟨_,_,_,_,⟨R,hR,hr,_⟩⟩ := BMaurer.groupTheorem H a K ha hk
  let W : ModelData.Euclidean d ≃L[ℝ] ModelData.Euclidean d :=
    ((K 1).trans (principalLieCoordinates L)).toContinuousLinearEquiv
  have hs := (GenomeAtlas.smoothMaps hb ha g).1.mpr hg
  have hRi : ContMDiff 𝓘(ℝ,ModelData.Euclidean n) 𝓘(ℝ,ModelData.Euclidean d →L[ℝ] ModelData.Euclidean d) ∞
      (fun x => (R (g x)⁻¹ : ModelData.Euclidean d →L[ℝ] ModelData.Euclidean d)) :=
    (Units.contMDiff_val (𝕜 := ℝ) (R := ModelData.Euclidean d →L[ℝ] ModelData.Euclidean d) (n := ∞)).comp (hR.comp hs.inv)
  let f := fun x => principalLieCoordinates L (principalAdjoint H (g x)⁻¹ ξ) i
  have hf : PartitionData.ScalarSmooth S.smoothStructure.val f := by
    apply (scalarSmooth_iff hb _).mp
    apply ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff.contMDiff.comp
      (W.contDiff.contMDiff.comp (hRi.clm_apply (contMDiff_const (c := (show ModelData.Euclidean d from (K 1).symm ξ)))))).congr
    intro x
    change f x = principalLieCoordinates L (K 1 ((R (g x)⁻¹ : ModelData.Euclidean d →L[ℝ] ModelData.Euclidean d)
      ((K 1).symm ξ))) i
    rw [hr,LinearEquiv.apply_symm_apply]
  refine ⟨⟨FormPullbackData.scalarField S f, ((canonicalCalculusValue S).val.mem_forms _ _).mpr ?_⟩, ?_⟩
  · apply (Geo06.DifferentialForms.scalar_smooth (cotangentValue S) (formBundleValue S 0) _).mpr
    convert hf using 1
    funext x
    exact (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TS S x))).apply_symm_apply _
  · intro x
    exact (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TS S x))).apply_symm_apply _

private theorem wedgeZero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : ExteriorData.Fiber V 0) (b : ExteriorData.Fiber V 2) :
    ExteriorData.wedge f b = exteriorPower.zeroEquiv ℝ (Module.Dual ℝ V) f • b := by
  let e := exteriorPower.zeroEquiv ℝ (Module.Dual ℝ V)
  apply Subtype.ext
  change f.val * b.val = e f • b.val
  conv_lhs => rw [← e.symm_apply_apply f]
  simp only [e, exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul]
  change (_ • ExteriorAlgebra.ιMulti ℝ 0 _) * _ = _
  rw [ExteriorAlgebra.ιMulti_zero_apply, smul_mul_assoc, one_mul]

private theorem wedgeVanishing (a b : smoothFormValue S 1) (x : M) (v w : TS S x)
    (hv : atVec x v a = 0) (hw : atVec x w a = 0) :
    atPair x v w (wedgeValue b a) = 0 := by
  refine (evaluate_wedge_one (V := TS S x) (b.val x) (a.val x) ![v,w]).trans ?_
  change atVec x v b * atVec x w a - atVec x w b * atVec x v a = 0
  rw [hv,hw,mul_zero,mul_zero,sub_zero]

private theorem evalZeroWedge {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : ExteriorData.Fiber V 0) (b : ExteriorData.Fiber V 2) (v w : V) :
    ExteriorData.evaluate V 2 (ExteriorData.wedge f b) ![v,w] =
      exteriorPower.zeroEquiv ℝ (Module.Dual ℝ V) f * ExteriorData.evaluate V 2 b ![v,w] := by
  rw [wedgeZero,map_smul]
  rfl

private theorem wedgeScaling (f : smoothFormValue S 0) (b : smoothFormValue S 2) (x : M)
    (v w : TS S x) : atPair x v w (wedgeValue f b) = valZero f x * atPair x v w b :=
  evalZeroWedge (f.val x) (b.val x) v w

private theorem dProduct (f : smoothFormValue S 0) (a : smoothFormValue S 1)
    (x : M) (v w : TS S x) (hv : atVec x v a = 0) (hw : atVec x w a = 0) :
    atPair x v w (exteriorDerivativeValue S 1 (wedgeValue f a)) =
      valZero f x * atPair x v w (exteriorDerivativeValue S 1 a) := by
  have h := (scalar S S id (smId S) f a).2
  change exteriorDerivativeValue S 1 (wedgeValue f a) =
    wedgeValue (exteriorDerivativeValue S 0 f) a + (-1 : ℝ)^0 •
      wedgeValue f (exteriorDerivativeValue S 1 a) at h
  rw [h,pow_zero,one_smul,map_add]
  rw [wedgeVanishing a _ x v w hv hw, zero_add]
  exact wedgeScaling f (exteriorDerivativeValue S 1 a) x v w

private theorem expandAd (H : LieStructure L) (g : G) (ξ : PrincipalLieAlgebra L) (i : Fin d) :
    principalLieCoordinates L (principalAdjoint H g ξ) i =
    ∑ j, principalLieCoordinates L (principalAdjoint H g (lieBasisVector L j)) i *
      principalLieCoordinates L ξ j := by
  conv_lhs => rw [lieCoordinates_expand (principalLieCoordinates L) ξ]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lieBasisVector,mul_comm]

private theorem dGauge (H : LieStructure L) {g : M → G} (hg : IsSmooth S L g)
    (A C D : LieForm S L 1)
    (h : ∀ x v, ev (L := L) D x v =
      principalAdjoint H (g x)⁻¹ (ev (L := L) A x v) + ev (L := L) C x v)
    (x : M) (v w : TS S x) (hv : ev (L := L) A x v = 0)
    (hw : ev (L := L) A x w = 0) :
    eval₂ (L := L) (vectorDerivative D) x v w =
      principalAdjoint H (g x)⁻¹ (eval₂ (L := L) (vectorDerivative A) x v w) +
      eval₂ (L := L) (vectorDerivative C) x v w := by
  choose q hq using fun i j => adjSmooth H hg (lieBasisVector L j) i
  have co (F : LieForm S L 1) (x : M) (v : TS S x) (i : Fin d) :
      principalLieCoordinates L (ev (L := L) F x v) i = atVec x v (F i) :=
    congrFun ((principalLieCoordinates L).apply_symm_apply _) i
  have co2 (F : LieForm S L 1) (i : Fin d) :
      principalLieCoordinates L (eval₂ (L := L) (vectorDerivative F) x v w) i =
        atPair x v w (exteriorDerivativeValue S 1 (F i)) :=
    congrFun ((principalLieCoordinates L).apply_symm_apply _) i
  have e : D = fun i => (∑ j, wedgeValue (q i j) (A j)) + C i := by
    apply ev_ext (L := L)
    intro y z
    rw [h]
    apply (principalLieCoordinates L).injective
    funext i
    rw [map_add,Pi.add_apply,expandAd,co C,co, map_add,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [scalar_act,co,← hq]
    rfl
  have hz (z : TS S x) (hz : ev (L := L) A x z = 0) (j : Fin d) : atVec x z (A j) = 0 := by
    rw [← co,hz,map_zero]; rfl
  apply (principalLieCoordinates L).injective
  funext i
  rw [map_add,Pi.add_apply,expandAd,co2,co2,e,map_add,map_sum,map_add,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [dProduct _ _ _ _ _ (hz v hv j) (hz w hw j), hq, co2]

end GaugeCalculation

open Specs.Geo0702.Holonomy.PrincipalDifferential
private theorem actionDerivative (p : P) (g : G) (v w : TS B.totalManifold p)
    (hv : principalOneForm B ω.form p v = 0) (hw : principalOneForm B ω.form p w = 0)
    (a b : TS L g) :
    let J := differential L B.totalManifold _ (smooth_orbit B p) g
    eval₂ (L := L) (vectorDerivative ω.form) (B.action.act p g)
      (principalRightDifferential B g p v + J a) (principalRightDifferential B g p w + J b) =
      principalAdjoint H g⁻¹ (eval₂ (L := L) (vectorDerivative ω.form) p v w) +
      eval₂ (L := L) (vectorDerivative ω.form) (B.action.act p g) (J a) (J b) := by
  let Z := B.actionProduct
  let R := Z.manifold
  obtain ⟨hf,hg,hs⟩ := differential_product B.totalManifold L Z.coordinates R Z.atlas_eq
  obtain ⟨E,he,he'⟩ := hs (p,g)
  let U := E.symm (v,a)
  let V := E.symm (w,b)
  have fst (x : TS B.totalManifold p) (y : TS L g) :
      differential R B.totalManifold Prod.fst hf (p,g) (E.symm (x,y)) = x :=
    (LinearMap.congr_fun ((differential_exists _ _ _ hf (p,g)).unique
      (differential_spec _ _ _ hf _) he) _).trans (congrArg Prod.fst (E.apply_symm_apply _))
  have snd (x : TS B.totalManifold p) (y : TS L g) :
      differential R L Prod.snd hg (p,g) (E.symm (x,y)) = y :=
    (LinearMap.congr_fun ((differential_exists _ _ _ hg (p,g)).unique
      (differential_spec _ _ _ hg _) he') _).trans (congrArg Prod.snd (E.apply_symm_apply _))
  let ha := smoothChangeOfSection B _ hf _ hg
  let hc := smooth_comp hg (smooth_orbit B p)
  have eh (z : P × G) (t : TS R z) :
      ev (L := L) (vectorPullback _ ha ω.form) z t =
        principalAdjoint H z.2⁻¹ (ev (L := L) (vectorPullback _ hf ω.form) z t) +
          ev (L := L) (vectorPullback _ hc ω.form) z t := by
    rw [ev_pull,ev_pull,ev_pull]
    unfold ha hc
    rw [actionDifferential_split B _ hf _ hg, ← chain hg (smooth_orbit B p),map_add,orbit,orbit]
    exact congrArg₂ (· + ·) (ω.equivariant _ _ _) ((ω.reproduces _ _).trans (ω.reproduces _ _).symm)
  have h := dGauge H hg _ _ _ eh (p,g) U V
    (by unfold U; rw [ev_pull,fst]; exact hv)
    (by unfold V; rw [ev_pull,fst]; exact hw)
  rw [dPull,dPull,dPull] at h
  unfold U V ha hc at h
  rw [actionDifferential_split B _ hf _ hg, actionDifferential_split B _ hf _ hg,
    ← chain hg (smooth_orbit B p), ← chain hg (smooth_orbit B p), fst,fst,snd,snd] at h
  exact h

open private dEq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts

private theorem mixed (p : P) (ξ : PrincipalLieAlgebra L) (v : TS B.totalManifold p)
    (hv : principalOneForm B ω.form p v = 0) :
    eval₂ (L := L) (vectorDerivative ω.form) p (principalFundamental B p ξ) v = 0 := by
  have h := actionDerivative B ω p 1 0 v (map_zero _) hv ξ 0
  dsimp only at h
  rw [map_zero,zero_add,map_zero,add_zero,zeroLeft,map_zero,zeroRight,add_zero] at h
  have eq : castTangent (T := B.totalManifold) (B.action.act_one p)
      (principalRightDifferential B 1 p v) = v :=
    (dEq (smooth_rightAction B 1) (smId B.totalManifold) (funext B.action.act_one)
      (B.action.act_one p) rfl v).trans (intrinsicId _ _ _)
  rw [castEval _ (B.action.act_one p),eq] at h
  exact h

private def hor (p : P) (v : TS B.totalManifold p) :=
  v - principalFundamental B p (principalOneForm B ω.form p v)

private theorem hor_add (p : P) (v : TS B.totalManifold p) :
    hor B ω p v + principalFundamental B p (principalOneForm B ω.form p v) = v :=
  sub_add_cancel v (principalFundamental B p (principalOneForm B ω.form p v))

private theorem lieNegZero (L : Manifold d .euclidean G) :
    -(0 : PrincipalLieAlgebra L) = 0 := @neg_zero (PrincipalLieAlgebra L) _

private theorem hor_zero (p : P) (v : TS B.totalManifold p) :
    principalOneForm B ω.form p (hor B ω p v) = 0 := by
  have h := congrArg (principalOneForm B ω.form p) (hor_add B ω p v)
  rw [map_add, show principalOneForm B ω.form p
      (principalFundamental B p (principalOneForm B ω.form p v)) =
        principalOneForm B ω.form p v from ω.reproduces _ _] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

private theorem verticalLeft (p : P) (ξ : PrincipalLieAlgebra L) (v : TS B.totalManifold p) :
    eval₂ (L := L) (principalCurvature B ω) p (principalFundamental B p ξ) v = 0 := by
  rw [structureEq,show principalOneForm B ω.form p (principalFundamental B p ξ) = ξ from
    ω.reproduces _ _]
  let η := principalOneForm B ω.form p v
  have h := addRight (L := L) (vectorDerivative ω.form) p (hor B ω p v)
    (principalFundamental B p η) (principalFundamental B p ξ)
  rw [mixed B ω _ _ _ (hor_zero B ω p v),zero_add,orbitDerivative,
    hor_add B ω p v] at h
  rw [h]
  exact neg_add_cancel (principalLieBracket H ξ η)

private theorem onHorizontal (p : P) (v w : TS B.totalManifold p)
    (hv : principalOneForm B ω.form p v = 0) :
    eval₂ (L := L) (principalCurvature B ω) p v w =
      eval₂ (L := L) (vectorDerivative ω.form) p v w := by
  obtain ⟨b,hb⟩ := (lieLaws H).1
  rw [structureEq,hv,← hb,map_zero,LinearMap.zero_apply,add_zero]

private theorem removeVertical (p : P) (v w : TS B.totalManifold p)
    (ξ η : PrincipalLieAlgebra L) :
    eval₂ (L := L) (principalCurvature B ω) p
      (v + principalFundamental B p ξ) (w + principalFundamental B p η) =
    eval₂ (L := L) (principalCurvature B ω) p v w := by
  rw [addLeft,verticalLeft,add_zero,addRight,skew _ _ v (principalFundamental B p η),
    verticalLeft,lieNegZero,add_zero]

theorem tensorial : tensorialType.{u} := by
  intro n d M G P _ _ _ _ S L H B ω
  constructor
  · intro p v w h
    rw [← (BMaurer.verticalTheorem B p).2] at h
    rcases h with ⟨ξ,rfl⟩ | ⟨ξ,rfl⟩
    · exact verticalLeft B ω p ξ w
    · rw [skew,verticalLeft,lieNegZero]
  intro p g v w
  let V := hor B ω p v
  let W := hor B ω p w
  have hv := hor_zero B ω p v
  have hw := hor_zero B ω p w
  have h := actionDerivative B ω p g V W hv hw 0 0
  dsimp only at h ⊢
  rw [map_zero,add_zero,add_zero,zeroLeft,add_zero] at h
  have hv' : principalOneForm B ω.form (B.action.act p g) (principalRightDifferential B g p V) = 0 :=
    (ω.equivariant p g V).trans ((congrArg (principalAdjoint H g⁻¹) hv).trans (map_zero _))
  rw [← onHorizontal B ω _ _ _ hv',← onHorizontal B ω p V W hv] at h
  have step (a b : TS B.totalManifold p) (ξ η : PrincipalLieAlgebra L) :
      eval₂ (L := L) (principalCurvature B ω) (B.action.act p g)
        (principalRightDifferential B g p (a + principalFundamental B p ξ))
        (principalRightDifferential B g p (b + principalFundamental B p η)) =
      eval₂ (L := L) (principalCurvature B ω) (B.action.act p g)
        (principalRightDifferential B g p a) (principalRightDifferential B g p b) := by
    rw [map_add,map_add,BMaurer.fundamentalRight,BMaurer.fundamentalRight,removeVertical]
  have eq := (step V W (principalOneForm B ω.form p v) (principalOneForm B ω.form p w)).trans
    (h.trans (congrArg (principalAdjoint H g⁻¹)
      (removeVertical B ω p V W (principalOneForm B ω.form p v) (principalOneForm B ω.form p w)).symm))
  unfold V W at eq
  rw [hor_add,hor_add] at eq
  exact eq

private theorem evalComp {k : ℕ} {X : Type u} [TopologicalSpace X]
    {R : Manifold k .euclidean X} {f : N → X} (hf : IsSmooth T R f)
    {g : X → P} (hg : IsSmooth R B.totalManifold g) (x : N) (v w : TS T x) :
    eval₂ (L := L) (vectorPullback f hf (vectorPullback g hg (principalCurvature B ω))) x v w =
      eval₂ (L := L) (vectorPullback _ (smooth_comp hf hg) (principalCurvature B ω)) x v w := by
  rw [evalPull,evalPull,evalPull,chain,chain]

private theorem pullEq {f g : N → P} (hf : IsSmooth T B.totalManifold f)
    (hg : IsSmooth T B.totalManifold g) (e : ∀ x, f x = g x) :
    vectorPullback f hf (principalCurvature B ω) = vectorPullback g hg (principalCurvature B ω) := by
  cases funext e
  rfl

theorem localForms : localType.{u} := by
  intro n d M G P _ _ _ _ S L H B ω U hu s
  refine ⟨naturalCurvature H s.smooth ω.form,?_⟩
  intro V hv t m N _ T a b g ha hb hg he x v w
  unfold localForm
  rw [naturalCurvature,naturalCurvature]
  change eval₂ (L := L) (vectorPullback b hb (vectorPullback _ t.smooth (principalCurvature B ω))) x v w =
    principalAdjoint H (g x)⁻¹ (eval₂ (L := L) (vectorPullback a ha
      (vectorPullback _ s.smooth (principalCurvature B ω))) x v w)
  rw [evalComp,evalComp,pullEq B ω (smooth_comp hb t.smooth)
    (smoothChangeOfSection B _ (smooth_comp ha s.smooth) g hg) he,
    evalPull,evalPull,actionDifferential_split B _ (smooth_comp ha s.smooth) _ hg,
    actionDifferential_split B _ (smooth_comp ha s.smooth) _ hg,orbit,orbit,removeVertical]
  exact (tensorial B ω).2 _ _ _ _

end JointTopology.Bundles.Curvature
