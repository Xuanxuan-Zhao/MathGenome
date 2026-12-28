import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernLine
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHopfCurvature
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveChartIntegral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopIntegral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineIntegral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDeRham
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.FibreGenerator
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LocalOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.MayerVietoris
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Cohomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothPrincipal
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.CoveringStructure
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothClassify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_4
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BAssociated
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_12
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCycleTest
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineIntegral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveRing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTopIntegral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrassCW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAssociated
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DetOrientation

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BHopfCurvature
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveChartIntegral
noncomputable section
namespace JointTopology.Bundles.ChernLine
open SmoothManifolds TangentData Frames SmoothFrames InvariantData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

private theorem abelian (g h : U) : g * h = h * g := by
  have scale (a : U) (v : Std ℂ 1) : a.val v = v 0 • a.val (fun _ => 1) := by
    rw [← map_smul]
    congr 1
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simp
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change g.val (h.val v) = h.val (g.val v)
  rw [scale g (h.val v), scale h (g.val v), scale h v, scale g v]
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem trivialAd (C : Model) (g : U) (v : LieFiber C.L) :
    Ad C.L C.H g v = v := by
  have aux (f : U → U) (hf : IsSmooth C.L C.L f) (he : f = id) (e : f 1 = 1) :
      (Eq.rec (motive := fun y _ => LieFiber C.L →ₗ[ℝ] TangentData.TangentSpace C.L y)
        (Classical.choose (differential_exists C.L C.L f hf 1).exists) e) v = v := by
    subst f
    change (Classical.choose (differential_exists C.L C.L id hf 1).exists) v = v
    rw [(differential_exists C.L C.L id hf 1).unique
      (Classical.choose_spec (differential_exists C.L C.L id hf 1).exists)
      (differential_id C.L 1)]
    rfl
  exact aux _ (conjugation_smooth C.L C.H g)
    (by funext x; rw [abelian g x, mul_inv_cancel_right]; rfl) (by simp)

private theorem coordSmooth (C : Model) :
    PartitionData.ScalarContDiffAt ⊤ C.L.smoothStructure.val coord 1 := by
  have h := (C.test C.L id).mp (manifoldContDiff_id _ _ C.L.smoothStructure.property.1)
    (fun _ => 1) 1 (Set.mem_univ _)
  let p : Std ℂ 1 →L[ℝ] ModelData.Euclidean 1 :=
    ContinuousLinearMap.pi fun _ => Complex.imCLM.comp (ContinuousLinearMap.proj 0)
  refine ⟨p.continuous.continuousAt.comp h.1, ?_⟩
  intro c hc hx
  obtain ⟨W,ho,hw,F,hF,he⟩ := h.2 c hc hx
  refine ⟨W,ho,hw,p ∘ F,p.contDiff.comp_contDiffOn hF,?_⟩
  filter_upwards [he] with x hEq
  exact congrArg p hEq

theorem exists_normalized (C : Model) : ∃ Q, Normalized C Q := by
  let a : TangentData.SmoothGerm C.L 1 := ⟨Filter.Germ.ofFun coord,
    Algebra.subset_adjoin ⟨coord, coordSmooth C, rfl⟩⟩
  let l : LieFiber C.L →ₗ[ℝ] ℝ :=
    { toFun := fun v => -(v.val a) / (2 * Real.pi)
      map_add' := by
        intro v w
        change -(v.val a + w.val a) / _ = _
        rw [neg_add, add_div]
      map_smul' := by
        intro c v
        change -(c * v.val a) / (2 * Real.pi) = c * (-(v.val a) / (2 * Real.pi))
        ring }
  refine ⟨⟨l, ⟨(MultilinearMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)) l, fun _ => rfl⟩,
    fun g v => ?_⟩, a, rfl, fun _ => rfl⟩
  rw [trivialAd]

theorem normalized_unique (C : Model) {Q R : homogeneous C.H 1}
    (h : Normalized C Q) (k : Normalized C R) : Q = R := by
  obtain ⟨a, ha, hq⟩ := h
  obtain ⟨b, hb, hr⟩ := k
  have e : a = b := Subtype.ext (ha.trans hb.symm)
  subst b
  exact Subtype.ext (funext fun v => (hq v).trans (hr v).symm)

open P202Specs.CupProduct ProjectiveRingSpec
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue singularRing)
open Geo0702.Cohomology.Spec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Project the finite projective ring basis onto degree two. In dimension
zero the same argument gives zero for every class. -/
theorem projective_span (models : Projective.complexComparison)
    (integral : ProjectiveRingSpec.complexType)
    (change : ProjectiveRingSpec.coefficientsType.{0})
    (μ : NaturalCohomologyRing.{0,0} ℤ) (n : ℕ) :
    ∃ w : H ℝ (X ℂ n) 2, ∀ x : H ℝ (X ℂ n) 2, ∃ r : ℝ, x = r • w ∧ (n = 0 → r = 0) := by
  obtain ⟨e,he,_⟩ := models
  obtain ⟨v,_,_,_,_,hp⟩ := integral μ n (e n) (he n)
  let D := singularRing (X ℂ n)
  let := D.gradedRing
  obtain ⟨w,_,hw⟩ := change n v (μ.ring _) hp ℝ D
  let M := H ℝ (X ℂ n)
  let π := DirectSum.component ℝ ℕ M 2
  have hom (i : ℕ) : ∃ b : M (2*i),
      (DirectSum.of M 2 w)^i = DirectSum.of M (2*i) b := by
    induction i with
    | zero =>
      rw [Nat.mul_zero,pow_zero]
      exact ⟨GradedMonoid.GOne.one (A := H ℝ (X ℂ n)), (DirectSum.of_zero_one (H ℝ (X ℂ n))).symm⟩
    | succ i ih =>
      obtain ⟨b,hb⟩ := ih
      rw [Nat.mul_succ, pow_succ, hb, DirectSum.of_mul_of]
      exact ⟨_,rfl⟩
  refine ⟨w,fun x => ?_⟩
  obtain ⟨c,hc⟩ := hw.surjective (DirectSum.of M 2 x)
  have eq := congrArg π hc
  dsimp only at eq
  rw [map_sum] at eq
  have term (i : Fin (n+1)) :
      π (c i • (DirectSum.of M 2 w)^i.val) = (if i.val = 1 then c i else 0) • w := by
    rw [map_smul]
    split
    · next h =>
        rw [h, pow_one]
        exact congrArg (fun y : M 2 => c i • y) (DirectSum.of_eq_same (β := M) 2 w)
    · next h =>
        obtain ⟨b,hb⟩ := hom i.val
        rw [hb,zero_smul]
        change c i • (DirectSum.of M (2*i.val) b) 2 = 0
        rw [DirectSum.of_eq_of_ne _ _ _ (by omega : 2 ≠ 2*i.val),smul_zero]
  refine ⟨∑ i, if i.val = 1 then c i else 0, ?_, ?_⟩
  · rw [Finset.sum_smul]
    exact (DirectSum.of_eq_same (β := M) 2 x).symm.trans
      (eq.symm.trans (Finset.sum_congr rfl fun i _ => term i))
  · intro hn
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

open CategoryTheory P202Specs.SingularChains

/-- One test on a projective line suffices. The nonzero value also proves
that the test is nonzero, without a separate restriction isomorphism. -/
theorem projective_detection (models : Projective.complexComparison)
    (integral : ProjectiveRingSpec.complexType)
    (change : ProjectiveRingSpec.coefficientsType.{0})
    (μ : NaturalCohomologyRing.{0,0} ℤ) (n : ℕ)
    (x y : H ℝ (X ℂ n) 2)
    (test : 1 ≤ n → ∃ (j : X ℂ 1 ⟶ X ℂ n) (g : homology ℝ ℝ (X ℂ 1) 2),
      Geo0702.Cohomology.Spec.eval ℝ _ 2 (Geo0702.Cohomology.Spec.pullback ℝ j 2 x) g = -1 ∧
      Geo0702.Cohomology.Spec.eval ℝ _ 2 (Geo0702.Cohomology.Spec.pullback ℝ j 2 y) g = -1) :
    x = y := by
  obtain ⟨w,hw⟩ := projective_span models integral change μ n
  obtain ⟨r,hr,h0⟩ := hw x
  obtain ⟨s,hs,k0⟩ := hw y
  rw [hr,hs]
  by_cases hn : n = 0
  · rw [h0 hn,k0 hn]
  obtain ⟨j,g,hx,hy⟩ := test (by omega)
  rw [hr,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul] at hx
  rw [hs,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul] at hy
  have hne : Geo0702.Cohomology.Spec.eval ℝ _ 2 (Geo0702.Cohomology.Spec.pullback ℝ j 2 w) g ≠ 0 := by
    intro e
    rw [e,mul_zero] at hx
    norm_num at hx
  rw [mul_right_cancel₀ hne (hx.trans hy.symm)]

variable {n : ℕ} {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P]
    {S : Manifold n .euclidean Y} {C : Model}
    {B : Principal C S P}

theorem independent (D : ChernWeil.Assignment B)
    {Q R : homogeneous C.H 1} (hq : Normalized C Q) (hr : Normalized C R)
    (ω η : PrincipalConnection B) :
    comparisonValue S 2 (deRhamClassValue S 2 (D.form 1 Q ω)) =
    comparisonValue S 2 (deRhamClassValue S 2 (D.form 1 R η)) := by
  rw [normalized_unique C hq hr, ← D.represents 1 R ω, ← D.represents 1 R η]

open FrameEquivalence SmoothClassify CycleTest
open P202Specs.SmoothSingularComparison

/-- The two classes can be tested using a common principal bundle on
the open set. No identification of connections is required. -/
theorem restrict_class (cw : ChernWeil.resultType.{0})
    {d : ℕ} {Z R : Type} [TopologicalSpace Z] [TopologicalSpace R]
    {T : Manifold d .euclidean Z} {E : Principal C T R}
    (f : Z → Y) (hf : IsSmooth T S f) (g : R → P)
    (hg : IsSmooth E.totalManifold B.totalManifold g)
    (hbase : ∀ p, B.proj (g p) = f (E.proj p))
    (act : ∀ p u, g (E.action.act p u) = B.action.act (g p) u)
    (D : ChernWeil.Assignment B) (D' : ChernWeil.Assignment E)
    (Q : homogeneous C.H 1) (ω : PrincipalConnection B) :
    deRhamPullbackValue f hf 2 (deRhamClassValue S 2 (D.form 1 Q ω)) = D'.hom 1 Q := by
  rw [← D.represents 1 Q ω]
  exact (cw B).2 E f hf g hg hbase act D D' 1 Q

/-- Reduction to two numerical evaluations on the projective line
and the local naturality equations for the classifying embeddings. -/
theorem reduce_to_pairings (detect : CycleTest.complexType) (transfer : transferType)
    (models : Projective.complexComparison) (integral : ProjectiveRingSpec.complexType)
    (change : ProjectiveRingSpec.coefficientsType.{0})
    {V : VBundle ℂ Y} (A : Lift S V) (m : V.Metric)
    (J : Link U.subtype B.toPrincipalBundle V (some m)) (hJ : Evaluates (B := B) A J)
    (ω : PrincipalConnection B) (D : ChernWeil.Assignment B)
    (Q : homogeneous C.H 1)
    (μ : NaturalCohomologyRing.{0,0} ℤ)
    (F : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom)
    (a : ∀ N ≥ 1, ∀ L : SmoothGrass.Geometry ℂ N V.rank, deRhamValue L.model 2)
    (b : ∀ N ≥ 1, SmoothGrass.Geometry ℂ N V.rank → Coh (Grass.Plane ℂ V.rank ↑N) 2)
    (test : ∀ N h (L : SmoothGrass.Geometry ℂ N V.rank), 2 ≤ N →
      ∃ (j : X ℂ 1 ⟶ TopCat.of (Grass.Plane ℂ V.rank ↑N)) (g : homology ℝ ℝ (X ℂ 1) 2),
        Geo0702.Cohomology.Spec.eval ℝ _ 2 (Geo0702.Cohomology.Spec.pullback ℝ j 2 (comparisonValue L.model 2 (a N h L))) g = -1 ∧
        Geo0702.Cohomology.Spec.eval ℝ _ 2 (Geo0702.Cohomology.Spec.pullback ℝ j 2 (b N h L)) g = -1)
    (natural : ∀ N h L (W : Set Y) (ho : IsOpen W) (E : Embedding A m W N) f
      (c : Classified ho E L f) (hi : IsSmooth (openManifold S W ho) S Subtype.val),
      deRhamPullbackValue Subtype.val hi 2 (D.hom 1 Q) =
        deRhamPullbackValue f c.1 2 (a N h L) ∧
      Geo0702.Cohomology.Spec.pullback ℝ (inc W) 2
        (absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of Y) 2
          (Characteristic.chern μ V 1)) =
        Geo0702.Cohomology.Spec.pullback ℝ (underlyingMap _ _ f c.1) 2 (b N h L)) :
    comparisonValue S 2 (deRhamClassValue S 2 (D.form 1 Q ω)) =
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of Y) 2
        (Characteristic.chern μ V 1) := by
  rw [← D.represents 1 Q ω]
  refine detect A m hJ.1 2 1 _ _ (fun N h L => comparisonValue L.model 2 (a N h L)) b ?_ ?_
  · intro N h L
    have step (r : ℕ) (hr : r = 1) (x y : Coh (Grass.Plane ℂ r ↑N) 2)
        (t : 2 ≤ N → ∃ (j : X ℂ 1 ⟶ TopCat.of (Grass.Plane ℂ r ↑N))
          (g : homology ℝ ℝ (X ℂ 1) 2),
          Geo0702.Cohomology.Spec.eval ℝ _ 2 (Geo0702.Cohomology.Spec.pullback ℝ j 2 x) g = -1 ∧ Geo0702.Cohomology.Spec.eval ℝ _ 2 (Geo0702.Cohomology.Spec.pullback ℝ j 2 y) g = -1) :
        x = y := by
      subst r
      cases N with
      | zero => omega
      | succ k => exact projective_detection models integral change μ k x y (fun hk => t (by omega))
    exact step _ J.rank _ _ (test N h L)
  · intro N h L W ho E f c
    have hi : IsSmooth (openManifold S W ho) S Subtype.val :=
      (exists_openSubset_smoothManifold S W ho).choose_spec.2.2
    obtain ⟨hd,ht⟩ := natural N h L W ho E f c hi
    exact ⟨transfer S L.model W ho f c.1 2 (D.hom 1 Q) (a N h L) hi hd,ht⟩

open P202Specs.CohomologyPairs
abbrev castInt := (Int.castRingHom ℝ).toAddMonoidHom

theorem coefficient_unique (F G : CoefficientMaps.{0,0} castInt) (Z : TopCat.{0}) :
    F.absolute Z = G.absolute Z := by
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | ofNat k =>
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    apply (ordinaryCochainsEquiv ℝ ℝ Z k).injective
    apply Finsupp.basisSingleOne.ext
    intro s
    exact (F.absolute_value Z k a s).trans (G.absolute_value Z k a s).symm
  | negSucc k =>
    have hz := ((P202.CohomologyPairs.negative ℤ ℤ).1 Z (Int.negSucc k) (by omega)).1
    exact (Functor.map_isZero (forget₂ _ Ab) hz).eq_of_src _ _

theorem coefficient_pull (F : CoefficientMaps.{0,0} castInt)
    {Z W : TopCat.{0}} (f : Z ⟶ W) (k : ℤ) (x : Absolute ℤ W k) :
    Geo0702.Cohomology.Spec.pullback ℝ f k (absoluteCoefficientMap castInt F W k x) =
      absoluteCoefficientMap castInt F Z k (Geo0702.Cohomology.Spec.pullback ℤ f k x) := by
  unfold absoluteCoefficientMap
  let G := Geo0702.Cohomology.coefficientMaps.{0,0} castInt
  rw [coefficient_unique F G W, coefficient_unique F G Z]
  exact Geo0702.Cohomology.changeCoefficients_pullback castInt f k x

open LineSpaces in
theorem tautological_integral (lines : Characteristic.complexLineType)
    (μ : NaturalCohomologyRing.{0,0} ℤ) :
    ∃ (T : VBundle ℂ (Infinite ℂ)), LineClass.Taut T ∧ T.rank = 1 ∧
      ∃ g, fundamental g ∧
        LineSpaces.eval (Characteristic.chern μ (T.pullback (incl ℂ)) 1) g = -1 := by
  obtain ⟨E,laws,_,hc,_,g,hg,_,hd⟩ := lines
  obtain ⟨T,t,r⟩ := hc.1
  refine ⟨T,t,r,g,hg,?_⟩
  obtain ⟨d,h⟩ := hd T t r
  obtain ⟨_,he,⟨d',e⟩,_⟩ := laws (T.pullback (incl ℂ)) r
  rw [he μ]
  rw [e,map_neg,LinearMap.neg_apply] at h
  simpa only [neg_neg] using congrArg Neg.neg h

section Universal
open LineSpaces Grass

def stage (k : ℕ) : C(Projective.Lines ℂ k, Infinite ℂ) :=
  ⟨extendPlane le_top, continuous_iSup_rng (i := k+1) continuous_coinduced_rng⟩

def axis (M : Schubert.Model ℂ 1) {k : ℕ} (h : 1 ≤ k) : X ℂ 1 ⟶ X ℂ k :=
  TopCat.ofHom ⟨Projective.inclusion h, by
    obtain ⟨_,_,_,e,_⟩ := M.stages (k+1)
    obtain ⟨_,_,_,u,_⟩ := M.stages 2
    exact e.continuous_iff.mpr u.continuous⟩

theorem stage_restriction (M : Schubert.Model ℂ 1) {k : ℕ} (h : 1 ≤ k)
    (T : VBundle ℂ (Infinite ℂ)) (μ : NaturalCohomologyRing.{0,0} ℤ)
    (laws : Characteristic.complexType.{0}) (F : CoefficientMaps.{0,0} castInt) :
    Geo0702.Cohomology.Spec.pullback ℝ (axis M h) 2
      (absoluteCoefficientMap castInt F (X ℂ k) 2
        (Characteristic.chern μ (T.pullback (stage k)) 1)) =
      absoluteCoefficientMap castInt F (X ℂ 1) 2
        (Characteristic.chern μ (T.pullback (incl ℂ)) 1) := by
  rw [coefficient_pull]
  apply congrArg
  have e (j : ℕ) :
      Characteristic.chern μ (T.pullback (stage j)) 1 =
        Geo0702.Cohomology.Spec.pullback ℤ (TopCat.ofHom (stage j)) 2 (Characteristic.chern μ T 1) :=
    (laws μ T).2.2.2.2.2 (stage j) 1
  change _ = Characteristic.chern μ (T.pullback (stage 1)) 1
  rw [e k,e 1]
  let H := ordinaryCohomologyFunctor ℤ ℤ 2
  exact (ConcreteCategory.congr_hom
    (H.map_comp (TopCat.ofHom (stage k)).op (axis M h).op)
    (Characteristic.chern μ T 1)).symm

end Universal

section Evaluation
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation P202Specs.CompactOrientation
open HomologicalComplex CategoryTheory.Limits DiskSpec
open private Geo0702.FibreGenerator.evaluation_classOf_general from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.FibreGenerator
open private BDeRham.realRep from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDeRham

private theorem projection_iso (R : Type) [CommRing R] (W : Pair.{0}) [IsEmpty W.sub] :
    IsIso (projection (ordinaryFunctor R R) W) := by
  have h : inclusion (ordinaryFunctor R R) W = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (P202.SingularDegreeZero.emptyOrdinaryX R R W.sub i).eq_of_src _ _
  change IsIso (cokernel.π (inclusion (ordinaryFunctor R R) W))
  rw [h]
  infer_instance

private theorem eval_supported (R : Type) [CommRing R] (k : ℕ)
    (a : (ordinaryCochains R R (TopCat.of Y)).cycles (k : ℤ))
    (g : homology R R (TopCat.of Y) k) (z : Chains R (TopCat.of Y) k)
    (hz : Represents R (supportedPair Y Set.univ) z (absoluteToSupported R Y k g)) :
    Geo0702.Cohomology.Spec.eval R _ k
      ((ordinaryCochains R R (TopCat.of Y)).homologyπ (k : ℤ) a) g =
      cocycleValue R (TopCat.of Y) k a z := by
  let W := supportedPair Y Set.univ
  let : IsEmpty W.sub := ⟨fun x => x.property (Set.mem_univ _)⟩
  let p := projection (ordinaryFunctor R R) W
  let : IsIso p := projection_iso R W
  let K := ordinaryComplex R R (TopCat.of Y)
  let b := (ordinaryNonnegativeIso R R (TopCat.of Y) k).inv z
  obtain ⟨hb,he⟩ := hz
  have h : K.d k ((k : ℤ)-1) b = 0 := by
    apply (ModuleCat.mono_iff_injective (p.f ((k : ℤ)-1))).mp inferInstance
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (p.comm (k : ℤ) ((k : ℤ)-1)) b).symm.trans hb
  have eg : P202Specs.SpheresDisks.classOf R K k b h = g := by
    apply (ModuleCat.mono_iff_injective (homologyMap p (k : ℤ))).mp inferInstance
    exact (P202.MayerVietoris.classOf_map.{0,0} p _ b h hb).trans he
  rw [← eg]
  exact Geo0702.FibreGenerator.evaluation_classOf_general K k a b h

theorem eval_change (coeff : OrientationSpec.coefficientsType.{0,0})
    [CompactSpace Y] (s : OrientationData.SignedCharts S)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth S))
    (p : P202Specs.LocalOrientation.Orientation ℝ (forgetSmooth S))
    (ho : OrientationSpec.Matches ℤ s o.val) (hp : OrientationSpec.Matches ℝ s p.val)
    (g : homology ℤ ℤ (TopCat.of Y) n) (h : homology ℝ ℝ (TopCat.of Y) n)
    (hg : HasLocalValues ℤ o.val Set.univ (absoluteToSupported ℤ Y n g))
    (hh : HasLocalValues ℝ p.val Set.univ (absoluteToSupported ℝ Y n h))
    (F : CoefficientMaps.{0,0} castInt) (x : H ℤ (TopCat.of Y) n) :
    Geo0702.Cohomology.Spec.eval ℝ _ n (absoluteCoefficientMap castInt F (TopCat.of Y) n x) h =
      (Geo0702.Cohomology.Spec.eval ℤ _ n x g : ℝ) := by
  let W := supportedPair Y Set.univ
  let φ := Int.castRingHom ℝ
  obtain ⟨z,hz,ez⟩ := P202.MayerVietoris.classOf_surjective.{0,0}
    (ordinary ℤ ℤ W) n (absoluteToSupported ℤ Y n g)
  let pr := projection (ordinaryFunctor ℤ ℤ) W
  let : IsEmpty W.sub := ⟨fun y => y.property (Set.mem_univ _)⟩
  let : IsIso pr := projection_iso ℤ W
  let a := (ordinaryNonnegativeIso ℤ ℤ (TopCat.of Y) n).hom (inv (pr.f (n : ℤ)) z)
  have ha : Represents ℤ W a (absoluteToSupported ℤ Y n g) := by
    have e : rel ℤ W a = z := by
      unfold rel a
      exact (congrArg (fun q => (pr.f (n : ℤ)) q)
        (Iso.hom_inv_id_apply (ordinaryNonnegativeIso ℤ ℤ W.space n) (inv (pr.f (n : ℤ)) z))).trans
        (IsIso.inv_hom_id_apply (pr.f (n : ℤ)) z)
    unfold Represents
    rw [e]
    exact ⟨hz,ez⟩
  have hb := coeff ℤ ℝ φ n Y S s o p ho hp Set.univ isCompact_univ _ _ hg hh a ha
  obtain ⟨u,rfl⟩ := P202.CupProduct.classMap_surjective ℤ (TopCat.of Y) n x
  obtain ⟨v,hv,ev⟩ := BDeRham.realRep φ F (TopCat.of Y) n u
  rw [hv,eval_supported ℝ n v h _ hb,eval_supported ℤ n u g _ ha]
  let f : Chains ℤ (TopCat.of Y) n →+ Chains ℝ (TopCat.of Y) n :=
    Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom
  change cocycleValue ℝ _ n v (f a) = φ (cocycleValue ℤ _ n u a)
  generalize a = b
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | single t r =>
    have e : Finsupp.single t r = r • (Finsupp.single t (1 : ℤ)) := by simp
    have e' : f (Finsupp.single t 1) = Finsupp.single t 1 := by
      change Finsupp.mapRange φ φ.map_zero _ = _
      simp
    rw [e,map_zsmul,e',map_zsmul,map_zsmul,map_zsmul,ev]

open OrientationData LineSpaces
open Specs.Geo0702.Euler.DeRhamBridge (calculus)

theorem real_orientation (convertSigns : OrientationSpec.conversionType.{0})
    (orient : DetData.signed_orientationType.{0}) (charts : DetData.signed_chartsType.{0})
    (ordinaryClass : OrientationSpec.ordinaryType.{0,0})
    [CompactSpace Y] (s : SignedCharts S) :
    ∃ (r : OrientationData.Orientation S)
      (p : P202Specs.LocalOrientation.Orientation ℝ (forgetSmooth S))
      (h : homology ℝ ℝ (TopCat.of Y) n),
      RepresentsSignedCharts r.val s ∧ OrientationSpec.Matches ℝ s p.val ∧
      HasLocalValues ℝ p.val Set.univ (absoluteToSupported ℝ Y n h) := by
  obtain ⟨r,hres,_⟩ := orient S s
  obtain ⟨s',hs',p,hp⟩ := convertSigns ℝ n Y S r
  have eq : s' = s := ((charts S r.val).mp r.property).unique hs' hres
  subst s'
  obtain ⟨h,hh,_⟩ := (ordinaryClass ℝ n Y (forgetSmooth S) p isCompact_univ).2
  exact ⟨r,p,h,hres,hp,hh⟩

theorem signed_pairings
    (coeff : OrientationSpec.coefficientsType.{0,0})
    (convertSigns : OrientationSpec.conversionType.{0})
    (orient : DetData.signed_orientationType.{0}) (charts : DetData.signed_chartsType.{0})
    (ordinaryClass : OrientationSpec.ordinaryType.{0,0}) (top : BTopIntegralSpec.evaluation)
    [CompactSpace Y] (s : SignedCharts S)
    (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth S))
    (ho : OrientationSpec.Matches ℤ s o.val)
    (g : homology ℤ ℤ (TopCat.of Y) n)
    (hg : HasLocalValues ℤ o.val Set.univ (absoluteToSupported ℤ Y n g))
    (F : CoefficientMaps.{0,0} castInt) (x : H ℤ (TopCat.of Y) n) :
    ∃ (r : OrientationData.Orientation S) (h : homology ℝ ℝ (TopCat.of Y) n),
      RepresentsSignedCharts r.val s ∧
      Geo0702.Cohomology.Spec.eval ℝ _ n (absoluteCoefficientMap castInt F (TopCat.of Y) n x) h =
        (Geo0702.Cohomology.Spec.eval ℤ _ n x g : ℝ) ∧
      ∀ ω : ChernWeil.ClosedForm S n, Geo0702.Cohomology.Spec.eval ℝ _ n
        (comparisonValue S n (deRhamClassValue S n ω)) h =
          integrateValue r ω.val isClosed_closure.isCompact := by
  obtain ⟨r,p,h,hres,hp,hh⟩ := real_orientation (S := S) convertSigns orient charts ordinaryClass s
  refine ⟨r,h,hres,eval_change coeff s o p ho hp g h hg hh F x,?_⟩
  intro ω
  obtain ⟨_,ev⟩ := top S r s hres p hp h hh ω.val
  exact ev

theorem axis_pairings
    (coeff : OrientationSpec.coefficientsType.{0,0})
    (convertSigns : OrientationSpec.conversionType.{0})
    (orient : DetData.signed_orientationType.{0}) (charts : DetData.signed_chartsType.{0})
    (ordinaryClass : OrientationSpec.ordinaryType.{0,0})
    (top : BTopIntegralSpec.evaluation) (compute : LineIntegral.computation)
    (laws : Characteristic.complexType.{0})
    (M : Grass.Schubert.Model ℂ 1) (μ : NaturalCohomologyRing.{0,0} ℤ)
    (F : CoefficientMaps.{0,0} castInt)
    (T : VBundle ℂ (Infinite ℂ)) (G : LineIntegral.Atlas)
    (s : SignedCharts G.model) (o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth G.model))
    (ho : OrientationSpec.Matches ℤ s o.val) (g : homology ℤ ℤ (TopCat.of CP) 2)
    (hg : HasLocalValues ℤ o.val Set.univ (absoluteToSupported ℤ CP 2 g))
    (he : LineSpaces.eval (Characteristic.chern μ (T.pullback (incl ℂ)) 1) g = -1) :
    let := G.closed.1
    ∃ (r : OrientationData.Orientation G.model) (h : homology ℝ ℝ (X ℂ 1) 2),
      RepresentsSignedCharts r.val s ∧
      (∀ k (hk : 1 ≤ k), Geo0702.Cohomology.Spec.eval ℝ _ 2 (Geo0702.Cohomology.Spec.pullback ℝ (axis M hk) 2
          (absoluteCoefficientMap castInt F (X ℂ k) 2
            (Characteristic.chern μ (T.pullback (stage k)) 1))) h = -1) ∧
      ∀ (ω : ChernWeil.ClosedForm G.model 2),
        integrateValue r ω.val isClosed_closure.isCompact = LineIntegral.integralCP G LineIntegral.A →
        Geo0702.Cohomology.Spec.eval ℝ _ 2
          (comparisonValue G.model 2 (deRhamClassValue G.model 2 ω)) h = -1 := by
  let := G.closed.1
  have q := signed_pairings (n := 2) (Y := CP) (S := G.model) coeff convertSigns orient charts
    ordinaryClass top s o ho g hg F (Characteristic.chern μ (T.pullback (incl ℂ)) 1)
  let r := q.choose
  let h := q.choose_spec.choose
  have et := q.choose_spec.choose_spec.2.1
  have ef := q.choose_spec.choose_spec.2.2
  refine ⟨r,h,q.choose_spec.choose_spec.1,?_,?_⟩
  · intro k hk
    rw [stage_restriction M hk T μ laws F]
    exact et.trans ((congrArg (Int.cast : ℤ → ℝ) he).trans (by norm_num))
  · intro ω hi
    have hG := compute.2.2.2.2.2.2.2.2 G
    exact (ef ω).trans (hi.trans hG.2.2.1)

end Evaluation
end JointTopology.Bundles.ChernLine
end

noncomputable section
namespace JointTopology.Bundles.ChernLine
open SmoothManifolds
open Specs.Geo0702.Core.Principal
set_option maxHeartbeats 1200000

section Models
variable {G X R : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace R] {n d e : ℕ} {S : Manifold n .euclidean X}
    {L : Manifold d .euclidean G} {L' : Manifold e .euclidean G}

private theorem model_dim (h : IsSmooth L L' id) (k : IsSmooth L' L id) : d = e := by
  obtain ⟨a,ha⟩ := (differential_exists L L' id h 1).exists
  obtain ⟨b,hb⟩ := (differential_exists L' L id k 1).exists
  have tab : b.comp a = LinearMap.id :=
    (differential_exists L L id (manifoldContDiff_id _ _ L.smoothStructure.property.1) 1).unique
      (differential_comp L L' L id id h k 1 a b ha hb) (differential_id L 1)
  have tba : a.comp b = LinearMap.id :=
    (differential_exists L' L' id (manifoldContDiff_id _ _ L'.smoothStructure.property.1) 1).unique
      (differential_comp L' L L' id id k h 1 b a hb ha) (differential_id L' 1)
  let eqv : LieFiber L ≃ₗ[ℝ] LieFiber L' := LinearEquiv.ofLinearMap a b tba tab
  have eq := ((principalLieCoordinates L).symm.trans
    (eqv.trans (principalLieCoordinates L'))).finrank_eq
  simpa [ModelData.Euclidean] using eq

/-- Changing the group presentation preserves the underlying bundle
and the smooth maps into its total space. -/
theorem changeModel {H : LieStructure L} (H' : LieStructure L')
    (h : IsSmooth L L' id) (k : IsSmooth L' L id) (D : SmoothPrincipalBundle S L H R) :
    ∃ D' : SmoothPrincipalBundle S L' H' R, D'.toPrincipalBundle = D.toPrincipalBundle ∧
    ∀ {t : ℕ} {Z : Type} [TopologicalSpace Z] (T : Manifold t .euclidean Z) (f : Z → R),
      IsSmooth T D'.totalManifold f ↔ IsSmooth T D.totalManifold f := by
  have ed := model_dim h k
  subst e
  have eq := CoveringStructure.smoothStructure_eq_of_id L L' h k
  let prod {m : ℕ} {a c : ModelKind} {Y : Type} [TopologicalSpace Y]
      {T : Manifold m a Y} (p : PrincipalProduct (c := c) T L) :
      PrincipalProduct (c := c) T L' :=
    ⟨p.coordinates,p.manifold,by rw [← eq]; exact p.atlas_eq⟩
  let D' : SmoothPrincipalBundle S L' H' R := {
    toPrincipalBundle := D.toPrincipalBundle
    totalManifold := D.totalManifold
    smooth_proj := D.smooth_proj
    actionProduct := prod D.actionProduct
    smooth_action := D.smooth_action
    smooth_charts := by
      intro i hi
      obtain ⟨p,hp,hq⟩ := D.smooth_charts i hi
      exact ⟨prod p,hp,hq⟩ }
  exact ⟨D',rfl,fun _ _ => Iff.rfl⟩

end Models
end JointTopology.Bundles.ChernLine
end

noncomputable section
namespace JointTopology.Bundles.ChernLine
open SmoothManifolds Frames SmoothFrames SmoothClassify FrameEquivalence Grass
open Specs.Geo0702.Core.Principal
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
section Stages
variable {r N d : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold d .euclidean X} {V : VBundle ℂ X} {A : Lift S V} {m : V.Metric}
    {W : Set X}
abbrev UnitModel (r : ℕ) := MatrixModel (isometryGroup ℂ r).subtype

theorem model_id (C D : UnitModel r) : IsSmooth C.L D.L id :=
  (D.test C.L id).mpr ((C.test C.L id).mp
    (manifoldContDiff_id _ _ C.L.smoothStructure.property.1))

structure StageBundle (C : UnitModel r) (D : SmoothGrass.Geometry ℂ N r) where
  bundle : Principal C D.model (Stiefel ℂ r ↑N)
  proj : bundle.proj = spanMap
  act : ∀ a g, bundle.action.act a g = Grass.right a g
  test : ∀ {t : ℕ} {Y : Type} [TopologicalSpace Y] (T : Manifold t .euclidean Y)
    (f : Y → Stiefel ℂ r ↑N), IsSmooth T bundle.totalManifold f ↔
      ∀ i j, BundleData.SmoothOnBase T (fun y => SmoothGrass.entries (f y) i j) Set.univ

theorem stage_exists (C : UnitModel r) (D : SmoothGrass.Geometry ℂ N r) :
    Nonempty (StageBundle C D) := by
  let C₀ : UnitModel r := D.charts.groupModel
  obtain ⟨D',he,ht⟩ := changeModel C.H (model_id C₀ C) (model_id C C₀) D.charts.bundle
  refine ⟨⟨D',?_,?_,fun T f => (ht T f).trans (D.charts.test T f)⟩⟩
  · exact (congrArg PrincipalBundle.proj he).trans D.charts.projection
  · intro a g
    exact (congrArg (fun B => B.action.act a g) he).trans (D.charts.action a g)

variable {C : UnitModel r} {B : Principal C S P}
  (J : Link (isometryGroup ℂ r).subtype B.toPrincipalBundle V (some m))

def modelFrame (p : P) : Std ℂ r ≃ₗ[ℂ] V.E (B.proj p) :=
  (J.linear _ p rfl).choose

lemma frame_ev (p : P) (v : Std ℂ r) :
    J.ev p v = ⟨B.proj p,modelFrame (B := B) J p v⟩ :=
  (J.linear _ p rfl).choose_spec.1 v

variable (E : Embedding A m W N)
abbrev RestrictTotal (B : Principal C S P) (W : Set X) :=
  PullbackTotal B.toPrincipalBundle (Subtype.val : W → X)

def frameImage (z : RestrictTotal B W) : Stiefel ℂ r ↑N where
  eval := (E.L (B.proj z.val.2)).comp (modelFrame (B := B) J z.val.2).toLinearMap
  inj := (E.inj _ (z.property ▸ z.val.1.property : B.proj z.val.2 ∈ W)).comp
    (modelFrame (B := B) J z.val.2).injective
  orth := by
    have h : B.proj z.val.2 ∈ W := z.property ▸ z.val.1.property
    refine ⟨N, le_rfl, fun v i hi => E.zero _ h _ i hi, fun v w => ?_⟩
    exact (E.iso _ h _ _).trans ((J.linear _ z.val.2 rfl).choose_spec.2 v w)

theorem image_span (z : RestrictTotal B W) (f : W → Plane ℂ r ↑N)
    (hf : ∀ y, LinearMap.range (E.L y.val) = (f y).space) :
    spanMap (frameImage (B := B) J E z) = f z.val.1 := by
  have ext {a b : Plane ℂ r ↑N} (h : a.space = b.space) : a = b := by
    cases a; cases b; congr
  apply ext
  change LinearMap.range ((E.L (B.proj z.val.2)).comp
    (modelFrame (B := B) J z.val.2).toLinearMap) = _
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  exact (congrArg (fun x => LinearMap.range (E.L x)) z.property.symm).trans (hf z.val.1)

theorem image_act (z : RestrictTotal B W) (g : isometryGroup ℂ r) :
    frameImage (B := B) J E ((pullbackAction B.toPrincipalBundle Subtype.val).act z g) =
      Grass.right (frameImage (B := B) J E z) g := by
  have ext {a b : Stiefel ℂ r ↑N} (h : a.eval = b.eval) : a = b := by
    cases a; cases b; congr
  apply ext
  apply LinearMap.ext
  intro v
  have e := J.act z.val.2 g v
  rw [frame_ev (B := B),frame_ev (B := B)] at e
  exact congrArg (fun t : V.Total => E.L t.1 t.2) e

theorem image_smooth (hJ : Evaluates (B := B) A J)
    {L : SmoothGrass.Geometry ℂ N r} (D : StageBundle C L)
    {t : ℕ} (Z : Manifold t .euclidean (RestrictTotal B W))
    (hp : IsSmooth Z B.totalManifold (fun z => z.val.2)) :
    IsSmooth Z D.bundle.totalManifold (frameImage (B := B) J E) := by
  apply (D.test _ _).mpr
  intro i j
  let v : Std ℂ r := Pi.single j 1
  have h := (hJ.2 Z (fun z => z.val.2)).1.mp hp v
  simp_rw [frame_ev (B := B)] at h
  exact E.smooth Z (fun z => B.proj z.val.2)
    (fun z => modelFrame (B := B) J z.val.2 v)
    (fun z => z.property ▸ z.val.1.property) h i.val
end Stages
end JointTopology.Bundles.ChernLine
end

noncomputable section
namespace JointTopology.Bundles.ChernLine
open SmoothManifolds Frames SmoothFrames SmoothClassify FrameEquivalence Grass
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus InvariantData
open private Geo0702.PrincipalGluing.smooth_pullback_bundle from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
section Local
variable {r N d : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold d .euclidean X} {V : VBundle ℂ X} {A : Lift S V} {m : V.Metric}
    {W : Set X} {C : UnitModel r} {B : Principal C S P}
    (J : Link (isometryGroup ℂ r).subtype B.toPrincipalBundle V (some m))
    (hJ : Evaluates (B := B) A J)
    (ho : IsOpen W) (E : Embedding A m W N)
    {L : SmoothGrass.Geometry ℂ N r} (D : StageBundle C L)
    (f : W → Plane ℂ r ↑N) (hf : IsSmooth (openManifold S W ho) L.model f)
    (hr : ∀ z, LinearMap.range (E.L z.val) = (f z).space)

include hJ D ho in
theorem image_continuous :
    Continuous (frameImage (B := B) J E) := by
  let T := openManifold S W ho
  have hi : IsSmooth T S Subtype.val := (exists_openSubset_smoothManifold S W ho).choose_spec.2.2
  let R := Geo0702.PrincipalGluing.smooth_pullback_bundle B Subtype.val continuous_subtype_val hi
  have h := image_smooth (B := B) J E hJ D R.bundle.totalManifold R.smooth_totalMap
  exact continuous_iff_continuousAt.mpr fun z => (h z).1

include hJ hr in
theorem frame_naturality (cw : ChernWeil.resultType.{0})
    (hi : IsSmooth (openManifold S W ho) S Subtype.val)
    (F : ChernWeil.Assignment B) (G : ChernWeil.Assignment D.bundle)
    {k : ℕ} (Q : homogeneous C.H k) :
    deRhamPullbackValue Subtype.val hi (2*k) (F.hom k Q) =
      deRhamPullbackValue f hf (2*k) (G.hom k Q) := by
  let R := Geo0702.PrincipalGluing.smooth_pullback_bundle B Subtype.val continuous_subtype_val hi
  let I := (cw R.bundle).1.some
  have pr : ∀ z, R.bundle.proj z = z.val.1 := by
    intro z
    rw [show R.bundle.proj = _ from congrArg PrincipalBundle.proj R.underlying]
    rfl
  have act : R.bundle.action = pullbackAction B.toPrincipalBundle Subtype.val :=
    congrArg PrincipalBundle.action R.underlying
  have a := (cw B).2 R.bundle Subtype.val hi _ R.smooth_totalMap
    (fun z => by rw [pr]; exact z.property.symm)
    (fun z g => by rw [act]; rfl) F I k Q
  refine a.trans (Eq.symm ?_)
  refine (cw D.bundle).2 R.bundle f hf _
    (image_smooth (B := B) J E hJ D R.bundle.totalManifold R.smooth_totalMap) ?_ ?_ G I k Q
  · intro z
    rw [D.proj, pr]
    exact image_span (B := B) J E z f hr
  · intro z g
    rw [act,D.act]
    exact image_act (B := B) J E z g
end Local
end JointTopology.Bundles.ChernLine
end

noncomputable section
namespace JointTopology.Bundles.ChernLine
open SmoothManifolds Frames SmoothFrames SmoothClassify FrameEquivalence Grass LineSpaces
open Specs.Geo0702.Core.Principal
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
section Iso
variable {X Z Y P R : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace R]
    {V : VBundle ℂ X} {T : VBundle ℂ Z}
    {B : PrincipalBundle (isometryGroup ℂ 1) X P}
    {D : PrincipalBundle (isometryGroup ℂ 1) Z R}
    {m : V.Metric} {u : T.Metric}

theorem linked_pullbacks (corr : FrameEquivalence.statement) (upgrade : Associated.Expected.iso.{0})
    (J : Link (isometryGroup ℂ 1).subtype B V (some m))
    (K : Link (isometryGroup ℂ 1).subtype D T (some u))
    (a : C(Y,X)) (b : C(Y,Z))
    (g : PullbackTotal B a → R) (hg : Continuous g)
    (hbase : ∀ p, D.proj (g p) = b p.val.1)
    (act : ∀ p t, g ((pullbackAction B a).act p t) = D.action.act (g p) t) :
    Nonempty ((V.pullback a).Iso (T.pullback b)) := by
  let F := Specs.Geo0702.Core.Principal.pullback B a a.continuous
  let G := Specs.Geo0702.Core.Principal.pullback D b b.continuous
  let l : PrincipalMap F G (ContinuousMap.id Y) := {
    toFun := ⟨fun p => ⟨(p.val.1,g p),(hbase p).symm⟩,
      (continuous_subtype_val.fst.prodMk hg).subtype_mk _⟩
    over_base := fun _ => rfl
    equivariant := fun p t => Subtype.ext (Prod.ext rfl (act p t)) }
  obtain ⟨e,_⟩ := upgrade F G l
  have h := ((corr ℂ).1 1).2
  obtain ⟨_,hl,_,I,_⟩ := (h.2 (by rfl) J).2.2 a
  obtain ⟨_,hk,_,L,_⟩ := (h.2 (by rfl) K).2.2 b
  obtain ⟨E,_⟩ := (h.2 hl I).2.1 hk L
  exact ⟨(E e).toIso⟩
end Iso

section ClassifiedIso
variable {N d : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold d .euclidean X} {V : VBundle ℂ X} {A : Lift S V} {m : V.Metric}
    {W : Set X} {C : UnitModel 1} {B : Principal C S P}

def toUnion (N : ℕ) : C(Plane ℂ 1 ↑N, Infinite ℂ) :=
  ⟨extendPlane le_top, continuous_iSup_rng (i := N) continuous_coinduced_rng⟩

theorem classified_iso (corr : FrameEquivalence.statement) (upgrade : Associated.Expected.iso.{0})
    (J : Link (isometryGroup ℂ 1).subtype B.toPrincipalBundle V (some m))
    (hJ : Evaluates (B := B) A J)
    (ho : IsOpen W) (E : Embedding A m W N)
    {L : SmoothGrass.Geometry ℂ N 1} (D : StageBundle C L)
    (f : C(↥W,Plane ℂ 1 ↑N)) (hr : ∀ z, LinearMap.range (E.L z.val) = (f z).space)
    {T : VBundle ℂ (Infinite ℂ)} (ht : LineClass.Taut T) :
    Nonempty ((V.pullback (⟨Subtype.val,continuous_subtype_val⟩ : C(↥W,X))).Iso
      (T.pullback ((toUnion N).comp f))) := by
  obtain ⟨R,pr,act,u,⟨K⟩⟩ := ht
  let g := frameImage (B := B) J E
  have hg : Continuous g := image_continuous (B := B) J hJ ho E D
  have he : Continuous (extend (𝕜 := ℂ) (r := 1) (s := ↑N) le_top) :=
    continuous_iSup_rng (i := N) continuous_coinduced_rng
  refine linked_pullbacks corr upgrade J K _ _ (Grass.extend le_top ∘ g) (he.comp hg) ?_ ?_
  · intro z
    rw [pr]
    exact congrArg (toUnion N) (image_span (B := B) J E z f hr)
  · intro z t
    rw [act]
    exact congrArg (Grass.extend le_top) (image_act (B := B) J E z t)
end ClassifiedIso

end JointTopology.Bundles.ChernLine
end

noncomputable section
namespace JointTopology.Bundles.ChernLine
open SmoothManifolds Frames SmoothFrames SmoothClassify FrameEquivalence Grass LineSpaces
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus InvariantData
open P202Specs.CupProduct P202Specs.CohomologyPairs P202Specs.SmoothSingularComparison
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open Geo0702.Cohomology.Spec CategoryTheory
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

def IsoLaw : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (V W : VBundle ℂ X), V.rank = 1 → W.rank = 1 →
    V.Iso W → ∀ μ : NaturalCohomologyRing.{0,0} ℤ,
      Characteristic.chern μ V 1 = Characteristic.chern μ W 1

theorem restrict_topological (iso : IsoLaw) (laws : Characteristic.complexType.{0})
    {X : Type} [TopologicalSpace X] (W : Set X)
    {k : ℕ} (f : C(↥W,Projective.Lines ℂ k))
    (V : VBundle ℂ X) (v : V.rank = 1) (T : VBundle ℂ (Infinite ℂ)) (t : T.rank = 1)
    (i : (V.pullback (⟨Subtype.val,continuous_subtype_val⟩ : C(↥W,X))).Iso
      (T.pullback ((stage k).comp f)))
    (μ : NaturalCohomologyRing.{0,0} ℤ) (F : CoefficientMaps.{0,0} castInt) :
    Geo0702.Cohomology.Spec.pullback ℝ (CycleTest.inc W) 2
      (absoluteCoefficientMap castInt F _ 2 (Characteristic.chern μ V 1)) =
    Geo0702.Cohomology.Spec.pullback ℝ (TopCat.ofHom f) 2
      (absoluteCoefficientMap castInt F _ 2 (Characteristic.chern μ (T.pullback (stage k)) 1)) := by
  rw [coefficient_pull, coefficient_pull]
  apply congrArg
  let j : C(↥W,X) := ⟨Subtype.val,continuous_subtype_val⟩
  refine ((laws μ V).2.2.2.2.2 j 1).symm.trans ((iso (V.pullback j) (T.pullback ((stage k).comp f)) v t i μ).trans ?_)
  refine ((laws μ T).2.2.2.2.2 ((stage k).comp f) 1).trans (Eq.trans ?_ (congrArg (Geo0702.Cohomology.Spec.pullback ℤ (TopCat.ofHom f) 2) ((laws μ T).2.2.2.2.2 (stage k) 1).symm))
  let H := ordinaryCohomologyFunctor ℤ ℤ 2
  exact ConcreteCategory.congr_hom
    (H.map_comp (TopCat.ofHom (stage k)).op (TopCat.ofHom f).op) (Characteristic.chern μ T 1)

theorem classified_line {n r N : ℕ} {X : Type} [TopologicalSpace X]
    {S : Manifold n .euclidean X} {V : VBundle ℂ X} {A : Lift S V} {m : V.Metric}
    {W : Set X} {ho : IsOpen W} (E : Embedding A m W N) (e : r = 1)
    (D : SmoothGrass.Geometry ℂ N r) (f : W → Plane ℂ r ↑N)
    (hf : IsSmooth (openManifold S W ho) D.model f)
    (hr : ∀ z, LinearMap.range (E.L z.val) = (f z).space) :
    ∃ (L : SmoothGrass.Geometry ℂ N 1) (g : W → Plane ℂ 1 ↑N),
      IsSmooth (openManifold S W ho) L.model g ∧
      ∀ z, LinearMap.range (E.L z.val) = (g z).space := by
  subst r
  exact ⟨D,f,hf,hr⟩

def StageLaw (C : Model) (Q : homogeneous C.H 1)
    (T : VBundle ℂ (Infinite ℂ)) (μ : NaturalCohomologyRing.{0,0} ℤ)
    (F : CoefficientMaps.{0,0} castInt) : Prop :=
  ∀ (k : ℕ) (L : SmoothGrass.Geometry ℂ (k+1) 1) (D : StageBundle C L)
    (G : ChernWeil.Assignment D.bundle),
    comparisonValue L.model 2 (G.hom 1 Q) =
      absoluteCoefficientMap castInt F _ 2 (Characteristic.chern μ (T.pullback (stage k)) 1)

theorem reduce_to_stages (iso : IsoLaw) (laws : Characteristic.complexType.{0})
    (corr : FrameEquivalence.statement) (upgrade : Associated.Expected.iso.{0})
    (cw : ChernWeil.resultType.{0}) (detect : CycleTest.compactType)
    (transfer : CycleTest.transferType) (classify : SmoothClassify.complexType)
    (finite : ∀ (C : Model) (Q : homogeneous C.H 1), Normalized C Q →
      ∀ (μ : NaturalCohomologyRing.{0,0} ℤ) (F : CoefficientMaps.{0,0} castInt),
      ∃ T, LineClass.Taut T ∧ T.rank = 1 ∧ StageLaw C Q T μ F) : resultType := by
  intro C
  refine ⟨exists_normalized C,?_⟩
  intro Q hq n X P _ _ S V A m B J hJ ω D μ F
  obtain ⟨T,ht,t,hs⟩ := finite C Q hq μ F
  rw [← D.represents 1 Q ω]
  apply detect 2
  intro K hK
  obtain ⟨W,ho,hW,k,_,he⟩ := classify A m hJ.1 K hK
  refine ⟨W,ho,hW,?_⟩
  obtain ⟨E,L,f,_,hc,_⟩ := he (k+1) (by omega)
  obtain ⟨R,g,hg,hr⟩ := classified_line (ho := ho) E J.rank L f hc.1 hc.2.1
  let Z := (stage_exists C R).some
  let G := (cw Z.bundle).1.some
  have hi := (exists_openSubset_smoothManifold S W ho).choose_spec.2.2
  have eq := frame_naturality (B := B) J hJ ho E Z g hg hr cw hi D G Q
  refine (transfer S R.model W ho g hg 2 (D.hom 1 Q) (G.hom 1 Q) hi eq).trans ?_
  rw [hs k R Z G]
  let b : C(↥W,Plane ℂ 1 ↑(k+1)) := ⟨g,continuous_iff_continuousAt.mpr fun z => (hg z).1⟩
  have i := classified_iso (B := B) corr upgrade J hJ ho E Z b hr ht
  exact (restrict_topological iso laws W (k := k) b V J.rank T t i.some μ F).symm
end JointTopology.Bundles.ChernLine
end

noncomputable section
namespace JointTopology.Bundles.ChernLine
open SmoothManifolds Frames SmoothFrames Grass
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus InvariantData
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open Geo0702.Cohomology.Spec
open private Geo0702.PrincipalGluing.smooth_pair Geo0702.PrincipalGluing.smooth_comp
  Geo0702.PrincipalGluing.smooth_of_restrictions from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open Geo0702.PrincipalGluing
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

theorem descend_smooth {n d : ℕ} {X Y P : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace P] {S : Manifold n .euclidean X} {T : Manifold d .euclidean Y}
    {C : Model} (B : Principal C S P) (f : X → Y)
    (h : IsSmooth B.totalManifold T (f ∘ B.proj)) : IsSmooth S T f := by
  apply Geo0702.PrincipalGluing.smooth_of_restrictions (fun c : B.charts => c.val.baseSet)
    (fun c => c.val.isOpen_baseSet) _ f
  · rintro ⟨c,hc⟩
    obtain ⟨Z,_,hz⟩ := B.smooth_charts c hc
    let W := openManifold S c.baseSet c.isOpen_baseSet
    have hu : IsSmooth W Z.manifold (fun x => (x,1)) :=
      Geo0702.PrincipalGluing.smooth_pair Z id (fun _ => 1) (manifoldContDiff_id _ _ W.smoothStructure.property.1)
        (LieBrackets.constant_smooth W 1)
    have hi := (exists_openSubset_smoothManifold B.totalManifold (B.proj ⁻¹' c.baseSet)
      (c.isOpen_baseSet.preimage B.continuous_proj)).choose_spec.2.2
    have hs := Geo0702.PrincipalGluing.smooth_comp hu (Geo0702.PrincipalGluing.smooth_comp hz hi)
    change IsSmooth W B.totalManifold c.section at hs
    have e : (f ∘ B.proj) ∘ c.section = fun x => f x.val := by
      funext x
      exact congrArg f (c.section_proj x)
    exact e ▸ (show IsSmooth W T ((f ∘ B.proj) ∘ c.section) from Geo0702.PrincipalGluing.smooth_comp (f := c.section) (g := f ∘ B.proj) hs h)
  · intro x
    obtain ⟨c,hc,hx⟩ := B.covers x
    exact ⟨⟨c,hc⟩,hx⟩

section Axis
variable {k : ℕ} {C : Model} {D : SmoothGrass.Geometry ℂ 2 1}
    {L : SmoothGrass.Geometry ℂ (k+1) 1} (A : StageBundle C D) (B : StageBundle C L)
    (h : 1 ≤ k)

def axisLift (h : 1 ≤ k) : Stiefel ℂ 1 ↑(2:ℕ) → Stiefel ℂ 1 ↑(k+1) :=
  Grass.extend (WithTop.coe_le_coe.mpr (Nat.succ_le_succ h))

theorem axisLift_smooth : IsSmooth A.bundle.totalManifold B.bundle.totalManifold (axisLift h) := by
  apply (B.test _ _).mpr
  intro i j
  by_cases e : i.val < 2
  · exact (A.test _ id).mp (manifoldContDiff_id _ _ A.bundle.totalManifold.smoothStructure.property.1)
      ⟨i.val,e⟩ j
  have hz : (fun a => SmoothGrass.entries (axisLift h a) i j) = fun _ => (0 : ℂ) := by
    funext a
    obtain ⟨N,hn,z,_⟩ := a.orth
    exact z (Pi.single j 1) i.val ((WithTop.coe_le_coe.mp hn).trans (le_of_not_gt e))
  rw [hz]
  intro p _
  refine ⟨continuousAt_const,?_⟩
  intro c _ _
  exact ⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ => 0,contDiffOn_const,Filter.EventuallyEq.rfl⟩

include A B in
theorem axis_smooth : IsSmooth D.model L.model (Projective.inclusion h) := by
  apply descend_smooth A.bundle
  have e : B.bundle.proj ∘ axisLift h = Projective.inclusion h ∘ A.bundle.proj := by
    rw [A.proj,B.proj]
    rfl
  rw [← e]
  exact Geo0702.PrincipalGluing.smooth_comp (g := B.bundle.proj) (f := axisLift h) (axisLift_smooth A B h) B.bundle.smooth_proj

theorem axis_naturality (cw : ChernWeil.resultType.{0})
    (M : Schubert.Model ℂ 1) (Q : homogeneous C.H 1)
    (F : ChernWeil.Assignment A.bundle) (G : ChernWeil.Assignment B.bundle) :
    Geo0702.Cohomology.Spec.pullback ℝ (axis M h) 2 (comparisonValue L.model 2 (G.hom 1 Q)) =
      comparisonValue D.model 2 (F.hom 1 Q) := by
  have hf := axis_smooth A B h
  have eq := (cw B.bundle).2 A.bundle _ hf _ (axisLift_smooth A B h)
    (fun p => by rw [A.proj,B.proj]; rfl) (fun p t => by rw [A.act,B.act]; rfl) G F 1 Q
  exact ((BDeRham.comparisonLaws.2.1 _ hf 2 (G.hom 1 Q)).symm).trans
    (congrArg (comparisonValue D.model 2) eq)
end Axis
end JointTopology.Bundles.ChernLine
end

noncomputable section
namespace JointTopology.Bundles.ChernLine
open SmoothManifolds OrientationData Frames SmoothFrames Grass LineSpaces
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus InvariantData
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open P202Specs.CupProduct P202Specs.CohomologyPairs
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

open LineEuler in
theorem chern_iso : IsoLaw := by
  intro X _ V W v w i μ
  obtain ⟨E,laws,_⟩ := Characteristic.complexLine
  refine ((laws V v).2.1 μ).trans (Eq.trans ?_ ((laws W w).2.1 μ).symm)
  obtain ⟨α,hα,hb⟩ := (laws V v).1.choose_spec (BundleOrientation.construction.1 V.underlyingReal).some
  obtain ⟨β,hβ,hd⟩ := (laws W w).1.choose_spec (BundleOrientation.construction.1 W.underlyingReal).some
  exact (complex_compare EulerLaws.natural BundleOrientation.construction.2.2
    (V := V) (W := W) (r := false) v hα hβ hb hd (ContinuousMap.id X)
    (fun x => realEquiv (V := V) (W := W) (i.equiv x))
    (fun x c z => map_smul (i.equiv x) c z) i.continuous).trans (pull_identity _)

/-- Remaining local calculation on the Hopf bundle in the two affine charts. -/
def HopfIntegral : Prop :=
  ∀ (C : Model) (Q : homogeneous C.H 1), Normalized C Q →
  ∀ (D : SmoothGrass.Geometry ℂ 2 1) (A : StageBundle C D) (F : ChernWeil.Assignment A.bundle)
    (G : LineIntegral.Atlas) (s : SignedCharts G.model) (r : OrientationData.Orientation G.model),
    (∀ v, G.coords v 0 = (v 0).re ∧ G.coords v 1 = (v 0).im) →
    (∀ i p, s.sign (G.chart i) (G.smooth i) p = true) → RepresentsSignedCharts r.val s →
    let := G.closed.1
    ∃ ω : ChernWeil.ClosedForm G.model 2,
      deRhamPullbackValue id (SmoothGrass.projectiveCompatible G D).1 2 (F.hom 1 Q) =
        deRhamClassValue G.model 2 ω ∧
      integrateValue r ω.val isClosed_closure.isCompact = LineIntegral.integralCP G LineIntegral.A

theorem from_hopf_integral (analytic : HopfIntegral) : resultType := by
  apply reduce_to_stages chern_iso Characteristic.complex FrameEquivalence.frameEquivalence
    Associated.iso ChernWeil.result CycleTest.compact CycleTest.transfer SmoothClassify.complex
  intro C Q hq μ F
  obtain ⟨T,ht,t,g,hg,he⟩ := tautological_integral Characteristic.complexLine μ
  refine ⟨T,ht,t,?_⟩
  obtain ⟨G,s,o,co,pos,ho,hval⟩ := hg
  let M := (Schubert.ordinary ℂ).choose 1
  let := G.closed.1
  have pair := axis_pairings Orientation.coefficients Orientation.conversion
    DetOrientation.signed_orientation DetOrientation.signed_charts Orientation.ordinary
    BTopIntegral.evaluation LineIntegral.computeIntegral Characteristic.complex M μ F
    T G s o ho g hval he
  let r := pair.choose
  let z := pair.choose_spec.choose
  have hr := pair.choose_spec.choose_spec.1
  have et := pair.choose_spec.choose_spec.2.1
  have ef := pair.choose_spec.choose_spec.2.2
  let D := (SmoothGrass.models 2 1).1.some
  let A := (stage_exists C D).some
  let I := (ChernWeil.result A.bundle).1.some
  obtain ⟨ω,rep,hω⟩ := analytic C Q hq D A I G s r co pos hr
  have e : comparisonValue D.model 2 (I.hom 1 Q) =
      comparisonValue G.model 2 (deRhamClassValue G.model 2 ω) := by
    rw [← rep]
    refine Eq.trans ?_ (BDeRham.comparisonLaws.2.1 id (SmoothGrass.projectiveCompatible G D).1 2 (I.hom 1 Q)).symm
    let H := ordinaryCohomologyFunctor ℝ ℝ 2
    exact (CategoryTheory.ConcreteCategory.congr_hom (H.map_id (Opposite.op (TopCat.of CP)))
      (comparisonValue D.model 2 (I.hom 1 Q))).symm
  intro k L B J
  apply projective_detection Projective.exists_complexComparison ProjectiveRing.complex
    ProjectiveRing.coefficients μ k
  intro hk
  refine ⟨axis M hk,z,?_,et k hk⟩
  rw [axis_naturality A B hk ChernWeil.result M Q I J,e]
  exact ef ω hω

/-- The representative obtained from the Hopf bundle gives the integral for the
same positive projective charts used to normalize the fundamental class. -/
theorem comparison_conditional
    (curvature : HopfCurvature.resultType)
    (integral : ProjectiveChartIntegral.resultType) : resultType := by
  apply from_hopf_integral
  intro C Q hq D A F G s r co pos hr
  have h := curvature G co C Q hq D A.bundle A.proj A.act A.test F
  -- The smooth identity witnesses in the two pullbacks agree by proof irrelevance.
  exact h.elim fun _ hw => hw.elim fun ω hk => hk.elim fun K hω =>
    ⟨ω, hω.1, integral G s r co pos hr ω K hω.2⟩

end JointTopology.Bundles.ChernLine
end

theorem _root_.«JointTopology».«Bundles».«ChernLine».«comparison» : _root_.«JointTopology».«Bundles».«ChernLine».«resultType» :=
  @_root_.«JointTopology».«Bundles».«ChernLine».«comparison_conditional» (@_root_.«JointTopology».«Bundles».«HopfCurvature».«result») (@_root_.«JointTopology».«Bundles».«ProjectiveChartIntegral».«result»)
