import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ZeroLocus_RelativeCap
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.AlexanderDuality
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JointGeometry.ZeroLocus.RelativeCap

open CategoryTheory HomologicalComplex
open JointGeometry.ZeroLocus.Specs (graph zeros zeroPair sectionPairMap forgetSectionPullbackType)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair zeroSection eulerClass)
open Geo0702.Cohomology.Spec (Absolute Relative pullback relativePullback forgetRelative)
open JointGeometry.ThomIso.Specs (F₂)
open SmoothManifolds.ModelData (Euclidean)
open P202Specs.CohomologyPairs
open Bundle (TotalSpace)

open private JointGeometry.ThomIso.continuous_scale from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation

universe u v w

variable {M : Type u} [TopologicalSpace M] {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]

/-- The section and zero section are joined by fiberwise linear interpolation. -/
private def sectionHomotopy (A : RealBundleAtlas r ι E) (s : ∀ p, E p)
    (hs : Continuous (graph (r := r) s)) :
    TopCat.Homotopy (zeroSection A) (sectionPairMap A s hs).map where
  toFun z := ⟨z.2, (z.1 : ℝ) • s z.2⟩
  continuous_toFun := (JointGeometry.ThomIso.continuous_scale A).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (hs.comp continuous_snd))
  map_zero_left := by
    intro p
    change (⟨p, (0 : ℝ) • s p⟩ : TotalSpace (Euclidean r) E) = ⟨p, 0⟩
    rw [zero_smul]
  map_one_left := by
    intro p
    change (⟨p, (1 : ℝ) • s p⟩ : TotalSpace (Euclidean r) E) = ⟨p, s p⟩
    rw [one_smul]

theorem forgetSectionPullback : forgetSectionPullbackType.{u,v} := by
  intro r M _ ι E _ _ _ A s hs t
  let f := sectionPairMap A s hs
  have h := P202.AlexanderDuality.relativeToAbsolute_naturality F₂
    (zeroPair s) (bundlePair A) f (r : ℤ)
  have hhom := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1
    (sectionHomotopy A s hs) (r : ℤ)
  unfold eulerClass
  calc
    _ = pullback F₂ f.map (r : ℤ) (forgetRelative F₂ (bundlePair A) (r : ℤ) t) :=
      congrArg (fun k : Relative F₂ (bundlePair A) (r : ℤ) ⟶
        Absolute F₂ (TopCat.of M) (r : ℤ) => k t) h
    _ = _ := congrArg (fun k : Absolute F₂ (bundlePair A).space (r : ℤ) ⟶
        Absolute F₂ (TopCat.of M) (r : ℤ) => k (forgetRelative F₂ (bundlePair A) (r : ℤ) t))
      hhom.symm

section Fiber

open Geo0702.Cohomology.Spec (relativeEval)
open Geo0702.ThomData.Spec (liftedSimplex fiberSimplex simplexClass)
open JointGeometry.ThomIso.Specs (Normalized)
open P202Specs.RelativeSingularChains (relativeHomologyFunctor)
open private Geo0702.Thom.relativeEvaluation_pullback Geo0702.Thom.relativePullback_comp from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

/-- A normal relative simplex whose section image is pair-homotopic to the
fiber simplex inherits its normalized mod-two Thom evaluation. -/
theorem sectionPullback_evaluates_one
    (A : RealBundleAtlas r ι E) (s : ∀ p, E p) (hs : Continuous (graph (r := r) s))
    (t : Relative F₂ (bundlePair A) (r : ℤ)) (ht : Normalized A t)
    (p : zeros s) (basis : Module.Basis (Fin r) ℝ (E p.val))
    (d : liftedSimplex.{u} r ⟶ zeroPair s)
    (h : P202Specs.PrismHomotopy.PairHomotopy (d ≫ sectionPairMap A s hs)
      (fiberSimplex A p.val basis)) :
    relativeEval F₂ (zeroPair s) (r : ℤ)
      (relativePullback F₂ (sectionPairMap A s hs) (r : ℤ) t)
      (((relativeHomologyFunctor F₂ F₂ (r : ℤ)).map d) (simplexClass F₂ r)) = 1 := by
  rw [← Geo0702.Thom.relativeEvaluation_pullback F₂ d r,
    Geo0702.Thom.relativePullback_comp]
  have he : relativePullback F₂ (d ≫ sectionPairMap A s hs) (r : ℤ) t =
      relativePullback F₂ (fiberSimplex A p.val basis) (r : ℤ) t := by
    exact congrArg (fun f : Relative F₂ (bundlePair A) (r : ℤ) ⟶
      Relative F₂ (liftedSimplex.{u} r) (r : ℤ) => f t)
      ((P202.CohomologyPairs.homotopy_invariant F₂ F₂).2 h (r : ℤ))
  rw [he, Geo0702.Thom.relativeEvaluation_pullback]
  exact ht p.val basis trivial

end Fiber

section Cap

open JointGeometry.CompactDuality.Specs (RepresentsCap)
open JointGeometry.Homology.Specs (H)
open P202Specs.RelativeSingularChains (Pair projection ordinary)
open P202Specs.SingularChains (ordinaryComplex ordinaryFunctor)
open P202Specs.CupProduct (cocycleValue)
open P202.CapProducts (pairProductsData relativeSystem)
open scoped TensorProduct

/-- Cap with a forgotten supported class is computed by the relative
cap operation on the image of the absolute fundamental class. -/
theorem representsCap_forgetRelative (P : Pair.{u}) (n p : ℕ)
    (μ : H F₂ P.space (n : ℤ))
    (D : ∀ q : ℤ, Absolute F₂ P.space q ≃ₗ[F₂] H F₂ P.space ((n : ℤ) - q))
    (hD : RepresentsCap P.space n μ D) (t : Relative F₂ P (p : ℤ)) :
    D (p : ℤ) (forgetRelative F₂ P (p : ℤ) t) =
      (relativeSystem F₂ P).homologyOp p (n : ℤ) t
        (homologyMap (projection (ordinaryFunctor F₂ F₂) P) (n : ℤ) μ) := by
  let A := relativeCochains F₂ F₂ P
  let C := ordinaryCochains F₂ F₂ P.space
  let K := ordinaryComplex F₂ F₂ P.space
  let L := ordinary F₂ F₂ P
  let j := relativeToAbsolute F₂ F₂ P
  let π := projection (ordinaryFunctor F₂ F₂) P
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ (p : ℤ))).mp
    inferInstance t
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (n : ℤ))).mp
    inferInstance μ
  let b := cyclesMap j (p : ℤ) a
  let w := cyclesMap π (n : ℤ) z
  have hb : C.homologyπ (p : ℤ) b = forgetRelative F₂ P (p : ℤ) t := by
    rw [← ha]
    exact (congrArg (fun f => f a) (homologyπ_naturality j (p : ℤ))).symm
  have hw : L.homologyπ (n : ℤ) w = homologyMap π (n : ℤ) μ := by
    rw [← hz]
    exact (congrArg (fun f => f z) (homologyπ_naturality π (n : ℤ))).symm
  have hzw : π.f (n : ℤ) (K.iCycles (n : ℤ) z) = L.iCycles (n : ℤ) w :=
    (congrArg (fun f => f z) (cyclesMap_i π (n : ℤ))).symm
  obtain ⟨v, hv, hDv⟩ := hD p b z hz
  obtain ⟨v', hv', hCv'⟩ := (pairProductsData F₂).relative_represents P p (n : ℤ)
    a w (K.iCycles (n : ℤ) z) hzw
  have hba : C.iCycles (p : ℤ) b = j.f (p : ℤ) (A.iCycles (p : ℤ) a) :=
    congrArg (fun f => f a) (cyclesMap_i j (p : ℤ))
  change K.iCycles ((n : ℤ) - p) v =
    P202Specs.CapProducts.cap F₂ P.space p (n : ℤ) (cocycleValue F₂ P.space p b)
      (K.iCycles (n : ℤ) z) at hv
  change D (p : ℤ) (C.homologyπ (p : ℤ) b) = K.homologyπ ((n : ℤ) - p) v at hDv
  have heq : v = v' := by
    apply (ModuleCat.mono_iff_injective (K.iCycles ((n : ℤ) - p))).mp inferInstance
    rw [hv, hv']
    congr 1
    change P202Specs.CapProducts.cap F₂ P.space p (n : ℤ)
        (ordinaryCochainsEquiv F₂ F₂ P.space p (C.iCycles (p : ℤ) b)) =
      P202Specs.CapProducts.cap F₂ P.space p (n : ℤ)
        (ordinaryCochainsEquiv F₂ F₂ P.space p (j.f (p : ℤ) (A.iCycles (p : ℤ) a)))
    rw [hba]
  change D (p : ℤ) (forgetRelative F₂ P (p : ℤ) t) =
    (relativeSystem F₂ P).homologyOp p (n : ℤ) t (homologyMap π (n : ℤ) μ)
  rw [← hb, hDv, heq, ← ha, ← hw]
  exact hCv'.symm

/-- The Euler cap class can be computed using the relative section pullback
and the image of the absolute fundamental class in the zero-set pair. -/
theorem eulerCap_as_relative (A : RealBundleAtlas r ι E) (s : ∀ p, E p)
    (hs : Continuous (graph (r := r) s)) (n : ℕ) (μ : H F₂ (TopCat.of M) (n : ℤ))
    (D : ∀ q : ℤ, Absolute F₂ (TopCat.of M) q ≃ₗ[F₂] H F₂ (TopCat.of M) ((n : ℤ) - q))
    (hD : RepresentsCap (TopCat.of M) n μ D) (t : Relative F₂ (bundlePair A) (r : ℤ)) :
    D (r : ℤ) (eulerClass F₂ A t) =
      (relativeSystem F₂ (zeroPair s)).homologyOp r (n : ℤ)
        (relativePullback F₂ (sectionPairMap A s hs) (r : ℤ) t)
        (homologyMap (projection (ordinaryFunctor F₂ F₂) (zeroPair s)) (n : ℤ) μ) := by
  rw [← forgetSectionPullback A s hs t]
  exact representsCap_forgetRelative (zeroPair s) n r μ D hD _

open P202Specs.LocalOrientation (supportedPair)
open P202.LocalOrientation (openSupportInclusion openSupportInclusion_isIso)
open P202Specs.RelativeSingularChains (relativeHomologyFunctor)
open P202.CompactSupport (ordinaryMap)

/-- Excision expresses the Euler cap class as a pushforward from any open
neighborhood of the zero set. The relative homology input is characterized
by its image under the excision isomorphism. -/
theorem eulerCap_in_neighborhood (A : RealBundleAtlas r ι E) (s : ∀ p, E p)
    (hs : Continuous (graph (r := r) s)) (U : Set M) (hU : IsOpen U)
    (hZ : IsClosed (zeros s)) (hZU : zeros s ⊆ U)
    (n : ℕ) (μ : H F₂ (TopCat.of M) (n : ℤ))
    (D : ∀ q : ℤ, Absolute F₂ (TopCat.of M) q ≃ₗ[F₂] H F₂ (TopCat.of M) ((n : ℤ) - q))
    (hD : RepresentsCap (TopCat.of M) n μ D) (t : Relative F₂ (bundlePair A) (r : ℤ)) :
    let f := openSupportInclusion U (zeros s)
    ∃ z : P202Specs.RelativeSingularChains.relativeHomology F₂ F₂
        (supportedPair U (Subtype.val ⁻¹' zeros s)) (n : ℤ),
      ((relativeHomologyFunctor F₂ F₂ (n : ℤ)).map f) z =
        homologyMap (projection (ordinaryFunctor F₂ F₂) (zeroPair s)) (n : ℤ) μ ∧
      D (r : ℤ) (eulerClass F₂ A t) =
        (homologyMap (ordinaryMap F₂ f.map) ((n : ℤ) - r))
          ((relativeSystem F₂ _).homologyOp r (n : ℤ)
            (relativePullback F₂ (f ≫ sectionPairMap A s hs) (r : ℤ) t) z) := by
  let f := openSupportInclusion U (zeros s)
  let g := (relativeHomologyFunctor F₂ F₂ (n : ℤ)).map f
  let : IsIso g := openSupportInclusion_isIso F₂ U hU (zeros s) hZ hZU n
  let v := homologyMap (projection (ordinaryFunctor F₂ F₂) (zeroPair s)) (n : ℤ) μ
  let z := (inv g) v
  have hz : g z = v := by
    change (inv g ≫ g) v = v
    rw [IsIso.inv_hom_id]
    rfl
  refine ⟨z, hz, ?_⟩
  let F := P202Specs.CohomologyPairs.relativeCohomologyFunctor F₂ F₂ (r : ℤ)
  let a := relativePullback F₂ (sectionPairMap A s hs) (r : ℤ) t
  have hco : relativePullback F₂ (f ≫ sectionPairMap A s hs) (r : ℤ) t =
      (F.map f.op) a := by
    change (F.map (f ≫ sectionPairMap A s hs).op) t = _
    rw [CategoryTheory.op_comp, Functor.map_comp]
    rfl
  rw [eulerCap_as_relative A s hs n μ D hD t, hco]
  have hcap := P202.CompactSupport.homologyCap_natural F₂ f r (n : ℤ) a z
  exact (hcap.trans (congrArg (fun x => (relativeSystem F₂ (zeroPair s)).homologyOp r (n : ℤ) a x)
    hz)).symm

open P202Specs.LocalOrientation (IsGenerator pointMap restrictPoint SupportedGroup openLocalInclusion)
open P202Specs.CompactOrientation (absoluteToSupported)
open P202Specs.RelativeFundamentalClass (absoluteLocalValues)

omit [∀ p, Module ℝ (E p)] in
/-- Excision transports the local fundamental values on the zero set to
the corresponding local values in its neighborhood. -/
theorem openZeroClass_isGenerator [T2Space M]
    (s : ∀ p, E p) (U : Set M) (hU : IsOpen U) (n : ℕ)
    (μ : H F₂ (TopCat.of M) (n : ℤ))
    (hμ : ∀ x : M, IsGenerator F₂ (absoluteLocalValues F₂ n μ x))
    (z : SupportedGroup F₂ U (Subtype.val ⁻¹' zeros s) n)
    (hz : ((relativeHomologyFunctor F₂ F₂ (n : ℤ)).map
      (openSupportInclusion U (zeros s))) z =
        homologyMap (projection (ordinaryFunctor F₂ F₂) (zeroPair s)) (n : ℤ) μ)
    (p : U) (hp : p.val ∈ zeros s) :
    IsGenerator F₂ (restrictPoint F₂ (show p ∈ Subtype.val ⁻¹' zeros s from hp) n z) := by
  let F := relativeHomologyFunctor F₂ F₂ (n : ℤ)
  let f := openSupportInclusion U (zeros s)
  let q := pointMap hp
  let q' := pointMap (show p ∈ Subtype.val ⁻¹' zeros s from hp)
  let e := openLocalInclusion U p
  let : IsIso (F.map e) := P202.LocalOrientation.openLocalInclusion_isIso F₂ U hU p n
  have hsq : f ≫ q = q' ≫ e := P202.LocalOrientation.openSupportInclusion_point_square U _ p hp
  have hpoint : (F.map e) ((F.map q') z) = (F.map q) ((F.map f) z) := by
    change (F.map q' ≫ F.map e) z = (F.map f ≫ F.map q) z
    rw [← F.map_comp, ← F.map_comp, hsq]
  let a := P202Specs.LocalOrientation.supportMap (Set.subset_univ (zeros s))
  have hproj : (F.map a) (absoluteToSupported F₂ M n μ) =
      homologyMap (projection (ordinaryFunctor F₂ F₂) (zeroPair s)) (n : ℤ) μ := by
    let K := ordinaryFunctor F₂ F₂
    change (homologyMap (projection K (supportedPair M Set.univ)) (n : ℤ) ≫
      homologyMap (P202Specs.RelativeSingularChains.relativeMap K a) (n : ℤ)) μ =
      homologyMap (projection K (zeroPair s)) (n : ℤ) μ
    change _ = homologyMap (projection K (supportedPair M (zeros s))) (n : ℤ) μ
    rw [← homologyMap_comp, P202Specs.RelativeSingularChains.projection_map]
    simp [a, P202Specs.LocalOrientation.supportMap]
    rfl
  have hqa : a ≫ q = pointMap (Set.mem_univ p.val) :=
    P202Specs.RelativeSingularChains.PairMap.ext _ _ (Category.id_comp _)
  have hlocal : (F.map e) ((F.map q') z) = absoluteLocalValues F₂ n μ p.val := by
    rw [hpoint, hz, ← hproj]
    change (F.map a ≫ F.map q) (absoluteToSupported F₂ M n μ) =
      (F.map (pointMap (Set.mem_univ p.val))) (absoluteToSupported F₂ M n μ)
    rw [← F.map_comp, hqa]
  apply (P202.LocalOrientation.generator_map_iff F₂ (asIso (F.map e)).toLinearEquiv _).mp
  change IsGenerator F₂ ((F.map e) ((F.map q') z))
  rw [hlocal]
  exact hμ p.val

end Cap

section RelativeCupCap

open P202Specs.RelativeCupProduct (TwoSubspaces NaturalRelativeCupProduct relativeCocycleValue
  sumCocycleValue sumCochains unionComparison)
open P202Specs.SingularChains (Chains ordinaryNonnegativeIso ordinaryFunctor ordinaryComplex)
open P202Specs.CapProducts (cap capAt castOrdinary)
open P202Specs.TransverseThomProduct (IsRelativeCycle IsSumRelativeCycle)
open P202.TransverseThomProduct (sumCocycleValue_eq_of_homologyπ_eq
  sumCocycleValue_unionComparison relativeChainProjection relativeCocycleValue_projection)
open P202Specs.RelativeSingularChains (Pair ordinary projection)
open scoped TensorProduct

/-- The chain-level pairing with a cap by the first supported cocycle is
the cup-product evaluation on a chain relative to the first subspace.
The chain also represents a cycle modulo the sum of the two subspace complexes. -/
theorem relative_cap_cup_value (P : TwoSubspaces.{u}) (μ : NaturalRelativeCupProduct.{0,u} F₂)
    (hP : P.IsOpen) (p q : ℕ)
    (a : (relativeCochains F₂ F₂ P.leftPair).cycles (p : ℤ))
    (b : (relativeCochains F₂ F₂ P.rightPair).cycles (q : ℤ))
    (v : (relativeCochains F₂ F₂ P.unionPair).cycles ((p + q : ℕ) : ℤ))
    (hv : (relativeCochains F₂ F₂ P.unionPair).homologyπ ((p + q : ℕ) : ℤ) v =
      μ.product P hP p q
        ((relativeCochains F₂ F₂ P.leftPair).homologyπ (p : ℤ) a ⊗ₜ[F₂]
          (relativeCochains F₂ F₂ P.rightPair).homologyπ (q : ℤ) b))
    (c : Chains F₂ P.space (p + q)) (hc : IsRelativeCycle F₂ P.space P.left (p + q) c) :
    relativeCocycleValue F₂ P.rightPair q b
      (capAt F₂ P.space p (p + q) q rfl (relativeCocycleValue F₂ P.leftPair p a) c) =
      relativeCocycleValue F₂ P.unionPair (p + q) v c := by
  obtain ⟨d, hd, hclass⟩ := μ.represents P hP p q a b
  let j := unionComparison F₂ P
  let w := cyclesMap j ((p + q : ℕ) : ℤ) v
  have hw : (sumCochains F₂ P).homologyπ ((p + q : ℕ) : ℤ) w =
      (sumCochains F₂ P).homologyπ ((p + q : ℕ) : ℤ) d := by
    change (cyclesMap j ((p + q : ℕ) : ℤ) ≫
      (sumCochains F₂ P).homologyπ ((p + q : ℕ) : ℤ)) v = _
    rw [← homologyπ_naturality]
    change homologyMap (unionComparison F₂ P) ((p + q : ℕ) : ℤ)
      ((relativeCochains F₂ F₂ P.unionPair).homologyπ ((p + q : ℕ) : ℤ) v) = _
    rw [hv]
    exact hclass
  have hsum (n : ℕ) (c : Chains F₂ P.space n) (hc : IsRelativeCycle F₂ P.space P.left n c) :
      IsSumRelativeCycle F₂ P n c := by
    cases n with
    | zero => trivial
    | succ n =>
      exact (le_sup_left (a := ((P202Specs.SingularChains.chainMap F₂ F₂
        P.leftPair.inclusion).f n).hom.range)) hc
  have heval := sumCocycleValue_eq_of_homologyπ_eq F₂ P (p + q) w d hw c (hsum _ c hc)
  change sumCocycleValue F₂ P (p + q) (cyclesMap (unionComparison F₂ P) _ v) c =
    sumCocycleValue F₂ P (p + q) d c at heval
  rw [sumCocycleValue_unionComparison, hd] at heval
  exact (P202.CapProducts.cap_pairing F₂ P.space p (p+q) q rfl
    (relativeCocycleValue F₂ P.leftPair p a)
    (relativeCocycleValue F₂ P.rightPair q b) c).trans heval.symm


open JointGeometry.CohomologyRing.Specs (naturalRelativeProduct)
open Geo0702.Cohomology.Spec (relativeEval)
open P202.CapProducts (relativeSystem)

open P202Specs.RelativeSingularChains (relativeMap relativeHomologyFunctor projection_map)
open P202.TransverseThomProduct (relativeCycle_lift)
open P202.CapProducts (chain_cycle_closed cap_nonnegative)
open P202.UniversalCoefficientsCohomology (cycleClass_eq evaluation_formula)

/-- Evaluation on a homology class uses the value of any representing cocycle
on any finite chain lifting a cycle of the pair. -/
private theorem relativeEval_on_lift (P : Pair.{u}) (n : ℕ)
    (a : (relativeCochains F₂ F₂ P).cycles (n : ℤ))
    (z : (ordinary F₂ F₂ P).cycles (n : ℤ))
    (c : Chains F₂ P.space n)
    (hc : relativeChainProjection F₂ P n c = (ordinary F₂ F₂ P).iCycles (n : ℤ) z) :
    relativeEval F₂ P (n : ℤ) ((relativeCochains F₂ F₂ P).homologyπ (n : ℤ) a)
      ((ordinary F₂ F₂ P).homologyπ (n : ℤ) z) =
      relativeCocycleValue F₂ P n a c := by
  let C := ordinary F₂ F₂ P
  let D := relativeCochains F₂ F₂ P
  let a' := (D.sc (n : ℤ)).moduleCatCyclesIso.hom a
  let z' := (C.sc (n : ℤ)).moduleCatCyclesIso.hom z
  have ha := cycleClass_eq F₂ D (n : ℤ) a'
  have hz := cycleClass_eq F₂ C (n : ℤ) z'
  simp only [a', z', Iso.hom_inv_id_apply] at ha hz
  rw [relativeCocycleValue_projection, hc]
  change P202Specs.UniversalCoefficientsCohomology.evaluation F₂ F₂ C (n : ℤ)
    (D.homologyπ (n : ℤ) a) (C.homologyπ (n : ℤ) z) = _
  rw [← ha, ← hz]
  refine (evaluation_formula F₂ F₂ C (n : ℤ) a' z').trans ?_
  have ha' : a'.val = D.iCycles (n : ℤ) a :=
    congrArg (fun k => k a) ((D.sc (n : ℤ)).moduleCatCyclesIso_hom_i)
  have hz' : z'.val = C.iCycles (n : ℤ) z :=
    congrArg (fun k => k z) ((C.sc (n : ℤ)).moduleCatCyclesIso_hom_i)
  change (show C.X (n : ℤ) →ₗ[F₂] F₂ from a'.val) z'.val = _
  rw [ha', hz']

private theorem project_cycle_change_degree (P : Pair.{u}) {i j : ℤ} (h : i = j)
    (w : (ordinaryComplex F₂ F₂ P.space).cycles i) :
    ∃ w' : (ordinary F₂ F₂ P).cycles j,
      (ordinary F₂ F₂ P).homologyπ j w' =
        homologyMap (projection (ordinaryFunctor F₂ F₂) P) j
          (cast (congrArg (fun k : ℤ => ↥((ordinaryComplex F₂ F₂ P.space).homology k)) h)
            ((ordinaryComplex F₂ F₂ P.space).homologyπ i w)) ∧
      (ordinary F₂ F₂ P).iCycles j w' =
        (projection (ordinaryFunctor F₂ F₂) P).f j
          (castOrdinary F₂ h ((ordinaryComplex F₂ F₂ P.space).iCycles i w)) := by
  subst j
  let π := projection (ordinaryFunctor F₂ F₂) P
  refine ⟨cyclesMap π i w, ?_, ?_⟩
  · exact (congrArg (fun k => k w) (homologyπ_naturality π i)).symm
  · exact congrArg (fun k => k w) (cyclesMap_i π i)

/-- Evaluation by a test class on the projected relative cap agrees with
evaluation by the ordered relative cup on the class projected to the union pair. -/
theorem relativeCapCupEvaluation (P : TwoSubspaces.{u}) (hP : P.IsOpen) (p q : ℕ)
    (a : Relative F₂ P.leftPair (p : ℤ)) (b : Relative F₂ P.rightPair (q : ℤ))
    (z : (ordinary F₂ F₂ P.leftPair).homology ((p + q : ℕ) : ℤ)) :
    let j : P.leftPair ⟶ P.unionPair := ⟨𝟙 P.space, Set.subset_union_left⟩
    let v := (relativeSystem F₂ P.leftPair).homologyOp p ((p + q : ℕ) : ℤ) a z
    relativeEval F₂ P.rightPair (q : ℤ) b
      (homologyMap (projection (ordinaryFunctor F₂ F₂) P.rightPair) (q : ℤ)
        (cast (congrArg (fun i : ℤ => ↥((ordinaryComplex F₂ F₂ P.space).homology i))
          (by omega : ((p + q : ℕ) : ℤ) - (p : ℤ) = (q : ℤ))) v)) =
    relativeEval F₂ P.unionPair ((p + q : ℕ) : ℤ)
      (naturalRelativeProduct.product P hP p q (a ⊗ₜ[F₂] b))
      ((P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂
        ((p + q : ℕ) : ℤ)).map j z) := by
  dsimp only
  obtain ⟨a₀, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains F₂ F₂ P.leftPair).homologyπ (p : ℤ))).mp inferInstance a
  obtain ⟨b₀, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains F₂ F₂ P.rightPair).homologyπ (q : ℤ))).mp inferInstance b
  let n := p + q
  let K := ordinaryComplex F₂ F₂ P.space
  let L := ordinary F₂ F₂ P.leftPair
  let U := ordinary F₂ F₂ P.unionPair
  let j : P.leftPair ⟶ P.unionPair := ⟨𝟙 P.space, Set.subset_union_left⟩
  let f := relativeMap (ordinaryFunctor F₂ F₂) j
  obtain ⟨z₀, rfl⟩ := (ModuleCat.epi_iff_surjective
    (L.homologyπ (n : ℤ))).mp inferInstance z
  obtain ⟨c, hc, hcyc⟩ := relativeCycle_lift F₂ P.leftPair n (L.iCycles (n : ℤ) z₀)
    (chain_cycle_closed L (n : ℤ) z₀)
  let c₀ := (ordinaryNonnegativeIso F₂ F₂ P.space n).inv c
  obtain ⟨w, hw, hwclass⟩ := (P202.CapProducts.pairProductsData F₂).relative_represents
    P.leftPair p (n : ℤ) a₀ z₀ c₀ hc
  let h : (n : ℤ) - (p : ℤ) = (q : ℤ) := by dsimp [n]; omega
  obtain ⟨w', hw'class, hw'⟩ := project_cycle_change_degree P.rightPair h w
  let c' := capAt F₂ P.space p n q rfl (relativeCocycleValue F₂ P.leftPair p a₀) c
  have hw'chain : relativeChainProjection F₂ P.rightPair q c' =
      (ordinary F₂ F₂ P.rightPair).iCycles (q : ℤ) w' := by
    rw [hw', hw, cap_nonnegative F₂ P.space p n q rfl]
    change (projection (ordinaryFunctor F₂ F₂) P.rightPair).f (q : ℤ)
      ((ordinaryNonnegativeIso F₂ F₂ P.space q).inv c') = _
    rw [ModuleCat.hom_inv_apply]
    rfl
  have hcap : (relativeSystem F₂ P.leftPair).homologyOp p (n : ℤ)
      ((relativeCochains F₂ F₂ P.leftPair).homologyπ (p : ℤ) a₀)
      (L.homologyπ (n : ℤ) z₀) = K.homologyπ ((n : ℤ) - p) w := hwclass
  let z₁ := cyclesMap f (n : ℤ) z₀
  have hz₁ : U.homologyπ (n : ℤ) z₁ =
      (relativeHomologyFunctor F₂ F₂ (n : ℤ)).map j (L.homologyπ (n : ℤ) z₀) :=
    (congrArg (fun k => k z₀) (homologyπ_naturality f (n : ℤ))).symm
  have hz₁chain : relativeChainProjection F₂ P.unionPair n c = U.iCycles (n : ℤ) z₁ := by
    have hi : U.iCycles (n : ℤ) z₁ = f.f (n : ℤ) (L.iCycles (n : ℤ) z₀) :=
      congrArg (fun k => k z₀) (cyclesMap_i f (n : ℤ))
    have hπ := congrArg (fun k => k.f (n : ℤ))
      (projection_map (ordinaryFunctor F₂ F₂) j)
    rw [hi, ← hc]
    change (projection (ordinaryFunctor F₂ F₂) P.unionPair).f (n : ℤ) c₀ =
      ((projection (ordinaryFunctor F₂ F₂) P.leftPair).f (n : ℤ) ≫ f.f (n : ℤ)) c₀
    change _ = ((projection (ordinaryFunctor F₂ F₂) P.leftPair ≫ f).f (n : ℤ)) c₀
    rw [hπ]
    simp [j]
  obtain ⟨d, hd⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains F₂ F₂ P.unionPair).homologyπ (n : ℤ))).mp inferInstance
    (naturalRelativeProduct.product P hP p q
      ((relativeCochains F₂ F₂ P.leftPair).homologyπ (p : ℤ) a₀ ⊗ₜ[F₂]
        (relativeCochains F₂ F₂ P.rightPair).homologyπ (q : ℤ) b₀))
  rw [hcap, ← hw'class, ← hz₁, ← hd, relativeEval_on_lift _ _ _ _ _ hw'chain,
    relativeEval_on_lift _ _ _ _ _ hz₁chain]
  exact relative_cap_cup_value P naturalRelativeProduct hP p q a₀ b₀ d hd c hcyc

end RelativeCupCap

end JointGeometry.ZeroLocus.RelativeCap
