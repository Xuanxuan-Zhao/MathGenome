import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTopIntegral
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.OrientedTopDegree
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.DeRhamBridge

noncomputable section
namespace JointTopology.Bundles.BTopIntegral
open SmoothManifolds ModelData OrientationData
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.DeRhamBridge
open P202Specs.CompactOrientation P202Specs.SingularChains
open JointTopology.OrientationSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

variable {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : JointTopology.Manifold n .euclidean M)
    (r : OrientationData.Orientation S) (g : homology ℝ ℝ (TopCat.of M) n)

omit [CompactSpace M] in
theorem closedTop (ω : smoothFormValue S n) : ω ∈ (calculus S).closed n := by
  change (calculus S).d n ω = 0
  apply Subtype.ext
  funext p
  exact ExteriorAlgebraResults.fields_above_dimension (cotangentValue S)
    (n+1) (Nat.lt_succ_self n) _ p

def paired : smoothFormValue S n →ₗ[ℝ] ℝ :=
  let toClosed : smoothFormValue S n →ₗ[ℝ] (calculus S).closed n :=
    LinearMap.id.codRestrict _ (closedTop S)
  ((Geo0702.Cohomology.Spec.eval ℝ (TopCat.of M) n).flip g).comp
    ((comparisonValue S n).toLinearMap.comp ((deRhamClassValue S n).comp toClosed))

def integral : smoothFormValue S n →ₗ[ℝ] ℝ :=
  let h := Geo06.OrientedIntegration.integral_spec r
  { toFun := fun ω => integrateValue r ω isClosed_closure.isCompact
    map_add' := by
      intro a b
      unfold integrateValue
      apply h.1
      rfl
    map_smul' := by
      intro c a
      unfold integrateValue
      apply h.2.1
      rfl }

theorem localization {ι : Type*} (V : ι → TopologicalSpace.Opens M)
    (cover : ∀ x, ∃ i, x ∈ V i)
    (H : ∀ i (ω : smoothFormValue S n), ModelData.sectionSupport ω.val ⊆ V i →
      paired S g ω = integral S r ω) :
    paired S g = integral S r := by
  classical
  let D := CompactSupportResults.supportedCalculus (calculus S) ⊤
  apply LinearMap.ext
  intro ω
  obtain ⟨a, ha⟩ := (D.range n ω).mp ⟨isClosed_closure.isCompact, Set.subset_univ _⟩
  obtain ⟨t, α, e, hs⟩ := OrientedTopDegreeResults.finite_localization D V cover n a
  rw [← ha, e, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => H i _ (hs i)

open CategoryTheory HomologicalComplex
open P202Specs.SmoothSingularComparison P202Specs.DeRhamComparison P202Specs.DeRhamRing

abbrev chainOf (z : (smoothOrdinaryComplex S).cycles (n : ℤ)) :=
  ((smoothDegreeIso S n).hom ((smoothOrdinaryComplex S).iCycles (n : ℤ) z)).val

abbrev classOfSmooth (z : (smoothOrdinaryComplex S).cycles (n : ℤ)) :=
  homologyMap (ordinaryInclusion S) (n : ℤ)
    ((smoothOrdinaryComplex S).homologyπ (n : ℤ) z)

omit [CompactSpace M] in
theorem existsCycle : ∃ z, classOfSmooth S z = g := by
  have := (P202.SmoothSingularComparison.smoothSingularComparison.1 S n).1
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective
    (homologyMap (ordinaryInclusion S) (n : ℤ))).mp inferInstance g
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective
    ((smoothOrdinaryComplex S).homologyπ (n : ℤ))).mp inferInstance y
  exact ⟨z, by unfold classOfSmooth; rw [hz, hy]⟩

omit [CompactSpace M] in
theorem paired_cycle (ω : smoothFormValue S n) (z : (smoothOrdinaryComplex S).cycles (n : ℤ)) :
    paired S (classOfSmooth S z) ω =
      integralCochain S (cotangentValue S) ω.val (chainOf S z) :=
  P202.DeRhamRing.integrationClass_ordinaryEvaluation S (cotangentValue S) ω.val _
    ((Geo0702.Euler.DeRhamBridge.integrationComparison S).2 n ⟨ω, closedTop S ω⟩) z

theorem of_local_integrals
    (H : ∀ {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
      (S : JointTopology.Manifold n .euclidean M)
      (r : OrientationData.Orientation S) (s : SignedCharts S),
      RepresentsSignedCharts r.val s →
      ∀ (o : P202Specs.LocalOrientation.Orientation ℝ (P202Specs.LocalOrientation.forgetSmooth S)),
      Matches ℝ s o.val →
      ∀ z, HasLocalValues ℝ o.val Set.univ (absoluteToSupported ℝ M n (classOfSmooth S z)) →
      ∀ x : M, ∃ V : TopologicalSpace.Opens M, x ∈ V ∧
        ∀ ω : smoothFormValue S n, ModelData.sectionSupport ω.val ⊆ V →
          integralCochain S (cotangentValue S) ω.val (chainOf S z) = integral S r ω) :
    BTopIntegralSpec.evaluation := by
  intro n M _ _ S r s hr o ho g hg ω
  obtain ⟨z, rfl⟩ := existsCycle S g
  choose V hx h using H S r s hr o ho z hg
  have E := localization S r (classOfSmooth S z) V (fun x => ⟨x, hx x⟩)
    (fun i α ha => (paired_cycle S α z).trans (h i α ha))
  exact ⟨closedTop S ω, DFunLike.congr_fun E ω⟩

open IntegrationCochainData

omit [CompactSpace M] in
theorem off_support (ω : smoothFormValue S n) (a : Chains ℝ (TopCat.of M) n)
    (ha : ∀ σ ∈ a.support, ∀ t,
      simplexEquiv (TopCat.of M) n σ t ∉ ModelData.sectionSupport ω.val) :
    integralCochain S (cotangentValue S) ω.val a = 0 := by
  classical
  unfold integralCochain
  rw [Finsupp.linearCombination_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  dsimp only
  split
  next h =>
    let τ := p104Simplex S (q := n) ⟨σ,h⟩
    have hz (x : SmoothSingularData.Simplex n) : ω.val (τ.val x) = 0 := by
      by_contra hn
      exact ha σ hσ (toBarycentric n x) (subset_closure hn)
    have he : ambientPullbackCoefficient S (cotangentValue S) ω.val τ = 0 := by
      funext y
      unfold ambientPullbackCoefficient
      split
      · unfold pullbackCoefficient
        rw [hz, map_zero]
        rfl
      · rfl
    change a σ • simplexIntegral S (cotangentValue S) ω.val τ = 0
    rw [simplexIntegral, he]
    simp
  next => simp

omit [CompactSpace M] in
theorem compare_relative (ω : smoothFormValue S n)
    (z b : (smoothOrdinaryComplex S).cycles (n : ℤ))
    (hb : classOfSmooth S b = 0)
    (c a : Chains ℝ (TopCat.of M) n)
    (he : chainOf S z = c + a + chainOf S b)
    (ha : ∀ σ ∈ a.support, ∀ t,
      simplexEquiv (TopCat.of M) n σ t ∉ ModelData.sectionSupport ω.val) :
    integralCochain S (cotangentValue S) ω.val (chainOf S z) =
      integralCochain S (cotangentValue S) ω.val c := by
  rw [he, map_add, map_add, off_support S ω a ha, ← paired_cycle, hb, add_zero]
  change _ + Geo0702.Cohomology.Spec.eval ℝ (TopCat.of M) n
    (comparisonValue S n (deRhamClassValue S n ⟨ω, closedTop S ω⟩)) 0 = _
  rw [map_zero, add_zero]

/-- In the open complement of the support, replace an ordinary chain
whose boundary is smooth by a smooth chain modulo an ordinary boundary. -/
theorem replaceChain {A B : ChainComplex (ModuleCat.{0} ℝ) ℤ}
    (f : A ⟶ B) (iso : ∀ i, IsIso (homologyMap f i))
    (q : ℤ) (a : B.X q) (b : A.X (q-1))
    (hb : A.d (q-1) (q-1-1) b = 0) (ha : B.d q (q-1) a = f.f (q-1) b) :
    ∃ c : A.X q, A.d q (q-1) c = b ∧
      ∃ y : B.X (q+1), f.f q c - a = B.d (q+1) q y := by
  let F := shortComplexFunctor' (ModuleCat.{0} ℝ) (ComplexShape.down ℤ) q (q-1) (q-1-1)
  let G := shortComplexFunctor' (ModuleCat.{0} ℝ) (ComplexShape.down ℤ) (q+1) q (q-1)
  have hF : IsIso (ShortComplex.homologyMap (F.map f)) :=
    (ShortComplex.quasiIso_iff _).mp ((quasiIsoAt_iff' f q (q-1) (q-1-1)
      (by simp) (by simp)).mp ((quasiIsoAt_iff_isIso_homologyMap f _).mpr (iso _)))
  have hG : IsIso (ShortComplex.homologyMap (G.map f)) :=
    (ShortComplex.quasiIso_iff _).mp ((quasiIsoAt_iff' f (q+1) q (q-1)
      (by simp) (by simp)).mp ((quasiIsoAt_iff_isIso_homologyMap f _).mpr (iso _)))
  obtain ⟨d, hd⟩ := (P202.SmoothSingularComparison.shortComplex_comparison_conditions
    (F.map f)).2 b hb a ha
  change A.X q at d
  change A.d q (q-1) d = b at hd
  have hz : B.d q (q-1) (a - f.f q d) = 0 := by
    rw [map_sub, ha, ← hd]
    exact sub_eq_zero.mpr (congrArg (fun g => g d) (f.comm q (q-1))).symm
  obtain ⟨x,hx,y,hy⟩ := (P202.SmoothSingularComparison.shortComplex_comparison_conditions
    (G.map f)).1 _ hz
  change A.X q at x
  change A.d q (q-1) x = 0 at hx
  change f.f q x - (a - f.f q d) = B.d (q+1) q y at hy
  refine ⟨x+d, by rw [map_add, hx, zero_add, hd], y, ?_⟩
  rw [map_add, ← hy]
  abel


open P202.SmoothSingularComparison
open P202Specs.RelativeSingularChains
section Relative
omit [CompactSpace M]

/-- Natural-degree comparison on an open submanifold. The zero-degree
case has no outgoing boundary. -/
theorem smoothReplacement (q : ℕ) (a : Chains ℝ (TopCat.of M) q)
    (ha : (complex ℝ ℝ (TopCat.of M)).d q (q-1) a ∈ smoothModule S (q-1)) :
    ∃ c : smoothModule S q, ∃ y : Chains ℝ (TopCat.of M) (q+1),
      c.val - a = P202Specs.SingularChains.boundary ℝ ℝ (TopCat.of M) q y := by
  let A := smoothComplex S
  let B := complex ℝ ℝ (TopCat.of M)
  let f := inclusion S
  have cmp (k : ℕ) :=
    let F := shortComplexFunctor' (ModuleCat.{0} ℝ) (ComplexShape.down ℕ) (k+1) k (k-1)
    have h : IsIso (ShortComplex.homologyMap (F.map f)) :=
      (ShortComplex.quasiIso_iff _).mp ((quasiIsoAt_iff' f (k+1) k (k-1)
        (by simp) (by cases k <;> simp)).mp
        ((quasiIsoAt_iff_isIso_homologyMap f _).mpr (boundaryless_homology_comparison S k)))
    shortComplex_comparison_conditions (F.map f)
  have aux (k : ℕ) (t : B.X k) (ht : B.d k (k-1) t ∈ smoothModule S (k-1)) :
      ∃ d : A.X k, B.d k (k-1) (f.f k d) = B.d k (k-1) t := by
    cases k with
    | zero =>
      refine ⟨0, ?_⟩
      rw [B.shape 0 (0-1) (by decide)]
      rfl
    | succ k =>
      let b : A.X k := ⟨_,ht⟩
      have hb : A.d k (k-1) b = 0 := by
        apply (show Function.Injective (f.f (k-1)) from Subtype.val_injective)
        rw [map_zero, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply]
        change B.d k (k-1) (B.d (k+1) k t) = 0
        rw [← ModuleCat.comp_apply, d_comp_d]
        rfl
      obtain ⟨d,hd⟩ := (cmp k).2 b hb t rfl
      change A.d (k+1) k d = b at hd
      refine ⟨d, ?_⟩
      change B.d (k+1) k (f.f _ d) = _
      rw [← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply, hd]
      rfl
  obtain ⟨d, hd⟩ := aux q a ha
  have hz : B.d q (q-1) ((show B.X q from a) - f.f q d) = 0 := by rw [map_sub, hd, sub_self]
  obtain ⟨x,_,y,hy⟩ := (cmp q).1 _ hz
  change f.f q x - ((show B.X q from a) - f.f q d) = B.d (q+1) q y at hy
  change A.X q at x
  refine ⟨x + d, y, ?_⟩
  change f.f q (x + d) - (show B.X q from a) = B.d (q+1) q y
  rw [map_add, ← hy]
  abel

set_option maxHeartbeats 2400000 in
theorem vanishes_boundary (ω : smoothFormValue S n)
    (y : Chains ℝ (TopCat.of M) (n+1))
    (h : P202Specs.SingularChains.boundary ℝ ℝ (TopCat.of M) n y ∈ smoothModule S n) :
    integralCochain S (cotangentValue S) ω.val
      (P202Specs.SingularChains.boundary ℝ ℝ (TopCat.of M) n y) = 0 := by
  let B := complex ℝ ℝ (TopCat.of M)
  let z := B.toCycles (n+1) n y
  have hi : B.iCycles n z = B.d (n+1) n y :=
    congrArg (fun f => f y) (B.toCycles_i (n+1) n)
  have hz : B.homologyπ n z = 0 :=
    congrArg (fun f => f y) (B.toCycles_comp_homologyπ (n+1) n)
  have hm : B.iCycles n z ∈ smoothModule S n := by rw [hi]; exact h
  have e := P202.DeRhamRing.integrationClass_smoothChain_evaluation S (cotangentValue S)
    ω.val _ ((Geo0702.Euler.DeRhamBridge.integrationComparison S).2 n
      ⟨ω,closedTop S ω⟩) z hm
  unfold B at hi hz
  rw [hi, hz, map_zero, map_zero] at e
  exact e.symm
open private decompose from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

theorem push_mem (U : Set M) (hU : IsOpen U) (k : ℕ)
    (a : Chains ℝ (TopCat.of U) k) :
    (chainMap ℝ ℝ (Pair.inclusion ⟨TopCat.of M,U⟩)).f k a ∈ smoothModule S k ↔
    a ∈ smoothModule (FiniteProperEmbedding.openSubmanifold S U hU) k := by
  let P : Pair := ⟨TopCat.of M,U⟩
  let i := (chainMap ℝ ℝ P.inclusion).f k
  let T := FiniteProperEmbedding.openSubmanifold S U hU
  constructor
  · intro ha
    have he : i a ∈ (i.hom.comp (smoothModule T k).subtype).range := by
      rw [range_openSmoothInclusion S U hU]
      refine ⟨ha, ?_⟩
      intro σ hσ
      apply (P202.RelativeSingularChains.simplex_image P k σ).mp
      by_contra hn
      exact Finsupp.mem_support_iff.mp hσ
        ((Finsupp.mem_range_mapDomain_iff _ (P202.RelativeSingularChains.simplex_injective P k)
          (i a)).mp ⟨a,rfl⟩ σ hn)
    obtain ⟨b,hb⟩ := he
    have eq : b.val = a := P202.RelativeSingularChains.inclusion_injective ℝ ℝ P k hb
    exact eq ▸ b.property
  · intro ha
    exact ((openSmoothInclusion S U hU).f k ⟨a, ha⟩).property

theorem relativeIntegral (ω : smoothFormValue S n)
    (x c : smoothModule S n)
    (h : DiskSpec.Same ℝ (P202Specs.LocalOrientation.supportedPair M
      (ModelData.sectionSupport ω.val)) x.val c.val) :
    integralCochain S (cotangentValue S) ω.val x.val =
      integralCochain S (cotangentValue S) ω.val c.val := by
  let U := (ModelData.sectionSupport ω.val)ᶜ
  have hU : IsOpen U := isClosed_closure.isOpen_compl
  let T := FiniteProperEmbedding.openSubmanifold S U hU
  let P : Pair := ⟨TopCat.of M,U⟩
  let A := complex ℝ ℝ (TopCat.of U)
  let B := complex ℝ ℝ (TopCat.of M)
  let i : A ⟶ B := chainMap ℝ ℝ P.inclusion
  obtain ⟨z,_,⟨a,rfl⟩,he⟩ := decompose ℝ h
  change Chains ℝ (TopCat.of U) n at a
  change x.val - c.val = B.d (n+1) n z + i.f n a at he
  have ha : A.d n (n-1) a ∈ smoothModule T (n-1) := by
    apply (push_mem S U hU _ _).mp
    change i.f (n-1) (A.d n (n-1) a) ∈ _
    rw [← ModuleCat.comp_apply, ← i.comm, ModuleCat.comp_apply]
    have e := congrArg (B.d n (n-1)) he
    rw [map_add, ← ModuleCat.comp_apply, d_comp_d] at e
    change _ = (0 : B.X (n-1)) + _ at e
    rw [zero_add] at e
    rw [← e]
    change B.d n (n-1) ((P202Specs.SmoothSingularComparison.inclusion S).f n (x-c)) ∈ _
    rw [← ModuleCat.comp_apply, (P202Specs.SmoothSingularComparison.inclusion S).comm, ModuleCat.comp_apply]
    exact ((smoothComplex S).d n (n-1) (x-c)).property
  obtain ⟨b,y,hy⟩ := smoothReplacement T n a ha
  change b.val - a = A.d (n+1) n y at hy
  have hb : i.f n b.val ∈ smoothModule S n := (push_mem S U hU n _).mpr b.property
  have e : (show B.X n from x.val - c.val) - i.f n b.val = B.d (n+1) n ((show B.X (n+1) from z) - i.f (n+1) y) := by
    rw [he, map_sub, ← ModuleCat.comp_apply, i.comm, ModuleCat.comp_apply, ← hy, map_sub]
    exact (add_sub_assoc _ _ _).trans ((congrArg (fun v : B.X n => B.d (n+1) n z + v) (neg_sub _ _).symm).trans (sub_eq_add_neg _ _).symm)
  have hm := (smoothModule S n).sub_mem ((smoothModule S n).sub_mem x.property c.property) hb
  rw [e] at hm
  have hz := vanishes_boundary S ω _ hm
  have ho : ∀ σ ∈ (i.f n b.val).support, ∀ t,
      simplexEquiv (TopCat.of M) n σ t ∉ ModelData.sectionSupport ω.val := by
    have hh : i.f n b.val ∈ ((i.f n).hom.comp (smoothModule T n).subtype).range := ⟨b,rfl⟩
    rw [range_openSmoothInclusion S U hU] at hh
    exact fun σ hσ => hh.2 hσ
  apply sub_eq_zero.mp
  rw [← map_sub, ← sub_zero (integralCochain S _ _ _), ← off_support S ω _ ho, ← map_sub, e]
  exact hz.trans (off_support S ω _ ho).symm


open P202Specs.LocalOrientation DiskSpec
open private represents_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

theorem represents_absolute (z : (smoothOrdinaryComplex S).cycles (n : ℤ)) :
    Represents ℝ (supportedPair M Set.univ) (chainOf S z)
      (absoluteToSupported ℝ M n (classOfSmooth S z)) := by
  let P := supportedPair M Set.univ
  let B := ordinary ℝ ℝ P
  let p : ordinaryComplex ℝ ℝ (TopCat.of M) ⟶ B := projection (ordinaryFunctor ℝ ℝ) P
  let f := ordinaryInclusion S
  let A := smoothOrdinaryComplex S
  rw [represents_iff]
  change B.homologyι n (homologyMap p n (homologyMap f n (A.homologyπ n z))) =
    B.pOpcycles n (p.f n ((ordinaryNonnegativeIso ℝ ℝ (TopCat.of M) n).inv (chainOf S z)))
  have nat (D E : ChainComplex (ModuleCat.{0} ℝ) ℤ) (g : D ⟶ E) (w : D.cycles n) :
      homologyMap g n (D.homologyπ n w) = E.homologyπ n (cyclesMap g n w) :=
    congrArg (fun t => t w) (homologyπ_naturality g n)
  have cyc (D E : ChainComplex (ModuleCat.{0} ℝ) ℤ) (g : D ⟶ E) (w : D.cycles n) :
      E.iCycles n (cyclesMap g n w) = g.f n (D.iCycles n w) :=
    congrArg (fun t => t w) (cyclesMap_i g n)
  rw [nat, nat, ← ModuleCat.comp_apply, B.homology_π_ι, ModuleCat.comp_apply, cyc, cyc]
  have hq : (degreeEmbedding 0).f n = (n : ℤ) := by simp [degreeEmbedding]
  rw [show f.f (n : ℤ) = (smoothDegreeIso S n).hom ≫ (P202Specs.SmoothSingularComparison.inclusion S).f n ≫
      (ordinaryNonnegativeIso ℝ ℝ (TopCat.of M) n).inv from extendMap_f _ _ hq]
  rfl

end Relative
open P202Specs.LocalOrientation DiskSpec
theorem evaluate_supported (ω : smoothFormValue S n)
    (o : P202Specs.LocalOrientation.Orientation ℝ (forgetSmooth S))
    (z : (smoothOrdinaryComplex S).cycles (n : ℤ))
    (hz : HasLocalValues ℝ o.val Set.univ (absoluteToSupported ℝ M n (classOfSmooth S z)))
    (c : smoothModule S n)
    (g : SupportedGroup ℝ M (ModelData.sectionSupport ω.val) n)
    (hc : Represents ℝ (supportedPair M (ModelData.sectionSupport ω.val)) c.val g)
    (hg : HasLocalValues ℝ o.val (ModelData.sectionSupport ω.val) g) :
    integralCochain S (cotangentValue S) ω.val (chainOf S z) =
      integralCochain S (cotangentValue S) ω.val c.val := by
  let K := ModelData.sectionSupport ω.val
  let f := supportMap (Set.subset_univ K)
  have h := DiskProduct.represents_push ℝ f (represents_absolute S z)
  have e : push ℝ f (chainOf S z) = chainOf S z := by
    change (chainMap ℝ ℝ (𝟙 (TopCat.of M))).f n _ = _
    rw [P202.SingularChains.chainMap_id]
    rfl
  rw [e] at h
  have he : P202.LocalOrientation.supportLinear ℝ (Set.subset_univ K) n
      (absoluteToSupported ℝ M n (classOfSmooth S z)) = g := by
    apply P202.CompactOrientation.localDetection ℝ n M (forgetSmooth S) K isClosed_closure.isCompact
    funext x
    change restrictPoint ℝ x.property n _ = restrictPoint ℝ x.property n g
    rw [P202.LocalOrientation.restrictPoint_supportLinear, hz, hg]
  exact relativeIntegral S ω ((smoothDegreeIso S n).hom
    ((smoothOrdinaryComplex S).iCycles n z)) c ⟨g, by rw [← he]; exact h, hc⟩

section Boxes
open LinearSignSpec DiskProduct DLinearSign P202Specs.PrismHomotopy
open private interpolate interpolate_nonzero end_ne rep_zsmul from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
omit [CompactSpace M]

/-- A map from the cube with the coordinate faces on opposite sides of
the origin represents the positive local class in the standard frame. -/
theorem positive_box (f : cube n ⟶ localPair (ModelData.Euclidean n) 0)
    (hf : ∀ (z : Cube n) (i : Fin n), z i = 0 ∨ z i = 1 →
      ∃ a : ℝ, 0 < a ∧ (show ModelData.Euclidean n from f.map z) i = a * (2 * (z i : ℝ) - 1)) :
    (relativeHomologyFunctor ℝ ℝ n).map f (boxClass ℝ n) = framed ℝ (frame n) := by
  let F := relativeHomologyFunctor ℝ ℝ n
  let g := f ≫ induced (frame n).symm
  let r := (radial n).choose
  have e : g ≫ induced (frame n) = f := by
    apply PairMap.ext
    ext z
    exact (frame n).apply_symm_apply _
  have hom : PairHomotopy g (localCube r) := by
    refine ⟨interpolate _ _, ?_⟩
    intro t z
    obtain ⟨i, hi⟩ := z.property
    obtain ⟨a,ha,h⟩ := hf z.val i hi
    obtain ⟨b,hb,k⟩ := (radial n).choose_spec.2 z.val
    exact interpolate_nonzero _ _ _ _ i a b _ ha hb (end_ne hi) h (k i)
  have eq : F.map g = F.map (localCube r) :=
    (P202.PrismHomotopy.relativeHomology ℝ ℝ hom _).1
  change F.map f _ = _
  rw [← e, Functor.map_comp, eq]
  rfl

/-- A continuous box in one coordinate chart. The sign and the
strict inequalities are required only at points of the support. -/
theorem box_local_values (c : Chart n M) (hc : c ∈ S.smoothStructure.val)
    (s : SignedCharts S) (o : LocalChoice ℝ n M) (ho : Matches ℝ s o)
    (K : Set M) (hK : K ⊆ c.source)
    (f : cube n ⟶ supportedPair M K) (hf : ∀ z, f.map z ∈ c.source)
    (u : ℤˣ) (hu : ∀ x (hx : x ∈ K), unitSign (s.sign c hc ⟨x,hK hx⟩) = u)
    (faces : ∀ x ∈ K, ∀ (z : Cube n) (i : Fin n), z i = 0 ∨ z i = 1 →
      ∃ a : ℝ, 0 < a ∧ (c (f.map z)).val i - (c x).val i = a * (2 * (z i : ℝ) - 1)) :
    HasLocalValues ℝ o K (u.val • (relativeHomologyFunctor ℝ ℝ n).map f (boxClass ℝ n)) := by
  intro x hx
  let t : c.source := ⟨x,hK hx⟩
  let j : cube n ⟶ chartLocalPair c t := {
    map := TopCat.ofHom ⟨fun z => ⟨f.map z, hf z⟩, f.map.hom.continuous.subtype_mk _⟩
    mapsTo := fun z hz e => f.mapsTo hz (show f.map z ∈ K from
      (show f.map z = x from e).symm ▸ hx) }
  let F := relativeHomologyFunctor ℝ ℝ n
  have comm : f ≫ pointMap hx = j ≫ chartInclusion c t := PairMap.ext _ _ rfl
  obtain ⟨a,ha,hor⟩ := ho c hc t
  have e : u.val • F.map j (boxClass ℝ n) = a := by
    have := JointTopology.Orientation.centered_iso c t ℝ
    apply (ModuleCat.mono_iff_injective (F.map (centered c t))).mp inferInstance
    have hp := positive_box (j ≫ centered c t) (faces x hx)
    have he := oriented_eq ℝ (frame n) _ hor
    change F.map (centered c t) a = (unitSign (s.sign c hc ⟨x,hK hx⟩)).val • _ at he
    rw [hu x hx] at he
    rw [map_zsmul, ← ModuleCat.comp_apply, ← F.map_comp, he]
    exact congrArg (fun v => u.val • v) hp
  change F.map (pointMap hx) (u.val • F.map f (boxClass ℝ n)) = _
  rw [map_zsmul, ← ModuleCat.comp_apply, ← F.map_comp, comm,
    F.map_comp, ModuleCat.comp_apply, ← map_zsmul, e]
  exact ha

end Boxes

open private rep_zsmul from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

theorem evaluate_box (ω : smoothFormValue S n)
    (s : SignedCharts S)
    (o : P202Specs.LocalOrientation.Orientation ℝ (forgetSmooth S))
    (ho : Matches ℝ s o.val)
    (z : (smoothOrdinaryComplex S).cycles (n : ℤ))
    (hz : HasLocalValues ℝ o.val Set.univ (absoluteToSupported ℝ M n (classOfSmooth S z)))
    (c : Chart n M) (hc : c ∈ S.smoothStructure.val)
    (hK : ModelData.sectionSupport ω.val ⊆ c.source)
    (f : cube n ⟶ supportedPair M (ModelData.sectionSupport ω.val))
    (hf : ∀ z, f.map z ∈ c.source)
    (u : ℤˣ) (hu : ∀ x (hx : x ∈ ModelData.sectionSupport ω.val),
      unitSign (s.sign c hc ⟨x,hK hx⟩) = u)
    (faces : ∀ x ∈ ModelData.sectionSupport ω.val, ∀ (z : Cube n) (i : Fin n),
      z i = 0 ∨ z i = 1 →
      ∃ a : ℝ, 0 < a ∧ (c (f.map z)).val i - (c x).val i = a * (2 * (z i : ℝ) - 1))
    (a : Chains ℝ (TopCat.of M) n) (hs : a ∈ smoothModule S n)
    (ha : rel ℝ (supportedPair M (ModelData.sectionSupport ω.val)) (push ℝ f (boxChain ℝ n)) =
      rel ℝ (supportedPair M (ModelData.sectionSupport ω.val)) a) :
    integralCochain S (cotangentValue S) ω.val (chainOf S z) =
      u.val • integralCochain S (cotangentValue S) ω.val a := by
  have h := box_local_values S c hc s o.val ho _ hK f hf u hu faces
  have hrep := DiskProduct.represents_push ℝ f (DLinearSign.boxRep ℝ n)
  rw [DiskSpec.Represents, ha] at hrep
  have hr := rep_zsmul ℝ u.val (P := supportedPair M (ModelData.sectionSupport ω.val)) (m := n) (a := a) hrep
  rw [← map_zsmul]
  exact evaluate_supported S ω o z hz ⟨_, (smoothModule S n).toAddSubgroup.zsmul_mem hs u.val⟩ _ hr h


/-- Coordinates relative to a translated positive homothety of the unit cube. -/
def normalized (c : Chart n M) (b : ModelData.Euclidean n) (d : ℝ) (x : M) :
    ModelData.Euclidean n := fun i => ((c x).val i - b i) / d

def affinePoint (b : ModelData.Euclidean n) (d : ℝ) (z : Cube n) : Coordinate n :=
  ⟨fun i => b i + d * (z i : ℝ), Set.mem_univ _⟩

omit [CompactSpace M] in
lemma fitBox (c : Chart n M) (x : c.source) (v : ModelData.Euclidean n) :
    ∃ (b : ModelData.Euclidean n) (d : ℝ), 0 < d ∧ normalized c b d x.val = v ∧
      ∀ z, affinePoint b d z ∈ c.target := by
  let B (d : ℝ) : ModelData.Euclidean n := fun i => (c x.val).val i - d * v i
  let F (p : ℝ × Cube n) := affinePoint (B p.1) p.1 p.2
  have hf : Continuous F := by
    unfold F affinePoint B
    apply Continuous.subtype_mk
    fun_prop
  have h : ({0} : Set ℝ) ×ˢ (Set.univ : Set (Cube n)) ⊆ F ⁻¹' c.target := by
    rintro ⟨d,z⟩ ⟨hd,_⟩
    change d = 0 at hd
    subst d
    have e : F (0,z) = c x.val := by
      apply Subtype.ext
      funext i
      simp [F,affinePoint,B]
    exact show F (0,z) ∈ c.target from e.symm ▸ c.map_source x.property
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (c.open_target.preimage hf) h
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU 0 (h0 rfl)
  obtain ⟨d,hd,hdε⟩ := exists_between hε
  have hu : d ∈ U := hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd] using hdε)
  refine ⟨B d,d,hd,?_,fun z => hUV (show (d,z) ∈ U ×ˢ V from ⟨hu,hV trivial⟩)⟩
  funext i
  change ((c x.val).val i - ((c x.val).val i - d * v i)) / d = v i
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ hd.ne']

/-- It suffices to calculate the integral on a positive affine chart cube.
The open region W may lie inside a single simplex of the triangulation. -/
def AffineCalculation : Prop :=
  ∀ n : ℕ, ∃ W : Set (ModelData.Euclidean n), IsOpen W ∧ W.Nonempty ∧
    (∀ v ∈ W, ∀ i, 0 < v i ∧ v i < 1) ∧
    ∀ {M : Type} [TopologicalSpace M] [CompactSpace M]
      (S : JointTopology.Manifold n .euclidean M) (r : OrientationData.Orientation S)
      (s : SignedCharts S), RepresentsSignedCharts r.val s →
      ∀ (c : Chart n M) (hc : c ∈ S.smoothStructure.val)
        (b : ModelData.Euclidean n) (d : ℝ), 0 < d →
      ∀ (ω : smoothFormValue S n) (hK : ModelData.sectionSupport ω.val ⊆ c.source)
        (u : ℤˣ), (∀ x (hx : x ∈ ModelData.sectionSupport ω.val),
          unitSign (s.sign c hc ⟨x,hK hx⟩) = u) →
        (∀ x ∈ ModelData.sectionSupport ω.val, normalized c b d x ∈ W) →
      ∀ f : cube n ⟶ supportedPair M (ModelData.sectionSupport ω.val),
        (∀ z, f.map z ∈ c.source) → (∀ z, c (f.map z) = affinePoint b d z) →
        ∃ a : Chains ℝ (TopCat.of M) n, a ∈ smoothModule S n ∧
        rel ℝ (supportedPair M (ModelData.sectionSupport ω.val)) (push ℝ f (boxChain ℝ n)) =
          rel ℝ (supportedPair M (ModelData.sectionSupport ω.val)) a ∧
        u.val • integralCochain S (cotangentValue S) ω.val a =
          integral S r ω

theorem of_affine (H : AffineCalculation) : BTopIntegralSpec.evaluation := by
  apply of_local_integrals
  intro n M _ _ S r s hr o ho z hz x
  obtain ⟨W,hW,⟨v,hv⟩,hinter,Hn⟩ := H n
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  let t : c.source := ⟨x,hx⟩
  obtain ⟨b,d,hd,he,hfit⟩ := fitBox c t v
  let N := fun y : c.source => normalized c b d y.val
  have hN : Continuous N := by
    have hcoord : Continuous (fun y : c.source => (c y.val).val) :=
      continuous_subtype_val.comp c.continuousOn.domRestrict
    apply continuous_pi
    intro i
    exact (((continuous_apply i).comp hcoord).sub continuous_const).div_const _
  let V := N ⁻¹' W ∩ {y | s.sign c hc y = s.sign c hc t}
  have hV : IsOpen V := (hW.preimage hN).inter ((s.locallyConstant c hc).isOpen_fiber _)
  refine ⟨⟨Subtype.val '' V, c.open_source.isOpenMap_subtype_val _ hV⟩,
    ⟨t, ⟨show N t ∈ W from by unfold N; rw [he]; exact hv, rfl⟩, rfl⟩, ?_⟩
  intro ω hω
  let K := ModelData.sectionSupport ω.val
  have hK : K ⊆ c.source := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := hω hy
    exact w.property
  have hm (y : M) (hy : y ∈ K) : (⟨y,hK hy⟩ : c.source) ∈ V := by
    obtain ⟨w,hw,rfl⟩ := hω hy
    exact hw
  let u := unitSign (s.sign c hc t)
  have hu (y : M) (hy : y ∈ K) : unitSign (s.sign c hc ⟨y,hK hy⟩) = u :=
    congrArg unitSign (hm y hy).2
  have hw (y : M) (hy : y ∈ K) : normalized c b d y ∈ W := (hm y hy).1
  let g := fun w => c.symm (affinePoint b d w)
  have eq (w : Cube n) : c (g w) = affinePoint b d w := c.right_inv (hfit w)
  have faces (y : M) (hy : y ∈ K) (w : Cube n) (i : Fin n) (hi : w i = 0 ∨ w i = 1) :
      ∃ a : ℝ, 0 < a ∧ (c (g w)).val i - (c y).val i = a * (2 * (w i : ℝ) - 1) := by
    obtain ⟨hl,hh⟩ := hinter _ (hw y hy) i
    unfold normalized at hl hh
    rw [eq]
    change ∃ a : ℝ, 0 < a ∧ b i + d * (w i : ℝ) - (c y).val i = _
    rcases hi with hi|hi
    · refine ⟨(c y).val i - b i, (div_pos_iff_of_pos_right hd).mp hl, ?_⟩
      rw [hi]; norm_num
    · refine ⟨b i + d - (c y).val i, by linarith [(div_lt_iff₀ hd).mp hh], ?_⟩
      rw [hi]; norm_num
  let f : cube n ⟶ supportedPair M K := {
    map := TopCat.ofHom ⟨g, c.continuousOn_symm.comp_continuous
      (by unfold affinePoint; apply Continuous.subtype_mk; fun_prop) hfit⟩
    mapsTo := by
      rintro w ⟨i,hi⟩ h
      obtain ⟨a,ha,e⟩ := faces (g w) h w i hi
      rw [sub_self] at e
      rcases hi with hi|hi <;> rw [hi] at e <;> norm_num at e <;> linarith }
  have hf : ∀ w, f.map w ∈ c.source := fun w => c.map_target (hfit w)
  obtain ⟨a,hs,ha,hi⟩ := Hn S r s hr c hc b d hd ω hK u hu hw f hf eq
  exact (evaluate_box S ω s o ho z hz c hc hK f hf u hu faces a hs ha).trans hi


open SmoothManifolds.LocalIntegrationData MeasureTheory

/-- Removing the orientation sign reduces the calculation to a scalar
Lebesgue integral. Only points of the support need a specified sign. -/
theorem unsignedIntegral (s : SignedCharts S) (hr : RepresentsSignedCharts r.val s)
    (c : Chart n M) (hc : c ∈ S.smoothStructure.val)
    (ω : smoothFormValue S n) (hK : ModelData.sectionSupport ω.val ⊆ c.source)
    (u : ℤˣ) (hu : ∀ x (hx : x ∈ ModelData.sectionSupport ω.val),
      unitSign (s.sign c hc ⟨x,hK hx⟩) = u) :
    integral S r ω = u.val •
      ∫ x, coordinateCoefficient (cotangentValue S).tangent.fiberCoordinates c hc ω.val x := by
  let K := (cotangentValue S).tangent.fiberCoordinates
  have he : signedCoordinateCoefficient s K c hc ω.val =
      fun x => u.val • coordinateCoefficient K c hc ω.val x := by
    funext x
    unfold signedCoordinateCoefficient coordinateCoefficient extendModel
    split
    next hx =>
      let y : Coordinate n := ⟨x,hx⟩
      unfold modelSignedCoefficient modelCoefficient
      split
      next hy =>
        by_cases h : c.symm y ∈ ModelData.sectionSupport ω.val
        · rw [← hu _ h]
          have aux (b : Bool) (v : ℝ) : OrientationData.signValue b * v = (unitSign b).val • v := by
            cases b <;> simp [OrientationData.signValue,unitSign]
          exact aux _ _
        · have hz : ω.val (c.symm y) = 0 := by
            by_contra hn
            exact h (subset_closure hn)
          unfold FormPullbackData.topCoefficient
          unfold y at hz
          rw [hz,map_zero]
          simp
      next => simp
    next => simp
  have eq : integral S r ω = coordinateIntegral s K c hc ω.val := by
    change integrateValue r ω isClosed_closure.isCompact = _
    unfold integrateValue
    exact (Geo06.OrientedIntegration.integral_spec r).2.2 s hr K c hc _ hK
  rw [eq, coordinateIntegral, he]
  rcases Int.units_eq_one_or u with h|h <;> simp [h,K]
  exact integral_neg _

open SmoothManifolds.SimplexPullbackIntegral
open scoped Topology

omit [CompactSpace M] in
theorem chart_pullback (c : Chart n M) (hc : c ∈ S.smoothStructure.val)
    (ω : smoothFormValue S n) (σ : SmoothSingularData.SingularSimplex S n)
    (x : SmoothSingularData.Simplex n) (hx : σ.val x ∈ c.source)
    (F : ModelData.Euclidean n → ModelData.Euclidean n)
    (hF : DifferentiableAt ℝ F x.val)
    (he : ∀ y : SmoothSingularData.Simplex n, F y.val = (c (σ.val y)).val) :
    pullbackCoefficient S (cotangentValue S) ω.val σ x =
      (fderiv ℝ F x.val).toLinearMap.det *
      FormPullbackData.topCoefficient (cotangentValue S).tangent.fiberCoordinates
        c hc (σ.val x) hx ω.val := by
  let K := (cotangentValue S).tangent.fiberCoordinates
  let L := K.equiv c hc (σ.val x) hx
  let J := (fderiv ℝ F x.val).toLinearMap
  let e := Pi.basisFun ℝ (Fin n)
  have hj := chartExpression_jacobian σ c x F hF (Filter.Eventually.of_forall he)
  have hd (i : Fin n) : simplexDifferential S (cotangentValue S) σ x (Pi.single i 1) =
      L.symm (J (e i)) := by
    apply L.injective
    rw [LinearEquiv.apply_symm_apply]
    unfold L K
    rw [simplexDifferential_chart, hj]
    simp [J,e,Pi.basisFun_apply]
  let A := (ExteriorData.evaluate (TangentData.TangentSpace S (σ.val x)) n
    (ω.val (σ.val x))).compLinearMap L.symm.toLinearMap
  have h := congrArg (fun a : AlternatingMap ℝ (ModelData.Euclidean n) ℝ (Fin n) =>
    a (J ∘ e)) (AlternatingMap.eq_smul_basis_det e A)
  rw [smul_apply, e.det_comp, e.det_self, mul_one, smul_eq_mul, mul_comm] at h
  unfold pullbackCoefficient
  rw [funext hd]
  have he' (i : Fin n) : L.symm (e i) = CovectorData.coordinateVector K c hc (σ.val x) hx i := by
    simp [L,e,Pi.basisFun_apply,CovectorData.coordinateVector]
  unfold FormPullbackData.topCoefficient
  rw [← funext he']
  exact h


open CornerData

omit [CompactSpace M] in
theorem positiveSimplex (c : Chart n M) (hc : c ∈ S.smoothStructure.val)
    (ω : smoothFormValue S n) (σ : SmoothSingularData.SingularSimplex S n)
    (hs : ∀ x, σ.val x ∈ c.source)
    (F : ModelData.Euclidean n → ModelData.Euclidean n)
    (hF : Differentiable ℝ F) (hi : Set.InjOn F (simplexSet n))
    (hp : ∀ x ∈ simplexSet n, 0 ≤ (fderiv ℝ F x).toLinearMap.det)
    (he : ∀ y : SmoothSingularData.Simplex n, F y.val = (c (σ.val y)).val)
    (hω : ∀ y ∈ ModelData.sectionSupport ω.val, (c y).val ∈ F '' simplexSet n) :
    simplexIntegral S (cotangentValue S) ω.val σ =
      ∫ x, coordinateCoefficient (cotangentValue S).tangent.fiberCoordinates c hc ω.val x := by
  let K := (cotangentValue S).tangent.fiberCoordinates
  let G := coordinateCoefficient K c hc ω.val
  have hz : ∀ x, x ∉ F '' simplexSet n → G x = 0 := by
    intro x hx
    unfold G coordinateCoefficient extendModel
    split
    next hm =>
      unfold modelCoefficient
      split
      next ht =>
        have h : ω.val (c.symm ⟨x,hm⟩) = 0 := by
          by_contra hn
          have h := hω _ (subset_closure hn)
          rw [c.right_inv ht] at h
          exact hx h
        unfold FormPullbackData.topCoefficient
        rw [h,map_zero]
        rfl
      next => rfl
    next => rfl
  have hm := (simplex_isCompact n).measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hz,
    integral_image_eq_integral_abs_det_fderiv_smul volume hm
      (fun x _ => (hF x).hasFDerivAt.hasFDerivWithinAt) hi, simplexIntegral]
  apply setIntegral_congr_fun hm
  intro y hy
  let t : SmoothSingularData.Simplex n := ⟨y,hy⟩
  rw [ambientPullbackCoefficient, dite_eq_left hy, chart_pullback S c hc ω σ t (hs t) F (hF y) he]
  have hg : G (F y) = FormPullbackData.topCoefficient K c hc (σ.val t) (hs t) ω.val := by
    change G (F t.val) = _
    rw [he]
    unfold G coordinateCoefficient extendModel
    rw [dite_eq_left (c (σ.val t)).property]
    unfold modelCoefficient
    rw [dite_eq_left (c.map_source (hs t))]
    simp only [c.left_inv (hs t)]
  change _ = |(fderiv ℝ F y).toLinearMap.det| • G (F y)
  rw [hg, abs_of_nonneg (hp y hy)]
  rfl

open Opposite
open scoped Simplicial

/-- One positive simplex suffices if the remaining chains miss an open
part of the interior of the cube contained in its image. -/
def CubeCell (n : ℕ) : Prop :=
  ∃ (W : Set (ModelData.Euclidean n)) (σ : Simplex (cube n).space n)
    (L : ModelData.Euclidean n →L[ℝ] ModelData.Euclidean n),
    IsOpen W ∧ W.Nonempty ∧ (∀ v ∈ W, ∀ i, 0 < v i ∧ v i < 1) ∧
    Function.Injective L ∧ 0 < L.toLinearMap.det ∧ W ⊆ L '' simplexSet n ∧
    (∀ x : SmoothSingularData.Simplex n, ∀ i, L x.val i =
      ((simplexEquiv (cube n).space n σ (toBarycentric n x) : Cube n) i : ℝ)) ∧
    ∀ τ ∈ (boxChain ℝ n - Finsupp.single σ 1).support, ∀ t,
      (fun i => ((simplexEquiv (cube n).space n τ t : Cube n) i : ℝ)) ∉ W

omit [CompactSpace M] in
theorem chartSmooth (σ : Simplex (TopCat.of M) n) (c : Chart n M)
    (hc : c ∈ S.smoothStructure.val)
    (hs : ∀ t, simplexEquiv (TopCat.of M) n σ t ∈ c.source)
    (F : ModelData.Euclidean n → ModelData.Euclidean n) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (he : ∀ y : SmoothSingularData.Simplex n, F y.val =
      (c (simplexEquiv (TopCat.of M) n σ (toBarycentric n y))).val) :
    IsSmoothSimplex S n σ := by
  apply P202.DeRhamRing.simplexSmooth_of_local_chart
  · exact (simplexEquiv (TopCat.of M) n σ).continuous.comp (continuous_toBarycentric n)
  · intro x
    exact ⟨c,hc,hs _,Set.univ,isOpen_univ,trivial,F,hF.contDiffOn,Filter.Eventually.of_forall he⟩

open private rel_supported from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

theorem affine_of_cell (H : ∀ n, CubeCell n) : AffineCalculation := by
  intro n
  obtain ⟨W,σ,L,hW,hn,hw,hL,hdet,himage,he,hoff⟩ := H n
  refine ⟨W,hW,hn,hw,?_⟩
  intro M _ _ S r s hr c hc b d hd ω hK u hu hv f hf eq
  let P := supportedPair M (ModelData.sectionSupport ω.val)
  let τ : Simplex (TopCat.of M) n := (TopCat.toSSet.map f.map).app (op ⦋n⦌) σ
  let F : ModelData.Euclidean n → ModelData.Euclidean n := fun x => b + d • L x
  have heq (x : SmoothSingularData.Simplex n) :
      F x.val = (c (simplexEquiv (TopCat.of M) n τ (toBarycentric n x))).val := by
    unfold τ
    erw [P202.SingularChains.simplexEquiv_postcomp f.map n σ]
    change _ = (c (f.map _)).val
    rw [eq]
    funext i
    change b i + d * L x.val i = _
    rw [he]
    rfl
  have ht : ∀ t, simplexEquiv (TopCat.of M) n τ t ∈ c.source := by
    unfold τ
    erw [P202.SingularChains.simplexEquiv_postcomp f.map n σ]
    exact fun _ => hf _
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by unfold F; fun_prop
  have hτ := chartSmooth S τ c hc ht F hF heq
  refine ⟨Finsupp.single τ 1,Finsupp.single_mem_supported ℝ 1 hτ,?_,?_⟩
  · let U := (ModelData.sectionSupport ω.val)ᶜ
    let a := boxChain ℝ n - Finsupp.single σ 1
    let V : Set (cube n).space := f.map ⁻¹' U
    have ha : ∀ ρ ∈ a.support, ∀ t, simplexEquiv (cube n).space n ρ t ∈ V := by
      intro ρ hρ t h
      let w := simplexEquiv (cube n).space n ρ t
      have hh := hv (f.map w) h
      apply hoff ρ hρ t
      have e : normalized c b d (f.map w) = fun i => ((w : Cube n) i : ℝ) := by
        funext i
        unfold normalized
        rw [eq]
        change (b i + d * ((w : Cube n) i : ℝ) - b i) / d = _
        rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hd.ne']
      exact e ▸ hh
    obtain ⟨a',ha'⟩ := openChain_lift V n a ha
    let j : TopCat.of V ⟶ P.sub := TopCat.ofHom
      ⟨fun x => ⟨f.map x.val,x.property⟩,
        (f.map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have ee : (Pair.inclusion ⟨(cube n).space,V⟩) ≫ f.map = j ≫ P.inclusion := rfl
    have hz : rel ℝ P (push ℝ f a) = 0 := by
      apply rel_supported
      refine ⟨(chainMap ℝ ℝ j).f n a', ?_⟩
      unfold push
      rw [← ha']
      exact congrArg (fun g => g.f n a') (show chainMap ℝ ℝ j ≫ chainMap ℝ ℝ P.inclusion =
        chainMap ℝ ℝ (Pair.inclusion ⟨(cube n).space,V⟩) ≫ chainMap ℝ ℝ f.map by
          rw [← P202.SingularChains.chainMap_comp, ← P202.SingularChains.chainMap_comp, ee])
    unfold a push rel at hz
    simp only [map_sub] at hz
    have ht' : (chainMap ℝ ℝ f.map).f n (Finsupp.single σ 1) = Finsupp.single τ 1 :=
      P202.SingularChains.chainMap_single ℝ ℝ f.map n σ 1
    rw [ht'] at hz
    exact sub_eq_zero.mp hz
  · have hi : Set.InjOn F (simplexSet n) := by
      intro x _ y _ he'
      exact hL (smul_right_injective _ hd.ne' (add_left_cancel he'))
    have hp (x) (_ : x ∈ simplexSet n) : 0 ≤ (fderiv ℝ F x).toLinearMap.det := by
      have hdf : HasFDerivAt F (d • L) x :=
        (L.hasFDerivAt.const_smul d).const_add b
      rw [hdf.fderiv]
      change 0 ≤ LinearMap.det (d • L.toLinearMap)
      rw [LinearMap.det_smul]
      exact mul_nonneg (pow_nonneg hd.le _) hdet.le
    have hw' (y : M) (hy : y ∈ ModelData.sectionSupport ω.val) :
        (c y).val ∈ F '' simplexSet n := by
      obtain ⟨x,hx,hxx⟩ := himage (hv y hy)
      refine ⟨x,hx,?_⟩
      unfold F
      rw [hxx]
      funext i
      change b i + d * (((c y).val i - b i) / d) = _
      rw [mul_div_cancel₀ _ hd.ne',add_sub_cancel]
    have hpos := positiveSimplex S c hc ω (p104Simplex S ⟨τ,hτ⟩)
      (fun _ => ht _) F (hF.differentiable (by simp)) hi hp heq hw'
    rw [unsignedIntegral S r s hr c hc ω hK u hu, ← hpos]
    simp [integralCochain,hτ]
end JointTopology.Bundles.BTopIntegral

/-! The strictly decreasing part of the cube intersects just the simplex
obtained by appending the last edge after all earlier edges. The inductive
argument controls the support of the entire remainder, including possible
cancellation. -/
namespace JointTopology.Bundles.BTopIntegral
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains
open DiskSpec SmoothManifolds P202Specs.SmoothSingularComparison
open Opposite
open scoped Simplicial
open P202Specs.ShuffleModel P202.ShuffleTriangulation

variable {p q : ℕ}

lemma perm_unique (s t : LatticePath p q) (h : s.permutation = t.permutation) : s = t := by
  apply P202.DeRhamRing.latticePath_eq_of_vertex_eq
  intro k
  have he := P202.ShuffleModel.parametrization_vertex s k
  have he' := P202.ShuffleModel.parametrization_vertex t k
  have eq : parametrization s (.single k) = parametrization t (.single k) := by
    apply productCoordinates_injective
    funext i
    obtain ⟨j,rfl⟩ := s.permutation.surjective i
    refine (coordinates_tail s _ j).trans ?_
    rw [h]
    exact (coordinates_tail t _ j).symm
  rw [he,he'] at eq
  exact congrArg (fun a : StdSimplex p × StdSimplex q => (weights a.1,weights a.2)) eq

lemma orderedPath (p q : ℕ) : ∃ s : LatticePath p q, s.permutation = 1 := by
  let e : Equiv.Perm (Fin (p+q)) := 1
  let s := pathOfPermutation (p := p) (q := q) e
  have hh : Monotone (fun a : Fin p => e.symm (a.castAdd q)) := fun _ _ h => h
  have hv : Monotone (fun a : Fin q => e.symm (a.natAdd p)) :=
    fun _ _ h => Nat.add_le_add_left h _
  refine ⟨s, ?_⟩
  ext i
  have aux (k : Fin (p+q+1)) :
      (if i.val < k.val then (1 : ℝ) else 0) =
      (if (s.stepLabel i).val < k.val then 1 else 0) :=
    (step_coordinate s i k).symm.trans (pathOfPermutation_coordinates e hh hv k _)
  have h1 := aux i.succ
  have h2 := aux (s.stepLabel i).succ
  simp only [Fin.val_succ, Nat.lt_succ_self, ↓reduceIte] at h1 h2
  change (s.stepLabel i).val = i.val
  split at h1 <;> split at h2 <;> first | omega | norm_num at *

lemma sorted_path (s : LatticePath p q) (z : StdSimplex (p+q))
    (h : StrictAnti (productCoordinates p q
      (weights (parametrization s z).1,weights (parametrization s z).2))) :
    s.permutation = 1 := by
  let c := productCoordinates p q
    (weights (parametrization s z).1,weights (parametrization s z).2)
  have he : c ∘ s.permutation = simplexTail z := funext (coordinates_tail s z)
  have hu := Tuple.unique_antitone (show Antitone (c ∘ s.permutation) by
    rw [he]; exact simplexTail_antitone z) (show Antitone (c ∘ (1 : Equiv.Perm (Fin (p+q)))) from h.antitone)
  exact Equiv.ext fun i => h.injective (congrFun hu i)

abbrev CS (n : ℕ) := Simplex (cube n).space n
def coords (σ : CS p) (z : StdSimplex p) (i : Fin p) : ℝ :=
  ((simplexEquiv (cube p).space p σ z : Cube p) i : ℝ)

def bad (p : ℕ) : Submodule ℝ (Chains ℝ (cube p).space p) :=
  Finsupp.supported ℝ ℝ {σ | ∀ z, ¬ StrictAnti (coords (p := p) σ z)}

def extendSimplex (σ : CS p) (s : LatticePath p 1) : CS (p+1) :=
  (TopCat.toSSet.map (joinCube p 1).map).app (op ⦋p+1⦌) (shuffleSimplex s σ edge)

lemma extend_left (σ : CS p) (s : LatticePath p 1) (z : StdSimplex (p+1)) (i : Fin p) :
    coords (extendSimplex σ s) z (i.castAdd 1) = coords σ (parametrization s z).1 i := by
  unfold coords extendSimplex
  erw [P202.SingularChains.simplexEquiv_postcomp, ContinuousMap.comp_apply,
    P202.ShuffleModel.simplex_formula]
  change ((Fin.append _ _ (i.castAdd 1) : unitInterval) : ℝ) = _
  rw [Fin.append_left]
  rfl

lemma extend_right (σ : CS p) (s : LatticePath p 1) (z : StdSimplex (p+1)) (i : Fin 1) :
    coords (extendSimplex σ s) z (i.natAdd p) = simplexTail (parametrization s z).2 i := by
  unfold coords extendSimplex
  erw [P202.SingularChains.simplexEquiv_postcomp, ContinuousMap.comp_apply,
    P202.ShuffleModel.simplex_formula]
  change ((Fin.append _ _ (i.natAdd p) : unitInterval) : ℝ) = _
  rw [Fin.append_right]
  unfold edge
  rw [Equiv.apply_symm_apply]
  change (Convexity.StdSimplex.homeomorphI (parametrization s z).2).val = _
  rw [Convexity.StdSimplex.homeomorphI_apply_coe]
  have : i = 0 := Subsingleton.elim _ _
  subst i
  simp [simplexTail,Fin.sum_univ_two,Finset.sum_filter,weights]

lemma extend_coords (σ : CS p) (hσ : ∀ z, coords σ z = simplexTail z)
    (s : LatticePath p 1) (z : StdSimplex (p+1)) :
    coords (extendSimplex σ s) z = productCoordinates p 1
      (weights (parametrization s z).1,weights (parametrization s z).2) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · rw [extend_left,hσ]
    simp [productCoordinates,simplexTail]
  · rw [extend_right]
    simp [productCoordinates,simplexTail]

def extendChain (p : ℕ) : Chains ℝ (cube p).space p →ₗ[ℝ] Chains ℝ (cube (p+1)).space (p+1) :=
  ((chainMap ℝ ℝ (joinCube p 1).map).f (p+1)).hom.comp
    ((shuffleComponent ℝ (cube p).space (cube 1).space p 1).comp
      ((TensorProduct.mk ℝ _ _).flip (Finsupp.single edge 1)))

lemma extend_single (σ : CS p) :
    extendChain p (Finsupp.single σ 1) =
      ∑ s : LatticePath p 1, s.sign • Finsupp.single (extendSimplex σ s) 1 := by
  change ((chainMap ℝ ℝ (joinCube p 1).map).f (p+1)).hom
    (P202.ShuffleModel.shuffleComponent ℝ _ _ p 1
      (TensorProduct.tmul ℝ (Finsupp.single σ 1) (Finsupp.single edge 1))) = _
  rw [P202.ShuffleModel.component_basis, shuffleGenerator,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_zsmul, P202.SingularChains.chainMap_single]
  rfl

lemma extend_bad : bad p ≤ (bad (p+1)).comap (extendChain p) := by
  unfold bad
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨σ,hσ,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, extend_single]
  apply Submodule.sum_mem
  intro s _
  refine (bad (p+1)).toAddSubgroup.zsmul_mem ?_ s.sign
  apply Finsupp.single_mem_supported ℝ 1
  intro z hz
  apply hσ (parametrization s z).1
  intro i j hij
  rw [← extend_left σ s z, ← extend_left σ s z]
  exact hz (show i.castAdd 1 < j.castAdd 1 from hij)


lemma main_cell (n : ℕ) :
    ∃ σ : CS n, (∀ z, coords σ z = simplexTail z) ∧
      boxChain ℝ n - Finsupp.single σ 1 ∈ bad n := by
  induction n with
  | zero =>
    refine ⟨DiskSpec.vertex (X := (cube 0).space) (fun _ => 0),fun z => ?_,?_⟩
    · funext i
      exact Fin.elim0 i
    · rw [boxChain,sub_self]
      exact zero_mem _
  | succ p ih =>
    obtain ⟨σ,hσ,hb⟩ := ih
    obtain ⟨s,hs⟩ := orderedPath p 1
    refine ⟨extendSimplex σ s,fun z => ?_,?_⟩
    · rw [extend_coords σ hσ s z]
      funext i
      have h : s.stepLabel i = i := DFunLike.congr_fun hs i
      simpa only [h,simplexTail] using coordinates_tail s z i
    · have hx : extendChain p (boxChain ℝ p - Finsupp.single σ 1) ∈ bad (p+1) :=
        extend_bad hb
      rw [map_sub] at hx
      change extendChain p (boxChain ℝ p) - _ ∈ _
      rw [← sub_add_sub_cancel _ (extendChain p (Finsupp.single σ 1)) _]
      apply Submodule.add_mem _ hx
      rw [extend_single, ← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
      have hsign : s.sign = 1 := by simp [LatticePath.sign,hs]
      rw [hsign,one_smul,add_sub_cancel_right]
      apply Submodule.sum_mem
      intro t ht
      refine (bad (p+1)).toAddSubgroup.zsmul_mem ?_ t.sign
      apply Finsupp.single_mem_supported ℝ 1
      intro z hz
      rw [extend_coords σ hσ] at hz
      exact (Finset.mem_erase.mp ht).1 (perm_unique t s ((sorted_path t z hz).trans hs.symm))

def tailMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i ≤ j then 1 else 0

lemma tail_det (n : ℕ) : (tailMatrix n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [tailMatrix]
  · intro i j hij
    change j < i at hij
    simp [tailMatrix,not_le.mpr hij]

def tailMap (n : ℕ) : ModelData.Euclidean n →L[ℝ] ModelData.Euclidean n :=
  (Matrix.toLin' (tailMatrix n)).toContinuousLinearMap

lemma tail_apply (n : ℕ) (z : StdSimplex n) : tailMap n (toCorner n z).val = simplexTail z := by
  funext i
  change (Matrix.toLin' (tailMatrix n) (toCorner n z).val) i = _
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  simp only [simplexTail, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero,
    Nat.not_lt_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.lt_succ_iff, weights,
    toCorner_val, tailMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul,Fin.le_def]

def decreasing (n : ℕ) : Set (ModelData.Euclidean n) :=
  {v | StrictAnti v ∧ ∀ i, 0 < v i ∧ v i < 1}

lemma decreasing_open (n : ℕ) : IsOpen (decreasing n) := by
  have e : decreasing n =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), Set.ofPred (fun v : ModelData.Euclidean n => v j < v i)) ∩
      (⋂ i : Fin n, Set.ofPred (fun v : ModelData.Euclidean n => 0 < v i ∧ v i < 1)) := by
    ext v
    simp only [decreasing,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,StrictAnti]
  rw [e]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply j) (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun i => (isOpen_Ioo.preimage (continuous_apply i)))

lemma decreasing_nonempty (n : ℕ) : (decreasing n).Nonempty := by
  refine ⟨fun i => 1 / ((i.val : ℝ) + 2), ?_, ?_⟩
  · intro i j hij
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_left (Nat.cast_lt.mpr (show i.val < j.val from hij)) 2)
  · intro i
    exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i.val])⟩

open CornerData
theorem cube_cell (n : ℕ) : CubeCell n := by
  obtain ⟨σ,hσ,hbad⟩ := main_cell n
  refine ⟨decreasing n,σ,tailMap n,decreasing_open n,decreasing_nonempty n,
    fun _ h => h.2,?_,?_,?_,?_,?_⟩
  · exact Matrix.mulVec_injective_of_det_ne_zero (by rw [tail_det]; exact one_ne_zero)
  · change 0 < LinearMap.det (Matrix.toLin' (tailMatrix n))
    rw [LinearMap.det_toLin',tail_det]
    exact zero_lt_one
  · intro v hv
    obtain ⟨z,hz⟩ := exists_simplex_of_antitone v hv.1.antitone
      (fun i => (hv.2 i).1.le) (fun i => (hv.2 i).2.le)
    exact ⟨_,(toCorner n z).property,(tail_apply n z).trans hz⟩
  · intro x i
    have h := tail_apply n (toBarycentric n x)
    rw [toCorner_toBarycentric, ← hσ] at h
    exact congrFun h i
  · intro τ hτ z hz
    exact hbad hτ z hz.1

/-- Integration of a smooth top form is evaluation on the ordinary
fundamental class with the matching chart orientation. -/
theorem evaluation : BTopIntegralSpec.evaluation :=
  of_affine (affine_of_cell cube_cell)

end JointTopology.Bundles.BTopIntegral
