import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerBundle
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomIso
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_WhitneySum
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SplitClasses
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinObstruction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Flags
noncomputable section

open CategoryTheory Bundle Topology
open SmoothManifolds.ModelData (Euclidean)
open P202Specs.CupProduct (H hPullback)
open _root_.Specs.Geo0702.Spin.ProjectiveFormula (F₂)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open _root_.Specs.Geo0702.Spin.StiefelWhitney (MetricBundleMap)
open JointGeometry.Flags.Specs
  (cupRing cohomologyUnit whitneyValue whitneyZeroValue whitneyNatural_type whitneyLine_type
    lineAtlasOfMetric flagProjection flagInjective_type)

namespace JointGeometry.WhitneySum

open JointGeometry.WhitneySum.Specs
open scoped JointGeometry.WhitneySum.Specs

open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair zeroSection eulerClass)
open Geo0702.Cohomology.Spec (Relative pullback forgetRelative)
open JointGeometry.ThomIso.Specs (mem_punctured)
open private pullback_comp_apply restriction_forget from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerBundle

universe u v w z

theorem zero_conditional : Specs.zero_type.{u} := by
  intro X
  have h : zeroTotal X = 1 := by
    change homogeneous 0 (whitneyZeroValue X 0) = _
    rw [whitneyZeroValue, dite_eq_left rfl]
    rfl
  exact ⟨h, fun i hi => dite_eq_right (Nat.ne_of_gt hi), fun a => by simp [h]⟩

/-- The individual Stiefel–Whitney classes are the homogeneous parts of the total class. -/
theorem totalClass_component {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) (i : ℕ) : totalClass B i = whitneyValue B i := by
  classical
  change DirectSum.component F₂ ℕ (H F₂ (TopCat.of X)) i (totalClass B) = whitneyValue B i
  rw [totalClass, map_sum]
  by_cases hi : i ∈ Finset.range (m + 2)
  · rw [Finset.sum_eq_single_of_mem i hi]
    · exact DirectSum.of_eq_same i _
    · intro b _ hb
      exact DirectSum.of_eq_of_ne b i _ (Ne.symm hb)
  · rw [Finset.sum_eq_zero]
    · have hr : ¬ i ≤ m + 1 := by
        rw [Finset.mem_range] at hi
        omega
      simp [whitneyValue, show i ≠ 0 by omega, hr]
    · intro b hb
      exact DirectSum.of_eq_of_ne b i _ (fun e => hi (e ▸ hb))

/-- The graded pullback derived from the existing singular cup algebra. -/
abbrev totalPullback {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Cohomology Y →+* Cohomology X :=
  letI := (cupRing.ring X).gradedRing
  letI := (cupRing.ring Y).gradedRing
  letI := (cupRing.ring X).algebra
  letI := (cupRing.ring Y).algebra
  (cupRing.pullback f).toRingHom

theorem totalPullback_component {X Y : TopCat.{u}} (f : X ⟶ Y)
    (a : Cohomology Y) (i : ℕ) : totalPullback f a i = hPullback F₂ f i (a i) := by
  let l := DirectSum.component F₂ ℕ (H F₂ X) i
  let r := DirectSum.component F₂ ℕ (H F₂ Y) i
  suffices he :
      l.toAddMonoidHom.comp (totalPullback f).toAddMonoidHom = (hPullback F₂ f i).toAddMonoidHom.comp r.toAddMonoidHom by
    exact DFunLike.congr_fun he a
  ext j b : 2
  change (totalPullback f (homogeneous j b)) i = hPullback F₂ f i ((homogeneous j b) i)
  rw [show totalPullback f (homogeneous j b) = homogeneous j (hPullback F₂ f j b)
      from cupRing.pullback_homogeneous f j b]
  by_cases h : i = j
  · subst j
    simp only [DirectSum.of_eq_same]
  · simp only [DirectSum.of_eq_of_ne _ _ _ h, map_zero]

theorem totalPullback_injective {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : ∀ i, Function.Injective (hPullback F₂ f i)) :
    Function.Injective (totalPullback f) := by
  intro a b hab
  ext i
  apply hf i
  simpa only [totalPullback_component] using congrArg (fun c : Cohomology X => c i) hab

theorem totalClass_pullback (natural : whitneyNatural_type.{u,v,w})
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
    {I : Type v} {J : Type w} {E : X → Type u} {F : Y → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
    (A : MetricBundle m I E) (B : MetricBundle m J F) (f : C(X, Y))
    (g : MetricBundleMap A B f) :
    totalClass A = totalPullback (TopCat.ofHom f) (totalClass B) := by
  ext i
  rw [totalPullback_component, totalClass_component, totalClass_component]
  exact natural A B f g i

/-- The flag projection detects equality of total cohomology classes. -/
theorem flag_totalPullback_injective (hinj : flagInjective_type.{u,v})
    {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) : Function.Injective (totalPullback (flagProjection B)) :=
  totalPullback_injective (flagProjection B) (hinj B)

/-- Once the split formula is established, its Euler-class version follows
from rank-one normalization, for every choice of normalized Thom class. -/
theorem splitEulerFormula_of_splitFormula
    (line : whitneyLine_type.{u,w}) (split : Specs.splitFormula_type.{u,v,w}) :
    Specs.splitEulerFormula_type.{u,v,w} := by
  intro X tX m E gE mE tE L gL mL tL I J B A h t ht
  have hsplit := split B A h
  rw [hsplit]
  congr 1
  congr 1
  funext j
  rw [line (A j) (t j) (ht j)]

/-- Stabilization follows from the direct-sum formula and triviality of the
positive-degree classes of a trivial bundle. -/
theorem stabilization_of_directSum (hsum : Specs.directSum_type.{u,v,w,z})
    (htrivial : Specs.trivial_type.{u,w}) : Specs.stabilization_type.{u,v,w,z} := by
  intro X tX m n E F gE mE gF mF tE tF tD I J K B C D h hC
  rw [hsum B C D h, htrivial C hC, mul_one]

/-- Scalar multiplication of a continuous section along a base map is
continuous in the given total-space topology. -/
private theorem continuous_scaled_section {X : Type u} [TopologicalSpace X]
    {Y : Type*} [TopologicalSpace Y] {d : ℕ} {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean d) E)]
    (charts : I → Trivialization (Euclidean d) (TotalSpace.proj (F := Euclidean d) (E := E)))
    (covers : ∀ x, ∃ i, x ∈ (charts i).baseSet) (linear : ∀ i, (charts i).IsLinear ℝ)
    (f : Y → X) (hf : Continuous f) (s : ∀ y, E (f y))
    (hs : Continuous (fun y => (⟨f y, s y⟩ : TotalSpace (Euclidean d) E)))
    (a : Y → ℝ) (ha : Continuous a) :
    Continuous (fun y => (⟨f y, a y • s y⟩ : TotalSpace (Euclidean d) E)) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, hi⟩ := covers (f p)
  let e := charts i
  let := linear i
  let W : Set Y := f ⁻¹' e.baseSet
  have hw : W ∈ 𝓝 p := (e.open_baseSet.preimage hf).mem_nhds hi
  apply ContinuousWithinAt.continuousAt _ hw
  have hc : ContinuousOn (fun q => e ⟨f q, s q⟩) W :=
    e.continuousOn.comp hs.continuousOn (fun q hq => e.mem_source.mpr hq)
  have hk : ContinuousOn (fun q => (f q, a q • (e ⟨f q, s q⟩).2)) W :=
    hf.continuousOn.prodMk (ha.continuousOn.smul hc.snd)
  apply ContinuousOn.continuousWithinAt _ (show p ∈ W from hi)
  refine (e.continuousOn_symm.comp hk (fun q hq => ⟨hq, Set.mem_univ _⟩)).congr ?_
  intro q hq
  change (⟨f q, a q • s q⟩ : TotalSpace (Euclidean d) E) =
    ⟨f q, e.symm (f q) (a q • (e ⟨f q, s q⟩).2)⟩
  rw [← e.linearEquivAt_symm_apply (R := ℝ) (f q) hq, map_smul,
    e.linearEquivAt_symm_apply (R := ℝ), e.symm_apply_apply_mk hq]

/-- A nowhere-vanishing section forces the mod-two Euler class to vanish.
The homotopy is scalar multiplication of the section in each fiber. -/
theorem eulerClass_eq_zero_of_section {X : Type u} [TopologicalSpace X]
    {d : ℕ} {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean d) E)] (B : RealBundleAtlas d I E)
    (s : ∀ x, E x) (hs : Continuous (fun x => (⟨x, s x⟩ : (bundlePair B).space)))
    (hn : ∀ x, s x ≠ 0) (t : Relative F₂ (bundlePair B) d) :
    eulerClass F₂ B t = 0 := by
  let H : C(unitInterval × X, (bundlePair B).space) :=
    ⟨fun p => ⟨p.2, p.1.val • s p.2⟩,
      continuous_scaled_section B.trivialization B.covers B.linear Prod.snd continuous_snd
        (fun p : unitInterval × X => s p.2) (hs.comp continuous_snd) (fun p => p.1.val)
        (continuous_subtype_val.comp continuous_fst)⟩
  let S : TopCat.of X ⟶ (bundlePair B).sub := TopCat.ofHom
    ⟨fun x => ⟨H (1, x), (mem_punctured B _).2 (by
      change (1 : ℝ) • s x ≠ 0
      simpa only [one_smul] using hn x)⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let hom : TopCat.Homotopy (zeroSection B) (S ≫ (bundlePair B).inclusion) :=
    { toContinuousMap := H
      map_zero_left := fun x => by
        change (⟨x, (0 : ℝ) • s x⟩ : TotalSpace (Euclidean d) E) = ⟨x, 0⟩
        rw [zero_smul]
      map_one_left := fun _ => rfl }
  have he := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1 hom (d : ℤ)
  have ht := congrArg (fun f => f (forgetRelative F₂ (bundlePair B) (d : ℤ) t)) he
  change pullback F₂ (zeroSection B) (d : ℤ) _ =
    pullback F₂ (S ≫ (bundlePair B).inclusion) (d : ℤ) _ at ht
  rw [eulerClass, ht, pullback_comp_apply, restriction_forget, map_zero]

/-- In rank one the only positive-degree term is the first class. -/
theorem totalClass_line {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)] (B : MetricBundle 0 I E) :
    totalClass B = 1 + homogeneous 1 (whitneyValue B 1) := by
  rw [totalClass, Finset.sum_range_succ, Finset.sum_range_one]
  rfl

/-- A global chart in positive rank gives a nowhere-vanishing section. -/
private theorem euler_of_global_chart {X : Type u} [TopologicalSpace X] {I : Type v}
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {r : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (r + 1)) E)] (B : RealBundleAtlas (r + 1) I E)
    (hB : IsTrivial (E := E) r) (t : Relative F₂ (bundlePair B) (r + 1 : ℕ)) :
    eulerClass F₂ B t = 0 := by
  obtain ⟨e, he, hU⟩ := hB
  let := he
  obtain ⟨a, ha⟩ := exists_ne (0 : Euclidean (r + 1))
  have hmem (x : X) : x ∈ e.baseSet := hU.symm ▸ Set.mem_univ x
  have hs : Continuous (fun x : X => (⟨x, e.symm x a⟩ : TotalSpace (Euclidean (r + 1)) E)) := by
    apply continuousOn_univ.mp
    exact e.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ => ⟨hmem x, Set.mem_univ a⟩)
  apply eulerClass_eq_zero_of_section B (fun x => e.symm x a) hs _ t
  intro x hx
  apply ha
  apply (e.linearEquivAt ℝ x (hmem x)).symm.injective
  rw [map_zero, e.linearEquivAt_symm_apply]
  exact hx

/-- A trivialized real line contributes the cohomology unit. -/
theorem trivialLine (line : whitneyLine_type.{u,v})
    {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)] (B : MetricBundle 0 I E)
    (hB : IsTrivial (E := E) 0) : totalClass B = 1 := by
  obtain ⟨t, ht, _⟩ := JointGeometry.ThomIso.thomClass_existsUnique (lineAtlasOfMetric B)
  rw [totalClass_line, line B t ht, euler_of_global_chart (lineAtlasOfMetric B) hB t,
    map_zero, add_zero]

section MetricIndependence

open scoped Bundle
open private continuous_base from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization
open private continuous_sameFibrePairing from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre
open Geo0702.Spin.StiefelWhitney (pullbackMetricBundle)

@[instance_reducible] private def pullbackGroup {Y : Type u} {Z : Type u} {E : Y → Type u}
    [∀ y, AddCommGroup (E y)] (f : Z → Y) (x : Z) : AddCommGroup ((f *ᵖ E) x) :=
  inferInstanceAs (AddCommGroup (E (f x)))

@[instance_reducible] private def pullbackModule {Y : Type u} {Z : Type u} {E : Y → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] (f : Z → Y) (x : Z) :
    @Module ℝ ((f *ᵖ E) x) _ (pullbackGroup (E := E) f x).toAddCommMonoid :=
  inferInstanceAs (Module ℝ (E (f x)))

variable {X : Type u} [TopologicalSpace X] {I : Type v} {J : Type w} {E : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

/-- For metric bundles on the same topological vector bundle, interpolate the
positive-definite forms on the product with the interval. -/
theorem totalClass_metric_independent (natural₀ : whitneyNatural_type.{u,v,v})
    (natural₁ : whitneyNatural_type.{u,w,v})
    (B : MetricBundle m I E) (C : MetricBundle m J E) :
    totalClass B = totalClass C := by
  let p : C(unitInterval × X, X) := ⟨Prod.snd, continuous_snd⟩
  let := pullbackGroup (E := E) (p : unitInterval × X → X)
  let := pullbackModule (E := E) (p : unitInterval × X → X)
  let P := pullbackMetricBundle B p
  let Q := pullbackMetricBundle C p
  let D : MetricBundle m I ((p : unitInterval × X → X) *ᵖ E) :=
    { P with
      metric := fun x => (1 - x.1.val) • P.metric x + x.1.val • Q.metric x
      symmetric := by
        intro x a b
        change (1 - x.1.val) * P.metric x a b + x.1.val * Q.metric x a b =
          (1 - x.1.val) * P.metric x b a + x.1.val * Q.metric x b a
        rw [P.symmetric x a b, Q.symmetric x a b]
      positive := by
        intro x a ha
        change 0 < (1 - x.1.val) * P.metric x a a + x.1.val * Q.metric x a a
        have hb := P.positive x a ha
        have hc := Q.positive x a ha
        by_cases hx : x.1.val < 1
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hx) hb)
            (mul_nonneg x.1.property.1 hc.le)
        · have hx' : x.1.val = 1 := le_antisymm x.1.property.2 (not_lt.mp hx)
          simpa only [hx', sub_self, zero_mul, one_mul, zero_add] using hc
      continuousMetric := by
        intro i
        let g (q : (P.chart i).baseSet × Euclidean (m + 1) × Euclidean (m + 1)) :=
          (⟨q.1.val, (P.chart i).symm q.1.val q.2.2⟩ :
            TotalSpace (Euclidean (m + 1)) ((p : unitInterval × X → X) *ᵖ E))
        let b (q : (P.chart i).baseSet × Euclidean (m + 1) × Euclidean (m + 1)) :=
          (P.chart i).symm q.1.val q.2.1
        have hg : Continuous g :=
          (P.chart i).continuousOn_symm.comp_continuous
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd)
            (fun q => ⟨q.1.property, Set.mem_univ _⟩)
        have hb : Continuous (fun q => (⟨(g q).proj, b q⟩ :
            TotalSpace (Euclidean (m + 1)) ((p : unitInterval × X → X) *ᵖ E))) :=
          (P.chart i).continuousOn_symm.comp_continuous
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.fst)
            (fun q => ⟨q.1.property, Set.mem_univ _⟩)
        have hq := continuous_sameFibrePairing Q g b hg hb
        have ht : Continuous (fun q : (P.chart i).baseSet × Euclidean (m + 1) × Euclidean (m + 1) =>
            q.1.val.1.val) := continuous_subtype_val.comp
              (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
        exact ((continuous_const.sub ht).mul (P.continuousMetric i)).add (ht.mul hq) }
  let atEnd (a : unitInterval) : C(X, unitInterval × X) :=
    ⟨fun x => (a, x), continuous_const.prodMk continuous_id⟩
  have hcontinuous (a : unitInterval) :
      Continuous (fun z : TotalSpace (Euclidean (m + 1)) E =>
        (⟨atEnd a z.proj, z.snd⟩ :
          TotalSpace (Euclidean (m + 1)) ((p : unitInterval × X → X) *ᵖ E))) := by
    apply (inducing_pullbackTotalSpaceEmbedding (Euclidean (m + 1)) E
      (p : unitInterval × X → X)).continuous_iff.mpr
    exact ((atEnd a).continuous.comp (continuous_base B)).prodMk continuous_id
  let g₀ : MetricBundleMap B D (atEnd 0) :=
    { fiber := fun _ => LinearEquiv.refl ℝ _
      isometry := by
        intro x a b
        change (1 - 0) * B.metric x a b + 0 * C.metric x a b = B.metric x a b
        ring
      continuous := hcontinuous 0 }
  let g₁ : MetricBundleMap C D (atEnd 1) :=
    { fiber := fun _ => LinearEquiv.refl ℝ _
      isometry := by
        intro x a b
        change (1 - 1) * B.metric x a b + 1 * C.metric x a b = C.metric x a b
        ring
      continuous := hcontinuous 1 }
  rw [totalClass_pullback natural₀ B D (atEnd 0) g₀,
    totalClass_pullback natural₁ C D (atEnd 1) g₁]
  let h : TopCat.Homotopy (TopCat.ofHom (atEnd 0)) (TopCat.ofHom (atEnd 1)) :=
    { toContinuousMap := ContinuousMap.id _
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  ext i
  rw [totalPullback_component, totalPullback_component]
  exact congrArg (fun g => g (totalClass D i))
    ((P202.CohomologyPairs.homotopy_invariant F₂ F₂).1 h (i : ℤ))

end MetricIndependence

section ElementarySymmetric

variable {X : TopCat.{u}}

local instance (X : TopCat.{u}) : CommRing (Cohomology X) :=
  { cupCohomologyRing X with
    mul_comm := P202.Cohomology.RealProjectiveRing.modTwoCommutative X (cupRing.ring X) }

/-- The product of degree-one classes has degree equal to the number of factors. -/
theorem homogeneous_product {ι : Type*} (s : Finset ι) (a : ι → H F₂ X 1) :
    ∃ b : H F₂ X s.card, (∏ j ∈ s, homogeneous 1 (a j)) = homogeneous s.card b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨cohomologyUnit X, by simp only [Finset.prod_empty, Finset.card_empty]; rfl⟩
  | @insert j s hj ih =>
    obtain ⟨b, hb⟩ := ih
    have he : 1 + s.card = (insert j s).card := by
      rw [Finset.card_insert_of_notMem hj, Nat.add_comm]
    refine ⟨he ▸ (cupRing.ring X).product 1 s.card (a j) b, ?_⟩
    rw [Finset.prod_insert hj, hb]
    let := (cupRing.ring X).gradedRing
    rw [DirectSum.of_mul_of, (cupRing.ring X).product_eq]
    apply DirectSum.of_eq_of_gradedMonoid_eq
    exact Sigma.ext he (eqRec_heq he _).symm

/-- The degree-\(i\) term is the sum over the \(i\)-element subsets of the
line indices, so the total product gives the elementary symmetric classes. -/
theorem elementarySymmetric_component {r : ℕ} (a : Fin r → H F₂ X 1) (i : ℕ) :
    ((List.ofFn fun j => 1 + homogeneous 1 (a j)).prod : Cohomology X) i =
      ∑ s ∈ (Finset.univ : Finset (Fin r)).powersetCard i,
        ((∏ j ∈ s, homogeneous 1 (a j)) : Cohomology X) i := by
  classical
  let component := DirectSum.component F₂ ℕ (H F₂ X) i
  change component _ = ∑ s ∈ _, component _
  rw [List.prod_ofFn]
  simp_rw [add_comm (1 : Cohomology X), Finset.prod_add, Finset.prod_const_one,
    mul_one, map_sum, Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.card = i
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    obtain ⟨b, hb⟩ := homogeneous_product s a
    rw [hb]
    exact DirectSum.of_eq_of_ne s.card i b (Ne.symm h)

/-- The homogeneous inclusion of a component is the sum of the corresponding
squarefree products before projection to that component. -/
theorem homogeneous_elementarySymmetric {r : ℕ} (a : Fin r → H F₂ X 1) (i : ℕ) :
    homogeneous i (((List.ofFn fun j => 1 + homogeneous 1 (a j)).prod : Cohomology X) i) =
      ∑ s ∈ (Finset.univ : Finset (Fin r)).powersetCard i, ∏ j ∈ s, homogeneous 1 (a j) := by
  rw [elementarySymmetric_component, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨b, hb⟩ := homogeneous_product s a
  have hc := (Finset.mem_powersetCard.mp hs).2
  rw [hb]
  generalize s.card = k at b hc
  subst k
  rw [DirectSum.of_eq_same]

/-- Expand the evaluated polynomial with roots given by the line classes.
Its coefficients are read in the cohomological degrees of the total class. -/
theorem product_linear_expansion {Y : TopCat.{u}} {r : ℕ} (f : X ⟶ Y)
    (x : Cohomology X) (a : Fin r → H F₂ Y 1) :
    (List.ofFn fun j => x + totalPullback f (homogeneous 1 (a j))).prod =
      ∑ i ∈ Finset.range (r + 1),
        totalPullback f (homogeneous i
          (((List.ofFn fun j => 1 + homogeneous 1 (a j)).prod : Cohomology Y) i)) *
          x ^ (r - i) := by
  classical
  rw [List.prod_ofFn]
  simp_rw [add_comm x, Finset.prod_add, Finset.prod_const, Finset.sum_powerset,
    Finset.card_univ, Fintype.card_fin, homogeneous_elementarySymmetric, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_prod, Finset.card_sdiff_of_subset (Finset.subset_univ s),
    (Finset.mem_powersetCard.mp hs).2, Finset.card_univ, Fintype.card_fin]

open Geo0702.Cohomology.Spec (Absolute)
open _root_.Specs.Geo0702.Spin.ProjectiveFormula (Coefficient formula term)
open P202Specs.RealProjectiveRing (cupPower)

private def coefficientAt {Y : TopCat.{u}} (r j : ℕ) (h : j ≤ r)
    (b : H F₂ Y (r - j)) : Coefficient Y r j :=
  cast (congrArg (fun d : ℤ => (Absolute F₂ Y d : Type u))
    (show ((r - j : ℕ) : ℤ) = (r : ℤ) - j by omega)) b

private theorem homogeneous_term {Y : TopCat.{u}} (f : X ⟶ Y)
    (x : H F₂ X 1) (r j : ℕ) (hj : j ≤ r) (b : H F₂ Y (r - j)) :
    homogeneous r (term f cupRing x r j (coefficientAt r j hj b)) =
      totalPullback f (homogeneous (r - j) b) * homogeneous 1 x ^ j := by
  have hp : totalPullback f (homogeneous (r - j) b) =
      homogeneous (r - j) (hPullback F₂ f (r - j) b) :=
    cupRing.pullback_homogeneous f (r - j) b
  rw [hp, P202.Cohomology.RealProjectiveRing.cupPower_homogeneous X (cupRing.ring X) x j]
  let := (cupRing.ring X).gradedRing
  rw [DirectSum.of_mul_of, (cupRing.ring X).product_eq]
  delta term
  rw [dite_eq_left hj]
  dsimp only
  rw [coefficientAt, cast_cast, cast_eq]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  exact Sigma.ext (Nat.sub_add_cancel hj).symm (cast_heq _ _)

private abbrev lineProduct {Y : TopCat.{u}} {r : ℕ} (a : Fin r → H F₂ Y 1) : Cohomology Y :=
  (List.ofFn fun j => 1 + homogeneous 1 (a j)).prod

private def elementaryCoefficients {Y : TopCat.{u}} {r : ℕ} (a : Fin r → H F₂ Y 1)
    (j : Fin r) : Coefficient Y r j :=
  coefficientAt r j (Nat.le_of_lt j.isLt) (lineProduct a (r - j))

private theorem elementaryRelation_eval {Y : TopCat.{u}} (f : X ⟶ Y)
    (x : H F₂ X 1) {r : ℕ} (a : Fin r → H F₂ Y 1) :
    homogeneous r (cupPower (cupRing.ring X) x r +
      formula f cupRing x r r (elementaryCoefficients a)) =
      (List.ofFn fun j => homogeneous 1 x + totalPullback f (homogeneous 1 (a j))).prod := by
  let x' := homogeneous 1 x
  let termAt (i : ℕ) := totalPullback f (homogeneous i (lineProduct a i)) * x' ^ (r - i)
  have h0 : lineProduct a 0 = cohomologyUnit Y := by
    rw [elementarySymmetric_component, Finset.powersetCard_zero, Finset.sum_singleton,
      Finset.prod_empty]
    change (homogeneous 0 (cohomologyUnit Y)) 0 = _
    exact DirectSum.of_eq_same 0 _
  have hsum :
      (∑ i ∈ Finset.range (r + 1), termAt i) =
        (∑ j ∈ Finset.range r, termAt (r - j)) + x' ^ r := by
    rw [← Finset.sum_range_reflect termAt (r + 1), Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, termAt, h0,
      show homogeneous 0 (cohomologyUnit Y) = 1 from rfl, map_one, one_mul, Nat.sub_zero]
  delta formula
  rw [map_add, ← P202.Cohomology.RealProjectiveRing.cupPower_homogeneous X (cupRing.ring X) x r,
    map_sum, product_linear_expansion]
  change x' ^ r + _ = ∑ i ∈ Finset.range (r + 1), termAt i
  rw [hsum, add_comm (x' ^ r)]
  congr 1
  simp_rw [elementaryCoefficients, homogeneous_term]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
    totalPullback f (homogeneous (r - j) (lineProduct a (r - j))) * homogeneous 1 x ^ j)]
  apply Finset.sum_congr rfl
  intro n hn
  dsimp only [termAt, x']
  rw [Nat.sub_sub_self (Nat.le_of_lt (Finset.mem_range.mp hn))]

open JointGeometry.Flags.Specs (eulerRelation_type coefficients)
open JointGeometry.EulerBundle.Specs (lineAtlas lineEuler)
open JointGeometry.ThomIso.Specs (Normalized)
open _root_.Specs.Geo0702.Spin.ProjectiveFormula (projection formula)
open _root_.Specs.Geo0702.Spin.Lines (dual liftTransitions)
open _root_.Specs.Geo0702.Spin.OrientationClass (w1)
open private product_vanishes nonzeroOpen nonzeroPatch_open nonzeroOpen_cover
  factor_restricts_zero from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SplitClasses
open _root_.Specs.Geo0702.Spin.StiefelWhitney (w)

/-- The geometric vanishing product on the projective bundle supplies the
unique monic relation, whose degree parts give the split formula. -/
theorem split_of_vanishing_product (hrel : eulerRelation_type.{u,v})
    {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) {J : Type (max u v)} (T : B.TautologicalPresentation J)
    (t : Relative F₂ (bundlePair (lineAtlas (dual T.transitions))) 1)
    (ht : Normalized (lineAtlas (dual T.transitions)) t)
    (a : Fin (m + 1) → H F₂ (TopCat.of X) 1)
    (hvan : (List.ofFn fun j =>
      homogeneous 1 (lineEuler (dual T.transitions) t) +
        totalPullback (projection B) (homogeneous 1 (a j))).prod = 0) :
    totalClass B = lineProduct a := by
  let x := lineEuler (dual T.transitions) t
  let c := elementaryCoefficients a
  have hc : c = _root_.Specs.Geo0702.Spin.StiefelWhitney.coefficients B := by
    apply (hrel B T t ht c).mp
    apply DirectSum.of_injective (m + 1)
    change homogeneous (m + 1) (cupPower (cupRing.ring (TopCat.of B.Space)) x (m + 1) +
      formula (projection B) cupRing x (m + 1) (m + 1) c) = _
    rw [elementaryRelation_eval (projection B) x a, hvan, map_zero]
  ext i
  rw [totalClass_component]
  by_cases h0 : i = 0
  · subst i
    simp only [whitneyValue]
    rw [elementarySymmetric_component, Finset.powersetCard_zero, Finset.sum_singleton,
      Finset.prod_empty]
    change _ = (homogeneous 0 (cohomologyUnit (TopCat.of X))) 0
    exact (DirectSum.of_eq_same 0 _).symm
  · by_cases hi : i ≤ m + 1
    · simp only [whitneyValue, dite_eq_right h0, dite_eq_left hi, w]
      rw [← hc]
      dsimp only [c, elementaryCoefficients, coefficientAt]
      rw [cast_cast]
      have hindex (p q : ℕ) (h : p = q) : HEq (lineProduct a p) (lineProduct a q) := by
        cases h
        rfl
      exact eq_of_heq ((cast_heq _ _).trans (hindex _ _ (Nat.sub_sub_self hi)))
    · simp only [whitneyValue, dite_eq_right h0, dite_eq_right hi]
      rw [elementarySymmetric_component, Finset.powersetCard_eq_empty.mpr (by simpa using hi),
        Finset.sum_empty]

/-- In an orthogonal unit-frame presentation the factors of the projective
relation vanish on the opens where the corresponding projections are nonzero. -/
theorem split_orthogonal (hrel : eulerRelation_type.{u,v})
    {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) {J : Type w}
    (S : _root_.Specs.Geo0702.Spin.SplitClasses.LineSplitting B J) :
    totalClass B = (List.ofFn fun j =>
      1 + homogeneous 1 (lineEuler (S.line j)
        (JointGeometry.ThomIso.thomClass_existsUnique (lineAtlas (S.line j))).exists.choose)).prod := by
  classical
  obtain ⟨η, T⟩ := Geo0702.Spin.Projectivization.tautologicalPresentation B
  obtain ⟨D, hD⟩ := Geo0702.Spin.Lines.realizeFrames (liftTransitions (dual T.transitions))
  let frames (j : Fin (m + 1)) := Geo0702.Spin.Lines.realizeFrames (liftTransitions (S.line j))
  let A (j : Fin (m + 1)) := (frames j).val
  have hA (j : Fin (m + 1)) := (frames j).property
  obtain ⟨t, ht, _⟩ := JointGeometry.ThomIso.thomClass_existsUnique (lineAtlas (dual T.transitions))
  let a (j : Fin (m + 1)) := lineEuler (S.line j)
    (JointGeometry.ThomIso.thomClass_existsUnique (lineAtlas (S.line j))).exists.choose
  change totalClass B = lineProduct a
  apply split_of_vanishing_product hrel B T t ht a
  have hx := JointGeometry.EulerBundle.transitionLineEuler (dual T.transitions) D hD t ht
  have ha (j : Fin (m + 1)) : a j = w1 (A j) :=
    JointGeometry.EulerBundle.transitionLineEuler (S.line j) (A j) (hA j) _
      (JointGeometry.ThomIso.thomClass_existsUnique (lineAtlas (S.line j))).exists.choose_spec
  have hprod := product_vanishes (cupRing.ring (TopCat.of B.Space)) (nonzeroOpen S T)
    (fun j => isOpen_iUnion fun i => isOpen_iUnion fun k => nonzeroPatch_open S T j i k)
    (nonzeroOpen_cover S T) (fun j => w1 D + hPullback F₂ (projection B) 1 (w1 (A j)))
    (fun j => factor_restricts_zero S T D hD j (A j) (hA j))
  let : CommRing (Cohomology (TopCat.of B.Space)) :=
    { cupCohomologyRing (TopCat.of B.Space) with
      mul_comm := P202.Cohomology.RealProjectiveRing.modTwoCommutative _ (cupRing.ring _) }
  rw [List.prod_ofFn]
  simp_rw [hx, ha, show (∀ j, totalPullback (projection B) (homogeneous 1 (w1 (A j))) =
      homogeneous 1 (hPullback F₂ (projection B) 1 (w1 (A j)))) from
        fun j => cupRing.pullback_homogeneous (projection B) 1 (w1 (A j)), ← map_add]
  exact hprod

end ElementarySymmetric

section TrivialClasses
open JointGeometry.Flags.Specs (eulerRelation_type)
open JointGeometry.EulerBundle.Specs (lineAtlas lineEuler)

open _root_.Specs.Geo0702.Spin.Projectivization (standardMetric)
open _root_.Specs.Geo0702.Spin.SplitClasses (LineSplitting)
open _root_.Specs.Geo0702.Spin.Lines (RealMetricLine)
open JointGeometry.EulerBundle.Specs (lineChart LineFiber LineTotal)

private theorem standardMetric_eq_sum {m : ℕ} (a b : Euclidean (m + 1)) :
    standardMetric m a b = ∑ i, a i * b i := by
  change inner ℝ (WithLp.toLp 2 a) (WithLp.toLp 2 b) = _
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private def trivialLineTransitions (X : Type u) [TopologicalSpace X] : RealMetricLine X PUnit.{u + 1} where
  baseSet _ := Set.univ
  isOpen_baseSet _ := isOpen_univ
  covers x := ⟨PUnit.unit, Set.mem_univ x⟩
  g _ _ _ := 1
  continuousOn_g _ _ := continuousOn_const
  self _ _ _ := rfl
  comp _ _ _ _ _ _ _ := one_mul _

private theorem trivialLineTransition_euler {X : Type u} [TopologicalSpace X]
    (t : Relative F₂ (bundlePair (lineAtlas (trivialLineTransitions X))) 1) :
    lineEuler (trivialLineTransitions X) t = 0 := by
  let T := trivialLineTransitions X
  let : TopologicalSpace (TotalSpace (Euclidean (0 + 1)) (LineFiber T)) :=
    inferInstanceAs (TopologicalSpace (LineTotal T))
  exact euler_of_global_chart (r := 0) (lineAtlas T)
    ⟨lineChart T PUnit.unit, (lineAtlas T).linear PUnit.unit, rfl⟩ t

theorem trivial_conditional (hrel : eulerRelation_type.{u,v})
    (natural : whitneyNatural_type.{u,v,v}) : Specs.trivial_type.{u,v} := by
  classical
  intro X tX I E gE mE m tE B hB
  obtain ⟨e, he, hbase⟩ := hB
  let := he
  have hx (x : X) : x ∈ e.baseSet := hbase.symm ▸ Set.mem_univ x
  let coord (x : X) := e.linearEquivAt ℝ x (hx x)
  let metricBundle : MetricBundle m PUnit.{v + 1} E :=
    { chart := fun _ => e
      covers := fun x => ⟨PUnit.unit, hx x⟩
      linear := fun _ => he
      metric := fun x => (standardMetric m).compl₁₂ (coord x).toLinearMap (coord x).toLinearMap
      symmetric := by
        intro x a b
        change standardMetric m (coord x a) (coord x b) =
          standardMetric m (coord x b) (coord x a)
        simp only [standardMetric_eq_sum, mul_comm (coord x a _)]
      positive := by
        intro x a ha
        change 0 < standardMetric m (coord x a) (coord x a)
        rw [standardMetric_eq_sum]
        have hn : coord x a ≠ 0 := by
          intro h
          apply ha ( (coord x).injective (h.trans (map_zero _).symm) )
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
        exact lt_of_lt_of_le (mul_self_pos.mpr hi)
          (Finset.single_le_sum (f := fun j => coord x a j * coord x a j)
            (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
      continuousMetric := by
        intro _
        have hc (x : e.baseSet) (a : Euclidean (m + 1)) :
            coord x.val (e.symm x.val a) = a := by
          rw [← e.linearEquivAt_symm_apply (R := ℝ) x.val (hx x.val)]
          exact (coord x.val).apply_symm_apply a
        change Continuous (fun p : e.baseSet × Euclidean (m + 1) × Euclidean (m + 1) =>
          standardMetric m (coord p.1.val (e.symm p.1.val p.2.1))
            (coord p.1.val (e.symm p.1.val p.2.2)))
        simp only [hc, standardMetric_eq_sum]
        exact continuous_finsetSum _ (fun i _ =>
          ((continuous_apply i).comp continuous_snd.fst).mul
            ((continuous_apply i).comp continuous_snd.snd)) }
  let unitFrame (i : Fin (m + 1)) (x : X) := (coord x).symm (Pi.single i (1 : ℝ))
  let S : LineSplitting metricBundle PUnit.{u + 1} :=
    { line := fun _ => trivialLineTransitions X
      frame := fun i _ x => unitFrame i x.val
      unit := by
        intro i j x
        change standardMetric m (coord x.val (unitFrame i x.val)) (coord x.val (unitFrame i x.val)) = 1
        simp [unitFrame, standardMetric_eq_sum, Pi.single_apply]
      continuous_frame := by
        intro i j
        change Continuous (fun x : Set.univ => (⟨x.val, unitFrame i x.val⟩ :
          TotalSpace (Euclidean (m + 1)) E))
        simp only [unitFrame, coord, e.linearEquivAt_symm_apply]
        exact e.continuousOn_symm.comp_continuous
          (continuous_subtype_val.prodMk continuous_const)
          (fun x => ⟨hx x.val, Set.mem_univ _⟩)
      change_frame := by intros; exact (one_smul ℝ _).symm
      orthogonal := by
        intro a b hab i j x hx hy
        change standardMetric m (coord x (unitFrame a x)) (coord x (unitFrame b x)) = 0
        simp [unitFrame, standardMetric_eq_sum, Pi.single_apply, Ne.symm hab]
      spans := by
        intro x i hi
        change Submodule.span ℝ (Set.range (fun a => unitFrame a x)) = ⊤
        simpa only [unitFrame, Module.Basis.coe_map, Function.comp_def, Pi.basisFun_apply] using
          ((Pi.basisFun ℝ (Fin (m + 1))).map (coord x).symm).span_eq }
  rw [totalClass_metric_independent natural natural B metricBundle,
    split_orthogonal hrel metricBundle S]
  change (List.ofFn fun _ : Fin (m + 1) => 1 + homogeneous 1 (lineEuler
    (trivialLineTransitions X) _)).prod = 1
  simp [trivialLineTransition_euler]

end TrivialClasses

section FlagFrames

open private continuous_sameFibrePairing from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre

open scoped Bundle
open JointGeometry.Flags.Specs (FlagSpace flagLine flagSplitting_type)
open Geo0702.Spin.StiefelWhitney (pullbackMetricBundle)
open _root_.Specs.Geo0702.Spin.SplitClasses (LineSplitting)
open P202Specs.SmallChainHomology (OpenCover)
open private lineSplittingOfUnitFrames from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinObstruction

variable {X : Type u} [TopologicalSpace X] {I : Type v} {E : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

/-- The flag splitting gives unit-transition presentations on the canonical
pullback of the given bundle. All lines use the same cover. -/
def flagLineSplitting (hsplit : flagSplitting_type.{u,v}) (B : MetricBundle m I E) :
    let f := (flagProjection B).hom
    letI := pullbackGroup (E := E) (f : FlagSpace B → X)
    letI := pullbackModule (E := E) (f : FlagSpace B → X)
    LineSplitting (pullbackMetricBundle B f) (FlagSpace B) := by
  classical
  let f := (flagProjection B).hom
  letI := pullbackGroup (E := E) (f : FlagSpace B → X)
  letI := pullbackModule (E := E) (f : FlagSpace B → X)
  let P := pullbackMetricBundle B f
  let L (j : Fin (m + 1)) (q : FlagSpace B) :
      Submodule ℝ (((f : FlagSpace B → X) *ᵖ E) q) := flagLine B j q
  obtain ⟨hloc, hfiber⟩ := hsplit B
  choose V hV hmem s hne hs using hloc
  let U : OpenCover (TopCat.of (FlagSpace B)) (FlagSpace B) :=
    { sets := fun p => ⋂ j, V j p
      isOpen := fun p => isOpen_iInter_of_finite (fun j => hV j p)
      covers := fun p => ⟨p, Set.mem_iInter.mpr (fun j => hmem j p)⟩ }
  let res (j : Fin (m + 1)) (p : FlagSpace B) (q : U.sets p) : V j p :=
    ⟨q.val, Set.mem_iInter.mp q.property j⟩
  let raw (j : Fin (m + 1)) (p : FlagSpace B) (q : U.sets p) : L j q.val :=
    s j p (res j p q)
  have hraw (j : Fin (m + 1)) (p : FlagSpace B) :
      Continuous (fun q : U.sets p => (⟨q.val, (raw j p q).val⟩ :
        TotalSpace (Euclidean (m + 1)) ((f : FlagSpace B → X) *ᵖ E))) := by
    apply (inducing_pullbackTotalSpaceEmbedding (Euclidean (m + 1)) E
      (f : FlagSpace B → X)).continuous_iff.mpr
    exact continuous_subtype_val.prodMk ((hs j p).comp (continuous_subtype_val.subtype_mk _))
  let scale (j : Fin (m + 1)) (p : FlagSpace B) (q : U.sets p) : ℝ :=
    (Real.sqrt (P.metric q.val (raw j p q).val (raw j p q).val))⁻¹
  have hpos (j : Fin (m + 1)) (p : FlagSpace B) (q : U.sets p) :
      0 < P.metric q.val (raw j p q).val (raw j p q).val :=
    P.positive q.val _ (hne j p (res j p q))
  have hscale (j : Fin (m + 1)) (p : FlagSpace B) : Continuous (scale j p) :=
    (Real.continuous_sqrt.comp (continuous_sameFibrePairing P _ _ (hraw j p) (hraw j p))).inv₀
      (fun q => (Real.sqrt_pos_of_pos (hpos j p q)).ne')
  let frame (j : Fin (m + 1)) (p : FlagSpace B) (q : U.sets p) : L j q.val :=
    scale j p q • raw j p q
  have hu (j : Fin (m + 1)) (p : FlagSpace B) (q : U.sets p) :
      P.metric q.val (frame j p q).val (frame j p q).val = 1 := by
    change P.metric q.val (scale j p q • (raw j p q).val) (scale j p q • (raw j p q).val) = 1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    let a := P.metric q.val (raw j p q).val (raw j p q).val
    change (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * a) = 1
    have h : 0 < a := hpos j p q
    calc
      _ = (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * (Real.sqrt a * Real.sqrt a)) := by
        rw [Real.mul_self_sqrt h.le]
      _ = 1 := by
        field_simp [(Real.sqrt_pos_of_pos h).ne']
  have hc (j : Fin (m + 1)) (p : FlagSpace B) :
      Continuous (fun q : U.sets p => (⟨q.val, (frame j p q).val⟩ :
        TotalSpace (Euclidean (m + 1)) ((f : FlagSpace B → X) *ᵖ E))) :=
    continuous_scaled_section P.chart P.covers P.linear Subtype.val continuous_subtype_val
      (fun q => (raw j p q).val) (hraw j p) (scale j p) (hscale j p)
  refine lineSplittingOfUnitFrames P U L frame hu hc ?_ (fun j q => (hfiber q).1 j)
    (fun a b hab q => (hfiber q).2.1 a b hab) (fun q => (hfiber q).2.2)
  intro a i j
  exact continuous_sameFibrePairing P
    (fun q : (U.sets i ∩ U.sets j : Set (FlagSpace B)) =>
      ⟨q.val, (frame a j ⟨q.val, q.property.2⟩).val⟩)
    (fun q => (frame a i ⟨q.val, q.property.1⟩).val)
    ((hc a j).comp (continuous_subtype_val.subtype_mk _))
    ((hc a i).comp (continuous_subtype_val.subtype_mk _))

end FlagFrames

section SumMetric

open private continuous_sameFibrePairing from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre

variable {X : Type u} [TopologicalSpace X] {m n : ℕ} {E F : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
  [TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) (fun x => E x × F x))]
  {I : Type v} {J : Type w} {K : Type z}

/-- Replace the given metric on the Whitney sum by the orthogonal sum of
the two metrics, retaining the underlying total-space topology and charts. -/
def whitneySumMetric (B : MetricBundle m I E) (C : MetricBundle n J F)
    (D : MetricBundle (m + n + 1) K (fun x => E x × F x))
    (h : IsSumTopology (X := X) (m := m) (n := n) (E := E) (F := F)) :
    MetricBundle (m + n + 1) K (fun x => E x × F x) :=
  { D with
    metric := fun x =>
      (B.metric x).compl₁₂ (LinearMap.fst ℝ (E x) (F x)) (LinearMap.fst ℝ (E x) (F x)) +
      (C.metric x).compl₁₂ (LinearMap.snd ℝ (E x) (F x)) (LinearMap.snd ℝ (E x) (F x))
    symmetric := by
      intro x a b
      change B.metric x a.1 b.1 + C.metric x a.2 b.2 =
        B.metric x b.1 a.1 + C.metric x b.2 a.2
      rw [B.symmetric x a.1 b.1, C.symmetric x a.2 b.2]
    positive := by
      intro x a ha
      change 0 < B.metric x a.1 a.1 + C.metric x a.2 a.2
      by_cases h₁ : a.1 = 0
      · have h₂ : a.2 ≠ 0 := fun h₂ => ha (Prod.ext h₁ h₂)
        simpa only [h₁, map_zero, LinearMap.zero_apply, zero_add] using C.positive x a.2 h₂
      · have h₂ : 0 ≤ C.metric x a.2 a.2 := by
          by_cases h₂ : a.2 = 0
          · simp [h₂]
          · exact (C.positive x a.2 h₂).le
        exact add_pos_of_pos_of_nonneg (B.positive x a.1 h₁) h₂
    continuousMetric := by
      intro i
      let Z := (D.chart i).baseSet × Euclidean ((m + n + 1) + 1) × Euclidean ((m + n + 1) + 1)
      let b₁ (p : Z) := (D.chart i).symm p.1.val p.2.1
      let b₂ (p : Z) := (D.chart i).symm p.1.val p.2.2
      have hZ₁ : Continuous (fun p : Z => (⟨p.1.val, b₁ p⟩ :
          TotalSpace (Euclidean ((m + n + 1) + 1)) (fun x => E x × F x))) :=
        (D.chart i).continuousOn_symm.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.fst)
          (fun p => ⟨p.1.property, Set.mem_univ _⟩)
      have hZ₂ : Continuous (fun p : Z => (⟨p.1.val, b₂ p⟩ :
          TotalSpace (Euclidean ((m + n + 1) + 1)) (fun x => E x × F x))) :=
        (D.chart i).continuousOn_symm.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd)
          (fun p => ⟨p.1.property, Set.mem_univ _⟩)
      exact (continuous_sameFibrePairing B
        (fun p : Z => ⟨p.1.val, (b₂ p).1⟩) (fun p => (b₁ p).1)
        (h.continuous.comp hZ₂).fst (h.continuous.comp hZ₁).fst).add
          (continuous_sameFibrePairing C
            (fun p : Z => ⟨p.1.val, (b₂ p).2⟩) (fun p => (b₁ p).2)
            (h.continuous.comp hZ₂).snd (h.continuous.comp hZ₁).snd) }

open _root_.Specs.Geo0702.Spin.SplitClasses (LineSplitting)
open _root_.Specs.Geo0702.Spin.Lines (RealMetricLine)
open Geo0702.ThomData.Spec (bundlePair)

private theorem metric_zero_continuous {Y : Type u} [TopologicalSpace Y]
    {I : Type v} {E : Y → Type u} {m : ℕ}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)] (B : MetricBundle m I E) :
    Continuous (fun y => (⟨y, 0⟩ : TotalSpace (Euclidean (m + 1)) E)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hi⟩ := B.covers x
  let e := B.chart i
  let := B.linear i
  apply ContinuousWithinAt.continuousAt _ (e.open_baseSet.mem_nhds hi)
  apply ContinuousOn.continuousWithinAt _ hi
  have hc : ContinuousOn (fun y : Y => (y, (0 : Euclidean (m + 1)))) e.baseSet :=
    (continuous_id.prodMk continuous_const).continuousOn
  refine (e.continuousOn_symm.comp hc
    (fun y hy => ⟨hy, Set.mem_univ _⟩)).congr ?_
  intro y hy
  change (⟨y, 0⟩ : TotalSpace (Euclidean (m + 1)) E) = ⟨y, e.symm y 0⟩
  rw [← e.linearEquivAt_symm_apply (R := ℝ) y hy, map_zero]

private abbrev sumLineIndex (m n : ℕ) : Fin ((m + n + 1) + 1) ≃ (Fin (m + 1) ⊕ Fin (n + 1)) :=
  (finCongr (by omega : (m + n + 1) + 1 = (m + 1) + (n + 1))).trans finSumFinEquiv.symm

/-- Concatenate two orthogonal line splittings using the fiber product
topology and the orthogonal sum metric. -/
def sumLineSplitting
    (B : MetricBundle m I E) (C : MetricBundle n J F)
    (D : MetricBundle (m + n + 1) K (fun x => E x × F x))
    (h : IsSumTopology (X := X) (m := m) (n := n) (E := E) (F := F))
    {M : Type a} (S : LineSplitting B M) (T : LineSplitting C M) :
    LineSplitting (whitneySumMetric B C D h) M := by
  let L := Sum.elim S.line T.line
  let c : ∀ j i (x : (L j).baseSet i), E x.val × F x.val :=
    Sum.rec (fun a i x => (S.frame a i x, 0)) (fun b i x => (0, T.frame b i x))
  let σ := sumLineIndex m n
  let D' := whitneySumMetric B C D h
  have hb (x : X) (a b : E x × F x) :
      D'.metric x a b = B.metric x a.1 b.1 + C.metric x a.2 b.2 := rfl
  have hu : ∀ j i (x : (L j).baseSet i), D'.metric x.val (c j i x) (c j i x) = 1 := by
    intro j i x
    cases j with
    | inl a => simpa [c, hb] using S.unit a i x
    | inr b => simpa [c, hb] using T.unit b i x
  have hc : ∀ j i, Continuous (fun x : (L j).baseSet i =>
      (⟨x.val, c j i x⟩ : TotalSpace (Euclidean ((m + n + 1) + 1)) (fun x => E x × F x))) := by
    intro j i
    apply h.continuous_iff.mpr
    cases j with
    | inl a =>
      exact (S.continuous_frame a i).prodMk
        ((metric_zero_continuous C).comp continuous_subtype_val)
    | inr b =>
      exact ((metric_zero_continuous B).comp continuous_subtype_val).prodMk
        (T.continuous_frame b i)
  have hchange : ∀ j i i' x (hi : x ∈ (L j).baseSet i) (hi' : x ∈ (L j).baseSet i'),
      c j i' ⟨x, hi'⟩ = ((L j).g i i' x : ℝ) • c j i ⟨x, hi⟩ := by
    intro j i i' x hi hi'
    cases j with
    | inl a =>
      exact Prod.ext (S.change_frame a i i' x hi hi') (smul_zero _).symm
    | inr b =>
      exact Prod.ext (smul_zero _).symm (T.change_frame b i i' x hi hi')
  have hortho : ∀ j k, j ≠ k → ∀ i i' x (hi : x ∈ (L j).baseSet i) (hi' : x ∈ (L k).baseSet i'),
      D'.metric x (c j i ⟨x, hi⟩) (c k i' ⟨x, hi'⟩) = 0 := by
    intro j k hjk i i' x hi hi'
    cases j with
    | inl a =>
      cases k with
      | inl b =>
        simp only [c, hb, map_zero, add_zero]
        exact S.orthogonal a b (fun hab => hjk (congrArg Sum.inl hab)) i i' x hi hi' 
      | inr b => simp [c, hb]
    | inr a =>
      cases k with
      | inl b => simp [c, hb]
      | inr b =>
        simp only [c, hb, map_zero, zero_add]
        exact T.orthogonal a b (fun hab => hjk (congrArg Sum.inr hab)) i i' x hi hi' 
  refine ⟨L ∘ σ, fun j => c (σ j), fun j => hu (σ j), fun j => hc (σ j),
    fun j => hchange (σ j), fun j k hjk => hortho (σ j) (σ k) (fun h => hjk (σ.injective h)), ?_⟩
  intro x i hi
  let P : Submodule ℝ (E x × F x) :=
    Submodule.span ℝ (Set.range fun j => (c (σ j) (i j) ⟨x, hi j⟩ : E x × F x))
  change P = ⊤
  have hc_eq (j k : Fin (m + 1) ⊕ Fin (n + 1)) (e : j = k) (l : M)
      (hj : x ∈ (L j).baseSet l) (hk : x ∈ (L k).baseSet l) :
      (c j l ⟨x, hj⟩ : E x × F x) = c k l ⟨x, hk⟩ := by
    cases e
    rfl
  have hE : ∀ a : E x, (a, 0) ∈ P := by
    let t (j : Fin (m + 1)) := i (σ.symm (.inl j))
    have ht (j : Fin (m + 1)) : x ∈ (S.line j).baseSet (t j) := by
      change x ∈ (L (.inl j)).baseSet (t j)
      exact σ.apply_symm_apply (.inl j) ▸ hi (σ.symm (.inl j))
    have hle : Submodule.span ℝ (Set.range fun j => S.frame j (t j) ⟨x, ht j⟩) ≤
        P.comap (LinearMap.inl ℝ (E x) (F x)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply Submodule.subset_span
      exact ⟨σ.symm (.inl j), hc_eq _ (.inl j) (σ.apply_symm_apply _) (t j) _ (ht j)⟩
    intro a
    apply hle
    rw [S.spans x t ht]
    exact Submodule.mem_top
  have hF : ∀ b : F x, (0, b) ∈ P := by
    let t (j : Fin (n + 1)) := i (σ.symm (.inr j))
    have ht (j : Fin (n + 1)) : x ∈ (T.line j).baseSet (t j) := by
      change x ∈ (L (.inr j)).baseSet (t j)
      exact σ.apply_symm_apply (.inr j) ▸ hi (σ.symm (.inr j))
    have hle : Submodule.span ℝ (Set.range fun j => T.frame j (t j) ⟨x, ht j⟩) ≤
        P.comap (LinearMap.inr ℝ (E x) (F x)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply Submodule.subset_span
      exact ⟨σ.symm (.inr j), hc_eq _ (.inr j) (σ.apply_symm_apply _) (t j) _ (ht j)⟩
    intro b
    apply hle
    rw [T.spans x t ht]
    exact Submodule.mem_top
  refine top_unique (fun p _ => ?_)
  convert P.add_mem (hE p.1) (hF p.2) using 1
  exact (Prod.ext (add_zero _) (zero_add _)).symm

open JointGeometry.Flags.Specs (eulerRelation_type)
open JointGeometry.EulerBundle.Specs (lineAtlas lineEuler)

set_option maxHeartbeats 1200000 in
/-- For orthogonal line presentations the sum formula follows by
concatenating the two lists of line factors. -/
theorem directSum_of_line_presentations
    (hB : eulerRelation_type.{u,v}) (hC : eulerRelation_type.{u,w})
    (hD : eulerRelation_type.{u,z}) (hmetric : whitneyNatural_type.{u,z,z})
    (B : MetricBundle m I E) (C : MetricBundle n J F)
    (D : MetricBundle (m + n + 1) K (fun x => E x × F x))
    (h : IsSumTopology (X := X) (m := m) (n := n) (E := E) (F := F))
    {M : Type a} (S : LineSplitting B M) (T : LineSplitting C M) :
    totalClass D = totalClass B * totalClass C := by
  let D' := whitneySumMetric B C D h
  let factor (L : RealMetricLine X M) : Cohomology (TopCat.of X) :=
    1 + homogeneous 1 (lineEuler L
      (JointGeometry.ThomIso.thomClass_existsUnique (lineAtlas L)).exists.choose)
  rw [totalClass_metric_independent hmetric hmetric D D',
    split_orthogonal hD D' (sumLineSplitting B C D h S T), split_orthogonal hB B S,
    split_orthogonal hC C T]
  change (List.ofFn fun j => factor (Sum.elim S.line T.line (sumLineIndex m n j))).prod =
    (List.ofFn fun j => factor (S.line j)).prod * (List.ofFn fun j => factor (T.line j)).prod
  rw [List.ofFn_congr (by omega : (m + n + 1) + 1 = (m + 1) + (n + 1)), List.ofFn_add]
  simp [sumLineIndex, Fin.cast_cast, List.prod_append, mul_assoc,
    show ∀ k : Fin (m + 1), k.castLE (Nat.le_add_right (m + 1) (n + 1)) =
      k.castAdd (n + 1) from fun _ => rfl]

end SumMetric

section Descent

universe a b c

/-- The direct-sum equality descends from any base on which the pulled-back
bundles are identified and whose cohomology pullback is injective. -/
theorem directSum_of_injective_pullback
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}
    {I : Type v} {J : Type w} {K : Type z} {I' : Type a} {J' : Type b} {K' : Type c}
    {E F G : X → Type u} {E' F' G' : Y → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)]
    [∀ y, AddCommGroup (E' y)] [∀ y, Module ℝ (E' y)]
    [∀ y, AddCommGroup (F' y)] [∀ y, Module ℝ (F' y)]
    [∀ y, AddCommGroup (G' y)] [∀ y, Module ℝ (G' y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
    [TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) G)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E')]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F')]
    [TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) G')]
    (hE : whitneyNatural_type.{u,a,v}) (hF : whitneyNatural_type.{u,b,w})
    (hG : whitneyNatural_type.{u,c,z})
    (B : MetricBundle m I E) (C : MetricBundle n J F) (D : MetricBundle (m + n + 1) K G)
    (B' : MetricBundle m I' E') (C' : MetricBundle n J' F')
    (D' : MetricBundle (m + n + 1) K' G')
    (f : C(Y, X)) (hf : ∀ i, Function.Injective (hPullback F₂ (TopCat.ofHom f) i))
    (gB : MetricBundleMap B' B f) (gC : MetricBundleMap C' C f) (gD : MetricBundleMap D' D f)
    (hprod : totalClass D' = totalClass B' * totalClass C') :
    totalClass D = totalClass B * totalClass C := by
  apply totalPullback_injective (TopCat.ofHom f) hf
  rw [map_mul, ← totalClass_pullback hE B' B f gB,
    ← totalClass_pullback hF C' C f gC, ← totalClass_pullback hG D' D f gD]
  exact hprod

end Descent

section PullbackSplittings

open scoped Bundle
open Geo0702.Spin.StiefelWhitney (pullbackMetricBundle)
open _root_.Specs.Geo0702.Spin.Lines (RealMetricLine)
open _root_.Specs.Geo0702.Spin.SplitClasses (LineSplitting)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v} {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  {m : ℕ} [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]

private def pullLine {M : Type w} (T : RealMetricLine X M) (f : C(Y, X)) :
    RealMetricLine Y M where
  baseSet i := f ⁻¹' T.baseSet i
  isOpen_baseSet i := (T.isOpen_baseSet i).preimage f.continuous
  covers y := T.covers (f y)
  g i j y := T.g i j (f y)
  continuousOn_g i j := (T.continuousOn_g i j).comp f.continuous.continuousOn
    (fun _ hy => hy)
  self i y hy := T.self i (f y) hy
  comp i j k y hi hj hk := T.comp i j k (f y) hi hj hk

/-- Pull back the orthogonal splitting and its local unit frames. -/
def pullbackLineSplitting (B : MetricBundle m I E) {M : Type w} (S : LineSplitting B M)
    (f : C(Y, X)) :
    letI := pullbackGroup (E := E) (f : Y → X)
    letI := pullbackModule (E := E) (f : Y → X)
    LineSplitting (pullbackMetricBundle B f) M := by
  letI := pullbackGroup (E := E) (f : Y → X)
  letI := pullbackModule (E := E) (f : Y → X)
  let lift (j : Fin (m + 1)) (i : M) (y : (pullLine (S.line j) f).baseSet i) :
      (S.line j).baseSet i := ⟨f y.val, y.property⟩
  refine
    { line := fun j => pullLine (S.line j) f
      frame := fun j i y => S.frame j i (lift j i y)
      unit := fun j i y => S.unit j i (lift j i y)
      continuous_frame := ?_
      change_frame := fun j i k y hi hk => S.change_frame j i k (f y) hi hk
      orthogonal := fun j k h i l y hi hl => S.orthogonal j k h i l (f y) hi hl
      spans := fun y i hi => S.spans (f y) i hi }
  intro j i
  apply (inducing_pullbackTotalSpaceEmbedding (Euclidean (m + 1)) E (f : Y → X)).continuous_iff.mpr
  exact continuous_subtype_val.prodMk ((S.continuous_frame j i).comp
    ((f.continuous.comp continuous_subtype_val).subtype_mk _))

private def reindexLine {M : Type w} {N : Type z} (T : RealMetricLine X M) (f : N → M)
    (hc : ∀ x, ∃ i, x ∈ T.baseSet (f i)) : RealMetricLine X N where
  baseSet i := T.baseSet (f i)
  isOpen_baseSet i := T.isOpen_baseSet (f i)
  covers := hc
  g i j := T.g (f i) (f j)
  continuousOn_g i j := T.continuousOn_g (f i) (f j)
  self i := T.self (f i)
  comp i j k := T.comp (f i) (f j) (f k)

private def reindexSplitting (B : MetricBundle m I E) {M : Type w} {N : Type z}
    (S : LineSplitting B M) (f : N → M) (hc : ∀ j x, ∃ i, x ∈ (S.line j).baseSet (f i)) :
    LineSplitting B N where
  line j := reindexLine (S.line j) f (hc j)
  frame j i := S.frame j (f i)
  unit j i := S.unit j (f i)
  continuous_frame j i := S.continuous_frame j (f i)
  change_frame j i k := S.change_frame j (f i) (f k)
  orthogonal j k h i l := S.orthogonal j k h (f i) (f l)
  spans x i hi := S.spans x (f ∘ i) hi

/-- The canonical map from the actual metric pullback to the original bundle. -/
def metricPullbackMap (B : MetricBundle m I E) (f : C(Y, X)) :
    letI := pullbackGroup (E := E) (f : Y → X)
    letI := pullbackModule (E := E) (f : Y → X)
    MetricBundleMap (pullbackMetricBundle B f) B f := by
  letI := pullbackGroup (E := E) (f : Y → X)
  letI := pullbackModule (E := E) (f : Y → X)
  exact
    { fiber := fun _ => LinearEquiv.refl ℝ _
      isometry := fun _ _ _ => rfl
      continuous := Pullback.continuous_lift (Euclidean (m + 1)) E f }

end PullbackSplittings

section PullbackSumTopology

open scoped Bundle

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ} {E F : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
  [TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) (fun x => E x × F x))]

omit [∀ x, AddCommGroup (E x)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℝ (F x)] in
private theorem pullback_sum_topology (f : C(Y, X))
    (h : IsSumTopology (X := X) (m := m) (n := n) (E := E) (F := F)) :
    let : TopologicalSpace
      (TotalSpace (Euclidean ((m + n + 1) + 1)) (fun y => E (f y) × F (f y))) :=
      Pullback.TotalSpace.topologicalSpace (Euclidean ((m + n + 1) + 1))
        (fun x => E x × F x) (f : Y → X)
    let : TopologicalSpace (TotalSpace (Euclidean (m + 1)) (fun y => E (f y))) :=
      Pullback.TotalSpace.topologicalSpace (Euclidean (m + 1)) E (f : Y → X)
    let : TopologicalSpace (TotalSpace (Euclidean (n + 1)) (fun y => F (f y))) :=
      Pullback.TotalSpace.topologicalSpace (Euclidean (n + 1)) F (f : Y → X)
    IsSumTopology (X := Y) (m := m) (n := n) (E := fun y => E (f y)) (F := fun y => F (f y)) := by
  let G (x : X) := E x × F x
  let sf := (f : Y → X)
  let : TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) (sf *ᵖ G)) :=
    Pullback.TotalSpace.topologicalSpace _ G sf
  let : TopologicalSpace (TotalSpace (Euclidean (m + 1)) (sf *ᵖ E)) :=
    Pullback.TotalSpace.topologicalSpace _ E sf
  let : TopologicalSpace (TotalSpace (Euclidean (n + 1)) (sf *ᵖ F)) :=
    Pullback.TotalSpace.topologicalSpace _ F sf
  let emb (z : TotalSpace (Euclidean ((m + n + 1) + 1)) (sf *ᵖ G)) :
      TotalSpace (Euclidean (m + 1)) (sf *ᵖ E) × TotalSpace (Euclidean (n + 1)) (sf *ᵖ F) :=
    (⟨z.proj, z.snd.1⟩, ⟨z.proj, z.snd.2⟩)
  change IsInducing emb
  let pack (z : TotalSpace (Euclidean (m + 1)) (sf *ᵖ E) ×
      TotalSpace (Euclidean (n + 1)) (sf *ᵖ F)) :
      Y × (TotalSpace (Euclidean (m + 1)) E × TotalSpace (Euclidean (n + 1)) F) :=
    (z.1.proj, Pullback.lift sf z.1, Pullback.lift sf z.2)
  have hpack : Continuous pack :=
    ((Pullback.continuous_proj (Euclidean (m + 1)) E sf).comp continuous_fst).prodMk
      (((Pullback.continuous_lift (Euclidean (m + 1)) E sf).comp continuous_fst).prodMk
        ((Pullback.continuous_lift (Euclidean (n + 1)) F sf).comp continuous_snd))
  have hcomp : IsInducing (pack ∘ emb) :=
    (IsInducing.id.prodMap h).comp
      (inducing_pullbackTotalSpaceEmbedding (Euclidean ((m + n + 1) + 1)) G sf)
  apply IsInducing.of_comp _ hpack hcomp
  refine Continuous.prodMk ?_ ?_
  · apply (inducing_pullbackTotalSpaceEmbedding (Euclidean (m + 1)) E sf).continuous_iff.mpr
    exact (Pullback.continuous_proj (Euclidean ((m + n + 1) + 1)) G sf).prodMk
      (h.continuous.comp (Pullback.continuous_lift (Euclidean ((m + n + 1) + 1)) G sf)).fst
  · apply (inducing_pullbackTotalSpaceEmbedding (Euclidean (n + 1)) F sf).continuous_iff.mpr
    exact (Pullback.continuous_proj (Euclidean ((m + n + 1) + 1)) G sf).prodMk
      (h.continuous.comp (Pullback.continuous_lift (Euclidean ((m + n + 1) + 1)) G sf)).snd

end PullbackSumTopology

section DirectSum

open scoped Bundle
open Geo0702.Spin.StiefelWhitney (pullbackMetricBundle)
open JointGeometry.Flags.Specs (eulerRelation_type FlagSpace flagSplitting_type)

set_option maxHeartbeats 1800000 in
theorem directSum_conditional
    (relationB : eulerRelation_type.{u,v}) (relationC : eulerRelation_type.{u,w})
    (relationD : eulerRelation_type.{u,z})
    (injectB : flagInjective_type.{u,v}) (injectC : flagInjective_type.{u,w})
    (splitB : flagSplitting_type.{u,v}) (splitC : flagSplitting_type.{u,w})
    (naturalB : whitneyNatural_type.{u,v,v}) (naturalC : whitneyNatural_type.{u,w,w})
    (naturalD : whitneyNatural_type.{u,z,z}) :
    Specs.directSum_type.{u,v,w,z} := by
  intro X tX m n E F gE mE gF mF tE tF tD I J K B C D hD
  let f := (flagProjection B).hom
  let := pullbackGroup (E := E) (f : FlagSpace B → X)
  let := pullbackModule (E := E) (f : FlagSpace B → X)
  let := pullbackGroup (E := F) (f : FlagSpace B → X)
  let := pullbackModule (E := F) (f : FlagSpace B → X)
  let := pullbackGroup (E := fun x => E x × F x) (f : FlagSpace B → X)
  let := pullbackModule (E := fun x => E x × F x) (f : FlagSpace B → X)
  let B₁ := pullbackMetricBundle B f
  let C₁ := pullbackMetricBundle C f
  let D₁ := pullbackMetricBundle D f
  apply directSum_of_injective_pullback naturalB naturalC naturalD B C D B₁ C₁ D₁ f
    (injectB B) (metricPullbackMap B f) (metricPullbackMap C f) (metricPullbackMap D f)
  let S₁ := flagLineSplitting splitB B
  let g := (flagProjection C₁).hom
  let := pullbackGroup (E := (f : FlagSpace B → X) *ᵖ E) (g : FlagSpace C₁ → FlagSpace B)
  let := pullbackModule (E := (f : FlagSpace B → X) *ᵖ E) (g : FlagSpace C₁ → FlagSpace B)
  let := pullbackGroup (E := (f : FlagSpace B → X) *ᵖ F) (g : FlagSpace C₁ → FlagSpace B)
  let := pullbackModule (E := (f : FlagSpace B → X) *ᵖ F) (g : FlagSpace C₁ → FlagSpace B)
  let := pullbackGroup (E := (f : FlagSpace B → X) *ᵖ (fun x => E x × F x))
    (g : FlagSpace C₁ → FlagSpace B)
  let := pullbackModule (E := (f : FlagSpace B → X) *ᵖ (fun x => E x × F x))
    (g : FlagSpace C₁ → FlagSpace B)
  let B₂ := pullbackMetricBundle B₁ g
  let C₂ := pullbackMetricBundle C₁ g
  let D₂ := pullbackMetricBundle D₁ g
  apply directSum_of_injective_pullback naturalB naturalC naturalD B₁ C₁ D₁ B₂ C₂ D₂ g
    (injectC C₁) (metricPullbackMap B₁ g) (metricPullbackMap C₁ g) (metricPullbackMap D₁ g)
  let S₂ := pullbackLineSplitting B₁ S₁ g
  let T₂ := flagLineSplitting splitC C₁
  let S := reindexSplitting B₂ S₂ (Prod.fst : FlagSpace B × FlagSpace C₁ → FlagSpace B) (by
    intro j x
    obtain ⟨i, hi⟩ := (S₂.line j).covers x
    exact ⟨(i, x), hi⟩)
  let T := reindexSplitting C₂ T₂ (Prod.snd : FlagSpace B × FlagSpace C₁ → FlagSpace C₁) (by
    intro j x
    obtain ⟨i, hi⟩ := (T₂.line j).covers x
    exact ⟨(g x, i), hi⟩)
  let : TopologicalSpace (TotalSpace (Euclidean (m + 1)) (fun y : FlagSpace B => E (f y))) :=
    Pullback.TotalSpace.topologicalSpace _ E (f : FlagSpace B → X)
  let : TopologicalSpace (TotalSpace (Euclidean (n + 1)) (fun y : FlagSpace B => F (f y))) :=
    Pullback.TotalSpace.topologicalSpace _ F (f : FlagSpace B → X)
  let : TopologicalSpace (TotalSpace (Euclidean (m + 1))
      (fun y : FlagSpace C₁ => E (f (g y)))) :=
    Pullback.TotalSpace.topologicalSpace _ (fun y : FlagSpace B => E (f y))
      (g : FlagSpace C₁ → FlagSpace B)
  let : TopologicalSpace (TotalSpace (Euclidean (n + 1))
      (fun y : FlagSpace C₁ => F (f (g y)))) :=
    Pullback.TotalSpace.topologicalSpace _ (fun y : FlagSpace B => F (f y))
      (g : FlagSpace C₁ → FlagSpace B)
  let : TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1))
      (fun y : FlagSpace B => E (f y) × F (f y))) :=
    Pullback.TotalSpace.topologicalSpace _ (fun x => E x × F x) (f : FlagSpace B → X)
  let : TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1))
      (fun y : FlagSpace C₁ => E (f (g y)) × F (f (g y)))) :=
    Pullback.TotalSpace.topologicalSpace _ (fun y : FlagSpace B => E (f y) × F (f y))
      (g : FlagSpace C₁ → FlagSpace B)
  have h₁ := pullback_sum_topology f hD
  have h₂ := pullback_sum_topology g h₁
  exact @directSum_of_line_presentations (FlagSpace C₁) inferInstance m n
    (fun y => E (f (g y))) (fun y => F (f (g y)))
    (fun y => gE (f (g y))) (fun y => mE (f (g y)))
    (fun y => gF (f (g y))) (fun y => mF (f (g y)))
    (Pullback.TotalSpace.topologicalSpace _ (fun y : FlagSpace B => E (f y))
      (g : FlagSpace C₁ → FlagSpace B))
    (Pullback.TotalSpace.topologicalSpace _ (fun y : FlagSpace B => F (f y))
      (g : FlagSpace C₁ → FlagSpace B))
    (Pullback.TotalSpace.topologicalSpace _ (fun y : FlagSpace B => E (f y) × F (f y))
      (g : FlagSpace C₁ → FlagSpace B))
    I J K relationB relationC relationD naturalD B₂ C₂ D₂ h₂ _ S T

theorem stabilization_conditional
    (relationB : eulerRelation_type.{u,v}) (relationC : eulerRelation_type.{u,w})
    (relationD : eulerRelation_type.{u,z})
    (injectB : flagInjective_type.{u,v}) (injectC : flagInjective_type.{u,w})
    (splitB : flagSplitting_type.{u,v}) (splitC : flagSplitting_type.{u,w})
    (naturalB : whitneyNatural_type.{u,v,v}) (naturalC : whitneyNatural_type.{u,w,w})
    (naturalD : whitneyNatural_type.{u,z,z}) :
    Specs.stabilization_type.{u,v,w,z} :=
  stabilization_of_directSum
    (directSum_conditional relationB relationC relationD injectB injectC splitB splitC
      naturalB naturalC naturalD)
    (trivial_conditional relationC naturalC)

end DirectSum

section SplitLines

open _root_.Specs.Geo0702.Spin.SplitClasses (LineSplitting)
open JointGeometry.Flags.Specs (eulerRelation_type)
open JointGeometry.EulerBundle.Specs (lineAtlas lineEuler)
open P202Specs.SmallChainHomology (OpenCover)
open private lineSplittingOfUnitFrames from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinObstruction
open private continuous_sameFibrePairing from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre

private theorem normalized_norm {r : ℝ} (h : 0 < r) :
    (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r) = 1 := calc
  _ = (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * (Real.sqrt r * Real.sqrt r)) := by
    rw [Real.mul_self_sqrt h.le]
  _ = 1 := by field_simp [(Real.sqrt_pos_of_pos h).ne']

private theorem line_finrank {X : Type u} [TopologicalSpace X] {I : Type v}
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)] (B : MetricBundle 0 I E) (x : X) :
    Module.finrank ℝ (E x) = 1 := by
  obtain ⟨i, hi⟩ := B.covers x
  let := B.linear i
  exact (((B.chart i).linearEquivAt ℝ x hi).finrank_eq).trans
    (by simp [Euclidean, Module.finrank_fintype_fun_eq_card])

/-- Unit-transition presentation of a line on any cover refining its charts. -/
private def linePresentation {X : Type u} [TopologicalSpace X] {I : Type v} {M : Type w}
    {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)] (B : MetricBundle 0 I E)
    (U : OpenCover (TopCat.of X) M) (idx : M → I)
    (hidx : ∀ i, U.sets i ⊆ (B.chart (idx i)).baseSet) : LineSplitting B M := by
  let raw (i : M) (x : U.sets i) := (B.chart (idx i)).symm x.val (fun _ => 1)
  have hraw (i : M) :
      Continuous (fun x : U.sets i => (⟨x.val, raw i x⟩ : TotalSpace (Euclidean 1) E)) :=
    (B.chart (idx i)).continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk continuous_const)
      (fun x => ⟨hidx i x.property, Set.mem_univ _⟩)
  have hne (i : M) (x : U.sets i) : raw i x ≠ 0 := by
    let e := B.chart (idx i)
    let := B.linear (idx i)
    intro h
    have hh := (e.linearEquivAt ℝ x.val (hidx i x.property)).symm.injective
      (show (e.linearEquivAt ℝ x.val (hidx i x.property)).symm (fun _ => 1) =
        (e.linearEquivAt ℝ x.val (hidx i x.property)).symm 0 from h.trans (map_zero _).symm)
    exact one_ne_zero (congrFun hh 0)
  let scale (i : M) (x : U.sets i) :=
    (Real.sqrt (B.metric x.val (raw i x) (raw i x)))⁻¹
  let s (_ : Fin 1) (i : M) (x : U.sets i) : (⊤ : Submodule ℝ (E x.val)) :=
    ⟨scale i x • raw i x, Submodule.mem_top⟩
  have hs (a : Fin 1) (i : M) :
      Continuous (fun x : U.sets i => (⟨x.val, (s a i x).val⟩ : TotalSpace (Euclidean 1) E)) := by
    apply continuous_scaled_section B.chart B.covers B.linear Subtype.val continuous_subtype_val
      (raw i) (hraw i) (scale i)
    exact (Real.continuous_sqrt.comp (continuous_sameFibrePairing B _ _ (hraw i) (hraw i))).inv₀
      (fun x => (Real.sqrt_pos_of_pos (B.positive x.val _ (hne i x))).ne')
  refine lineSplittingOfUnitFrames B U (fun _ _ => ⊤) s ?_ hs ?_ ?_ ?_ ?_
  · intro a i x
    change B.metric x.val (scale i x • raw i x) (scale i x • raw i x) = 1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact normalized_norm (B.positive x.val _ (hne i x))
  · intro a i j
    exact continuous_sameFibrePairing B
      (fun x : (U.sets i ∩ U.sets j : Set X) => ⟨x.val, (s a j ⟨x.val, x.property.2⟩).val⟩)
      (fun x => (s a i ⟨x.val, x.property.1⟩).val)
      ((hs a j).comp (continuous_subtype_val.subtype_mk _))
      ((hs a i).comp (continuous_subtype_val.subtype_mk _))
  · intro _ x
    rw [finrank_top]
    exact line_finrank B x
  · intro a b hab
    exact (hab (Fin.ext (by omega))).elim
  · intro x
    simp

set_option maxHeartbeats 1400000 in
theorem splitFormula_conditional
    (relation : eulerRelation_type.{u,v}) (lineRelation : eulerRelation_type.{u,w})
    (natural : whitneyNatural_type.{u,v,v}) : Specs.splitFormula_type.{u,v,w} := by
  classical
  intro X tX m E gE mE tE L gL mL tL I J B A h
  obtain ⟨d⟩ := h
  have hcharts (j : Fin (m + 1)) (x : X) :
      ∃ i, x ∈ ((A j).chart i).baseSet := (A j).covers x
  choose idx hidx using hcharts
  let U : OpenCover (TopCat.of X) X :=
    { sets := fun x => ⋂ j, ((A j).chart (idx j x)).baseSet
      isOpen := fun x => isOpen_iInter_of_finite fun j => ((A j).chart (idx j x)).open_baseSet
      covers := fun x => ⟨x, Set.mem_iInter.mpr (fun j => hidx j x)⟩ }
  let T (j : Fin (m + 1)) : LineSplitting (A j) X :=
    linePresentation (A j) U (idx j) (fun x y hy => Set.mem_iInter.mp hy j)
  let pr (x : X) (j : Fin (m + 1)) : E x →ₗ[ℝ] L j x :=
    (LinearMap.proj j).comp (d.fiber x).toLinearMap
  let D : MetricBundle m I E :=
    { B with
      metric := fun x => ∑ j, ((A j).metric x).compl₁₂ (pr x j) (pr x j)
      symmetric := by
        intro x a b
        simp only [LinearMap.sum_apply]
        exact Finset.sum_congr rfl (fun j _ => (A j).symmetric x _ _)
      positive := by
        intro x a ha
        simp only [LinearMap.sum_apply]
        have hn : d.fiber x a ≠ 0 := by
          intro h
          exact ha ((d.fiber x).injective (h.trans (map_zero _).symm))
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
        apply lt_of_lt_of_le ((A j).positive x (d.fiber x a j) hj)
        apply Finset.single_le_sum _ (Finset.mem_univ j)
        intro k _
        by_cases h : d.fiber x a k = 0
        · change 0 ≤ (A k).metric x (d.fiber x a k) (d.fiber x a k)
          simp [h]
        · exact ((A k).positive x _ h).le
      continuousMetric := by
        intro i
        let Z := (B.chart i).baseSet × Euclidean (m + 1) × Euclidean (m + 1)
        let b₁ (q : Z) := (B.chart i).symm q.1.val q.2.1
        let b₂ (q : Z) := (B.chart i).symm q.1.val q.2.2
        have hc₁ : Continuous (fun q : Z => (⟨q.1.val, b₁ q⟩ : TotalSpace (Euclidean (m + 1)) E)) :=
          (B.chart i).continuousOn_symm.comp_continuous
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.fst)
            (fun q => ⟨q.1.property, Set.mem_univ _⟩)
        have hc₂ : Continuous (fun q : Z => (⟨q.1.val, b₂ q⟩ : TotalSpace (Euclidean (m + 1)) E)) :=
          (B.chart i).continuousOn_symm.comp_continuous
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd)
            (fun q => ⟨q.1.property, Set.mem_univ _⟩)
        simp only [LinearMap.sum_apply]
        apply continuous_finsetSum
        intro j _
        exact continuous_sameFibrePairing (A j)
          (fun q : Z => ⟨q.1.val, d.fiber q.1.val (b₂ q) j⟩)
          (fun q => d.fiber q.1.val (b₁ q) j)
          ((continuous_apply j).comp (d.inducing.continuous.comp hc₂))
          ((continuous_apply j).comp (d.inducing.continuous.comp hc₁)) }
  have hmetric (x : X) (a b : E x) :
      D.metric x a b = ∑ j, (A j).metric x (d.fiber x a j) (d.fiber x b j) := by
    simp only [D, LinearMap.sum_apply]
    rfl
  let fr (j : Fin (m + 1)) (i : X) (x : U.sets i) : E x.val :=
    (d.fiber x.val).symm (Pi.single j ((T j).frame 0 i x))
  let P : LineSplitting D X :=
    { line := fun j => (T j).line 0
      frame := fr
      unit := by
        intro j i x
        rw [hmetric]
        simp only [fr, LinearEquiv.apply_symm_apply]
        rw [Finset.sum_eq_single j]
        · simpa only [Pi.single_eq_same] using (T j).unit 0 i x
        · intro k _ hk
          simp [Pi.single_eq_of_ne hk]
        · simp
      continuous_frame := by
        intro j i
        apply d.inducing.continuous_iff.mpr
        apply continuous_pi
        intro k
        by_cases hk : k = j
        · subst k
          simpa only [Function.comp_def, fr, LinearEquiv.apply_symm_apply, Pi.single_eq_same] using
            (T j).continuous_frame 0 i
        · change Continuous (fun x : U.sets i =>
            (⟨x.val, d.fiber x.val (fr j i x) k⟩ : TotalSpace (Euclidean 1) (L k)))
          simp only [fr, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hk]
          exact (metric_zero_continuous (A k)).comp continuous_subtype_val
      change_frame := by
        intro j i k x hi hk
        change (d.fiber x).symm (Pi.single j ((T j).frame 0 k ⟨x, hk⟩)) =
          (((T j).line 0).g i k x : ℝ) • (d.fiber x).symm (Pi.single j ((T j).frame 0 i ⟨x, hi⟩))
        rw [(T j).change_frame 0 i k x hi hk, Pi.single_smul, map_smul]
      orthogonal := by
        intro j k hjk i l x hi hl
        rw [hmetric]
        simp only [fr, LinearEquiv.apply_symm_apply]
        apply Finset.sum_eq_zero
        intro d _
        by_cases h : d = j
        · subst d
          simp [Pi.single_eq_of_ne hjk]
        · simp [Pi.single_eq_of_ne h]
      spans := by
        intro x i hi
        apply top_unique
        intro b _
        let W : Submodule ℝ (E x) :=
          Submodule.span ℝ (Set.range fun j => (fr j (i j) ⟨x, hi j⟩ : E x))
        change b ∈ W
        let e := d.fiber x
        have hu (j : Fin (m + 1)) : (T j).frame 0 (i j) ⟨x, hi j⟩ ≠ 0 := by
          intro hz
          have h := (T j).unit 0 (i j) ⟨x, hi j⟩
          simp [hz] at h
        have hsum : b = ∑ j, e.symm (Pi.single j (e b j)) := by
          rw [← map_sum]
          apply e.injective
          rw [e.apply_symm_apply]
          funext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp
          · intro k _ h
            simp [Pi.single_eq_of_ne (Ne.symm h)]
          · simp
        rw [hsum]
        apply Submodule.sum_mem
        intro j _
        obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (line_finrank (A j) x)
          (hu j) (e b j)
        rw [← hc, Pi.single_smul, map_smul]
        exact W.smul_mem c (Submodule.subset_span ⟨j, rfl⟩) }
  rw [totalClass_metric_independent natural natural B D, split_orthogonal relation D P]
  congr 1
  apply congrArg List.ofFn
  funext j
  have ht := split_orthogonal lineRelation (A j) (T j)
  rw [totalClass_line, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at ht
  exact ht.symm

theorem splitEulerFormula_conditional
    (relation : eulerRelation_type.{u,v}) (lineRelation : eulerRelation_type.{u,w})
    (natural : whitneyNatural_type.{u,v,v}) (line : whitneyLine_type.{u,w}) :
    Specs.splitEulerFormula_type.{u,v,w} :=
  splitEulerFormula_of_splitFormula line (splitFormula_conditional relation lineRelation natural)

end SplitLines

end JointGeometry.WhitneySum

universe v8_closure_0d25567756539251_u0 v8_closure_0d25567756539251_u1 v8_closure_0d25567756539251_u2 v8_closure_0d25567756539251_u3
theorem _root_.«JointGeometry».«WhitneySum».«directSum» : _root_.«JointGeometry».«WhitneySum».«Specs».«directSum_type».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u2, v8_closure_0d25567756539251_u3} :=
  @_root_.«JointGeometry».«WhitneySum».«directSum_conditional».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u2, v8_closure_0d25567756539251_u3} (@_root_.«JointGeometry».«Flags».«eulerRelation».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«eulerRelation».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u2}) (@_root_.«JointGeometry».«Flags».«eulerRelation».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u3}) (@_root_.«JointGeometry».«Flags».«flagInjective».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«flagInjective».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u2}) (@_root_.«JointGeometry».«Flags».«flagSplitting».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«flagSplitting».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u2}) (@_root_.«JointGeometry».«Flags».«whitneyNatural».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«whitneyNatural».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u2, v8_closure_0d25567756539251_u2}) (@_root_.«JointGeometry».«Flags».«whitneyNatural».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u3, v8_closure_0d25567756539251_u3})
theorem _root_.«JointGeometry».«WhitneySum».«splitEulerFormula» : _root_.«JointGeometry».«WhitneySum».«Specs».«splitEulerFormula_type».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u2} :=
  @_root_.«JointGeometry».«WhitneySum».«splitEulerFormula_conditional».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u2} (@_root_.«JointGeometry».«Flags».«eulerRelation».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«eulerRelation».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u2}) (@_root_.«JointGeometry».«Flags».«whitneyNatural».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«whitneyLine».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u2})
theorem _root_.«JointGeometry».«WhitneySum».«splitFormula» : _root_.«JointGeometry».«WhitneySum».«Specs».«splitFormula_type».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u2} :=
  @_root_.«JointGeometry».«WhitneySum».«splitFormula_conditional».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u2} (@_root_.«JointGeometry».«Flags».«eulerRelation».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«eulerRelation».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u2}) (@_root_.«JointGeometry».«Flags».«whitneyNatural».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u1})
theorem _root_.«JointGeometry».«WhitneySum».«stabilization» : _root_.«JointGeometry».«WhitneySum».«Specs».«stabilization_type».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u2, v8_closure_0d25567756539251_u3} :=
  @_root_.«JointGeometry».«WhitneySum».«stabilization_conditional».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u2, v8_closure_0d25567756539251_u3} (@_root_.«JointGeometry».«Flags».«eulerRelation».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«eulerRelation».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u2}) (@_root_.«JointGeometry».«Flags».«eulerRelation».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u3}) (@_root_.«JointGeometry».«Flags».«flagInjective».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«flagInjective».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u2}) (@_root_.«JointGeometry».«Flags».«flagSplitting».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«flagSplitting».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u2}) (@_root_.«JointGeometry».«Flags».«whitneyNatural».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«whitneyNatural».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u2, v8_closure_0d25567756539251_u2}) (@_root_.«JointGeometry».«Flags».«whitneyNatural».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u3, v8_closure_0d25567756539251_u3})
theorem _root_.«JointGeometry».«WhitneySum».«trivial» : _root_.«JointGeometry».«WhitneySum».«Specs».«trivial_type».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1} :=
  @_root_.«JointGeometry».«WhitneySum».«trivial_conditional».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1} (@_root_.«JointGeometry».«Flags».«eulerRelation».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1}) (@_root_.«JointGeometry».«Flags».«whitneyNatural».{v8_closure_0d25567756539251_u0, v8_closure_0d25567756539251_u1, v8_closure_0d25567756539251_u1})
theorem _root_.«JointGeometry».«WhitneySum».«zero» : _root_.«JointGeometry».«WhitneySum».«Specs».«zero_type».{v8_closure_0d25567756539251_u0} :=
  @_root_.«JointGeometry».«WhitneySum».«zero_conditional».{v8_closure_0d25567756539251_u0}
