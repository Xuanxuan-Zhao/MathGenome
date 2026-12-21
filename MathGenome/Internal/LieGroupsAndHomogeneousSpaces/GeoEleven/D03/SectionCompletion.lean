import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.SectionCompletion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.BundleSectionSpace
import Mathlib.Topology.PartitionOfUnity

open Set MeasureTheory Topology Function Filter
open scoped Manifold ContDiff

noncomputable section

namespace GeoEleven.D03.SectionCompletion

open Specs.GeoEleven.D03.BundleSectionSpace Specs.GeoEleven.D03.SectionCompletion
open private read_on fiberNorm_read memLp_pieces from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.BundleSectionSpace

variable {B W : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [SecondCountableTopology W]
  {F : B → Type*} [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
  {m : ∀ b, F b → F b → ℂ} {I : Type*} (A : Atlas W m I) (ν : Measure B)
  {ι : Type*} [Fintype ι] (P : Partition A ι)

omit [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology W] in
private theorem read_continuousOn (s : continuousSections A) (i : I) :
    ContinuousOn ((A.chart i).read s.val) (A.chart i).domain := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (s.property i).congr fun b => (read_on _ _ _ b.property).symm

omit [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology W] in
private theorem fiberNorm_continuous (s : continuousSections A) :
    Continuous (fiberNorm (m := m) s.val) := by
  apply continuous_of_cover_nhds (s := fun i => (A.chart i).domain)
  · intro b
    obtain ⟨i, hi⟩ := A.cover b
    exact ⟨i, (A.chart i).domain.isOpen.mem_nhds hi⟩
  · intro i
    exact (read_continuousOn A s i).norm.congr fun _ hb => (fiberNorm_read _ _ hb).symm

private theorem continuous_squareIntegrable [CompactSpace B] [IsFiniteMeasure ν]
    (s : continuousSections A) : SquareIntegrable A ν s.val := by
  refine ⟨fun i => (read_continuousOn A s i).aestronglyMeasurable
    (A.chart i).domain.isOpen.measurableSet, ?_⟩
  exact ((fiberNorm_continuous A s).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [SecondCountableTopology W] in
private theorem eq_of_ae_section [ν.IsOpenPosMeasure] {s t : continuousSections A}
    (h : ∀ᵐ b ∂ν, s.val b = t.val b) : s = t := by
  apply Subtype.ext
  funext b
  obtain ⟨i, hi⟩ := A.cover b
  have hread : (A.chart i).read s.val =ᵐ[ν.restrict (A.chart i).domain]
      (A.chart i).read t.val := by
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (A.chart i).domain.isOpen.measurableSet]
      with x hx hmem
    simp only [read_on _ _ _ hmem, hx]
  have he := Measure.eqOn_open_of_ae_eq hread (A.chart i).domain.isOpen
    (read_continuousOn A s i) (read_continuousOn A t i) hi
  apply ((A.chart i).coord ⟨b, hi⟩).injective
  simpa only [read_on _ _ _ hi] using he

private def cutSection (i : I) (ψ : B → ℝ) (f : B → W) (b : B) : F b :=
  open Classical in
  if h : b ∈ (A.chart i).domain then
    ((A.chart i).coord ⟨b, h⟩).symm ((ψ b : ℂ) • f b)
  else 0

omit [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology W] in
private theorem cutSection_continuous (i : I) (ψ : C(B, ℝ)) {f : B → W}
    (hf : Continuous f) (hψ : tsupport ψ ⊆ (A.chart i).domain) :
    cutSection A i ψ f ∈ continuousSections A := by
  intro j
  let U := (A.chart i).domain
  let V := (A.chart j).domain
  let D : Set B := U ∩ V
  let g : V → W := fun b => (A.chart j).coord b (cutSection A i ψ f b)
  change Continuous g
  let S : Bool → Set V := fun k => if k then Subtype.val ⁻¹' (U : Set B)
    else Subtype.val ⁻¹' (tsupport ψ)ᶜ
  apply continuous_of_cover_nhds (s := S)
  · intro b
    by_cases hb : b.val ∈ U
    · exact ⟨true, (U.isOpen.preimage continuous_subtype_val).mem_nhds hb⟩
    · exact ⟨false, ((isClosed_tsupport _).isOpen_compl.preimage
        continuous_subtype_val).mem_nhds (fun h => hb (hψ h))⟩
  · intro k
    cases k
    · apply (continuousOn_const : ContinuousOn (fun _ : V => (0 : W)) (S false)).congr
      intro b hb
      have hz : ψ b.val = 0 := image_eq_zero_of_notMem_tsupport hb
      simp [g, cutSection, hz]
    · rw [continuousOn_iff_continuous_domRestrict]
      let p : S true → D := fun b => ⟨b.val.val, b.property, b.val.property⟩
      have hp : Continuous p := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have hc : Continuous (fun b : B => (ψ b : ℂ) • f b) :=
        (Complex.continuous_ofReal.comp ψ.continuous).smul hf
      apply ((A.continuous_transition i j).comp
        (hp.prodMk (hc.comp (continuous_subtype_val.comp continuous_subtype_val)))).congr
      intro b
      have hb : b.val.val ∈ (A.chart i).domain := b.property
      simp [g, cutSection, hb, p]

omit [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology W] in
private theorem read_smul (i : I) (ψ : B → ℂ) (s : ∀ b, F b) (b : B) :
    (A.chart i).read (fun x => ψ x • s x) b = ψ b • (A.chart i).read s b := by
  by_cases hb : b ∈ (A.chart i).domain
  · simp only [read_on _ _ _ hb, map_smul]
  · simp [Chart.read, hb]

include P in
private theorem weight_squareIntegrable (ψ : C(B, ℝ)) (hψ : ∀ b, ψ b ∈ Icc (0 : ℝ) 1)
    {s : ∀ b, F b} (hs : SquareIntegrable A ν s) :
    SquareIntegrable A ν (fun b => (ψ b : ℂ) • s b) := by
  rw [memLp_pieces A ν P] at hs ⊢
  intro i
  have he : (A.chart (P.index i)).read (fun b => (ψ b : ℂ) • s b) =
      fun b => (ψ b : ℂ) • (A.chart (P.index i)).read s b := funext (read_smul A (P.index i) (fun b => (ψ b : ℂ)) s)
  rw [he]
  apply (hs i).of_le ((Complex.continuous_ofReal.comp ψ.continuous).aestronglyMeasurable.smul
    (hs i).aestronglyMeasurable)
  exact Eventually.of_forall fun b => by
    change ‖(ψ b : ℂ) • (A.chart (P.index i)).read s b‖ ≤ ‖(A.chart (P.index i)).read s b‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ b).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ b).2

omit [SecondCountableTopology W] in
private theorem read_memLp (s : ∀ b, F b) (hs : SquareIntegrable A ν s) (i : I) :
    MemLp ((A.chart i).read s) 2 ν := by
  let U := (A.chart i).domain
  let f := (A.chart i).read s
  have he : (U : Set B).indicator f = f := by
    funext b
    by_cases hb : b ∈ (A.chart i).domain
    · exact indicator_of_mem hb f
    · rw [indicator_of_notMem hb]
      simp [f, Chart.read, hb]
  have hm : AEStronglyMeasurable f ν := by
    rw [← he]
    exact (aestronglyMeasurable_indicator_iff U.isOpen.measurableSet).mpr (hs.1 i)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply hs.2.mono' (hm.norm.pow 2)
  exact Eventually.of_forall fun b => by
    change ‖‖f b‖ ^ 2‖ ≤ (fiberNorm (m := m) s b) ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hb : b ∈ U
    · exact le_of_eq (congrArg (fun r : ℝ => r ^ 2) (fiberNorm_read (A.chart i) s hb))
    · have hf : f b = 0 := by simp [f, Chart.read, show b ∉ (A.chart i).domain from hb]
      simp only [hf, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity

variable [CompleteSpace W]

private def represent (s : ∀ b, F b) (hs : SquareIntegrable A ν s) : L2 A ν P :=
  ((GeoEleven.D03.BundleSectionSpace.sectionSpace A ν P).2.1 s |>.mp hs).choose

private theorem represents_represent (s : ∀ b, F b) (hs : SquareIntegrable A ν s) :
    Represents (represent A ν P s hs) s :=
  ((GeoEleven.D03.BundleSectionSpace.sectionSpace A ν P).2.1 s |>.mp hs).choose_spec

private theorem rep_eq {x y : L2 A ν P} {s : ∀ b, F b} (hx : Represents x s)
    (hy : Represents y s) : x = y :=
  ((GeoEleven.D03.BundleSectionSpace.sectionSpace A ν P).2.2.2.1 x y s s hx hy).1.mpr
    (Eventually.of_forall fun _ => rfl)

omit [SecondCountableTopology W] [Fintype ι] [CompleteSpace W] in
private theorem rep_sub {x y : L2 A ν P} {s t : ∀ b, F b} (hx : Represents x s)
    (hy : Represents y t) : Represents (x - y) (s - t) := by
  intro i
  filter_upwards [Lp.coeFn_sub (x i) (y i), hx i, hy i, ae_restrict_mem (P.measurable i)]
    with b hab hb hc hd
  have hp := P.subset i hd
  rw [show (x - y) i = x i - y i from rfl, hab]
  simp only [Pi.sub_apply, hb, hc, read_on _ _ _ hp, Pi.sub_apply, map_sub]

private theorem rep_sum {κ : Type*} (S : Finset κ) {x : κ → L2 A ν P} {s : κ → ∀ b, F b}
    (hr : ∀ i, Represents (x i) (s i)) : Represents (∑ i ∈ S, x i) (∑ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro i
    filter_upwards [Lp.coeFn_zero W 2 (ν.restrict (P.piece i)),
      ae_restrict_mem (P.measurable i)] with b hb hc
    change (0 : Lp W 2 (ν.restrict (P.piece i))) b = _
    simpa only [read_on _ _ _ (P.subset i hc), Pi.zero_apply, map_zero] using hb
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (GeoEleven.D03.BundleSectionSpace.sectionSpace A ν P).2.2.2.2.1 _ _ _ _ (hr i) ih

variable [CompactSpace B] [IsFiniteMeasure ν]

private def sectionMap : continuousSections A →ₗ[ℂ] L2 A ν P where
  toFun s := represent A ν P s.val (continuous_squareIntegrable A ν s)
  map_add' s t := by
    apply rep_eq A ν P (represents_represent A ν P _ _)
    exact (GeoEleven.D03.BundleSectionSpace.sectionSpace A ν P).2.2.2.2.1 _ _ _ _
      (represents_represent A ν P _ _) (represents_represent A ν P _ _)
  map_smul' c s := by
    apply rep_eq A ν P (represents_represent A ν P _ _)
    exact (GeoEleven.D03.BundleSectionSpace.sectionSpace A ν P).2.2.2.2.2 _ _
      (represents_represent A ν P _ _) c

private theorem sectionMap_rep (s : continuousSections A) :
    Represents (sectionMap A ν P s) s.val :=
  represents_represent A ν P s.val (continuous_squareIntegrable A ν s)

omit [CompactSpace B] [IsFiniteMeasure ν] in
private theorem rep_norm {x : L2 A ν P} {s : ∀ b, F b} (h : Represents x s) :
    ‖x‖ ^ 2 = ∫ b, (fiberNorm (m := m) s b) ^ 2 ∂ν :=
  ((GeoEleven.D03.BundleSectionSpace.sectionSpace A ν P).2.2.2.1 x x s s h h).2.2.2


private theorem weight_mem_closure [T2Space B] [ν.WeaklyRegular]
    (i : I) (ψ : C(B, ℝ)) (hψ : ∀ b, ψ b ∈ Icc (0 : ℝ) 1)
    (hU : tsupport ψ ⊆ (A.chart i).domain)
    (s : ∀ b, F b) (hs : SquareIntegrable A ν s) :
    represent A ν P _ (weight_squareIntegrable A ν P ψ hψ hs) ∈
      closure (range (sectionMap A ν P)) := by
  let f := (A.chart i).read s
  let t : ∀ b, F b := fun b => (ψ b : ℂ) • s b
  let x := represent A ν P t (weight_squareIntegrable A ν P ψ hψ hs)
  have hx : Represents x t := represents_represent A ν P _ _
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hε' : 0 < ε ^ 2 / 2 := by positivity
  have hf : MemLp f (ENNReal.ofReal 2) ν := by
    norm_num
    exact read_memLp A ν s hs i
  obtain ⟨g, hg, hgp⟩ :=
    hf.exists_boundedContinuous_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) hε'
  have hg' : (∫ b, ‖f b - g b‖ ^ (2 : ℕ) ∂ν) ≤ ε ^ 2 / 2 := by
    simpa only [Real.rpow_two] using hg
  let u : continuousSections A :=
    ⟨cutSection A i ψ g, cutSection_continuous A i ψ g.continuous hU⟩
  let y := sectionMap A ν P u
  have hr : Represents (x - y) (t - u.val) :=
    rep_sub A ν P hx (sectionMap_rep A ν P u)
  have hInt := ((GeoEleven.D03.BundleSectionSpace.sectionSpace A ν P).2.1 _).mpr
    ⟨x - y, hr⟩ |>.2
  have hfg : MemLp (f - (g : B → W)) 2 ν := by
    have hc := hf.sub hgp
    norm_num at hc
    exact hc
  have hInt' := (memLp_two_iff_integrable_sq_norm hfg.aestronglyMeasurable).mp hfg
  have hle (b : B) : (fiberNorm (m := m) (t - u.val) b) ^ 2 ≤ ‖f b - g b‖ ^ 2 := by
    by_cases hb : b ∈ (A.chart i).domain
    · rw [← fiberNorm_read (A.chart i) _ hb, read_on _ _ _ hb]
      have he : (A.chart i).coord ⟨b, hb⟩ ((t - u.val) b) =
          (ψ b : ℂ) • (f b - g b) := by
        simp only [Pi.sub_apply, t, u, cutSection, dite_eq_left hb, map_sub, map_smul,
          LinearEquiv.apply_symm_apply, f, read_on _ _ _ hb, smul_sub]
      rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ b).1]
      exact pow_le_pow_left₀ (mul_nonneg (hψ b).1 (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (hψ b).2) 2
    · have hz : ψ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => hb (hU h))
      obtain ⟨j, hj⟩ := A.cover b
      rw [← fiberNorm_read (A.chart j) _ hj, read_on _ _ _ hj]
      simp [t, u, cutSection, hb, hz]
  have hn : ‖x - y‖ ^ 2 ≤ ε ^ 2 / 2 := by
    rw [rep_norm A ν P hr]
    exact (integral_mono hInt hInt' hle).trans hg'
  refine ⟨y, ⟨u, rfl⟩, ?_⟩
  change dist x y < ε
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

private theorem sectionMap_dense [T2Space B] [ν.WeaklyRegular] :
    DenseRange (sectionMap A ν P) := by
  classical
  let U (i : ι) : Set B := (A.chart (P.index i)).domain
  have hcover : (univ : Set B) ⊆ ⋃ i, U i := by
    rw [← P.cover]
    exact iUnion_mono P.subset
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    (s := (univ : Set B)) isClosed_univ U (fun i => (A.chart (P.index i)).domain.isOpen)
      (locallyFinite_of_finite U) hcover
  intro x
  obtain ⟨s, hs, hr⟩ := (GeoEleven.D03.BundleSectionSpace.sectionSpace A ν P).2.2.1 x
  let s' (i : ι) (b : B) := (ρ i b : ℂ) • s b
  have hweights (i : ι) (b : B) : ρ i b ∈ Icc (0 : ℝ) 1 :=
    ⟨ρ.nonneg i b, ρ.le_one i b⟩
  let x' (i : ι) := represent A ν P (s' i)
    (weight_squareIntegrable A ν P (ρ i) (hweights i) hs)
  have hr' (i : ι) : Represents (x' i) (s' i) := represents_represent A ν P _ _
  have he : (∑ i, s' i) = s := by
    funext b
    simp only [Finset.sum_apply, s', ← Finset.sum_smul, ← Complex.ofReal_sum]
    have h := ρ.sum_eq_one (mem_univ b)
    rw [finsum_eq_sum_of_fintype] at h
    rw [h, Complex.ofReal_one, one_smul]
  have hsum : (∑ i, x' i) = x := by
    have h := rep_sum A ν P Finset.univ hr'
    rw [he] at h
    exact rep_eq A ν P h hr
  let R := (sectionMap A ν P).range.topologicalClosure
  have hR : (R : Set (L2 A ν P)) = closure (range (sectionMap A ν P)) :=
    Submodule.topologicalClosure_coe _
  rw [← hR, ← hsum]
  exact R.sum_mem fun i _ => show x' i ∈ (R : Set (L2 A ν P)) by
    rw [hR]
    exact weight_mem_closure A ν P (P.index i) (ρ i) (hweights i) (hρ i) s hs

theorem sectionCompletion : sectionCompletionType := by
  intro B W _ _ _ _ _ _ _ _ _ F _ _ m I A ν _ _ _ ι _ P
  refine ⟨inferInstance, sectionMap A ν P, ?_, sectionMap_dense A ν P, fun s => ?_⟩
  · intro s t h
    apply eq_of_ae_section A ν
    exact ((GeoEleven.D03.BundleSectionSpace.sectionSpace A ν P).2.2.2.1 _ _ _ _
      (sectionMap_rep A ν P s) (sectionMap_rep A ν P t)).1.mp h
  · exact ⟨sectionMap_rep A ν P s, rep_norm A ν P (sectionMap_rep A ν P s)⟩

open Specs.GeoEleven.AssociatedBundle Specs.GeoEleven.EquivariantBundles
open Specs.GeoEleven.D03.HomogeneousHermitian
open _root_.AN06.Groups

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem homogeneousSectionCompletion : homogeneousSectionCompletionType := by
  intro D G W _ _ _ _ _ _ _ _ _ _ _ H hH _ _ _ σ _ μ hHaar hμ
  let := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, D) ∞
  let ν := μ.map (proj H)
  let : SecondCountableTopology W :=
    (stdOrthonormalBasis ℂ W).repr.toHomeomorph.secondCountableTopology
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  let : T2Space (G ⧸ H) := GeoEleven.C03.t2Space_coset H hH
  let : SecondCountableTopology (G ⧸ H) := GeoEleven.C03.secondCountableTopology_coset H
  have hp : Continuous (proj H : G → G ⧸ H) := QuotientGroup.continuous_mk
  let : ν.IsOpenPosMeasure := hp.isOpenPosMeasure_map QuotientGroup.mk_surjective
  obtain ⟨hover, A, M, m, C, hC, hprob, n, P, htest, hspace⟩ :=
    GeoEleven.D03.BundleSectionSpace.homogeneousSectionSpace (D := D) H hH σ μ
  let := A
  let := M
  let : IsProbabilityMeasure ν := hprob
  exact ⟨hover, A, M, m, C, hC, hprob, n, P, htest, hspace,
    sectionCompletion C ν P⟩

end GeoEleven.D03.SectionCompletion
