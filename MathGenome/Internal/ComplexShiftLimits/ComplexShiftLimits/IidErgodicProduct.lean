import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.IidErgodicProduct
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MeanProjection
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open Function MeasureTheory Set ProbabilityTheory
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal Topology

namespace ComplexShiftLimits.IidErgodicProduct

open Specs

variable {B A : Type*} [MeasurableSpace B] [MeasurableSpace A]
variable {μ : Measure B} {ν : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private instance : IsProbabilityMeasure (law μ ν) :=
  inferInstanceAs (IsProbabilityMeasure (μ.prod (Measure.infinitePi (fun _ : ℤ => ν))))

omit [IsProbabilityMeasure μ] in
private theorem fstPreserves : MeasurePreserving
    (Prod.fst : B × (ℤ → A) → B) (law μ ν) μ := by
  refine ⟨measurable_fst, ?_⟩
  simp [law]

private theorem memLp_of_bounded {X : Type*} [MeasurableSpace X]
    {η : Measure X} [IsFiniteMeasure η] {f : X → ℂ} (hf : BoundedMeasurable f) :
    MemLp f 2 η := by
  obtain ⟨C, hC⟩ := hf.2
  exact MemLp.of_bound hf.1.aestronglyMeasurable C (ae_of_all _ hC)

private theorem integral_tensor (s : Finset ℤ) (g : ℤ → A → ℂ)
    (hg : ∀ i ∈ s, Measurable (g i)) :
    (∫ x, ∏ i ∈ s, g i (x i) ∂Measure.infinitePi (fun _ : ℤ => ν)) =
      ∏ i ∈ s, ∫ y, g i y ∂ν := by
  classical
  let G : (s → A) → ℂ := fun x => ∏ i : s, g i (x i)
  have hG : Measurable G :=
    Finset.measurable_prod _ fun i _ => (hg i i.property).comp (measurable_pi_apply i)
  calc
    _ = ∫ x, G (s.restrict x) ∂Measure.infinitePi (fun _ : ℤ => ν) := by
      congr 1
      funext x
      exact (Finset.prod_attach s (fun i => g i (x i))).symm
    _ = ∫ x, G x ∂Measure.pi (fun _ : s => ν) :=
      integral_restrict_infinitePi (fun _ : ℤ => ν) hG.aestronglyMeasurable
    _ = _ := by
      rw [show G = fun x => ∏ i : s, g i (x i) from rfl, integral_fintype_prod_eq_prod]
      exact Finset.prod_attach s (fun i => ∫ y, g i y ∂ν)

private theorem tensor_inner_zero {s t : Finset ℤ} (hst : s ≠ t)
    {v u : Lp ℂ 2 (law μ ν)} (hv : Tensor μ ν s v) (hu : Tensor μ ν t u) :
    ⟪v, u⟫_ℂ = 0 := by
  classical
  obtain ⟨b, f, _, hf, hv⟩ := hv
  obtain ⟨c, g, _, hg, hu⟩ := hu
  let F : ℤ → A → ℂ := fun i y => if i ∈ s then conj (f i y) else 1
  let G : ℤ → A → ℂ := fun i y => if i ∈ t then g i y else 1
  let H : ℤ → A → ℂ := fun i y => F i y * G i y
  have hH (i : ℤ) : Measurable (H i) := by
    have hF : Measurable (F i) := by
      by_cases hi : i ∈ s
      · have hc : Measurable (fun y => conj (f i y)) :=
          Complex.continuous_conj.measurable.comp (hf i hi).1.1
        rwa [show F i = (fun y => conj (f i y)) by funext y; simp [F, hi]]
      · simp [F, hi]
    have hG : Measurable (G i) := by
      by_cases hi : i ∈ t
      · simpa [G, hi] using (hg i hi).1.1
      · simp [G, hi]
    exact hF.mul hG
  have hFprod (x : ℤ → A) :
      (∏ i ∈ s ∪ t, F i (x i)) = conj (∏ i ∈ s, f i (x i)) := by
    rw [← Finset.prod_subset (Finset.subset_union_left : s ⊆ s ∪ t)
      (fun i _ hi => show F i (x i) = 1 by simp [F, hi]), map_prod]
    exact Finset.prod_congr rfl fun i hi => by simp [F, hi]
  have hGprod (x : ℤ → A) :
      (∏ i ∈ s ∪ t, G i (x i)) = ∏ i ∈ t, g i (x i) := by
    rw [← Finset.prod_subset (Finset.subset_union_right : t ⊆ s ∪ t)
      (fun i _ hi => show G i (x i) = 1 by simp [G, hi])]
    exact Finset.prod_congr rfl fun i hi => by simp [G, hi]
  have hz : (∏ i ∈ s ∪ t, ∫ y, H i y ∂ν) = 0 := by
    have hex : (∃ i ∈ s, i ∉ t) ∨ (∃ i ∈ t, i ∉ s) := by
      by_contra! hn
      exact hst (Finset.Subset.antisymm hn.1 hn.2)
    rcases hex with ⟨i, hi, hn⟩ | ⟨i, hi, hn⟩
    · apply Finset.prod_eq_zero (Finset.mem_union_left t hi)
      simp [H, F, G, hi, hn, integral_conj, (hf i hi).2]
    · apply Finset.prod_eq_zero (Finset.mem_union_right s hi)
      simp [H, F, G, hi, hn, (hg i hi).2]
  rw [L2.inner_def]
  calc
    _ = ∫ x : B × (ℤ → A),
        (conj (b x.1) * c x.1) * ∏ i ∈ s ∪ t, H i (x.2 i) ∂law μ ν := by
      apply integral_congr_ae
      filter_upwards [hv, hu] with x hxv hxu
      rw [hxv, hxu, RCLike.inner_apply, show
        (∏ i ∈ s ∪ t, H i (x.2 i)) =
          (∏ i ∈ s ∪ t, F i (x.2 i)) * (∏ i ∈ s ∪ t, G i (x.2 i))
        from Finset.prod_mul_distrib, hFprod, hGprod, map_mul]
      ring
    _ = 0 := by
      calc
        _ = (∫ y, conj (b y) * c y ∂μ) *
            (∫ x, ∏ i ∈ s ∪ t, H i (x i) ∂Measure.infinitePi (fun _ : ℤ => ν)) :=
          integral_prod_mul (fun y => conj (b y) * c y) (fun (x : ℤ → A) => ∏ i ∈ s ∪ t, H i (x i))
        _ = 0 := by rw [integral_tensor _ _ (fun i _ => hH i), hz, mul_zero]

theorem orthogonalSupports : OrthogonalSupports := by
  intro B A _ _ μ ν _ _ s t hst
  change (Submodule.span ℂ {v | Tensor μ ν s v}).closure ≤ (support μ ν t)ᗮ
  apply Submodule.closure_le.mpr
  change Submodule.span ℂ {v | Tensor μ ν s v} ≤
    ((Submodule.span ℂ {v | Tensor μ ν t v}).topologicalClosure)ᗮ
  rw [Submodule.orthogonal_closure, ← Submodule.isOrtho_iff_le, Submodule.isOrtho_span]
  intro v hv u hu
  exact tensor_inner_zero hst hv hu

private theorem closed_eq_top_of_indicators {X : Type*} [mX : MeasurableSpace X]
    {η : Measure X} [IsFiniteMeasure η] (K : ClosedSubmodule ℂ (Lp ℂ 2 η))
    {C : Set (Set X)} (hgen : mX = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (huniv : univ ∈ C)
    (hmem : ∀ s, s ∈ C → ∀ hs : MeasurableSet s,
      indicatorConstLp 2 hs (measure_ne_top η s) (1 : ℂ) ∈ K) : K = ⊤ := by
  apply ClosedSubmodule.orthogonal_injective
  change Kᗮ = (⊤ : ClosedSubmodule ℂ (Lp ℂ 2 η))ᗮ
  rw [ClosedSubmodule.top_orthogonal_eq_bot]
  apply le_antisymm _ bot_le
  intro v hv
  change v = 0
  have hInt : Integrable (v : X → ℂ) η :=
    (Lp.memLp v).integrable (by norm_num)
  have hzero (s : Set X) (hs : MeasurableSet s) (hsc : s ∈ C) : (∫ x in s, v x ∂η) = 0 := by
    rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top η s)]
    exact Submodule.inner_right_of_mem_orthogonal (hmem s hsc hs) hv
  have hall : ∀ s, MeasurableSet s → (∫ x in s, v x ∂η) = 0 := by
    refine MeasurableSpace.induction_on_inter (C := fun s _ => (∫ x in s, v x ∂η) = 0)
      hgen hpi (by simp) (fun s hs => hzero s (hgen ▸ MeasurableSpace.measurableSet_generateFrom hs) hs) ?_ ?_
    · intro s hs hz
      rw [setIntegral_compl hs hInt, ← setIntegral_univ, hzero univ .univ huniv, hz, sub_zero]
    · intro f hd hf hz
      rw [integral_iUnion hf hd hInt.integrableOn]
      simp [hz]
  exact Lp.ext ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero v (by norm_num) (by simp)
    (fun _ _ _ => hInt.integrableOn) (fun s hs _ => hall s hs)).trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := η)).symm)

private theorem bounded_const {X : Type*} [MeasurableSpace X] (c : ℂ) :
    BoundedMeasurable (fun _ : X => c) :=
  ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

private theorem bounded_mul {X : Type*} [MeasurableSpace X] {f g : X → ℂ}
    (hf : BoundedMeasurable f) (hg : BoundedMeasurable g) :
    BoundedMeasurable (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.mul hg.1, max 0 C * max 0 D, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (le_max_of_le_right (hC x)) (le_max_of_le_right (hD x))
    (norm_nonneg _) (le_max_left _ _)

private theorem bounded_sub_const {X : Type*} [MeasurableSpace X] {f : X → ℂ}
    (hf : BoundedMeasurable f) (c : ℂ) : BoundedMeasurable (fun x => f x - c) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1.sub measurable_const, C + ‖c‖, fun x =>
    (norm_sub_le (f x) c).trans (add_le_add_left (hC x) _)⟩

private theorem bounded_tensor (s : Finset ℤ) (b : B → ℂ) (g : ℤ → A → ℂ)
    (hb : BoundedMeasurable b) (hg : ∀ i ∈ s, BoundedMeasurable (g i)) :
    BoundedMeasurable (fun x : B × (ℤ → A) => b x.1 * ∏ i ∈ s, g i (x.2 i)) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    obtain ⟨C, hC⟩ := hb.2
    exact ⟨hb.1.comp measurable_fst, C, fun x => hC x.1⟩
  | insert i s hi ih =>
    have hi' := hg i (Finset.mem_insert_self i s)
    have h1 : BoundedMeasurable (fun x : B × (ℤ → A) => g i (x.2 i)) :=
      ⟨hi'.1.comp ((measurable_pi_apply i).comp measurable_snd),
        let ⟨C, hC⟩ := hi'.2
        ⟨C, fun x => hC _⟩⟩
    have h2 := ih b hb (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    convert bounded_mul h1 h2 using 1
    funext x
    rw [Finset.prod_insert hi]
    ring

private theorem partlyCentered_mem_sup (s r : Finset ℤ) (b : B → ℂ) (g : ℤ → A → ℂ)
    (hd : Disjoint r s) (hb : BoundedMeasurable b)
    (hr : ∀ i ∈ r, BoundedMeasurable (g i) ∧ ∫ y, g i y ∂ν = 0)
    (hs : ∀ i ∈ s, BoundedMeasurable (g i))
    (v : Lp ℂ 2 (law μ ν))
    (hv : (v : B × (ℤ → A) → ℂ) =ᵐ[law μ ν]
      fun x => b x.1 * ∏ i ∈ r ∪ s, g i (x.2 i)) :
    v ∈ ⨆ t : Finset ℤ, support μ ν t := by
  classical
  induction s using Finset.induction_on generalizing r b g v with
  | empty =>
    apply (le_iSup (support μ ν) r)
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b, g, hb, hr, by simpa using hv⟩)
  | insert i s hi ih =>
    let m := ∫ y, g i y ∂ν
    let f : ℤ → A → ℂ := Function.update g i (fun y => g i y - m)
    have hir : i ∉ r := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self _ _)
    have hdis : Disjoint r s := hd.mono_right (Finset.subset_insert _ _)
    have hdis' : Disjoint (insert i r) s := Finset.disjoint_insert_left.mpr ⟨hi, hdis⟩
    have hgi := hs i (Finset.mem_insert_self i s)
    have hfi : BoundedMeasurable (f i) := by
      simpa [f] using bounded_sub_const hgi m
    have hf_ne j (hj : j ≠ i) : f j = g j := Function.update_of_ne hj _ _
    have hcenter : (∫ y, f i y ∂ν) = 0 := by
      have hInt : Integrable (g i) ν :=
        (memLp_of_bounded (η := ν) hgi).integrable (by norm_num)
      simp [f, integral_sub hInt (integrable_const m), m]
    have hfr : ∀ j ∈ insert i r, BoundedMeasurable (f j) ∧ ∫ y, f j y ∂ν = 0 := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨hfi, hcenter⟩
      · rw [hf_ne j (ne_of_mem_of_not_mem hj hir)]
        exact hr j hj
    have hgs : ∀ j ∈ s, BoundedMeasurable (g j) :=
      fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have hfs : ∀ j ∈ s, BoundedMeasurable (f j) := by
      intro j hj
      rw [hf_ne j (ne_of_mem_of_not_mem hj hi)]
      exact hgs j hj
    let ufun : B × (ℤ → A) → ℂ := fun x =>
      b x.1 * ∏ j ∈ insert i r ∪ s, f j (x.2 j)
    let c : B → ℂ := fun y => b y * m
    let wfun : B × (ℤ → A) → ℂ := fun x => c x.1 * ∏ j ∈ r ∪ s, g j (x.2 j)
    have hc := bounded_mul hb (bounded_const m)
    have hu : MemLp ufun 2 (law μ ν) := memLp_of_bounded (bounded_tensor _ b f hb
      (fun j hj => (Finset.mem_union.mp hj).elim (fun h => (hfr j h).1) (hfs j)))
    have hw : MemLp wfun 2 (law μ ν) := memLp_of_bounded (bounded_tensor _ c g hc
      (fun j hj => (Finset.mem_union.mp hj).elim (fun h => (hr j h).1) (hgs j)))
    have hsum : v = hu.toLp ufun + hw.toLp wfun := by
      apply Lp.ext
      filter_upwards [hv, hu.coeFn_toLp, hw.coeFn_toLp,
        Lp.coeFn_add (hu.toLp ufun) (hw.toLp wfun)] with x hx hxu hxw hxa
      rw [hx, hxa, Pi.add_apply, hxu, hxw]
      have hnot : i ∉ r ∪ s := by simp [hir, hi]
      have hprod : (∏ j ∈ r ∪ s, f j (x.2 j)) = ∏ j ∈ r ∪ s, g j (x.2 j) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [hf_ne j (ne_of_mem_of_not_mem hj hnot)]
      simp only [ufun, wfun, c, Finset.union_insert, Finset.insert_union, Finset.prod_insert hnot,
        hprod, f, Function.update_self]
      ring
    rw [hsum]
    exact Submodule.add_mem _ (ih _ _ _ hdis' hb hfr hfs _ hu.coeFn_toLp)
      (ih _ _ _ hdis hc hr hgs _ hw.coeFn_toLp)

private theorem bounded_indicator {X : Type*} [MeasurableSpace X]
    {s : Set X} (hs : MeasurableSet s) :
    BoundedMeasurable (s.indicator fun _ => (1 : ℂ)) := by
  classical
  refine ⟨measurable_const.indicator hs, 1, fun x => ?_⟩
  by_cases hx : x ∈ s <;> simp [hx]

private theorem support_total :
    (⨆ s : Finset ℤ, support μ ν s) = ⊤ := by
  classical
  let C : Set (Set (ℤ → A)) := squareCylinders fun _ => {s : Set A | MeasurableSet s}
  have hC : (Set.univ : Set (ℤ → A)) ∈ C := by
    refine ⟨∅, fun _ => Set.univ, ?_, by simp⟩
    simp
  refine closed_eq_top_of_indicators _
    (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet
      generateFrom_squareCylinders isCountablySpanning_measurableSet
      ⟨fun _ => univ, fun _ => hC, by ext x; simp⟩).symm
    (MeasurableSpace.isPiSystem_measurableSet.prod
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        (fun _ => MeasurableSet.univ)))
    ⟨univ, MeasurableSet.univ, univ, hC, Set.univ_prod_univ⟩ ?_
  rintro _ ⟨d, hd, _, ⟨s, e, he, rfl⟩, rfl⟩ hD
  let b := d.indicator (fun _ => (1 : ℂ))
  let g := fun i => (e i).indicator (fun _ => (1 : ℂ))
  refine partlyCentered_mem_sup s ∅ b g (by simp) (bounded_indicator hd) (by simp)
    (fun i _ => bounded_indicator (he i (mem_univ i)))
    (indicatorConstLp 2 hD (measure_ne_top (law μ ν) _) 1) ?_
  apply (indicatorConstLp_coeFn (p := 2) (hs := hD) (μ := law μ ν) (c := (1 : ℂ))).mono
  intro x hx
  rw [hx, Finset.empty_union]
  by_cases hb : x.1 ∈ d
  · by_cases hg : ∀ i ∈ s, x.2 i ∈ e i
    · have hone : (∏ i ∈ s, g i (x.2 i)) = 1 :=
        Finset.prod_eq_one (fun i hi => Set.indicator_of_mem (hg i hi) _)
      simpa [b, hb, hone, Set.mem_pi] using hg
    · push Not at hg
      obtain ⟨i, hi, hxi⟩ := hg
      have hz : (∏ j ∈ s, g j (x.2 j)) = 0 :=
        Finset.prod_eq_zero hi (Set.indicator_of_notMem hxi _)
      have hx' : x.2 ∉ (s : Set ℤ).pi e := fun h => hxi (h i hi)
      simp [b, hb, hx', hz]
  · simp [b, hb]

private noncomputable def liftBase :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 (law μ ν) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ fstPreserves

private theorem mem_empty_iff (v : Lp ℂ 2 (law μ ν)) :
    v ∈ support μ ν ∅ ↔
      ∃ b : Lp ℂ 2 μ, (v : B × (ℤ → A) → ℂ) =ᵐ[law μ ν] fun x => b x.1 := by
  let L := liftBase (μ := μ) (ν := ν)
  let R : ClosedSubmodule ℂ (Lp ℂ 2 (law μ ν)) :=
    ⟨L.toLinearMap.range, L.isometry.isClosedEmbedding.isClosed_range⟩
  have hcoe (b : Lp ℂ 2 μ) : (L b : B × (ℤ → A) → ℂ) =ᵐ[law μ ν] fun x => b x.1 :=
    Lp.coeFn_compMeasurePreserving b fstPreserves
  have h₁ : support μ ν ∅ ≤ R := by
    apply Submodule.closure_le.mpr
    apply Submodule.span_le.mpr
    rintro u ⟨b, g, hb, _, hu⟩
    let hbl : MemLp b 2 μ := memLp_of_bounded hb
    refine ⟨hbl.toLp b, Lp.ext ?_⟩
    exact (hcoe _).trans ((fstPreserves (ν := ν)).quasiMeasurePreserving.ae_eq_comp hbl.coeFn_toLp) |>.trans
      (by simpa [Function.comp_def] using hu.symm)
  have h₂ : ∀ b : Lp ℂ 2 μ, L b ∈ support μ ν ∅ := by
    let K := (support μ ν ∅).comap L.toContinuousLinearMap
    have hK : K = ⊤ := by
      refine closed_eq_top_of_indicators K
        MeasurableSpace.generateFrom_measurableSet.symm MeasurableSpace.isPiSystem_measurableSet
        MeasurableSet.univ (fun s _ hs => ?_)
      change L (indicatorConstLp 2 hs (measure_ne_top μ s) 1) ∈ support μ ν ∅
      apply Submodule.le_topologicalClosure _
      apply Submodule.subset_span
      refine ⟨_, fun _ _ => 0, bounded_indicator hs, by simp, ?_⟩
      simpa [Function.comp_def] using (hcoe _).trans
        ((fstPreserves (ν := ν)).quasiMeasurePreserving.ae_eq_comp indicatorConstLp_coeFn)
    intro b
    change b ∈ K
    simp [hK]
  constructor
  · intro hv
    obtain ⟨b, rfl⟩ := h₁ hv
    exact ⟨b, hcoe b⟩
  · rintro ⟨b, hb⟩
    rw [Lp.ext (hb.trans (hcoe b).symm)]
    exact h₂ b

theorem supportDecomposition : SupportDecomposition := by
  intro B A _ _ μ ν _ _
  refine ⟨support_total, ?_, mem_empty_iff⟩
  let K := support μ ν ∅
  let L := ⨆ s : {s : Finset ℤ // s.Nonempty}, support μ ν s.1
  have hLK : L ≤ Kᗮ := iSup_le fun s =>
    orthogonalSupports μ ν (Finset.nonempty_iff_ne_empty.mp s.2)
  have hKL : K ≤ Lᗮ := by
    simpa using ClosedSubmodule.orthogonal_le hLK
  have htop : K ⊔ L = ⊤ := by
    apply le_antisymm le_top
    rw [← support_total (μ := μ) (ν := ν)]
    refine iSup_le fun s => ?_
    by_cases hs : s.Nonempty
    · exact (le_iSup (fun t : {s : Finset ℤ // s.Nonempty} => support μ ν t.1) ⟨s, hs⟩).trans le_sup_right
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact le_sup_left
  have hbot : Kᗮ ⊓ Lᗮ = ⊥ := by
    rw [ClosedSubmodule.inf_orthogonal, htop, ClosedSubmodule.top_orthogonal_eq_bot]
  apply ClosedSubmodule.orthogonal_injective
  change Lᗮ = (Kᗮ)ᗮ
  rw [ClosedSubmodule.orthogonal_orthogonal_eq]
  have heq := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (K₁ := K.toSubmodule) (K₂ := (Lᗮ).toSubmodule) hKL
  have hb : (Kᗮ).toSubmodule ⊓ (Lᗮ).toSubmodule = ⊥ :=
    congrArg ClosedSubmodule.toSubmodule hbot
  change (K : Submodule ℂ _) ⊔ ((Kᗮ).toSubmodule ⊓ (Lᗮ).toSubmodule) =
    (Lᗮ).toSubmodule at heq
  rw [hb, sup_bot_eq] at heq
  exact ClosedSubmodule.toSubmodule_injective heq.symm

private def translate (T : B → B) (d : ℤ) (x : B × (ℤ → A)) : B × (ℤ → A) :=
  (T x.1, fun i => x.2 (i + d))

private theorem noise_translate_preserves (d : ℤ) :
    MeasurePreserving (fun (x : ℤ → A) i => x (i + d))
      (Measure.infinitePi fun _ : ℤ => ν) (Measure.infinitePi fun _ : ℤ => ν) := by
  let e : ℤ ≃ ℤ := Equiv.addRight d
  refine ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (i + d)), ?_⟩
  have heq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ => A) e.symm) =
      (fun (x : ℤ → A) i => x (i + d)) := by
    funext x i
    rw [MeasurableEquiv.coe_piCongrLeft]
    calc
      _ = (Equiv.piCongrLeft (fun _ : ℤ => A) e.symm) x (e.symm (e i)) := by
        simp only [e.symm_apply_apply]
      _ = x (e i) := Equiv.piCongrLeft_apply_apply (fun _ : ℤ => A) e.symm x (e i)
  rw [← heq]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ => ν) e.symm
omit [IsProbabilityMeasure μ] in
private theorem translates_preserve {T : B → B} (hT : MeasurePreserving T μ μ) (d : ℤ) :
    MeasurePreserving (translate (A := A) T d) (law μ ν) (law μ ν) := by
  have hNoise := noise_translate_preserves (ν := ν) d
  refine ⟨hT.measurable.prodMap hNoise.measurable, ?_⟩
  change Measure.map (Prod.map T (fun x i => x (i + d))) (law μ ν) = law μ ν
  rw [law, ← Measure.map_prod_map _ _ hT.measurable hNoise.measurable, hT.map_eq, hNoise.map_eq]

theorem preserves : Preserves := by
  intro B A _ _ μ ν _ _ T hT
  exact translates_preserve hT 1

private noncomputable def pull {S : B × (ℤ → A) → B × (ℤ → A)}
    (h : MeasurePreserving S (law μ ν) (law μ ν)) :
    Lp ℂ 2 (law μ ν) →ₗᵢ[ℂ] Lp ℂ 2 (law μ ν) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem pull_mem_support {T : B → B} (hT : Measurable T) (d : ℤ)
    (h : MeasurePreserving (translate T d) (law μ ν) (law μ ν)) (s : Finset ℤ)
    {v : Lp ℂ 2 (law μ ν)} (hv : v ∈ support μ ν s) :
    pull h v ∈ support μ ν (s.map (Equiv.addRight d).toEmbedding) := by
  let e : ℤ ≃ ℤ := Equiv.addRight d
  let K := (support μ ν (s.map e.toEmbedding)).comap (pull h).toContinuousLinearMap
  apply (show support μ ν s ≤ K from ?_) hv
  apply Submodule.closure_le.mpr
  apply Submodule.span_le.mpr
  rintro u ⟨b, g, hb, hg, hu⟩
  change pull h u ∈ support μ ν (s.map e.toEmbedding)
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨b ∘ T, fun i => g (e.symm i), ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hb.2
    exact ⟨hb.1.comp hT, C, fun x => hC (T x)⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    simpa using hg j hj
  · refine (Lp.coeFn_compMeasurePreserving u h).trans ?_
    apply (h.quasiMeasurePreserving.ae_eq_comp hu).mono
    intro x hx
    simp only [Function.comp_apply, Finset.prod_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    exact hx

theorem shiftSupports : ShiftSupports := by
  intro B A _ _ μ ν _ _ T Tinv hT hTinv hInv h s
  let e : ℤ ≃ ℤ := Equiv.addRight 1
  let S := translate (A := A) T 1
  let R := translate (A := A) Tinv (-1)
  have hR : MeasurePreserving R (law μ ν) (law μ ν) :=
    translates_preserve hTinv (-1)
  have hRS : R ∘ S =ᵐ[law μ ν] id := by
    filter_upwards [(fstPreserves (ν := ν)).quasiMeasurePreserving.ae_eq_comp hInv] with x hx
    ext i
    · exact hx
    · change x.2 (i + -1 + 1) = x.2 i
      rw [show i + -1 + 1 = i by omega]
  have hmaps : (s.map e.toEmbedding).map (Equiv.addRight (-1 : ℤ)).toEmbedding = s := by
    have he : e.toEmbedding.trans (Equiv.addRight (-1 : ℤ)).toEmbedding = Function.Embedding.refl ℤ := by
      ext i
      change i + 1 + -1 = i
      omega
    rw [Finset.map_map, he, Finset.map_refl]
  ext v
  change (∃ u ∈ support μ ν s, pull h u = v) ↔ v ∈ support μ ν (s.map e.toEmbedding)
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact pull_mem_support hT.measurable 1 h s hu
  · intro hv
    refine ⟨pull hR v, ?_, ?_⟩
    · simpa only [hmaps] using
        (pull_mem_support hTinv.measurable (-1) hR (s.map e.toEmbedding) hv)
    · change Lp.compMeasurePreserving S h (Lp.compMeasurePreserving R hR v) = v
      calc
        _ = Lp.compMeasurePreserving (R ∘ S) (hR.comp h) v :=
          (Lp.compMeasurePreserving_comp_apply v hR h).symm
        _ = v := by
          apply Lp.ext
          exact (Lp.coeFn_compMeasurePreserving v (hR.comp h)).trans
            (hRS.mono (fun x hx => congrArg (fun y => v y) hx))

omit [MeasurableSpace B] [MeasurableSpace A] in
private theorem shift_iterate {T : B → B} (n : ℕ) :
    (shift (A := A) T)^[n] = translate T^[n] n := by
  induction n with
  | zero =>
    funext x
    simp [translate]
  | succ n ih =>
    rw [Function.iterate_succ', ih, Function.iterate_succ' T]
    funext x
    simp only [Function.comp_apply, shift, translate, Nat.cast_succ]
    congr 1
    funext i
    rw [show i + 1 + (n : ℤ) = i + ((n : ℤ) + 1) by omega]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem pull_iterate_mem_support {T : B → B}
    (hT : Measurable T) (h : MeasurePreserving (shift T) (law μ ν) (law μ ν))
    (n : ℕ) (s : Finset ℤ) {v : Lp ℂ 2 (law μ ν)} (hv : v ∈ support μ ν s) :
    (pull h)^[n] v ∈ support μ ν (s.map (Equiv.addRight (n : ℤ)).toEmbedding) := by
  have h' : MeasurePreserving (translate (A := A) T^[n] n) (law μ ν) (law μ ν) := by
    rw [← shift_iterate]
    exact h.iterate n
  have heq : (pull h)^[n] v = pull h' v := by
    change (Lp.compMeasurePreserving (shift T) h)^[n] v = _
    rw [Lp.compMeasurePreserving_iterate]
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving v (h.iterate n)).trans ?_
    rw [shift_iterate]
    exact (Lp.coeFn_compMeasurePreserving v h').symm
  rw [heq]
  exact pull_mem_support (hT.iterate n) _ h' s hv

theorem supportOrbitInjective : SupportOrbitInjective := by
  intro s hs j k heq
  have hmax (n : ℤ) :
      (s.map (Equiv.addRight n).toEmbedding).max' hs.map = s.max' hs + n := by
    apply le_antisymm
    · apply Finset.max'_le
      intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
      exact add_le_add_left (s.le_max' a ha) _
    · apply Finset.le_max'
      exact Finset.mem_map.mpr ⟨s.max' hs, s.max'_mem hs, rfl⟩
  have h := (hmax j).symm.trans (Eq.trans (by congr) (hmax k))
  omega

private theorem eigen_orthogonal_support {T : B → B} (hT : Measurable T)
    (h : MeasurePreserving (shift T) (law μ ν) (law μ ν))
    {z : ℂ} {v : Lp ℂ 2 (law μ ν)} (hv : pull h v = z • v)
    {s : Finset ℤ} (hs : s.Nonempty) :
    v ∈ (support μ ν s)ᗮ := by
  change v ∈ (support μ ν s).toSubmoduleᗮ
  rw [Submodule.mem_orthogonal]
  intro u hu
  by_cases huz : u = 0
  · simp [huz]
  by_cases hvz : v = 0
  · simp [hvz]
  have hz : ‖z‖ = 1 := by
    have hn := (pull h).norm_map v
    rw [hv, norm_smul] at hn
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hvz) (hn.trans (one_mul _).symm))
  let x : Lp ℂ 2 (law μ ν) := ((‖u‖ : ℂ)⁻¹) • u
  have hn : ‖x‖ = 1 := by
    simp [x, norm_smul, norm_ne_zero_iff.mpr huz]
  have hx : x ∈ support μ ν s := (support μ ν s).toSubmodule.smul_mem _ hu
  let w : ℕ → Lp ℂ 2 (law μ ν) := fun n => (pull h)^[n] x
  have hmem n := pull_iterate_mem_support hT h n s hx
  have horth : Orthonormal ℂ w := by
    refine ⟨fun n => ?_, fun j k hjk => ?_⟩
    · change ‖(pull h)^[n] x‖ = 1
      induction n with
      | zero => exact hn
      | succ n ih => simpa only [Function.iterate_succ_apply', LinearIsometry.norm_map] using ih
    · have hd : s.map (Equiv.addRight (j : ℤ)).toEmbedding ≠
          s.map (Equiv.addRight (k : ℤ)).toEmbedding := by
        intro he
        have hz : (j : ℤ) = (k : ℤ) := supportOrbitInjective hs he
        exact hjk (by exact_mod_cast hz)
      exact Submodule.inner_right_of_mem_orthogonal (hmem j)
        (orthogonalSupports μ ν (Ne.symm hd) (hmem k))
  have hp n : (pull h)^[n] v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [Function.iterate_succ_apply', hn, map_smul, hv, smul_smul, pow_succ]
  have hnorm n : ‖⟪w n, v⟫_ℂ‖ = ‖⟪x, v⟫_ℂ‖ := by
    have heq : ⟪w n, (pull h)^[n] v⟫_ℂ = ⟪x, v⟫_ℂ := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simpa only [w, Function.iterate_succ_apply', LinearIsometry.inner_map_map] using ih
    rw [hp, inner_smul_right] at heq
    simpa [norm_mul, norm_pow, hz] using congrArg norm heq
  have hsum := (horth.inner_products_summable (x := v)).tendsto_atTop_zero
  simp only [hnorm] at hsum
  have hz' : ‖⟪x, v⟫_ℂ‖ ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hsum
  have hz'' : ⟪x, v⟫_ℂ = 0 := by simpa [sq_eq_zero_iff] using hz'
  rw [show x = ((‖u‖ : ℂ)⁻¹) • u from rfl, inner_smul_left, mul_eq_zero] at hz''
  exact hz''.resolve_left ((map_ne_zero _).2 (inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr huz)))

omit [IsProbabilityMeasure μ] in
private theorem liftBase_comm {T : B → B} (hT : MeasurePreserving T μ μ)
    (h : MeasurePreserving (shift T) (law μ ν) (law μ ν)) (b : Lp ℂ 2 μ) :
    pull h (liftBase b) = liftBase (MeanProjection.Specs.koopmanValue hT b) := by
  change Lp.compMeasurePreserving (shift T) h (Lp.compMeasurePreserving Prod.fst fstPreserves b) =
    Lp.compMeasurePreserving Prod.fst fstPreserves (Lp.compMeasurePreserving T hT b)
  rw [← Lp.compMeasurePreserving_comp_apply b fstPreserves h,
    ← Lp.compMeasurePreserving_comp_apply b hT fstPreserves]
  rfl

theorem eigenfunctions : Eigenfunctions := by
  intro B A _ _ μ ν _ _ T hT h z v
  change pull h v = z • v ↔ _
  have hcoe (b : Lp ℂ 2 μ) : (liftBase b : B × (ℤ → A) → ℂ) =ᵐ[law μ ν] fun x => b x.1 :=
    Lp.coeFn_compMeasurePreserving b fstPreserves
  constructor
  · intro hv
    have hv0 : v ∈ support μ ν ∅ := by
      rw [← ClosedSubmodule.orthogonal_orthogonal_eq (support μ ν ∅),
        ← (supportDecomposition μ ν).2.1, ← ClosedSubmodule.iInf_orthogonal]
      exact ClosedSubmodule.mem_iInf.mpr fun s => eigen_orthogonal_support hT.measurable h hv s.2
    obtain ⟨b, hb⟩ := (mem_empty_iff v).mp hv0
    have heq : v = liftBase b := Lp.ext (hb.trans (hcoe b).symm)
    refine ⟨b, (liftBase (μ := μ) (ν := ν)).injective ?_, hb⟩
    rw [map_smul, ← liftBase_comm hT h, ← heq, hv]
  · rintro ⟨b, hb, he⟩
    rw [Lp.ext (he.trans (hcoe b).symm), liftBase_comm hT h, hb, map_smul]

theorem ergodicProduct : ErgodicProduct := by
  intro B A _ _ μ ν _ _ T hT
  have h := preserves (ν := ν) hT.toMeasurePreserving
  refine (MeanProjection.ergodicIffFixedConstants h).mpr fun v => ?_
  constructor
  · intro hv
    obtain ⟨b, hb, he⟩ := (eigenfunctions hT.toMeasurePreserving h 1 v).mp (by simpa using hv)
    have hbc := (MeanProjection.ergodicIffFixedConstants hT.toMeasurePreserving).mp hT b
    obtain ⟨c, hc⟩ := hbc.mp (by simpa using hb)
    exact ⟨c, he.trans ((fstPreserves (ν := ν)).quasiMeasurePreserving.ae_eq_comp hc)⟩
  · rintro ⟨c, hc⟩
    exact (MeanProjection.koopman_fixed_iff_ae h v).mpr
      (((h.quasiMeasurePreserving.ae_eq_comp hc)).trans hc.symm)

theorem ergodicFactor : ErgodicFactor := by
  intro B A Y _ _ _ μ ν _ _ T V observe ρ hT hobs hV hcomm
  have hE : Ergodic (shift T) (law μ ν) := ergodicProduct hT
  refine ⟨⟨hV, ?_⟩, ⟨?_⟩⟩
  · rw [← hobs.map_eq, Measure.map_map hV hobs.measurable, ← Measure.map_congr hcomm,
      ← Measure.map_map hobs.measurable hE.toMeasurePreserving.measurable,
      hE.toMeasurePreserving.map_eq]
  · intro s hs hinv
    rw [← hobs.aeconst_preimage hs]
    apply hE.toPreErgodic.aeconst_set (hs.preimage hobs.quasiMeasurePreserving)
    change (observe ∘ shift T) ⁻¹' s =ᵐ[law μ ν] observe ⁻¹' s
    have he : (observe ∘ shift T) ⁻¹' s =ᵐ[law μ ν] (V ∘ observe) ⁻¹' s := by
      filter_upwards [hcomm] with x hx
      exact congrArg (fun y => y ∈ s) hx
    exact he.trans (hobs.quasiMeasurePreserving.preimage_ae_eq hinv)

private theorem window_inner_zero {T : B → B}
    (h : MeasurePreserving (shift T) (law μ ν) (law μ ν))
    (s : Finset ℤ) (b : B → ℂ) {g : (s → A) → ℂ} (hg : Measurable g)
    (hc : (∫ x, g x ∂Measure.pi (fun _ : s => ν)) = 0)
    (v : Lp ℂ 2 (law μ ν))
    (hv : (v : B × (ℤ → A) → ℂ) =ᵐ[law μ ν] fun x => b x.1 * g (s.restrict x.2))
    {j k : ℕ}
    (hd : Disjoint (s.map (Equiv.addRight (j : ℤ)).toEmbedding)
      (s.map (Equiv.addRight (k : ℤ)).toEmbedding)) :
    ⟪(pull h)^[j] v, (pull h)^[k] v⟫_ℂ = 0 := by
  let η : Measure (ℤ → A) := Measure.infinitePi (fun _ : ℤ => ν)
  let G (n : ℕ) (x : ℤ → A) := g (fun i : s => x (i.1 + n))
  have hG (n : ℕ) : Measurable (G n) :=
    hg.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
  have hGc (n : ℕ) : (∫ x, G n x ∂η) = 0 := by
    have hp := noise_translate_preserves (ν := ν) n
    have hm : Measurable (fun x : ℤ → A => g (s.restrict x)) :=
      hg.comp (Finset.measurable_restrict _)
    calc
      _ = ∫ x, g (s.restrict x) ∂η := by
        change (∫ x, G n x ∂η) = ∫ x, g (s.restrict x) ∂Measure.infinitePi (fun _ : ℤ => ν)
        conv_rhs => rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
        rfl
      _ = _ := (integral_restrict_infinitePi (fun _ : ℤ => ν) hg.aestronglyMeasurable).trans hc
  have hI : IndepFun (fun x => conj (G j x)) (G k) η := by
    let e (n : ℕ) : s → s.map (Equiv.addRight (n : ℤ)).toEmbedding :=
      fun i => ⟨i + (n : ℤ), Finset.mem_map.mpr ⟨i, i.2, rfl⟩⟩
    let F (n : ℕ) (x : (s.map (Equiv.addRight (n : ℤ)).toEmbedding) → A) : ℂ :=
      g (fun i => x (e n i))
    have hF (n : ℕ) : Measurable (F n) :=
      hg.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (e n i))
    have hind : iIndepFun (fun i (x : ℤ → A) => x i) η :=
      iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
    exact (hind.indepFun_finset _ _ hd measurable_pi_apply).comp
      (Complex.continuous_conj.measurable.comp (hF j)) (hF k)
  have he (n : ℕ) : ((pull h)^[n] v : B × (ℤ → A) → ℂ) =ᵐ[law μ ν]
      (fun x => b (T^[n] x.1) * G n x.2) := by
    change (Lp.compMeasurePreserving (shift T) h)^[n] v =ᵐ[law μ ν] _
    rw [Lp.compMeasurePreserving_iterate]
    refine (Lp.coeFn_compMeasurePreserving v (h.iterate n)).trans ?_
    apply ((h.iterate n).quasiMeasurePreserving.ae_eq_comp hv).mono
    intro x hx
    rw [Function.comp_apply, shift_iterate] at hx
    rw [Function.comp_apply, shift_iterate]
    exact hx
  rw [L2.inner_def]
  let F : B → ℂ := fun x => conj (b (T^[j] x)) * b (T^[k] x)
  let W : (ℤ → A) → ℂ := fun x => conj (G j x) * G k x
  calc
    _ = ∫ x : B × (ℤ → A), F x.1 * W x.2 ∂law μ ν := by
      apply integral_congr_ae
      filter_upwards [he j, he k] with x hj hk
      rw [hj, hk, RCLike.inner_apply, map_mul]
      dsimp [F, W]
      ring
    _ = (∫ y, F y ∂μ) * ∫ x, W x ∂η := integral_prod_mul F W
    _ = 0 := by
      have hconj : Measurable (fun x => conj (G j x)) :=
        Complex.continuous_conj.measurable.comp (hG j)
      rw [show (∫ x, W x ∂η) = (∫ x, conj (G j x) ∂η) * ∫ x, G k x ∂η
        from hI.integral_fun_mul_eq_mul_integral hconj.aestronglyMeasurable (hG k).aestronglyMeasurable,
        hGc k, mul_zero, mul_zero]

private theorem card_overlap_le (j w n : ℕ) :
    ((Finset.range n).filter fun k => j ≤ k + w ∧ k ≤ j + w).card ≤ 2 * w + 1 := by
  have hcard := Finset.card_le_card_of_injOn (fun k : ℕ => (k : ℤ))
    (s := (Finset.range n).filter fun k => j ≤ k + w ∧ k ≤ j + w)
    (t := Finset.Icc ((j : ℤ) - w) ((j : ℤ) + w))
    (by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      apply Finset.mem_Icc.mpr
      change (j : ℤ) - w ≤ (k : ℤ) ∧ (k : ℤ) ≤ (j : ℤ) + w
      omega)
    (fun i _ k _ h => by
      change (i : ℤ) = (k : ℤ) at h
      exact_mod_cast h)
  refine hcard.trans_eq ?_
  rw [Int.card_Icc]
  omega

theorem windowAverageBound : WindowAverageBound := by
  intro B A _ _ μ ν _ _ T h a w b g _ hg hc v hv n hn
  let U := pull h
  let x (j : ℕ) := U^[j] v
  let s := Finset.Icc a (a + (w : ℤ))
  have hnorm (j : ℕ) : ‖x j‖ = ‖v‖ := by
    induction j with
    | zero => rfl
    | succ j hj =>
      simpa only [x, Function.iterate_succ_apply', LinearIsometry.norm_map] using hj
  have hzero (j k : ℕ) (hk : ¬ (j ≤ k + w ∧ k ≤ j + w)) : ⟪x j, x k⟫_ℂ = 0 := by
    apply window_inner_zero h s b hg hc v hv
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨t, ht, he⟩ := Finset.mem_map.mp hi'
    change t + (k : ℤ) = r + (j : ℤ) at he
    have hr' : a ≤ r ∧ r ≤ a + w := Finset.mem_Icc.mp hr
    have ht' : a ≤ t ∧ t ≤ a + w := Finset.mem_Icc.mp ht
    omega
  have hrow (j : ℕ) :
      (∑ k ∈ Finset.range n, (⟪x j, x k⟫_ℂ).re) ≤ (2 * (w : ℝ) + 1) * ‖v‖ ^ 2 := by
    let t := (Finset.range n).filter fun k => j ≤ k + w ∧ k ≤ j + w
    have hsum : (∑ k ∈ Finset.range n, (⟪x j, x k⟫_ℂ).re) =
        ∑ k ∈ t, (⟪x j, x k⟫_ℂ).re := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hk'
      rw [hzero j k (fun h => hk' (Finset.mem_filter.mpr ⟨hk, h⟩)), Complex.zero_re]
    rw [hsum]
    calc
      _ ≤ ∑ _k ∈ t, ‖v‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        calc
          _ ≤ ‖⟪x j, x k⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ _ := by simpa [hnorm, pow_two] using norm_inner_le_norm (𝕜 := ℂ) (x j) (x k)
      _ = (t.card : ℝ) * ‖v‖ ^ 2 := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast card_overlap_le j w n
  have hsum : ‖∑ j ∈ Finset.range n, x j‖ ^ 2 ≤
      (n : ℝ) * ((2 * (w : ℝ) + 1) * ‖v‖ ^ 2) := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
    simp only [inner_sum, map_sum]
    exact (Finset.sum_le_sum (fun j _ => hrow j)).trans_eq (by simp)
  change ‖((n : ℂ)⁻¹ • ∑ j ∈ Finset.range n, x j)‖ ^ 2 ≤ _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow]
  calc
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ((2 * (w : ℝ) + 1) * ‖v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by field_simp

end ComplexShiftLimits.IidErgodicProduct
