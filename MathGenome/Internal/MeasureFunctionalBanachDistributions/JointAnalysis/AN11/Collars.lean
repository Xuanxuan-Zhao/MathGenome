import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C05_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LocalNormalCharts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SmoothPullbackBound
import Mathlib.MeasureTheory.Function.Jacobian

import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.LocalNormalCharts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SmoothPullbackBound
/-! AN11-C05-07, normal collars and localized Sobolev transport.

The geometric argument passes from local normal charts to a single radius
by compactness of the zero section. The analytic argument extends the test
estimate by density before restricting to either side of a chart.
-/

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4 Filter
open scoped ContDiff ENNReal Topology

namespace JointAnalysis.AN11.Collar
variable {n : ℕ} {Ω : Opens (Space (n+1))} {ν : Space (n+1) → Space (n+1)}
  {r s : ℝ} {y : Space (n+1)}

theorem HasChart.shrink (h : HasChart Ω ν r y) (hs : s ≤ r) : HasChart Ω ν s y := by
  obtain ⟨B,b,e,hB,hb,hy,hsu,hV,ho,he,hf,hd,hi⟩ := h
  let W := {z : Space (n+1) | z (Fin.last n) ∈ Ioo (-s) s}
  have hw : IsOpen W := isOpen_Ioo.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n))
  refine ⟨B,b,e.restrOpen W hw,hB,hb,hy,hsu,hV,ho,?_,fun z hz => hf z hz.1,
    hd.mono inter_subset_left, hi.mono inter_subset_left⟩
  rw [e.restrOpen_source, he]
  ext z
  exact ⟨fun hz => ⟨hz.1.1,hz.2⟩, fun hz =>
    ⟨⟨hz.1,Ioo_subset_Ioo (neg_le_neg hs) hs hz.2⟩,hz.2⟩⟩

def join (x : Space n) (t : ℝ) : Space (n+1) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => x i) t)

@[simp] theorem horizontal_join (x : Space n) (t : ℝ) : horizontal (join x t) = x := by
  ext i
  exact Fin.snoc_castSucc (α := fun _ => ℝ) t (fun i => x i) i

@[simp] theorem last_join (x : Space n) (t : ℝ) : join x t (Fin.last n) = t :=
  Fin.snoc_last (α := fun _ => ℝ) t (fun i => x i)

theorem HasChart.local_inj (h : HasChart Ω ν r y) :
    ∃ V, IsOpen V ∧ y ∈ V ∧
      InjOn (segment ν) ((V ∩ frontier (Ω : Set (Space (n+1)))) ×ˢ Ioo (-r) r) := by
  obtain ⟨B,b,e,_,_,hy,_,⟨V,hV,hb⟩,_,he,hf,_,_⟩ := h
  refine ⟨V,hV,(hb ▸ hy : y ∈ V ∩ frontier (Ω : Set (Space (n+1)))).1,?_⟩
  rw [← hb]
  have lift (x : Space n) (hx : x ∈ B) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      join x t ∈ e.source ∧ e (join x t) = segment ν (b x,t) := by
    have hz : join x t ∈ e.source := by
      rw [he]
      simp only [mem_ofPred_eq, horizontal_join, last_join]
      exact ⟨hx, ht⟩
    exact ⟨hz,by simpa using hf _ hz⟩
  rintro ⟨_,t⟩ ⟨⟨x,hx,rfl⟩,ht⟩ ⟨_,u⟩ ⟨⟨w,hw,rfl⟩,hu⟩ h
  obtain ⟨ha,ea⟩ := lift x hx t ht
  obtain ⟨hc,ec⟩ := lift w hw u hu
  have eq := e.injOn ha hc (ea.trans (h.trans ec.symm))
  simpa using congrArg (fun z : Space (n+1) => (b (horizontal z),z (Fin.last n))) eq

theorem compact_boundary (h : IsBoundedSmoothOpen (n := n) Ω) :
    IsCompact (frontier (Ω : Set (Space (n+1)))) := by
  let g := P102.Fractional.geometryCoordinates n
  have hc := h.2.1.isCompact_closure.image g.continuous
  refine hc.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans ?_)
  apply closure_minimal _ hc.isClosed
  intro x hx
  exact ⟨g.symm x, subset_closure (show g (g.symm x) ∈ Ω by simpa using hx),
    g.apply_symm_apply x⟩

abbrev Boundary (Ω : Opens (Space (n+1))) := ↥(frontier (Ω : Set (Space (n+1))))

def normalMap (Ω : Opens (Space (n+1))) (ν : Space (n+1) → Space (n+1))
    (z : Boundary Ω × ℝ) := segment ν (z.1.val,z.2)

/-- The normal map is the inclusion on the compact zero section. Local
injectivity gives an open neighborhood of this section on which it stays
injective, and the tube lemma then gives a product neighborhood. -/
theorem uniform_injective (hc : IsCompact (frontier (Ω : Set (Space (n+1)))))
    (hν : Continuous (fun x : Boundary Ω => ν x.val))
    (hl : ∀ x : Boundary Ω, ∃ a > 0, HasChart Ω ν a x.val) :
    ∃ r > 0, InjOn (segment ν) (tube Ω r) := by
  let : CompactSpace (Boundary Ω) := isCompact_iff_compactSpace.mp hc
  let Z := (univ : Set (Boundary Ω)) ×ˢ ({0} : Set ℝ)
  have hi : InjOn (normalMap Ω ν) Z := by
    rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,u⟩ ⟨_,hu⟩ he
    change t = 0 at ht
    change u = 0 at hu
    subst t u
    have eq : x.val = y.val := by simpa [normalMap,segment] using he
    rw [Subtype.ext eq]
  have hf : Continuous (normalMap Ω ν) :=
    (continuous_subtype_val.comp continuous_fst).add
      (continuous_snd.smul (hν.comp continuous_fst))
  have loc : ∀ z ∈ Z, ∃ W ∈ 𝓝 z, InjOn (normalMap Ω ν) W := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    obtain ⟨a,ha,hh⟩ := hl x
    obtain ⟨V,hV,hx,hj⟩ := hh.local_inj
    refine ⟨(Subtype.val ⁻¹' V) ×ˢ Ioo (-a) a,
      prod_mem_nhds ((hV.preimage continuous_subtype_val).mem_nhds hx)
        (Ioo_mem_nhds (neg_lt_zero.mpr ha) ha),?_⟩
    intro z hz w hw he
    have eq : (z.1.val,z.2) = (w.1.val,w.2) :=
      @hj (z.1.val,z.2) ⟨⟨hz.1,z.1.property⟩,hz.2⟩ (w.1.val,w.2) ⟨⟨hw.1,w.1.property⟩,hw.2⟩ he
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    exact Prod.ext (Subtype.ext e₁) e₂
  obtain ⟨W,hW,hZ,hj⟩ := hi.exists_isOpen_superset
    (isCompact_univ.prod isCompact_singleton) (fun _ _ => hf.continuousAt) loc
  obtain ⟨U,V,_,hV,hU,h0,sub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hW hZ
  obtain ⟨a,ha,hsub⟩ := Metric.isOpen_iff.mp hV 0 (h0 rfl)
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hsub
  refine ⟨a,ha,?_⟩
  intro z hz w hw he
  have eq : ((⟨z.1,hz.1⟩ : Boundary Ω),z.2) = ((⟨w.1,hw.1⟩ : Boundary Ω),w.2) :=
    hj (sub ⟨hU (mem_univ _),hsub hz.2⟩) (sub ⟨hU (mem_univ _),hsub hw.2⟩) he
  exact congrArg (fun p : Boundary Ω × ℝ => (p.1.val,p.2)) eq

/-- Pointwise construction needed before passage to a uniform radius. -/
def LocalData (Ω : Opens (Space (n+1))) (ν : Space (n+1) → Space (n+1)) : Prop :=
  Continuous (fun x : Boundary Ω => ν x.val) ∧
  (∀ x : Boundary Ω, ‖ν x.val‖ = 1) ∧
  ∀ x : Boundary Ω, ∃ V : Set (Boundary Ω), IsOpen V ∧ x ∈ V ∧
    ∃ a > 0, ∀ y ∈ V, HasChart Ω ν a y.val ∧
      ∀ t ∈ Ioo (-a) a, (segment ν (y.val,t) ∈ Ω ↔ 0 < t) ∧
        (segment ν (y.val,t) ∉ closure (Ω : Set (Space (n+1))) ↔ t < 0)

/-- Shrink the injectivity radius so every boundary point has both a
chart and the two sign equivalences for the entire time interval. -/
theorem LocalData.uniform (h : LocalData Ω ν) (hs : IsBoundedSmoothOpen (n := n) Ω) :
    ∃ r, IsCollar Ω ν r := by
  obtain ⟨hc,hu,hl⟩ := h
  have hk := compact_boundary hs
  let : CompactSpace (Boundary Ω) := isCompact_iff_compactSpace.mp hk
  choose V hV hx a ha hlocal using hl
  obtain ⟨b,hb,hi⟩ := uniform_injective hk hc
    (fun x => ⟨a x,ha x,(hlocal x x (hx x)).1⟩)
  let W := ⋃ x, V x ×ˢ Ioo (-(a x)) (a x)
  have ho : IsOpen W := isOpen_iUnion fun x => (hV x).prod isOpen_Ioo
  have sub : (univ : Set (Boundary Ω)) ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    exact mem_iUnion.mpr ⟨x,hx x,neg_lt_zero.mpr (ha x),ha x⟩
  obtain ⟨U,T,_,hT,hU,h0,hsub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton ho sub
  obtain ⟨c,hc',hct⟩ := Metric.isOpen_iff.mp hT 0 (h0 rfl)
  rw [Real.ball_eq_Ioo,zero_sub,zero_add] at hct
  let r := min b (c/2)
  have hr : 0 < r := lt_min hb (half_pos hc')
  have hr' : r < c := (min_le_right _ _).trans_lt (half_lt_self hc')
  have cover (y : Boundary Ω) : ∃ x, y ∈ V x ∧ r ≤ a x := by
    have mem : (y,r) ∈ W := hsub ⟨hU (mem_univ _),hct
      ⟨(neg_lt_zero.mpr hc').trans hr,hr'⟩⟩
    obtain ⟨x,hx',ht⟩ := mem_iUnion.mp mem
    exact ⟨x,hx',ht.2.le⟩
  refine ⟨r,hr,?_,hi.mono (prod_mono Subset.rfl
    (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))),?_⟩
  · intro y hy
    obtain ⟨x,hx',he⟩ := cover ⟨y,hy⟩
    exact ⟨hu ⟨y,hy⟩, (hlocal x _ hx').1.shrink he⟩
  · intro z hz
    obtain ⟨x,hx',he⟩ := cover ⟨z.1,hz.1⟩
    exact (hlocal x _ hx').2 _ (Ioo_subset_Ioo (neg_le_neg he) he hz.2)

/-- Every chart of the uniform collar meets the side condition used for
Sobolev transport. The positive last coordinate is the inward time. -/
theorem IsCollar.chart_side (h : IsCollar Ω ν r)
    {B : Set (Space n)} {b : Space n → Space (n+1)}
    {e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1))}
    (hb : b '' B ⊆ frontier (Ω : Set (Space (n+1))))
    (he : e.source = {z | horizontal z ∈ B ∧ z (Fin.last n) ∈ Ioo (-r) r})
    (hf : ∀ z ∈ e.source, e z = segment ν (b (horizontal z), z (Fin.last n))) :
    ∀ z ∈ e.source, e z ∈ Ω ↔ z ∈ P102.Trace.halfSpace n := by
  intro z hz
  rw [hf z hz]
  rw [he] at hz
  exact (h.2.2.2 (b (horizontal z), z (Fin.last n)) ⟨hb ⟨_, hz.1, rfl⟩, hz.2⟩).1

end JointAnalysis.AN11.Collar

namespace JointAnalysis.AN11.Collar
variable {d : ℕ} {U V : Opens (Space d)}
  {e : OpenPartialHomeomorph (Space d) (Space d)}

/-- On a neighborhood of a compact subchart the operator is pure
composition. Its outputs vanish off a fixed compact subset of the chart. -/
theorem Pullback.on_compact {f : Space d → Space d} {S K : Set (Space d)}
    (h : Pullback U V f S) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (hm : 1 ≤ m) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ W : Opens (Space d), K ⊆ W ∧ (W : Set (Space d)) ⊆ S ∧
      ∃ L : Set (Space d), IsCompact L ∧ L ⊆ S ∧
      ∃ T : Sobolev 𝕜 V m p →L[𝕜] Sobolev 𝕜 U m p, ∀ u,
        ‖T u‖ ≤ ‖T‖ * ‖u‖ ∧ ∀ᵐ x ∂volume.restrict U,
          (x ∈ W → sobolevUnderlying (T u) x = sobolevUnderlying u (f x)) ∧
          (x ∉ L → sobolevUnderlying (T u) x = 0) := by
  obtain ⟨χ, _, W, hKW, hWS, hχ⟩ := P102.U4.cutoff d ⟨S, hS⟩ ⟨K, hK⟩ hKS
  obtain ⟨T, hT⟩ := h χ χ.contDiff χ.hasCompactSupport χ.tsupport_subset 𝕜 m hm p hp
  refine ⟨W, hKW, hWS, tsupport χ, χ.hasCompactSupport, χ.tsupport_subset, T,
    fun u => ⟨T.le_opNorm u, ?_⟩⟩
  filter_upwards [hT u] with x hx
  rw [hx]
  constructor
  · intro hw
    rw [hχ x hw, one_smul]
  · intro hx'
    rw [image_eq_zero_of_notMem_tsupport hx', zero_smul]

/-- Pull back an almost everywhere statement by mapping the exceptional
set in the target through the smooth inverse. -/
theorem ae_pull (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hs : ∀ x ∈ e.source, x ∈ U → e x ∈ V)
    {P : Space d → Prop} (hp : ∀ᵐ y ∂volume.restrict V, P y) :
    ∀ᵐ x ∂volume.restrict U, x ∈ e.source → P (e x) := by
  rw [ae_restrict_iff' U.isOpen.measurableSet]
  rw [ae_restrict_iff' V.isOpen.measurableSet, ae_iff] at hp
  let N := e.target ∩ {y | ¬ (y ∈ V → P y)}
  have hn : volume N = 0 := measure_mono_null inter_subset_right hp
  have hd : DifferentiableOn ℝ e.symm N :=
    (hi.differentiableOn (by simp)).mono inter_subset_left
  have hz := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hn
  rw [ae_iff]
  apply measure_mono_null _ hz
  intro x hx
  change ¬ (x ∈ U → x ∈ e.source → P (e x)) at hx
  push Not at hx
  exact ⟨e x,⟨e.map_source hx.2.1,fun h => hx.2.2 (h (hs x hx.2.1 hx.1))⟩,e.left_inv hx.2.1⟩

def Extendible (V : Opens (Space d)) : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (m : ℕ), 1 ≤ m → ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
    ∃ E : Sobolev 𝕜 V m p →L[𝕜] Sobolev 𝕜 (⊤ : Opens (Space d)) m p,
      ∀ u, sobolevUnderlying (E u) =ᵐ[volume.restrict V] sobolevUnderlying u

theorem pullback_restrict (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hs : ∀ x ∈ e.source, x ∈ U → e x ∈ V) (hv : Extendible V)
    (hw : Pullback ⊤ ⊤ e e.source) : Pullback U V e e.source := by
  intro χ hχ hc hsub 𝕜 _ m hm p _ hp
  obtain ⟨E,hE⟩ := hv 𝕜 m hm p hp
  obtain ⟨T,hT⟩ := hw χ hχ hc hsub 𝕜 m hm p hp
  let R : Sobolev 𝕜 (⊤ : Opens (Space d)) m p →L[𝕜] Sobolev 𝕜 U m p :=
    sobolevRestrictCLM U
  refine ⟨R.comp (T.comp E),fun u => ?_⟩
  have hr : sobolevUnderlying (R (T (E u))) =ᵐ[volume.restrict U]
      sobolevUnderlying (T (E u)) := domainLpRestrict_ae U _
  have ht := hT (E u)
  have hle : (volume : Measure (Space d)).restrict U ≤ volume.restrict (⊤ : Opens (Space d)) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  filter_upwards [hr,ae_mono hle ht,ae_pull hi hs (hE u)] with x hx hy hz
  refine hx.trans (hy.trans ?_)
  by_cases h : x ∈ e.source
  · rw [hz h]
  · rw [image_eq_zero_of_notMem_tsupport (mt (@hsub x) h),zero_smul,zero_smul]

end JointAnalysis.AN11.Collar

namespace JointAnalysis.AN11.Collar

theorem extend_smooth {n : ℕ} (Ω : Opens (Space (n+1)))
    (hs : IsBoundedSmoothOpen (n := n) Ω) : Extendible Ω := by
  have hl : P102.Fractional.IsBoundedLipschitzOpen (n := n) Ω := by
    refine ⟨hs.1,hs.2.1,?_⟩
    intro x hx
    obtain ⟨C,hc,_⟩ := hs.2.2 x hx
    exact ⟨C,hc⟩
  intro 𝕜 _ m hm p _ _
  obtain ⟨_,_,E,hE⟩ := integerExtension 𝕜 Ω hl m hm p
  exact ⟨E,fun u => (hE u).1⟩

theorem extend_half (n : ℕ) : Extendible (P102.Trace.halfSpace n) := by
  intro 𝕜 _ m hm p _ _
  obtain ⟨_,_,h⟩ := integerHalfSpace m hm
  obtain ⟨E,hE⟩ := h n 𝕜 p
  refine ⟨E,fun u => ?_⟩
  filter_upwards [ae_restrict_of_ae (hE u (zeroSobolevIndex _ _)),
    self_mem_ae_restrict (P102.Trace.halfSpace n).isOpen.measurableSet] with x hx hpos
  exact hx.1 hpos

theorem transport_of_whole (hw : ∀ {n : ℕ}, 1 ≤ n →
    ∀ e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1)),
    ContDiffOn ℝ ∞ e e.source → ContDiffOn ℝ ∞ e.symm e.target →
      Pullback ⊤ ⊤ e e.source) : Expected.collarTransport := by
  intro n hn Ω hΩ e he hi hs
  have hf := hw hn e he hi
  have hg := hw hn e.symm hi he
  refine ⟨pullback_restrict hi (fun x hx => (hs x hx).mpr) (extend_smooth Ω hΩ) hf,
    pullback_restrict (e := e.symm) he ?_ (extend_half n) hg,hf,hg⟩
  intro y hy h
  exact (hs (e.symm y) (e.map_target hy)).mp (by rwa [e.right_inv hy])

end JointAnalysis.AN11.Collar

namespace JointAnalysis.AN11.Collar
open Exterior
variable {d : ℕ} {e : OpenPartialHomeomorph (Space d) (Space d)}
  {χ : Space d → ℝ} {𝕜 : Type} [RCLike 𝕜] {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "W" => Sobolev (d := d) 𝕜 ⊤ m p

/-- Identify the extended operator using a common subsequence with pointwise
a.e. convergence for both the inputs and the outputs. -/
theorem pass_pull (hi : ContDiffOn ℝ ∞ e.symm e.target) (hc : tsupport χ ⊆ e.source)
    (T : W →L[𝕜] W) {u : W} {v : ℕ → W} (ht : Tendsto v atTop (𝓝 u))
    (h : ∀ i, ∀ᵐ x ∂volume.restrict ((⊤ : Opens (Space d)) : Set (Space d)),
      sobolevUnderlying (T (v i)) x = χ x • sobolevUnderlying (v i) (e x)) :
    ∀ᵐ x ∂volume.restrict ((⊤ : Opens (Space d)) : Set (Space d)),
      sobolevUnderlying (T u) x = χ x • sobolevUnderlying u (e x) := by
  let L := sobolevUnderlyingCLM (𝕜 := 𝕜) (⊤ : Opens (Space d)) m p
  have ho : Tendsto (fun i => sobolevUnderlying (T (v i))) atTop (𝓝 (sobolevUnderlying (T u))) :=
    (L.continuous.tendsto _).comp ((T.continuous.tendsto u).comp ht)
  obtain ⟨r,hr,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ho).exists_seq_tendsto_ae
  have hv : Tendsto (fun i => sobolevUnderlying (v (r i))) atTop (𝓝 (sobolevUnderlying u)) :=
    (L.continuous.tendsto _).comp (ht.comp hr.tendsto_atTop)
  obtain ⟨s,hs,hb⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  have he := ae_pull (U := ⊤) (V := ⊤) hi (fun _ _ _ => trivial) hb
  filter_upwards [ha,he,ae_all_iff.mpr h] with x hx hy hz
  apply tendsto_nhds_unique (hx.comp hs.tendsto_atTop)
  by_cases hxe : x ∈ e.source
  · exact ((hy hxe).const_smul (χ x)).congr'
      (Eventually.of_forall fun i => (hz (r (s i))).symm)
  · apply tendsto_nhds_of_eventually_eq
    exact Eventually.of_forall fun i => (hz (r (s i))).trans (by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hc x) hxe),zero_smul,zero_smul])

/-- Use the norm estimate on smooth representatives to extend linearly
from the dense space of tests to the whole Sobolev space. -/
theorem pull_of_tests (hi : ContDiffOn ℝ ∞ e.symm e.target) (hc : tsupport χ ⊆ e.source)
    (_hm : 1 ≤ m) (hp : p ≠ ⊤)
    (bound : ∃ C : ℝ, ∀ (f : WholeTests d 𝕜) (u : W),
      sobolevUnderlying u =ᵐ[volume] ⇑f → ∃ v : W,
        (sobolevUnderlying v =ᵐ[volume] fun x => χ x • f (e x)) ∧ ‖v‖ ≤ C * ‖u‖) :
    ∃ T : W →L[𝕜] W, ∀ u,
      ∀ᵐ x ∂volume.restrict ((⊤ : Opens (Space d)) : Set (Space d)),
        sobolevUnderlying (T u) x = χ x • sobolevUnderlying u (e x) := by
  obtain ⟨C,hC⟩ := bound
  have test : ∀ f : WholeTests d 𝕜, ∃ u : W, sobolevUnderlying u =ᵐ[volume] ⇑f := by
    intro f
    obtain ⟨v,hv⟩ := smoothTest_hasSobolevRepresentative m p f
    refine ⟨v,?_⟩
    simpa [sobolevUnderlying,zeroSobolevIndex,multiPartial,partialWord] using! hv (zeroSobolevIndex _ _)
  choose A hA using test
  obtain ⟨L,hL⟩ := underlyingLinear A (fun f => ⇑f)
    (fun f => ae_restrict_of_ae (hA f)) (fun _ _ _ _ => rfl)
  choose B hB hb using fun f => hC f (A f) (hA f)
  obtain ⟨F,hF⟩ := underlyingLinear B (fun f x => χ x • f (e x))
    (fun f => ae_restrict_of_ae (hB f)) (by
      intro f g c x
      change χ x • (c • f (e x) + g (e x)) = _
      rw [smul_add,smul_comm (χ x) c])
  have dense (u : W) : ∃ φ : ℕ → WholeTests d 𝕜, Tendsto (fun i => L (φ i)) atTop (𝓝 u) := by
    obtain ⟨φ,v,hv,ht,_⟩ := sobolev_wholeSpaceDensity m p hp u
    refine ⟨φ,ht.congr' (Eventually.of_forall fun i => ?_)⟩
    change v i = L (φ i)
    rw [hL]
    apply sobolevUnderlying_injective _ _ _
    apply Lp.ext
    apply ae_restrict_of_ae
    have h : sobolevUnderlying (v i) =ᵐ[volume] ⇑(φ i) := by
      simpa [sobolevUnderlying,zeroSobolevIndex,multiPartial,partialWord]
        using! hv i (zeroSobolevIndex _ _)
    exact h.trans (hA _).symm
  have hd : DenseRange L := by
    intro u
    obtain ⟨φ,ht⟩ := dense u
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun i => ⟨φ i,rfl⟩)
  have hn : ∃ D : ℝ, ∀ x, ‖F x‖ ≤ D * ‖L x‖ :=
    ⟨C,fun x => by rw [hF,hL]; exact hb x⟩
  let complete := sobolev_complete (𝕜 := 𝕜) (⊤ : Opens (Space d)) m p
  refine ⟨F.extendOfNorm L,fun u => ?_⟩
  obtain ⟨φ,ht⟩ := dense u
  apply pass_pull hi hc _ ht
  intro i
  rw [LinearMap.extendOfNorm_eq hd hn,hF,hL]
  have hh := ae_pull (U := ⊤) (V := ⊤) hi (fun _ _ _ => trivial)
    (ae_restrict_of_ae (hA (φ i)))
  filter_upwards [ae_restrict_of_ae (hB (φ i)),hh] with x hx hy
  rw [hx]
  by_cases hxe : x ∈ e.source
  · rw [hy hxe]
  · rw [image_eq_zero_of_notMem_tsupport (mt (@hc x) hxe),zero_smul,zero_smul]

end JointAnalysis.AN11.Collar

namespace JointAnalysis.AN11.Collar

/-- Uniform two-sided normal collar from the local chart construction. -/
theorem geometry_reduction (h : Expected.localNormalCharts) : Expected.normalCollar := by
  intro n hn Ω hs
  obtain ⟨ν, hν⟩ := h hn Ω hs
  exact ⟨ν, LocalData.uniform (ν := ν) hν hs⟩

/-- Both directions of transport on the domains and on the whole space,
conditional only on the smooth test estimate. -/
theorem transport_reduction (h : Expected.smoothPullbackBound) : Expected.collarTransport := by
  apply transport_of_whole
  intro n hn e he hi χ hd hc hs 𝕜 _ m hm p _ hp
  exact pull_of_tests hi hs hm hp (h hn e he hi χ hd hc hs 𝕜 m hm p hp)

end JointAnalysis.AN11.Collar

theorem _root_.«JointAnalysis».«AN11».«collarTransport» : _root_.«JointAnalysis».«AN11».«Expected».«collarTransport» :=
  @_root_.«JointAnalysis».«AN11».«Collar».«transport_reduction» (@_root_.«JointAnalysis».«AN11».«Collar».«smoothPullbackBound»)
theorem _root_.«JointAnalysis».«AN11».«normalCollar» : _root_.«JointAnalysis».«AN11».«Expected».«normalCollar» :=
  @_root_.«JointAnalysis».«AN11».«Collar».«geometry_reduction» (@_root_.«JointAnalysis».«AN11».«Collar».«localNormalCharts»)
