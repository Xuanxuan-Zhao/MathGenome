import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Normal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limits
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Marty
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Metrizable.Uniformity

noncomputable section
open Set Filter
open scoped Topology

set_option linter.style.haveILetI false

namespace YeChenII

open DiskSpec (S sphericalDist)
open LimitSpec GermSpec CompactConvergenceSpec NormalitySpec

open private chart_continuous chart_inverse_continuous chart_open_preimage
  chart_inverse_open_preimage holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem chordal_convergence_iff {U : Set ℂ} {F : ℕ → ℂ → S} {f : ℂ → S} :
    D12Complex.SphericalLimits.SphericalLocallyUniformOn F f U ↔
      TendstoLocallyUniformlyOn atTop sphericalDist (fun _ => U) F U f := by
  constructor
  · intro h
    refine ⟨fun _ _ hKU => Eventually.of_forall fun _ => hKU, ?_⟩
    intro K hK hKU ε hε
    have hp : 0 < (2 / Real.pi : ℝ) := div_pos (by norm_num) Real.pi_pos
    filter_upwards [h K hK hKU _ (mul_pos hp hε)] with i hi z hz
    have hle := (sphericalChordalBounds (F i z) (f z)).2.1
    rw [D12Complex.Chordal.chordal_comm] at hle
    exact lt_of_mul_lt_mul_left (hle.trans_lt (hi z hz)) hp.le
  · intro h K hK hKU ε hε
    filter_upwards [h.2 K hK hKU ε hε] with i hi z hz
    rw [D12Complex.Chordal.chordal_comm]
    exact (sphericalChordalBounds (F i z) (f z)).2.2.trans_lt (hi z hz)

theorem normalOn_iff_sphericallyNormal : normalOn_iff_sphericallyNormal_type := by
  intro U family hU hf
  have hc (f) := Germs.plane_scalar_bridge U f hU
  constructor
  · intro hn
    refine ⟨fun f h => (hc f).mp (hf f h), ?_⟩
    intro F hF
    obtain ⟨σ, f, hσ, _, hl⟩ := hn.2 F hF
    have hh : HolomorphicConvergence (M := .plane) (N := .sphere)
        atTop (fun _ => U) (F ∘ σ) U f :=
      ⟨hU.2.1, Eventually.of_forall fun n => hf _ (hF (σ n)), hl⟩
    exact ⟨σ, f, hσ, (hc f).mp (holomorphicLimit hh), chordal_convergence_iff.mpr hl⟩
  · intro hn
    refine ⟨hU.2.1, ?_⟩
    intro F hF
    obtain ⟨σ, f, hσ, hh, hl⟩ := hn.2 F hF
    exact ⟨σ, f, hσ, fun x hx => ((hc f).mpr hh).2 x hx |>.1.continuousWithinAt,
      chordal_convergence_iff.mp hl⟩

private theorem derivative_eq_zero_of_eqOn_infty {U : Set ℂ} {f : ℂ → S}
    (hU : IsOpen U) (hf : EqOn f (fun _ => DiskSpec.sphereInfty) U) {x : ℂ}
    (hx : x ∈ U) : DiskSpec.planeSphericalDeriv f x = 0 := by
  have he : (fun z => D12Complex.infinityCoordinate (f z)) =ᶠ[𝓝 x]
      (fun _ => D12Complex.infinityCoordinate DiskSpec.sphereInfty) :=
    (show ∀ᶠ z in 𝓝 x, z ∈ U from hU.mem_nhds hx).mono fun z hz => congrArg D12Complex.infinityCoordinate (hf hz)
  change D12Complex.SphericalDerivative.sphericalDeriv f x = 0
  rw [D12Complex.SphericalDerivative.sphericalDeriv_pole f x (hf hx), he.deriv_eq, deriv_const]
  exact norm_zero

/-- A sequence with infinitely many constant-infinity restrictions has a
constant-infinity subsequence. Otherwise a tail consists of scalar maps. -/
private theorem normalOn_add_infty {U : Set ℂ} {family : Set (ℂ → S)}
    (hU : IsOpen U)
    (h : NormalSpec.NormalOn U {f ∈ family | D12Complex.ScalarMeromorphicOn U f})
    (hf : ∀ f ∈ family, D12Complex.ScalarMeromorphicOn U f ∨
      EqOn f (fun _ => DiskSpec.sphereInfty) U) : NormalSpec.NormalOn U family := by
  classical
  refine ⟨hU, fun F hF => ?_⟩
  by_cases hinf : ∃ᶠ n in atTop, EqOn (F n) (fun _ => DiskSpec.sphereInfty) U
  · obtain ⟨σ, hσ, hs⟩ := extraction_of_frequently_atTop hinf
    refine ⟨σ, fun _ => DiskSpec.sphereInfty, hσ, continuousOn_const,
      fun _ _ hK => Eventually.of_forall fun _ => hK, ?_⟩
    intro K _ hKU ε hε
    obtain ⟨m, hm, hd, _⟩ := sphericalMetric
    letI := m
    exact Eventually.of_forall fun n z hz => by
      change sphericalDist (F (σ n) z) DiskSpec.sphereInfty < ε
      rw [hs n (hKU hz)]
      change DiskSpec.sphericalDist DiskSpec.sphereInfty DiskSpec.sphereInfty < ε
      rw [← hd, dist_self]
      exact hε
  · have hscalar : ∀ᶠ n in atTop, D12Complex.ScalarMeromorphicOn U (F n) := by
      filter_upwards [not_frequently.mp hinf] with n hn using (hf _ (hF n)).resolve_right hn
    obtain ⟨N, hN⟩ := eventually_atTop.mp hscalar
    obtain ⟨σ, f, hσ, hfc, hl⟩ := h.2 (fun n => F (n + N))
      (fun n => ⟨hF _, hN _ (Nat.le_add_left _ _)⟩)
    exact ⟨fun n => σ n + N, fun n => f n,
      fun _ _ hij => Nat.add_lt_add_right (hσ hij) N, hfc, hl⟩

private theorem marty_on_domain {U : Set ℂ} {family : Set (ℂ → S)}
    (hU : DiskSpec.IsDomain U) (hf : ∀ f ∈ family, DiskSpec.PlaneSphereHolomorphicOn U f) :
    NormalSpec.NormalOn U family ↔
      LocallyBoundedSphericalDerivatives (M := .plane) U family := by
  let scalar := {f ∈ family | D12Complex.ScalarMeromorphicOn U f}
  have hsf : ∀ f ∈ scalar, D12Complex.ScalarMeromorphicOn U f := fun _ h => h.2
  have hb := (normalOn_iff_sphericallyNormal (family := scalar) hU (fun f h => hf f h.1)).trans
    (D12Complex.Marty.marty U scalar hU hsf)
  constructor
  · intro hn K hK hKU
    obtain ⟨B, hB⟩ := hb.mp (⟨hn.1, fun F hF => hn.2 F (fun n => (hF n).1)⟩) K hK hKU
    refine ⟨max B 0, fun f hmem z hz => ?_⟩
    rcases (Germs.plane_scalar_bridge U f hU).mp (hf f hmem) with h | h
    · exact (hB f ⟨hmem, h⟩ z hz).trans (le_max_left ..)
    · change DiskSpec.planeSphericalDeriv f z ≤ _
      rw [derivative_eq_zero_of_eqOn_infty hU.2.1 h (hKU hz)]
      exact le_max_right ..
  · intro h
    apply normalOn_add_infty hU.2.1 (hb.mpr ?_)
      (fun f hmem => (Germs.plane_scalar_bridge U f hU).mp (hf f hmem))
    intro K hK hKU
    obtain ⟨B, hB⟩ := h K hK hKU
    exact ⟨B, fun f hf z hz => hB f hf.1 z hz⟩


private abbrev sphericalSpace : MetricSpace S :=
  sphericalMetric.choose.replaceTopology sphericalMetric.choose_spec.1.symm

private theorem sphericalSpace_dist (x y : S) :
    @dist S sphericalSpace.toDist x y = sphericalDist x y :=
  sphericalMetric.choose_spec.2.1 x y

private def extendMap {X : Type*} [TopologicalSpace X] {U : Set X} (g : C(U, S)) :
    X → S := by
  classical
  exact fun x => if hx : x ∈ U then g ⟨x, hx⟩ else DiskSpec.sphereInfty

private theorem extendMap_apply {X : Type*} [TopologicalSpace X] {U : Set X}
    (g : C(U, S)) (x : U) : extendMap g x = g x := by simp [extendMap, x.2]

private theorem extendMap_continuousOn {X : Type*} [TopologicalSpace X] {U : Set X}
    (g : C(U, S)) : ContinuousOn (extendMap g) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert g.continuous using 1
  ext x
  exact extendMap_apply g x

private def restrictMap {X : Type*} [TopologicalSpace X] {U : Set X}
    {f : X → S} (h : ContinuousOn f U) : C(U, S) :=
  ⟨U.domRestrict f, continuousOn_iff_continuous_domRestrict.mp h⟩

/-- Compact sets of the open subtype correspond to ambient compact subsets
of the domain. The functions outside the domain play no role. -/
private theorem compactOpen_iff {ι X : Type*} [TopologicalSpace X] {U : Set X}
    {l : Filter ι} {G : ι → C(U, S)} {g : C(U, S)}
    {F : ι → X → S} {f : X → S}
    (hG : ∀ᶠ i in l, ∀ x : U, G i x = F i x) (hg : ∀ x : U, g x = f x) :
    Tendsto G l (𝓝 g) ↔ TendstoLocallyUniformlyOn l sphericalDist (fun _ => U) F U f := by
  letI := sphericalSpace
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  constructor
  · intro h
    refine ⟨fun _ _ hKU => Eventually.of_forall fun _ => hKU, ?_⟩
    intro K hK hKU ε hε
    let L : Set U := Subtype.val ⁻¹' K
    have hL : IsCompact L := Subtype.isCompact_iff.mpr (by
      simpa only [L, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hKU] using hK)
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (h L hL)) ε hε, hG] with i hi hGi x hx
    let y : U := ⟨x, hKU hx⟩
    have hh := hi y hx
    rw [hGi y, hg y, dist_comm, sphericalSpace_dist] at hh
    exact hh
  · intro h K hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [h.2 (Subtype.val '' K) (hK.image continuous_subtype_val)
      (show Subtype.val '' K ⊆ U from fun _ ⟨x, _, h⟩ => h ▸ x.2) ε hε, hG] with i hi hGi x hx
    rw [hGi x, hg x, dist_comm, sphericalSpace_dist]
    exact hi x (mem_image_of_mem _ hx)

/-- Approximate each term in a sequence in the closure by a family member
with error at most the chosen vanishing tolerance. -/
private theorem compact_closure_of_subsequences {Y : Type*} [PseudoMetricSpace Y]
    {A : Set Y} (h : ∀ F : ℕ → Y, (∀ n, F n ∈ A) →
      ∃ σ : ℕ → ℕ, ∃ y : Y, StrictMono σ ∧ Tendsto (F ∘ σ) atTop (𝓝 y)) :
    IsCompact (closure A) := by
  apply IsSeqCompact.isCompact
  intro G hG
  obtain ⟨F, hF, hdist⟩ : ∃ F : ℕ → Y, (∀ n, F n ∈ A) ∧
      ∀ n, dist (F n) (G n) < 1 / ((n : ℝ) + 1) := by
    have hex (n : ℕ) := Metric.mem_closure_iff.mp (hG n) (1 / ((n : ℝ) + 1)) (by positivity)
    choose F hF hdist using hex
    exact ⟨F, hF, fun n => by rw [dist_comm]; exact hdist n⟩
  obtain ⟨σ, y, hσ, hy⟩ := h F hF
  refine ⟨y, mem_closure_of_tendsto hy (Eventually.of_forall fun n => hF (σ n)), σ, hσ, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop).eventually
    (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall, Metric.tendsto_nhds.mp hy _ (half_pos hε)] with n hn hn'
  have htri := dist_triangle (G (σ n)) (F (σ n)) y
  rw [dist_comm (G (σ n)) (F (σ n))] at htri
  have hclose := hdist (σ n)
  dsimp [Function.comp_def] at hn hn' ⊢
  linarith

theorem normalOn_iff_compactClosure : normalOn_iff_compactClosure_type := by
  intro X _ _ _ _ U family hU hf
  letI := sphericalSpace
  letI := hU.locallyCompactSpace
  letI := UniformSpace.pseudoMetricSpace C(U, S)
  constructor
  · intro h
    apply compact_closure_of_subsequences
    intro G hG
    choose F hF hGF using hG
    obtain ⟨σ, f, hσ, hc, hl⟩ := h.2 F hF
    exact ⟨σ, restrictMap hc, hσ,
      (compactOpen_iff (G := G ∘ σ) (g := restrictMap hc)
        (Eventually.of_forall fun i => hGF (σ i)) (fun _ => rfl)).mpr hl⟩
  · intro h
    refine ⟨hU, fun F hF => ?_⟩
    let G (n : ℕ) : C(U, S) := restrictMap (hf (F n) (hF n))
    obtain ⟨g, _, σ, hσ, hl⟩ := h.tendsto_subseq
      (x := G) (fun n => subset_closure ⟨F n, hF n, fun _ => rfl⟩)
    exact ⟨σ, extendMap g, hσ, extendMap_continuousOn g,
      (compactOpen_iff (G := G ∘ σ) (g := g) (Eventually.of_forall fun _ _ => rfl)
        (fun x => (extendMap_apply g x).symm)).mp hl⟩

private theorem pointwise_of_compact_convergence {ι X : Type*} [TopologicalSpace X]
    {l : Filter ι} {D : ι → Set X} {F : ι → X → S} {U : Set X} {f : X → S}
    (h : TendstoLocallyUniformlyOn l sphericalDist D F U f) {x : X} (hx : x ∈ U) :
    Tendsto (fun i => F i x) l (𝓝 (f x)) := by
  letI := sphericalSpace
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.2 {x} isCompact_singleton (singleton_subset_iff.mpr hx) ε hε] with i hi
  rw [sphericalSpace_dist]
  exact hi x (mem_singleton x)

private theorem unique_compact_limit {ι X : Type*} [TopologicalSpace X]
    {l : Filter ι} [l.NeBot] {D₁ D₂ : ι → Set X} {F : ι → X → S} {U : Set X} {f g : X → S}
    (hf : TendstoLocallyUniformlyOn l sphericalDist D₁ F U f)
    (hg : TendstoLocallyUniformlyOn l sphericalDist D₂ F U g) : EqOn f g U :=
  fun _ hx => tendsto_nhds_unique (pointwise_of_compact_convergence hf hx)
    (pointwise_of_compact_convergence hg hx)

theorem normalOn_ultralimit : normalOn_ultralimit_type := by
  classical
  intro X _ _ _ _ U family u F hn hc hF
  haveI : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨i₀, hi₀⟩ := hF.exists
  let G (i : ℕ) : C(U, S) := if hi : F i ∈ family then restrictMap (hc _ hi)
    else restrictMap (hc _ hi₀)
  have hG : ∀ᶠ i in freeFilter u, ∀ x : U, G i x = F i x :=
    hF.mono fun i hi x => by simp [G, hi, restrictMap]
  have hG' : ∀ᶠ i in freeFilter u, G i ∈ closure (restrictedFamily U family) :=
    (hF.and hG).mono fun i hi => subset_closure ⟨F i, hi.1, hi.2⟩
  obtain ⟨g, _, hg⟩ := compactUltralimit u.val _ G
    ((normalOn_iff_compactClosure hn.1 hc).mp hn) hG'
  have hl := (compactOpen_iff hG (fun x => (extendMap_apply g x).symm)).mp hg
  exact ⟨extendMap g, extendMap_continuousOn g, hl, fun _ h => unique_compact_limit h hl⟩

/-- Pointwise ultrafilter limits on the compact sphere identify the limits on
overlapping neighborhoods. A finite subcover gives convergence on each compact set. -/
private theorem glue_compact_limits {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {U : Set X} {D : ℕ → Set X} {F : ℕ → X → S} (u : FreeUltrafilter)
    (hD : EventuallyContainsCompacts (freeFilter u) D U)
    (hloc : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ g, ContinuousOn g V ∧
        TendstoLocallyUniformlyOn (freeFilter u) sphericalDist (fun _ => V) F V g) :
    ∃ f, ContinuousOn f U ∧ TendstoLocallyUniformlyOn (freeFilter u) sphericalDist D F U f := by
  classical
  haveI : (freeFilter u).NeBot := u.val.neBot
  have hex (x : X) : ∃ y : S, Tendsto (fun i => F i x) (freeFilter u) (𝓝 y) := by
    obtain ⟨y, _, hy⟩ := compactUltralimit u.val univ (fun i => F i x) isCompact_univ
      (Eventually.of_forall fun _ => mem_univ _)
    exact ⟨y, hy⟩
  choose f hf using hex
  have heq {V : Set X} {g : X → S}
      (h : TendstoLocallyUniformlyOn (freeFilter u) sphericalDist (fun _ => V) F V g) :
      EqOn f g V :=
    fun x hx => tendsto_nhds_unique (hf x) (pointwise_of_compact_convergence h hx)
  refine ⟨f, ?_, hD, ?_⟩
  · intro x hx
    obtain ⟨V, hV, hxV, g, hg, hl⟩ := hloc x hx
    exact ((hg.congr (heq hl)).continuousAt (hV.mem_nhds hxV)).continuousWithinAt
  · intro K hK hKU ε hε
    have hexK (x : K) : ∃ L : Set X, IsCompact L ∧ L ∈ 𝓝 x.val ∧
        ∀ᶠ i in freeFilter u, ∀ y ∈ L, sphericalDist (F i y) (f y) < ε := by
      obtain ⟨V, hV, hxV, g, _, hl⟩ := hloc x (hKU x.2)
      obtain ⟨L, hLx, hLV, hL⟩ := local_compact_nhds (hV.mem_nhds hxV)
      refine ⟨L, hL, hLx, (hl.2 L hL hLV ε hε).mono ?_⟩
      intro i hi y hy
      rw [heq hl (hLV hy)]
      exact hi y hy
    choose L _ hLx hL using hexK
    obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => L ⟨x, hx⟩) (fun x hx => hLx ⟨x, hx⟩)
    filter_upwards [t.eventually_all.mpr (fun j _ => hL j)] with i hi x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (ht hx)
    exact hi j hj x hxj

theorem normalOn_of_locallyNormal : normalOn_of_locallyNormal_type := by
  intro X _ _ _ _ U family hU hloc
  refine ⟨hU, fun F hF => ?_⟩
  obtain ⟨u⟩ := freeUltrafilterExists
  have hlocal (x : X) (hx : x ∈ U) := by
    show ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ g, ContinuousOn g V ∧
        TendstoLocallyUniformlyOn (freeFilter u) sphericalDist (fun _ => V) F V g
    obtain ⟨V, _, hxV, hV⟩ := hloc x hx
    have hc (g) (hg : g ∈ family) : ContinuousOn g V := by
      obtain ⟨σ, f, _, hfc, hlim⟩ := hV.2 (fun _ => g) (fun _ => hg)
      apply hfc.congr
      intro y hy
      exact tendsto_nhds_unique tendsto_const_nhds (pointwise_of_compact_convergence hlim hy)
    obtain ⟨g, hgc, hgl, _⟩ := normalOn_ultralimit u F hV hc (Eventually.of_forall hF)
    exact ⟨V, hV.1, hxV, g, hgc, hgl⟩
  obtain ⟨f, hfc, hl⟩ := glue_compact_limits (F := F) (U := U) u
    (D := fun _ => U) (fun _ _ hKU => Eventually.of_forall fun _ => hKU) hlocal
  obtain ⟨σ, hσ, hlim⟩ := subsequenceLocallyUniformlyOn u sphericalDist
    (fun _ => U) F U f hU hl
  exact ⟨σ, f, hσ, hfc, hlim⟩

private theorem model_locallyCompact (M : Model) : LocallyCompactSpace M.Point := by
  cases M
  · exact inferInstanceAs (LocallyCompactSpace ℂ)
  · exact inferInstanceAs (LocallyCompactSpace S)

private theorem model_secondCountable (M : Model) : SecondCountableTopology M.Point := by
  cases M
  · exact inferInstanceAs (SecondCountableTopology ℂ)
  · letI := sphericalSpace
    exact inferInstanceAs (SecondCountableTopology S)

theorem normalOn_varyingDomains_ultralimit : normalOn_varyingDomains_ultralimit_type := by
  intro M D F U u hU hF hD hloc
  letI := model_locallyCompact M
  letI := model_secondCountable M
  haveI : (freeFilter u).NeBot := u.val.neBot
  have hlocal (x : M.Point) (hx : x ∈ U) := by
    show ∃ V : Set M.Point, IsOpen V ∧ x ∈ V ∧
      ∃ g, ContinuousOn g V ∧
        TendstoLocallyUniformlyOn (freeFilter u) sphericalDist (fun _ => V) F V g
    obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_subset hU hx
    have hcl : closure (interior L) ⊆ L := closure_minimal interior_subset hL.isClosed
    obtain ⟨family, hn, hh, hfam⟩ := hloc _ isOpen_interior
      (hL.of_isClosed_subset isClosed_closure hcl) (hcl.trans hLU)
    have hc (f) (hf : f ∈ family) : ContinuousOn f (interior L) :=
      fun y hy => ((Germs.holomorphic_iff _ _).mp (hh _ hf)).2 y hy |>.1.continuousWithinAt
    obtain ⟨g, hgc, hgl, _⟩ := normalOn_ultralimit u F hn hc hfam
    exact ⟨interior L, isOpen_interior, hxL, g, hgc, hgl⟩
  obtain ⟨f, _, hl⟩ := glue_compact_limits u hD hlocal
  have hh : HolomorphicConvergence (M := M) (N := .sphere) (freeFilter u) D F U f :=
    ⟨hU, hF, hl⟩
  exact ⟨f, holomorphicLimit hh, hh, fun _ hg => unique_compact_limit hg hl⟩

open private density_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem normalOn_pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} {V : Set Y} {A : Set (X → S)} {B : Set (Y → S)} {e : Y → X}
    (h : NormalSpec.NormalOn U A) (hV : IsOpen V) (he : ContinuousOn e V)
    (heU : MapsTo e V U) (hB : ∀ f ∈ B, ∃ g ∈ A, EqOn f (g ∘ e) V) :
    NormalSpec.NormalOn V B := by
  classical
  refine ⟨hV, fun F hF => ?_⟩
  choose G hG hEq using fun n => hB (F n) (hF n)
  obtain ⟨σ, g, hσ, hgc, hl⟩ := h.2 G hG
  refine ⟨σ, g ∘ e, hσ, hgc.comp he heU,
    fun _ _ hKV => Eventually.of_forall fun _ => hKV, ?_⟩
  intro K hK hKV ε hε
  filter_upwards [hl.2 (e '' K) (hK.image_of_continuousOn (he.mono hKV))
      (image_subset_iff.mpr (heU.mono_left hKV)) ε hε] with n hn y hy
  change sphericalDist (F (σ n) y) (g (e y)) < ε
  rw [hEq (σ n) (hKV hy)]
  exact hn _ (mem_image_of_mem _ hy)

private theorem chart_pullback_holomorphic {M : Model} {U : Set M.Point}
    {B : Set ℂ} {f : M.Point → S} (c : M.Chart)
    (hB : IsOpen B) (hBT : B ⊆ (chart c).target)
    (hBU : MapsTo (chart c).symm B U) (hf : Holomorphic (M := M) (N := .sphere) U f) :
    Holomorphic (M := .plane) (N := .sphere) B (f ∘ (chart c).symm) := by
  apply (Germs.holomorphic_iff _ _).mpr
  refine ⟨hB, fun z hz => ?_⟩
  have ht := hBT hz
  have h := (Germs.holomorphic_iff _ _).mp hf |>.2 ((chart c).symm z) (hBU hz)
  refine ⟨h.1.comp (chart_inverse_continuous c ht), fun _ d _ hd => ?_⟩
  have hh := h.2 c d ((chart c).map_target ht) hd
  rw [(chart c).right_inv ht] at hh
  exact hh

private theorem chart_pullback_derivative {M : Model} {U : Set M.Point} {B : Set ℂ}
    {f : M.Point → S} (c : M.Chart)
    (hB : IsOpen B) (hBT : B ⊆ (chart c).target)
    (hBU : MapsTo (chart c).symm B U) (hf : Holomorphic (M := M) (N := .sphere) U f)
    {z : ℂ} (hz : z ∈ B) :
    derivativeNorm (M := M) (N := .sphere) f ((chart c).symm z) =
      DiskSpec.planeSphericalDeriv (f ∘ (chart c).symm) z / density M z := by
  let G := f ∘ (chart c).symm
  let d := chosenChart .sphere (G z)
  have hd := Germs.chart_valid .sphere (G z)
  have hnorm := Germs.derivative_norm_in_charts c d hf (hBU hz)
    ((chart c).map_target (hBT hz)) hd
  rw [(chart c).right_inv (hBT hz)] at hnorm
  have hp := Germs.derivative_norm_in_charts () d
    (chart_pullback_holomorphic c hB hBT hBU hf) hz trivial hd
  change DiskSpec.planeSphericalDeriv G z =
    ‖deriv (coordinateMap c d f) z‖ * density .sphere (chart d (G z)) / 1 at hp
  rw [div_one] at hp
  rw [hp]
  exact hnorm

private theorem density_continuous (M : Model) : Continuous (density M) := by
  cases M
  · exact continuous_const
  · change Continuous (fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹)
    exact (continuous_const.add (continuous_norm.pow 2)).inv₀ (by
      intro z
      exact ne_of_gt (show (0 : ℝ) < 1 + ‖z‖ ^ 2 by positivity))

private theorem density_le_one (M : Model) (z : ℂ) : density M z ≤ 1 := by
  cases M
  · exact le_rfl
  · change (1 + ‖z‖ ^ 2)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg ‖z‖))

private theorem compact_bound_of_local_bounds {M : Model} {U : Set M.Point}
    {family : Set (M.Point → S)}
    (h : ∀ x ∈ U, ∃ V : Set M.Point, V ∈ 𝓝 x ∧ ∃ B : ℝ,
      ∀ f ∈ family, ∀ y ∈ V, derivativeNorm (N := .sphere) f y ≤ B) :
    LocallyBoundedSphericalDerivatives U family := by
  classical
  intro K hK hKU
  choose V hV B hB using fun x : K => h x (hKU x.2)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => V ⟨x, hx⟩) (fun x hx => hV ⟨x, hx⟩)
  refine ⟨∑ i ∈ t, max (B i) 0, ?_⟩
  intro f hf y hy
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (ht hy)
  exact (hB j f hf y hyj).trans ((le_max_left ..).trans
    (Finset.single_le_sum (f := fun i => max (B i) 0) (fun i _ => le_max_right ..) hj))

theorem normalOn_iff_locallyBoundedSphericalDerivatives :
    normalOn_iff_locallyBoundedSphericalDerivatives_type := by
  intro M U family hU hf
  letI := model_locallyCompact M
  letI := model_secondCountable M
  have localMarty (x : M.Point) {W : Set M.Point} (hW : IsOpen W)
      (hx : x ∈ W) (hWU : W ⊆ U) :
      ∃ V : Set M.Point, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧
        (NormalSpec.NormalOn W family → ∃ C : ℝ,
          ∀ f ∈ family, ∀ y ∈ V, derivativeNorm (N := .sphere) f y ≤ C) ∧
        ((∃ C : ℝ, ∀ f ∈ family, ∀ y ∈ W, derivativeNorm (N := .sphere) f y ≤ C) →
          NormalSpec.NormalOn V family) := by
    let c := chosenChart M x
    have hc := Germs.chart_valid M x
    let T := (chart c).target ∩ (chart c).symm ⁻¹' W
    have hT : IsOpen T := chart_inverse_open_preimage c hW
    have hcx : chart c x ∈ T := ⟨(chart c).map_source hc, by
      change (chart c).symm (chart c x) ∈ W
      rwa [(chart c).left_inv hc]⟩
    obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp hT _ hcx
    let B := Metric.ball (chart c x) r
    let L := Metric.closedBall (chart c x) (r / 2)
    let V := (chart c).source ∩ chart c ⁻¹' Metric.ball (chart c x) (r / 2)
    have hVo : IsOpen V := chart_open_preimage c Metric.isOpen_ball
    have hLB : L ⊆ B := Metric.closedBall_subset_ball (by linarith)
    have hVx : x ∈ V := ⟨hc, Metric.mem_ball_self (half_pos hr)⟩
    have hVz {y : M.Point} (hy : y ∈ V) : chart c y ∈ L := Metric.ball_subset_closedBall hy.2
    have hVW : V ⊆ W := fun y hy => by
      have hh := (hrT (hLB (hVz hy))).2
      change (chart c).symm (chart c y) ∈ W at hh
      rwa [(chart c).left_inv hy.1] at hh
    have hBT : B ⊆ (chart c).target := fun _ hz => (hrT hz).1
    have hBW : MapsTo (chart c).symm B W := fun _ hz => (hrT hz).2
    have hBU : MapsTo (chart c).symm B U := hBW.mono_right hWU
    let A := (fun f : M.Point → S => f ∘ (chart c).symm) '' family
    have hA : ∀ g ∈ A, DiskSpec.PlaneSphereHolomorphicOn B g := by
      rintro _ ⟨f, hmem, rfl⟩
      exact chart_pullback_holomorphic c Metric.isOpen_ball hBT hBU (hf f hmem)
    have hm := marty_on_domain
      ⟨⟨_, Metric.mem_ball_self hr⟩, Metric.isOpen_ball, Metric.isPreconnected_ball⟩ hA
    refine ⟨V, hVo, hVx, hVW, ?_, ?_⟩
    · intro hn
      have hnA : NormalSpec.NormalOn B A :=
        normalOn_pullback hn Metric.isOpen_ball (fun z hz =>
          (chart_inverse_continuous c (hBT hz)).continuousWithinAt) hBW
          (by rintro _ ⟨f, hmem, rfl⟩; exact ⟨f, hmem, fun _ _ => rfl⟩)
      obtain ⟨C, hC⟩ := hm.mp hnA L (isCompact_closedBall ..) hLB
      obtain ⟨a, _, ha⟩ := (isCompact_closedBall (chart c x) (r / 2)).exists_isMinOn
        ⟨_, Metric.mem_closedBall_self (half_pos hr).le⟩ (density_continuous M).continuousOn
      refine ⟨max C 0 / density M a, fun f hmem y hy => ?_⟩
      have hbound := hC _ (mem_image_of_mem _ hmem) _ (hVz hy)
      have hnorm := chart_pullback_derivative c Metric.isOpen_ball hBT hBU (hf f hmem)
        (hLB (hVz hy))
      rw [(chart c).left_inv hy.1] at hnorm
      rw [hnorm]
      exact (div_le_div_of_nonneg_right (hbound.trans (le_max_left ..))
        (density_pos M _).le).trans
        (div_le_div_of_nonneg_left (le_max_right ..) (density_pos M _) (ha (hVz hy)))
    · rintro ⟨C, hC⟩
      have hnA : NormalSpec.NormalOn B A := hm.mpr fun K _ hKB => by
        refine ⟨max C 0, ?_⟩
        rintro _ ⟨f, hmem, rfl⟩ z hz
        have hnorm := chart_pullback_derivative c Metric.isOpen_ball hBT hBU (hf f hmem) (hKB hz)
        have heq := (eq_div_iff (density_pos M z).ne').mp hnorm
        change DiskSpec.planeSphericalDeriv (f ∘ (chart c).symm) z ≤ max C 0
        rw [← heq]
        exact (mul_le_mul_of_nonneg_right ((hC f hmem _ (hBW (hKB hz))).trans (le_max_left ..))
          (density_pos M _).le).trans (mul_le_of_le_one_right (le_max_right ..) (density_le_one M z))
      refine normalOn_pullback hnA hVo
        (fun y hy => (chart_continuous c hy.1).continuousWithinAt)
        (fun y hy => hLB (hVz hy)) ?_
      intro f hmem
      exact ⟨_, mem_image_of_mem _ hmem, fun _ hy => (congrArg f ((chart c).left_inv hy.1)).symm⟩
  constructor
  · intro hn
    apply compact_bound_of_local_bounds
    intro x hx
    obtain ⟨V, hV, hxV, _, h, _⟩ := localMarty x hU hx Subset.rfl
    exact ⟨V, hV.mem_nhds hxV, h hn⟩
  · intro hb
    apply normalOn_of_locallyNormal hU
    intro x hx
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
    obtain ⟨V, _, hxV, hVI, _, h⟩ := localMarty x isOpen_interior hxK (interior_subset.trans hKU)
    obtain ⟨C, hC⟩ := hb K hK hKU
    exact ⟨V, hVI.trans (interior_subset.trans hKU), hxV,
      h ⟨C, fun f hf y hy => hC f hf y (interior_subset hy)⟩⟩

end YeChenII
