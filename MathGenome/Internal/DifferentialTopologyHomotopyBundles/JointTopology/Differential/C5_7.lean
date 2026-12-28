import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCompressField
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Flow
import MathGenome.Internal.ODEDynamics.D13Unified.Ch04.LinearGrowth

noncomputable section
namespace JointTopology
open SmoothManifolds ModelData TangentData DifferentialData DoubleData CompressData
  Set Filter Topology Module
open scoped RealInnerProductSpace ContDiff
namespace Compression
open D13Unified D13Unified.Ch06.StateDerivative
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma boundedFlow (X : E → E) (hX : ContDiff ℝ ∞ X) (B : ℝ)
    (hb : ∀ z, ‖X z‖ ≤ B) :
    ∃ P : ℝ → E → E, (∀ t, ContDiff ℝ ∞ (P t)) ∧ (∀ z, P 0 z = z) ∧
      (∀ s t z, P t (P s z) = P (s+t) z) ∧
      ∀ t z, HasDerivAt (fun u => P u z) (X (P t z)) t := by
  let F : AutonomousODE E := ⟨univ,isOpen_univ,fun z => X z.val,
    hX.continuous.comp continuous_subtype_val⟩
  have he : F.eval = X := by
    funext z
    simp [AutonomousODE.eval, Specs.D13Unified.Ch01.AutonomousParameters.autonomousEvalValue,F]
  have hc : ContDiffOn ℝ ∞ F.eval F.domain := he.symm ▸ hX.contDiffOn
  have h1 : ContDiffOn ℝ 1 F.eval F.domain := hc.of_le (by simp)
  have hl := F.locallyLipschitzInState_of_contDiffOn h1
  have hg : ∀ z, (flowInterval F z).carrier = univ := by
    intro z
    obtain ⟨hx,_,_,hm,_⟩ := ODE.canonical_solution F.toODE hl 0 z (mem_univ z)
    refine Ch04.LinearGrowth.global_existence F.toODE hl (Set.eq_univ_of_forall fun p =>
      mem_univ p.2) ?_ _ hm
    intro R _
    refine ⟨B,0,(norm_nonneg _).trans (hb 0),le_rfl,fun t _ y => ?_⟩
    simpa only [AutonomousODE.toODE_eval,he,zero_mul,add_zero] using hb y
  have hd : flowDomain F = univ :=
    Set.eq_univ_of_forall fun p => ⟨mem_univ _,by rw [hg]; trivial⟩
  have hs : ContDiff ℝ ∞ (fun p : ℝ × E => flow F p.1 p.2) := by
    rw [← contDiffOn_univ,← hd,contDiffOn_infty]
    intro k
    by_cases hk : k = 0
    · subst k
      exact (Ch06.CkDependence.autonomous_joint_ck 1 le_rfl _ h1).of_le (by simp)
    exact Ch06.CkDependence.autonomous_joint_ck k (Nat.one_le_iff_ne_zero.mpr hk) _
      (hc.of_le (by simp))
  have h0 : ∀ z, flow F 0 z = z := fun z => (flow_ivp F h1 (mem_univ z)).2.2
  have hder : ∀ t z, HasDerivAt (fun u => flow F u z) (X (flow F t z)) t := by
    intro t z
    simpa only [AutonomousODE.toODE_eval,he] using
      (flow_ivp F h1 (mem_univ z)).1.2.2 t (by rw [hg]; trivial)
  refine ⟨flow F, fun t => hs.comp (contDiff_const.prodMk contDiff_id),h0,?_,hder⟩
  intro s t z
  obtain ⟨_,_,_,_,_,hu,_⟩ := ODE.canonical_solution F.toODE hl 0 (flow F s z) (mem_univ _)
  refine (hu OpenTimeInterval.whole (fun r => flow F (s+r) z)
    ⟨⟨?_,fun _ _ => mem_univ _,?_⟩,mem_univ _,by simp⟩).2 (mem_univ t)
  · exact ((hs.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const)).of_le
      (by simp)).contDiffOn
  · intro r _
    rw [AutonomousODE.toODE_eval,he]
    exact (hder (s+r) z).comp_const_add s r

variable {n : ℕ}

private lemma escapeTime (v : Space n) (K A : Set (Space n))
    (hk : IsCompact K) (ha : IsCompact A) (c : ℝ) (hc : 0 < c)
    (X : Space n → Space n) (hx : ∀ z, c ≤ ⟪X z,v⟫)
    (P : ℝ → Space n → Space n) (h0 : ∀ z, P 0 z = z)
    (hd : ∀ t z, HasDerivAt (fun u => P u z) (X (P t z)) t) :
    ∃ t, ∀ z ∈ A, P t z ∉ K := by
  have h : Continuous (fun z => ⟪z,v⟫) := continuous_id.inner continuous_const
  obtain ⟨b,hb⟩ := (hk.image h).bddAbove
  obtain ⟨a,ha'⟩ := (ha.image h).bddBelow
  obtain ⟨t,ht⟩ := exists_gt (max 0 ((b-a)/c))
  obtain ⟨ht0,htc⟩ := max_lt_iff.mp ht
  have hl := (div_lt_iff₀ hc).mp htc
  refine ⟨t,?_⟩
  intro z hz htz
  let g := fun u => ⟪P u z,v⟫
  have hg : ∀ u, HasDerivAt g ⟪X (P u z),v⟫ u := by
    intro u
    simpa [g] using (hd u z).inner ℝ (hasDerivAt_const u v)
  have hdiff : Differentiable ℝ g := fun u => (hg u).differentiableAt
  have hle := (convex_univ (𝕜 := ℝ) (E := ℝ)).mul_sub_le_image_sub_of_le_deriv
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (C := c) (fun u _ => by rw [(hg u).deriv]; exact hx _) 0 (mem_univ _) t (mem_univ _) ht0.le
  unfold g at hle
  rw [h0,sub_zero] at hle
  have h₁ : a ≤ ⟪z,v⟫ := ha' (mem_image_of_mem _ hz)
  have h₂ : ⟪P t z,v⟫ ≤ b := hb (mem_image_of_mem _ htz)
  linarith

omit [FiniteDimensional ℝ E] in
private lemma flowDifferential (X : E → E) (P : ℝ → E → E)
    (hs : ∀ t, ContDiff ℝ ∞ (P t)) (h0 : ∀ z, P 0 z = z)
    (ha : ∀ s t z, P t (P s z) = P (s+t) z)
    (hd : ∀ t z, HasDerivAt (fun u => P u z) (X (P t z)) t) (t : ℝ) (z : E) :
    Function.Injective (fderiv ℝ (P t) z) ∧
      fderiv ℝ (P t) z (X z) = X (P t z) := by
  have hp := ((hs t).differentiable (by simp) z).hasFDerivAt
  constructor
  · have hinv := (((hs (-t)).differentiable (by simp) (P t z)).hasFDerivAt.comp z hp)
    rw [show P (-t) ∘ P t = id from funext fun y => by simp [ha,h0]] at hinv
    have he := hinv.unique (hasFDerivAt_id z)
    apply Function.Injective.of_comp (f := fderiv ℝ (P (-t)) (P t z))
    change Function.Injective ((fderiv ℝ (P (-t)) (P t z)).comp (fderiv ℝ (P t) z))
    rw [he]
    exact Function.injective_id
  · have hd0 := hd 0 z
    rw [h0] at hd0
    have hp0 : HasFDerivAt (P t) (fderiv ℝ (P t) z) (P 0 z) := by rwa [h0]
    have h := hp0.comp_hasDerivAt 0 hd0
    have ht := (hd (0+t) z).comp_add_const 0 t
    rw [zero_add] at ht
    apply h.unique
    simpa only [Function.comp_def,ha] using ht


private lemma projection (v : Space n) (hv : ‖v‖ = 1) :
    ∃ Q : Space n →L[ℝ] ModelData.Euclidean (n-1), ∀ w, Q w = 0 → ∃ r : ℝ, r • v = w := by
  let W := Submodule.span ℝ {v}
  have hw : finrank ℝ W = 1 := finrank_span_singleton (by
    intro h; simp [h] at hv)
  have hr := W.finrank_quotient_add_finrank
  rw [hw] at hr
  have hd : finrank ℝ (Space n ⧸ W) = finrank ℝ (ModelData.Euclidean (n-1)) := by
    simp [Space,ModelData.Euclidean] at hr ⊢
    omega
  let J := LinearEquiv.ofFinrankEq _ _ hd
  refine ⟨(J.toLinearMap.comp W.mkQ).toContinuousLinearMap,?_⟩
  intro w h
  have hz : W.mkQ w = 0 := J.injective (h.trans (map_zero J).symm)
  exact Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero W).mp hz)

private lemma compressAmbient (v : Space n) (hv : ‖v‖ = 1) (X : Space n → Space n)
    (K A : Set (Space n)) (c B : ℝ) (hs : ContDiff ℝ ∞ X) (hk : IsCompact K)
    (hout : ∀ z, z ∉ K → X z = v) (hc : 0 < c) (hx : ∀ z, c ≤ ⟪X z,v⟫)
    (hb : ∀ z, ‖X z‖ ≤ B) (ha : IsCompact A) :
    ∃ H : Space n → ModelData.Euclidean (n-1), ContDiff ℝ ∞ H ∧
      ∀ z ∈ A, ∀ w, fderiv ℝ H z w = 0 → ∃ r : ℝ, r • X z = w := by
  obtain ⟨P,hp,h0,hadd,hd⟩ := boundedFlow X hs B hb
  obtain ⟨t,ht⟩ := escapeTime v K A hk ha c hc X hx P h0 hd
  obtain ⟨Q,hq⟩ := projection v hv
  refine ⟨Q ∘ P t,Q.contDiff.comp (hp t),?_⟩
  intro z hz w hw
  rw [(Q.hasFDerivAt.comp z (((hp t).differentiable (by simp)) z).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply] at hw
  obtain ⟨r,hr⟩ := hq _ hw
  obtain ⟨hi,he⟩ := flowDifferential X P hp h0 hadd hd t z
  exact ⟨r,hi (by rw [map_smul,he,hout _ (ht z hz),hr])⟩

open EmbeddedData
private lemma postcompose {m k : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    (S : Manifold m a M) (T : Manifold n .euclidean (ModelData.Euclidean n))
    (U : Manifold k .euclidean (ModelData.Euclidean k))
    (ht : euclideanChart n ∈ T.smoothStructure.val)
    (hu : euclideanChart k ∈ U.smoothStructure.val)
    (f : M → ModelData.Euclidean n) (hf : IsSmoothImmersion S T f)
    (g : ModelData.Euclidean n → ModelData.Euclidean k) (hg : ContDiff ℝ ∞ g)
    (hinj : ∀ x (D : TangentData.TangentSpace T (f x) ≃ₗ[ℝ] ModelData.Euclidean n),
      IsChartCoordinates T (f x) (euclideanChart n) D →
      ∀ w, fderiv ℝ g (f x) (D (differential S T f hf.1 x w)) = 0 →
        D (differential S T f hf.1 x w) = 0) :
    IsSmoothImmersion S U (g ∘ f) := by
  have hgs : IsSmooth T U g := by
    intro y
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ T.smoothStructure.property.1
      U.smoothStructure.property.1 g y).mpr
    exact ⟨hg.continuous.continuousAt,_,ht,_,hu,mem_univ _,mem_univ _,
      univ,isOpen_univ,mem_univ _,g,hg.contDiffOn,Eventually.of_forall fun _ => rfl⟩
  have hgf : IsSmooth S U (g ∘ f) := manifoldContDiff_comp ⊤ _ _ _
    T.smoothStructure.property.1.1 _ _ hf.1 hgs
  refine ⟨hgf,?_⟩
  intro x
  obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 x
  have hi := (MapClasses.chart_invariants S T f
    (manifoldContDiff_of_le ⊤ 1 _ _ f le_top hf.1) x e _ he ht hx (mem_univ _)).2.1.mp (hf.2 x)
  apply (MapClasses.chart_invariants S U (g ∘ f)
    (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hgf) x e _ he hu hx (mem_univ _)).2.1.mpr
  rw [FiniteRegularity.chartDerivative_comp ⊤ le_top e (euclideanChart n) (euclideanChart k)
    f g x hx (hf.1 x).1 ((hf.1 x).2 e he _ ht hx (mem_univ _))
    ((hgs (f x)).2 _ ht _ hu (mem_univ _) (mem_univ _))]
  have hder : FiniteRegularityData.chartDerivative (euclideanChart n) (euclideanChart k)
      g (f x) = fderiv ℝ g (f x) :=
    FiniteRegularity.coordinateDerivative_eq _ _ _ (mem_univ _) _
      ⟨g, (hg.differentiable (by simp) _).hasFDerivAt,Eventually.of_forall fun _ => rfl⟩
  rw [hder]
  obtain ⟨R,hR⟩ := FiniteRegularity.exists_smooth_chart_coordinates S x e he hx
  obtain ⟨D,hD⟩ := FiniteRegularity.exists_smooth_chart_coordinates T (f x) _ ht (mem_univ _)
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨w,rfl⟩ := R.surjective z
  have heq := FiniteRegularity.smooth_jacobian_coordinateDerivative S T f hf.1 x _
    (differential_spec S T f hf.1 x) e _ he ht hx (mem_univ _) R D hR hD w
  rw [ContinuousLinearMap.comp_apply,← heq] at hz
  apply hi
  rw [map_zero,← heq]
  exact hinj x D hD w hz

end Compression

/-- Compression of a compact immersion with transverse double points. -/
theorem compression : compressionType := by
  intro m hm a M _ _ S T ht f hf htriple hdouble α ha hn ho U hu
  obtain ⟨_,v,X,K,c,B,hv,_,_,hs,hk,hout,hc,hx,hb,hpos⟩ :=
    DCompressField.field hm S T ht f hf htriple hdouble α ha hn ho
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+m) => ℝ)).symm
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf.1 x).1
  obtain ⟨H,hH,hker⟩ := Compression.compressAmbient v hv X K (range (L ∘ f))
    c B hs hk hout hc hx hb (isCompact_range (L.continuous.comp cf))
  refine ⟨_,Compression.postcompose S T U ht hu f hf (H ∘ L) (hH.comp L.contDiff) ?_⟩
  intro x D hD w hw
  let A := differential S T f hf.1 x
  let β := ‖α x‖⁻¹ • α x
  have hor : ⟪L (D (A w)),β⟫ = 0 := by
    unfold β
    rw [real_inner_smul_right,show ⟪L (D (A w)),α x⟫ = 0 from
      ho x A (differential_spec S T f hf.1 x) D hD w,mul_zero]
  rw [(((hH.differentiable (by simp)) (L (f x))).hasFDerivAt.comp (f x)
    L.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply] at hw
  obtain ⟨r,hr⟩ := hker (L (f x)) (mem_range_self x) (L (D (A w))) hw
  rw [← hr,real_inner_smul_left] at hor
  have hr0 := (mul_eq_zero.mp hor).resolve_right (hpos x).ne'
  apply L.injective
  change L (D (A w)) = _
  rw [← hr,hr0,zero_smul,map_zero]

end JointTopology
