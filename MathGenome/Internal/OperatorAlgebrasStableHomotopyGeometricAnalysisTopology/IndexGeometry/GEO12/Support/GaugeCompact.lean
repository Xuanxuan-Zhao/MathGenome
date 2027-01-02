import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD02_01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeCurvatureSup
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeInteriorFirst
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeInteriorHigher
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeCompact
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.MetricSpace.Equicontinuity

noncomputable section
open Set Filter Topology
open scoped UniformConvergence ContDiff Matrix.Norms.Elementwise

open IndexGeometry.GEO12.GaugeInteriorFirst (full)
open private component component_d entryL promote productSmooth productDeriv fieldSmooth
  pd_swap pd_field from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeCurvatureSup
open private basis_vec atBall smoothPd smoothWeight pd_local weightFamily fluxFamily
  covariantFamily ExtendsSmoothly extendFamily ExtendsSmoothly.diff
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeInteriorFirst

namespace IndexGeometry.GEO12.GaugeCompact
open BoundaryHodge Gauge
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set X} {f : ℕ → X → E}

private theorem jetDiff (ho : IsOpen U) (hs : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (k n : ℕ) {x : X} (hx : x ∈ U) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ k (f n)) x :=
  (ho.contDiffOn_iff.mp (hs n) hx).differentiableAt_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k)

private def jetMap (ho : IsOpen U) (hs : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (k n : ℕ) : C(U, X [×k]→L[ℝ] E) :=
  ⟨fun x => iteratedFDeriv ℝ k (f n) x,
    continuousOn_iff_continuous_domRestrict.mp fun _ hx =>
      (jetDiff ho hs k n hx).continuousAt.continuousWithinAt⟩

private theorem jetCompact [FiniteDimensional ℝ E] (ho : IsOpen U)
    (hs : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hb : BoundedJets U f) (k : ℕ) :
    IsCompact (closure (range (jetMap ho hs k))) := by
  let := ho.locallyCompactSpace
  let J := X [×k]→L[ℝ] E
  have : FiniteDimensional ℝ J := by
    unfold J
    induction k with
    | zero => exact (continuousMultilinearCurryFin0 ℝ X E).symm.toLinearEquiv.finiteDimensional
    | succ k ih =>
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => X) E).symm.toLinearEquiv.finiteDimensional
  let S : Set (Set U) := {K | IsCompact K}
  have : T2Space (U →ᵤ[S] J) := UniformOnFun.t2Space_of_covering
    (eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) (show {x} ∈ S from isCompact_singleton))
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun p : C(U,J) => ⇑p) (𝔖 := S) (fun _ h => h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding ?_ ?_
  · intro K _
    apply Equicontinuous.equicontinuousOn
    intro x
    obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds x.property)
    obtain ⟨C,hC⟩ := hb _ (isCompact_closedBall _ _) hsub (k+1)
    refine Metric.equicontinuousAt_iff_right.mpr ?_
    intro ε hε
    have h : Tendsto (fun y : U => C * ‖(x:X) - y‖) (𝓝 x) (𝓝 0) := by
      simpa using (show Continuous (fun y : U => C * ‖(x:X) - y‖) by fun_prop).tendsto x
    filter_upwards [h.eventually (gt_mem_nhds hε),
      continuous_subtype_val.continuousAt.eventually (Metric.closedBall_mem_nhds (x:X) hδ)]
      with y hy hy'
    rintro ⟨_,n,rfl⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((convex_closedBall (x:X) δ).norm_image_sub_le_of_norm_fderiv_le
      (f := iteratedFDeriv ℝ k (f n)) (x := (y:X)) (y := (x:X)) (C := C)
      (fun z hz => jetDiff ho hs k n (hsub hz))
      (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact hC n z hz)
      hy' (Metric.mem_closedBall_self hδ.le)) hy
  · intro K _ x _
    obtain ⟨C,hC⟩ := hb _ (isCompact_singleton (x := (x:X)))
      (singleton_subset_iff.mpr x.property) k
    refine ⟨_, isCompact_closedBall (0 : J) C, ?_⟩
    rintro _ ⟨n,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hC n x rfl

private theorem identify (ho : IsOpen U) (hs : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (h : ∀ k, ∃ g : X → X [×k]→L[ℝ] E,
      TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ k (f n)) g atTop U) :
    ∃ g, SmoothLimit U f g := by
  choose b hb using h
  let g := continuousMultilinearCurryFin0 ℝ X E ∘ b 0
  have step (k : ℕ) (hk : EqOn (b k) (iteratedFDeriv ℝ k g) U) :
      DifferentiableOn ℝ (iteratedFDeriv ℝ k g) U ∧
      EqOn (b (k+1)) (iteratedFDeriv ℝ (k+1) g) U := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => X) E
    have d : TendstoLocallyUniformlyOn
        (fun n => fderiv ℝ (iteratedFDeriv ℝ k (f n))) (L ∘ b (k+1)) atTop U := by
      apply (L.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hb (k+1))).congr
      intro n x _
      exact L.apply_symm_apply _
    have hd := fun x (hx : x ∈ U) =>
      hasFDerivAt_of_tendstoLocallyUniformlyOn ho d
        (fun n _ hy => (jetDiff ho hs k n hy).hasFDerivAt)
        (fun _ hy => ((hb k).congr_right hk).tendsto_at hy) hx
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, ?_⟩
    intro x hx
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, (hd x hx).fderiv]
    exact (L.symm_apply_apply _).symm
  have eq (k : ℕ) : EqOn (b k) (iteratedFDeriv ℝ k g) U := by
    induction k with
    | zero => exact fun x _ => ((continuousMultilinearCurryFin0 ℝ X E).symm_apply_apply _).symm
    | succ k ih => exact (step k ih).2
  refine ⟨g, ?_, fun k => (hb k).congr_right (eq k)⟩
  have d (k : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ k g U) U :=
    (step k (eq k)).1.congr (iteratedFDerivWithin_of_isOpen k ho)
  exact (contDiffOn_iff_continuousOn_differentiableOn ho.uniqueDiffOn).mpr
    ⟨fun k _ => (d k).continuousOn, fun k _ => d k⟩

theorem smoothSubsequence [FiniteDimensional ℝ E] {I : Type} [Countable I]
    {V : I → Set X} (ho : ∀ i, IsOpen (V i)) {u : ℕ → I → X → E}
    (hs : ∀ i n, ContDiffOn ℝ ∞ (u n i) (V i))
    (hb : ∀ i, BoundedJets (V i) (fun n => u n i)) :
    ∃ (φ : ℕ → ℕ) (g : I → X → E), StrictMono φ ∧
      ∀ i, SmoothLimit (V i) (fun n => u (φ n) i) (g i) := by
  classical
  have : ∀ i, LocallyCompactSpace (V i) := fun i => (ho i).locallyCompactSpace
  let p (n : ℕ) (i : I) (k : ℕ) := jetMap (ho i) (hs i) k n
  have hc := isCompact_pi_infinite fun i => isCompact_pi_infinite (jetCompact (ho i) (hs i) (hb i))
  obtain ⟨b,_,φ,hφ,hlim⟩ := hc.tendsto_subseq (x := p)
    (fun n i k => subset_closure (mem_range_self n))
  have ex (i : I) : ∃ g, SmoothLimit (V i) (fun n => u (φ n) i) g := by
    apply identify (ho i) (fun n => hs i (φ n))
    intro k
    refine ⟨fun x => if h : x ∈ V i then b i k ⟨x,h⟩ else 0, ?_⟩
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) k)
    exact h.congr_right fun x => by simp [x.property]
  choose g hg using ex
  exact ⟨φ,g,hφ,hg⟩

section Bounds
variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {K : Set X}

private def BoundAt (K : Set X) (f : ℕ → X → E) (k : ℕ) :=
  ∃ C : ℝ, ∀ n x, x ∈ K → ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C

private theorem common {k : ℕ} (hb : ∀ l ≤ k, BoundAt K f l) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l ≤ k, ∀ n x, x ∈ K → ‖iteratedFDeriv ℝ l (f n) x‖ ≤ C := by
  induction k with
  | zero =>
    obtain ⟨C,hC⟩ := hb 0 le_rfl
    exact ⟨max 1 C, le_max_left .., fun l hl n x hx => by
      obtain rfl := Nat.eq_zero_of_le_zero hl
      exact (hC n x hx).trans (le_max_right ..)⟩
  | succ k ih =>
    obtain ⟨A,hA,ha⟩ := ih fun l hl => hb l (by omega)
    obtain ⟨B,hb⟩ := hb (k+1) le_rfl
    refine ⟨max A B,hA.trans (le_max_left ..),fun l hl n x hx => ?_⟩
    rcases Nat.eq_or_lt_of_le hl with rfl|h
    · exact (hb n x hx).trans (le_max_right ..)
    · exact (ha l (by omega) n x hx).trans (le_max_left ..)

private theorem bilinearBound (L : E →L[ℝ] F →L[ℝ] H)
    {g : ℕ → X → F} (ho : IsOpen U) (hK : K ⊆ U)
    (sf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (sg : ∀ n, ContDiffOn ℝ ∞ (g n) U)
    {k : ℕ} (bf : ∀ l ≤ k, BoundAt K f l) (bg : ∀ l ≤ k, BoundAt K g l) :
    BoundAt K (fun n x => L (f n x) (g n x)) k := by
  obtain ⟨A,hA,ha⟩ := common bf
  obtain ⟨B,hB,hb⟩ := common bg
  refine ⟨‖L‖ * ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * A * B, fun n x hx => ?_⟩
  have h := L.norm_iteratedFDerivWithin_le_of_bilinear (sf n) (sg n) ho.uniqueDiffOn
    (hK hx) (n := k) (by exact_mod_cast (ENat.natCast_lt_top k).le)
  rw [iteratedFDerivWithin_of_isOpen k ho (hK hx)] at h
  apply h.trans
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg L)
  rw [iteratedFDerivWithin_of_isOpen i ho (hK hx),
    iteratedFDerivWithin_of_isOpen (k-i) ho (hK hx)]
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i (by omega) n x hx) (by positivity))
    (hb _ (Nat.sub_le ..) n x hx) (norm_nonneg _) (by positivity)

private theorem fixedBound {a : X → E} (ho : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (hc : IsCompact K) (hK : K ⊆ U) (k : ℕ) :
    BoundAt K (fun _ => a) k := by
  have cont : ContinuousOn (iteratedFDeriv ℝ k a) K := fun x hx =>
    (jetDiff (f := fun _ => a) ho (fun _ => ha) k 0 (hK hx)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn cont
  exact ⟨C,fun _ => hC⟩

private theorem compBound {V : Set X} (ho : IsOpen U) (hv : IsOpen V)
    {a : X → X} (ha : ContDiffOn ℝ ∞ a U) (hm : MapsTo a U V)
    (sf : ∀ n, ContDiffOn ℝ ∞ (f n) V) (bf : BoundedJets V f) :
    BoundedJets U (fun n => f n ∘ a) := by
  intro K hc hK k
  obtain ⟨A,_,hA⟩ := common (K := a '' K) (f := f) (k := k) fun l _ =>
    bf _ (hc.image_of_continuousOn (ha.continuousOn.mono hK))
      ((hm.mono_left hK).image_subset) l
  obtain ⟨B,hB,hb⟩ := common (K := K) (f := fun _ => a) (k := k) fun l _ =>
    fixedBound ho ha hc hK l
  refine ⟨k.factorial * A * B^k, fun n x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen k ho (hK hx)]
  refine norm_iteratedFDerivWithin_comp_le (sf n) ha
    (by exact_mod_cast (ENat.natCast_lt_top k).le) hv.uniqueDiffOn ho.uniqueDiffOn hm (hK hx) ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hv (hm (hK hx))]
    exact hA i hi n _ (mem_image_of_mem _ hx)
  · intro i h1 hi
    rw [iteratedFDerivWithin_of_isOpen i ho (hK hx)]
    exact (hb i hi 0 x hx).trans (le_self_pow₀ hB (by omega))
end Bounds

private def actForm [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    E →L[ℝ] Covector E →L[ℝ] Covector E :=
  (ContinuousLinearMap.compL ℝ X E E).comp (promote B)

private theorem actSmooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F →L[ℝ] F) {a : X → F} {g : X → E} (hg : ContDiffOn ℝ ∞ g U)
    (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (fun x => B (g x) (a x)) U :=
  (B.contDiff.comp_contDiffOn hg).clm_apply ha

private theorem pullBound {V : Set X} {a : ℕ → X → Covector E}
    (ho : IsOpen U) (hv : IsOpen V) {e : X → X} (he : ContDiffOn ℝ ∞ e U)
    (hm : MapsTo e U V) (ha : ∀ n, ContDiffOn ℝ ∞ (a n) V) (ba : BoundedJets V a) :
    (∀ n, ContDiffOn ℝ ∞ (fun x => (a n (e x)).comp (fderiv ℝ e x)) U) ∧
    BoundedJets U (fun n x => (a n (e x)).comp (fderiv ℝ e x)) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ e) U := he.fderiv_of_isOpen ho (by simp)
  have hA (n : ℕ) := (ha n).comp he hm
  refine ⟨fun n => (hA n).clm_comp hd, fun K hc hK k => ?_⟩
  exact bilinearBound (ContinuousLinearMap.compL ℝ X X E) ho hK hA (fun _ => hd)
    (fun l _ => compBound ho hv he hm ha ba K hc hK l)
    (fun l _ => fixedBound ho hd hc hK l)

variable {r : ℕ} {G : StructureGroup r}

theorem frameBounds [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] E →ₗ[ℝ] E)
    {g : ℕ → X → E} {a b : ℕ → X → Covector E} {S : Set E} (hcpt : IsCompact S)
    (ho : IsOpen U) (hg : ∀ n, ContDiffOn ℝ ∞ (g n) U ∧ ∀ x ∈ U, g n x ∈ S)
    (ha : ∀ n, ContDiffOn ℝ ∞ (a n) U) (hb : ∀ n, ContDiffOn ℝ ∞ (b n) U)
    (ba : BoundedJets U a) (bb : BoundedJets U b)
    (eq : ∀ n x, x ∈ U → ∀ v, fderiv ℝ (g n) x v =
      L (g n x) (b n x v) - L (a n x v) (g n x)) : BoundedJets U g := by
  intro K hc hK k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      obtain ⟨C,hC⟩ := hcpt.exists_bound_of_continuousOn continuousOn_id
      exact ⟨C, fun n x hx => by
        rw [norm_iteratedFDeriv_zero]
        exact hC _ ((hg n).2 x (hK hx))⟩
    | succ k =>
      have bg : ∀ l ≤ k, BoundAt K g l := fun l hl => ih l (by omega)
      obtain ⟨C,hC⟩ := bilinearBound (actForm L) ho hK (fun n => (hg n).1) hb bg
        (fun l _ => bb K hc hK l)
      obtain ⟨D,hD⟩ := bilinearBound (actForm L.flip) ho hK (fun n => (hg n).1) ha bg
        (fun l _ => ba K hc hK l)
      refine ⟨C+D,fun n x hx => ?_⟩
      have he : fderiv ℝ (g n) =ᶠ[𝓝 x]
          (fun y => actForm L (g n y) (b n y)) - (fun y => actForm L.flip (g n y) (a n y)) :=
        (ho.eventually_mem (hK hx)).mono fun y hy => ContinuousLinearMap.ext (eq n y hy)
      have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (ENat.natCast_lt_top k).le
      rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ k).eq_of_nhds,
        iteratedFDeriv_sub_apply
          ((ho.contDiffOn_iff.mp (actSmooth (actForm L) (hg n).1 (hb n)) (hK hx)).of_le hk)
          ((ho.contDiffOn_iff.mp (actSmooth (actForm L.flip) (hg n).1 (ha n)) (hK hx)).of_le hk)]
      exact (norm_sub_le ..).trans (add_le_add (hC n x hx) (hD n x hx))

variable {I : Type} {c : Cover I} {A : ℕ → I → X → One r}
  {g : ℕ → I → I → X → Mat r}

theorem overlapBounds (hs : ∀ n, Compatible G c (A n) (g n))
    (hb : ∀ i, BoundedJets (c.dom i) (fun n => A n i)) (i j : I) :
    BoundedJets (c.overlap i j) (fun n => g n i j) := by
  obtain ⟨h,b⟩ := pullBound (E := Mat r) (a := fun n => A n j)
    (c.op i j) (c.opened j) (c.smooth i j) (c.maps i j)
    (fun n => ((hs n).1 j).1) (hb j)
  exact frameBounds (LinearMap.mul ℝ (Mat r)) G.compact (c.op i j)
    (fun n => (hs n).2.1 i j) (fun n => ((hs n).1 i).1.mono (c.sub i j)) h
    (fun K hc hK => hb i K hc (hK.trans (c.sub i j))) b
    (fun n => (hs n).2.2.2.2 i j)

theorem SmoothLimit.subseq {a : X → E} (h : SmoothLimit U f a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmoothLimit U (fun n => f (φ n)) a := by
  refine ⟨h.1, fun k s hs x hx => ?_⟩
  obtain ⟨t,ht,he⟩ := h.2 k s hs x hx
  exact ⟨t,ht,hφ.tendsto_atTop.eventually he⟩

theorem SmoothLimit.point {a : X → E} (h : SmoothLimit U f a) {x : X} (hx : x ∈ U) :
    Tendsto (fun n => f n x) atTop (𝓝 (a x)) := by
  have t := (continuousMultilinearCurryFin0 ℝ X E).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (h.2 0)
  simpa only [Function.comp_apply, iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.apply_symm_apply]
    using t.tendsto_at hx

theorem SmoothLimit.deriv {a : X → E} (h : SmoothLimit U f a) {x : X} (hx : x ∈ U)
    (v : X) : Tendsto (fun n => fderiv ℝ (f n) x v) atTop (𝓝 (fderiv ℝ a x v)) := by
  have ev : Continuous (fun p : X [×1]→L[ℝ] E => p (fun _ => v)) := by fun_prop
  simpa only [Function.comp_def, iteratedFDeriv_one_apply] using
    (ev.tendsto _).comp ((h.2 1).tendsto_at hx)

private theorem evalLimit {a : X → One r} {u : ℕ → X → One r}
    (h : SmoothLimit U u a) {x : X} (hx : x ∈ U) (v : X) :
    Tendsto (fun n => u n x v) atTop (𝓝 (a x v)) :=
  (show Continuous (fun p : One r => p v) by fun_prop).continuousAt.tendsto.comp (h.point hx)

private theorem continuousProduct [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    Continuous (fun p : E × E => B p.1 p.2) :=
  show Continuous (fun p : E × E => promote B p.1 p.2) by fun_prop

private theorem mulLimit {u v : ℕ → Mat r} {p q : Mat r}
    (hu : Tendsto u atTop (𝓝 p)) (hv : Tendsto v atTop (𝓝 q)) :
    Tendsto (fun n => u n * v n) atTop (𝓝 (p*q)) :=
  ((continuousProduct (LinearMap.mul ℝ (Mat r))).tendsto (p,q)).comp (hu.prodMk_nhds hv)

theorem compatibleLimit {a : I → X → One r} {b : I → I → X → Mat r}
    (hs : ∀ n, Compatible G c (A n) (g n))
    (ha : ∀ i, SmoothLimit (c.dom i) (fun n => A n i) (a i))
    (hg : ∀ i j, SmoothLimit (c.overlap i j) (fun n => g n i j) (b i j)) :
    Compatible G c a b := by
  refine ⟨fun i => ⟨(ha i).1,fun x hx v => ?_⟩,
    fun i j => ⟨(hg i j).1,fun x hx => ?_⟩, ?_, ?_, ?_⟩
  · exact G.lie.closed_of_finiteDimensional.mem_of_tendsto (evalLimit (ha i) hx v)
      (.of_forall fun n => ((hs n).1 i).2 x hx v)
  · exact G.compact.isClosed.mem_of_tendsto ((hg i j).point hx)
      (.of_forall fun n => ((hs n).2.1 i j).2 x hx)
  · intro i x hx
    exact tendsto_nhds_unique ((hg i i).point (by rwa [c.diag]))
      (tendsto_const_nhds.congr' (.of_forall fun n => ((hs n).2.2.1 i x hx).symm))
  · intro i j k x hx
    exact tendsto_nhds_unique (mulLimit ((hg i j).point hx.1)
      ((hg j k).point (c.triple i j k hx)))
      (((hg i k).point hx.2).congr' (.of_forall fun n => ((hs n).2.2.2.1 i j k x hx).symm))
  · intro i j x hx v
    have t := (hg i j).point hx
    exact tendsto_nhds_unique ((hg i j).deriv hx v)
      (((mulLimit t (evalLimit (ha j) (c.maps i j hx) (fderiv ℝ (c.change i j) x v))).sub
        (mulLimit (evalLimit (ha i) (c.sub i j hx) v) t)).congr'
          (.of_forall fun n => ((hs n).2.2.2.2 i j x hx v).symm))

theorem extraction : Specs.IndexGeometry.GEO12.GaugeCompact.extraction := by
  intro I _ c r G A g hs hb
  obtain ⟨φ,a,hφ,ha⟩ := smoothSubsequence (u := A) c.opened
    (fun i n => ((hs n).1 i).1) hb
  obtain ⟨ψ,b,hψ,hb'⟩ := smoothSubsequence (I := I × I)
    (u := fun n p => g (φ n) p.1 p.2) (V := fun p => c.overlap p.1 p.2)
    (fun p => c.op p.1 p.2) (fun p n => ((hs (φ n)).2.1 p.1 p.2).1)
    (fun p K hc hK k => by
      obtain ⟨C,hC⟩ := overlapBounds hs hb p.1 p.2 K hc hK k
      exact ⟨C, fun n => hC (φ n)⟩)
  refine ⟨φ ∘ ψ, a, fun i j => b (i,j), hφ.comp hψ, ?_,
    fun i => (ha i).subseq hψ, fun i j => hb' (i,j)⟩
  exact compatibleLimit (A := fun n => A (φ (ψ n))) (g := fun n => g (φ (ψ n)))
    (fun n => hs _) (fun i => (ha i).subseq hψ) (fun i j => hb' (i,j))
end IndexGeometry.GEO12.GaugeCompact

namespace IndexGeometry.GEO12.GaugeCompact
open MeasureTheory GaugeClosed GaugeBounds
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
open GaugeSpaces (Connection GaugeMap Acts Coeff strength value)
open Support.GaugeClosed (Cap formBound)
open scoped NNReal ENNReal

/-- Critical absorption at exponent three. The smallness threshold is independent
of the higher integrability bound B on the original curvature. -/
theorem coulombThree {T : Type} [TopologicalSpace T] [CompactSpace T]
    (m : BoundaryHodge.Metrics T) {r : ℕ} (G : Gauge.StructureGroup r) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : T,
    let p : ℝ≥0 := 3
    letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by norm_num [p]⟩
    ∀ A : Forms r p, Connection G A → (∀ i, SmoothRep (A i)) →
    NormalGauge.energy m t G A < ENNReal.ofReal ε →
    ∀ B : ℝ, 0 ≤ B → (∀ i j, Cap p (strength A i j) B) →
    ∃ (g : Coeff BoundaryHodge.ball p r 2) (a : Forms r p),
      GaugeMap G g ∧ SmoothRep g ∧ Acts A g a ∧ (∀ i, SmoothRep (a i)) ∧
      Coulomb m t a ∧ ‖a‖ ≤ C * B := by
  let q : ℝ≥0 := 3
  let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by norm_num [q]⟩
  obtain ⟨δ,K,hδ,hK,hc⟩ := criticalCoulomb T m r G
  obtain ⟨D,hD,hF⟩ := NormalGauge.uniform_energy m G
  obtain ⟨η,C,hη,hC,ha⟩ := formBound (p := q) m G q (by norm_num [q]) (by norm_num [q])
  refine ⟨min δ (η / K) / D,C,div_pos (lt_min hδ (div_pos hη hK)) hD,hC,?_⟩
  intro t p A hA hs he B hB hb
  let E := NormalGauge.energy m t G A
  have hf : E ≠ ⊤ := (he.trans ENNReal.ofReal_lt_top).ne
  have ht : E.toReal < min δ (η / K) / D :=
    (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (div_pos (lt_min hδ (div_pos hη hK)) hD).le)
  have hsmall : D * E.toReal < min δ (η / K) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hD).mp ht
  obtain ⟨g,a,b,hg,hsg,hact,hsa,hco,hba,hb'⟩ :=
    hc t A hA hs (D * E.toReal) (by positivity) (lt_min_iff.mp hsmall).1 (by
      rw [ENNReal.ofReal_mul hD.le, ENNReal.ofReal_toReal hf]
      exact hF t A hA)
  refine ⟨g,a,hg,hsg,hact,hsa,hco,
    ha t A a g b a B hB hg hact hco hba (fun _ => .rfl) (hb'.trans_lt ?_) hb⟩
  rw [mul_comm K]
  exact (lt_div_iff₀ hK).mp (lt_min_iff.mp hsmall).2
end IndexGeometry.GEO12.GaugeCompact

namespace IndexGeometry.GEO12.GaugeCompact
open BoundaryHodge Gauge MeasureTheory
open GaugeClosed (Forms)
open GaugeBounds (SmoothRep Coulomb)
open GaugeSpaces (Connection GaugeMap Acts Coeff strength value)
open scoped NNReal ENNReal
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {T : Type} [TopologicalSpace T] {r : ℕ} {G : StructureGroup r}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem entrySmooth {f : X → Mat r} {U : Set X}
    (h : ContDiffOn ℝ ∞ f U) (u v : Fin r) :
    ContDiffOn ℝ ∞ (fun x => f x u v) U :=
  (entryL u v).contDiff.comp_contDiffOn h

private theorem matrixSmooth {f : X → Mat r} {U : Set X}
    (h : ∀ u v, ContDiffOn ℝ ∞ (fun x => f x u v) U) :
    ContDiffOn ℝ ∞ f U := by
  let L : (Fin r → Fin r → ℂ) ≃L[ℝ] Mat r :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn (f := fun x i j => f x i j)
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (h i))

private def assemble {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : D → E) : Covector E :=
  ((EuclideanSpace.basisFun D ℝ).toBasis.constr ℝ f).toContinuousLinearMap

private theorem assemble_vec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : D → E) (i : D) : assemble f (vec i) = f i := by
  rw [← basis_vec]
  change (EuclideanSpace.basisFun D ℝ).toBasis.constr ℝ f
    ((EuclideanSpace.basisFun D ℝ).toBasis i) = f i
  exact Module.Basis.constr_basis .. 

private theorem covector_ext {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Covector E} (h : ∀ i, f (vec i) = g (vec i)) : f = g := by
  simp_rw [← basis_vec] at h
  exact ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun D ℝ).toBasis.ext (f₁ := f.toLinearMap) (f₂ := g.toLinearMap) h)

private def assembleL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (D → E) →L[ℝ] Covector E :=
  LinearMap.toContinuousLinearMap {
    toFun := assemble
    map_add' := fun a b => covector_ext fun i => by simp [assemble_vec]
    map_smul' := fun c a => covector_ext fun i => by simp [assemble_vec] }

private theorem assembleSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : D → X → E} {U : Set X}
    (h : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun x => assemble (fun i => f i x)) U :=
  (assembleL (E := E)).contDiff.comp_contDiffOn (f := fun x i => f i x) (contDiffOn_pi.mpr h)

private theorem closedRange {E : Type} [TopologicalSpace E] {S : Set E} {f : X → E}
    (h : ContinuousOn f ball) (hc : IsClosed S) (he : ∀ᵐ x ∂μ, f x ∈ S) :
    MapsTo f ball S := by
  intro x hx
  by_contra hn
  have bad : {y | ¬ (y ∈ (ball : Set X) → f y ∈ S)} ∈ 𝓝 x := by
    filter_upwards [ball.isOpen.mem_nhds hx,(h.continuousAt (ball.isOpen.mem_nhds hx))
      (hc.isOpen_compl.mem_nhds hn)] with y hy hy'
    exact fun he' => hy' (he' hy)
  exact (Measure.measure_pos_of_mem_nhds volume bad).ne'
    ((ae_restrict_iff' ball.isOpen.measurableSet).mp he)

private theorem sqrtEnergy {f : X → ℝ} (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) :
    eLpNorm (fun x => Real.sqrt (f x)) 2 μ ^ 2 = ENNReal.ofReal (∫ x, f x ∂μ) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  norm_num [ENNReal.rpow_two] at h
  rw [h,ofReal_integral_eq_lintegral_ofReal hf hn]
  apply lintegral_congr_ae
  filter_upwards [hn] with x hx
  rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hx]

private theorem lie_of_components {A : One r} (h : ∀ i, A (vec i) ∈ G.lie) (v : X) :
    A v ∈ G.lie := by
  rw [← (EuclideanSpace.basisFun D ℝ).toBasis.sum_repr v, map_sum]
  refine G.lie.sum_mem (fun i _ => ?_)
  rw [map_smul, basis_vec]
  exact G.lie.smul_mem _ (h i)

theorem smoothFrame {g : Coeff ball p r 2} (hg : GaugeMap G g) (hs : SmoothRep g) :
    ∃ f : X → Mat r, FrameOn G ball f ∧ value g =ᵐ[μ] f := by
  obtain ⟨f,he,hf⟩ := hs
  have h := (matrixSmooth hf).mono (show (ball : Set X) ⊆ full from Metric.ball_subset_closedBall)
  exact ⟨f, ⟨h,fun x hx => closedRange h.continuousOn G.compact.isClosed
    (by filter_upwards [he,hg] with y hy hy'; exact hy ▸ hy') hx⟩, he⟩

theorem smoothForm {a : Forms r p} (ha : Connection G a) (hs : ∀ i, SmoothRep (a i)) :
    ∃ A : X → One r, PotentialOn G ball A ∧
      ∀ i, value (a i) =ᵐ[μ] fun x => A x (vec i) := by
  choose f he hf using hs
  let A := fun x => assemble (fun i => f i x)
  have hA : ContDiffOn ℝ ∞ A ball :=
    (assembleSmooth (f := f) (fun i => matrixSmooth (hf i))).mono Metric.ball_subset_closedBall
  have he' (i) : value (a i) =ᵐ[μ] fun x => A x (vec i) :=
    (he i).mono fun x hx => hx.trans (assemble_vec (fun j => f j x) i).symm
  refine ⟨A,⟨hA, fun x hx => lie_of_components fun i => ?_⟩,he'⟩
  apply closedRange (component hA i).continuousOn G.lie.closed_of_finiteDimensional _ hx
  filter_upwards [he' i,ha] with y hy hy'
  exact hy ▸ hy' i

open P102.U4

theorem weakPartial {a : Coeff ball p r 1} {f : X → Mat r}
    (hf : ContDiffOn ℝ ∞ f ball) (he : value a =ᵐ[μ] f) (i : D) :
    GaugeSpaces.partialAt a i =ᵐ[μ] fun x => fderiv ℝ f x (vec i) := by
  suffices H : ∀ u v, ∀ᵐ x ∂μ, GaugeSpaces.partialAt a i x u v =
      (fderiv ℝ f x (vec i)) u v from
    (ae_all_iff.mpr fun u => ae_all_iff.mpr (H u)).mono fun _ hx => Matrix.ext hx
  intro u v
  have hd := Support.GaugeOpen.classicalDerivative (a u v) (fun x => f x u v)
    ((entrySmooth hf u v).of_le (by simp)) (he.fun_comp (fun M => M u v)) i
  filter_upwards [hd,ae_restrict_mem ball.isOpen.measurableSet] with x hx hx'
  refine hx.trans ?_
  have h := (ball.isOpen.contDiffOn_iff.mp hf hx').differentiableAt (by simp)
  have h' := ((entryL u v).hasFDerivAt.comp x h.hasFDerivAt).fderiv
  have hv : coordinateVector 4 i = vec i := basis_vec i
  rw [hv]
  exact congrArg (fun L : X →L[ℝ] ℂ => L (vec i)) h'

theorem field_eq {A : X → One r} {a : Forms r p}
    (hA : ContDiffOn ℝ ∞ A ball) (he : ∀ i, value (a i) =ᵐ[μ] fun x => A x (vec i))
    (i j : D) : strength a i j =ᵐ[μ] fun x => field A x i j := by
  filter_upwards [weakPartial (component hA j) (he j) i,
    weakPartial (component hA i) (he i) j, he i, he j,
    ae_restrict_mem ball.isOpen.measurableSet] with x h1 h2 hi hj hx
  have h := (ball.isOpen.contDiffOn_iff.mp hA hx).differentiableAt (by simp)
  rw [strength, h1.trans (component_d (E := Mat r) h i j), h2.trans (component_d (E := Mat r) h j i), hi, hj]
  rfl

theorem energy_eq {A : X → One r} {a : Forms r p}
    (m : Metrics T) (t : T) (hA : ContDiffOn ℝ ∞ A ball)
    (he : ∀ i, value (a i) =ᵐ[μ] fun x => A x (vec i))
    (hn : 0 ≤ᵐ[μ] mass m t G A) (hi : Integrable (mass m t G A) μ) :
    NormalGauge.energy m t G a ^ 2 = ENNReal.ofReal (∫ x, mass m t G A x ∂μ) := by
  rw [← sqrtEnergy hi hn]
  apply congrArg (fun z : ℝ≥0∞ => z^2)
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr
    (field_eq hA he i)] with x hx
  exact congrArg (fun F => Real.sqrt (m.density t x * NormalGauge.tensorSq m t G x F / 2))
    (funext fun i => funext (hx i))

private theorem equationAt {A a : X → One r} {g : X → Mat r}
    (hA : ContDiffOn ℝ ∞ A ball) (ha : ContDiffOn ℝ ∞ a ball)
    (hg : ContDiffOn ℝ ∞ g ball)
    (he : ∀ i, ∀ᵐ x ∂μ, fderiv ℝ g x (vec i) =
      g x * a x (vec i) - A x (vec i) * g x) :
    ∀ x ∈ (ball : Set X), ∀ v, fderiv ℝ g x v = g x * a x v - A x v * g x := by
  intro x hx
  have H (i : D) : fderiv ℝ g x (vec i) = g x * a x (vec i) - A x (vec i) * g x := by
    have hd := (hg.continuousOn_fderiv_of_isOpen ball.isOpen (by simp)).clm_apply
      (continuousOn_const (c := vec i))
    have hm {u v : X → Mat r} (hu : ContinuousOn u ball) (hv : ContinuousOn v ball) :
        ContinuousOn (fun y => u y * v y) ball :=
      (continuousProduct (LinearMap.mul ℝ (Mat r))).comp_continuousOn (hu.prodMk hv)
    exact Measure.eqOn_open_of_ae_eq (he i) ball.isOpen hd
      ((hm hg.continuousOn (component ha i).continuousOn).sub
        (hm (component hA i).continuousOn hg.continuousOn)) hx
  intro v
  rw [← (EuclideanSpace.basisFun D ℝ).toBasis.sum_repr v, map_sum, map_sum, map_sum,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [basis_vec, map_smul, map_smul, map_smul, H, smul_sub, smul_mul_assoc, mul_smul_comm]

private theorem representativeEquation {A a : Forms r p} {z : Coeff ball p r 1}
    {B b : X → One r} {f : X → Mat r}
    (hB : ContDiffOn ℝ ∞ B ball) (hb : ContDiffOn ℝ ∞ b ball) (hf : ContDiffOn ℝ ∞ f ball)
    (hA : ∀ i, value (A i) =ᵐ[μ] fun x => B x (vec i))
    (ha : ∀ i, value (a i) =ᵐ[μ] fun x => b x (vec i))
    (hz : value z =ᵐ[μ] f)
    (he : ∀ i, ∀ᵐ x ∂μ, value z x * value (a i) x =
      value (A i) x * value z x + GaugeSpaces.partialAt z i x) :
    ∀ x ∈ (ball : Set X), ∀ v, fderiv ℝ f x v = f x * b x v - B x v * f x := by
  apply equationAt hB hb hf
  intro i
  filter_upwards [hz,hA i,ha i,he i,weakPartial hf hz i]
    with x hx hi hj he' hd
  rw [← hd, ← hx, ← hi, ← hj, he', add_sub_cancel_left]

private theorem smallEnergyNorm {f : X → ℝ} {a : Forms r p}
    {m : Metrics T} {t : T} {δ : ℝ} (hδ : 0 < δ)
    (he : NormalGauge.energy m t G a ^ 2 = ENNReal.ofReal (∫ x, f x ∂μ))
    (hi : (∫ x, f x ∂μ) < δ^2) :
    NormalGauge.energy m t G a < ENNReal.ofReal δ := by
  by_contra! h
  have hle := pow_le_pow_left₀ (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal δ) h 2
  rw [he, ← ENNReal.ofReal_pow hδ.le] at hle
  exact (not_lt.mpr hle) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hi)

omit [Fact (1 ≤ p)] in
private theorem uniformLp {B : ℝ} {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    ∃ u : DomainLp ℂ ball p, (u : X → ℂ) =ᵐ[μ] f ∧
      ‖u‖ ≤ (μ univ ^ p.toReal⁻¹ * ENNReal.ofReal B).toReal := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hm : MemLp f p μ := MemLp.of_bound hf B hb
  refine ⟨hm.toLp f, hm.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)) ENNReal.ofReal_ne_top)
    (eLpNorm_le_of_ae_bound hf hb)

open Support.GaugeBounds (piece pieceFirst pieceZero gaugeEq)

theorem realizeGauge {A a : Forms r p} {g : Coeff ball p r 2} {B : X → One r}
    (hB : ContDiffOn ℝ ∞ B ball) (hA : Connection G A)
    (he : ∀ i, value (A i) =ᵐ[μ] fun x => B x (vec i))
    (hg : GaugeMap G g) (hsg : SmoothRep g) (hact : Acts A g a)
    (hsa : ∀ i, SmoothRep (a i)) :
    ∃ (f : X → Mat r) (b : X → One r), FrameOn G ball f ∧ PotentialOn G ball b ∧ value g =ᵐ[μ] f ∧
      (∀ i, value (a i) =ᵐ[μ] fun x => b x (vec i)) ∧
      ∀ x ∈ (ball : Set X), ∀ v, fderiv ℝ f x v = f x * b x v - B x v * f x := by
  obtain ⟨f,hf,ef⟩ := smoothFrame hg hsg
  obtain ⟨b,hb,eb⟩ := smoothForm (GaugeSpaces.preserves G g A a hg hA hact) hsa
  refine ⟨f,b,hf,hb,ef,eb,representativeEquation (z := piece g (zeroSobolevIndex 4 1))
    hB hb.1 hf.1 he eb (by rw [pieceZero]; exact ef) ?_⟩
  intro i
  rw [pieceFirst,pieceZero]
  exact gaugeEq hg hact i

theorem mass_nn {A : X → One r} (m : Metrics T) (t : T) (hA : PotentialOn G ball A) :
    0 ≤ᵐ[μ] mass m t G A := by
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx'
  have hx := GaugeCurvatureSup.fieldLie hA hx'
  let F : NormalGauge.LieTensor G := fun i j => ⟨field A x i j,hx i j⟩
  change 0 ≤ m.density t x * NormalGauge.tensorSq m t G x (fun i j => F i j) / 2
  by_cases hz : F = 0
  · simp [hz,NormalGauge.tensorSq]
  exact (Real.sqrt_pos.mp (NormalGauge.size_pos m G (t,x)
    (Metric.ball_subset_closedBall hx') F hz)).le

end IndexGeometry.GEO12.GaugeCompact

namespace IndexGeometry.GEO12.GaugeCompact
open BoundaryHodge Gauge MeasureTheory
open GaugeClosed (Forms)
open GaugeBounds (SmoothRep Coulomb)
open GaugeSpaces (Connection GaugeMap Acts Coeff strength value)
open scoped NNReal ENNReal
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {T : Type} [TopologicalSpace T] {r : ℕ} {G : StructureGroup r}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {s : ℝ}
def dil (s : ℝ) : X →L[ℝ] X := s • ContinuousLinearMap.id ℝ X

theorem dil_maps (hs : 0 < s) (hl : s < 1) : MapsTo (dil s) full ball := by
  intro x hx
  change dist x 0 ≤ 1 at hx
  change dist (s • x) 0 < 1
  rw [dist_zero_right] at hx
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  exact (mul_le_of_le_one_right hs.le hx).trans_lt hl

def zoomMetric (m : Metrics T) (hs : 0 < s) (hl : s < 1) : Metrics T where
  inv t x := m.inv t (dil s x)
  positive t x hx := m.positive t _ (Metric.ball_subset_closedBall (dil_maps hs hl hx))
  smooth t i j := (m.smooth t i j).comp (dil s).contDiff.contDiffOn
    ((dil_maps hs hl).mono_right Metric.ball_subset_closedBall)
  jets n i j := by
    have hm : MapsTo (dil s) full full :=
      (dil_maps hs hl).mono_right Metric.ball_subset_closedBall
    have hu : UniqueDiffOn ℝ full := uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self one_pos)⟩
    have hp : UniqueDiffOn ℝ ((dil s) ⁻¹' full) := by
      apply uniqueDiffOn_convex ((convex_closedBall (0 : X) 1).linear_preimage (dil s).toLinearMap)
      exact ⟨0,interior_mono hm (interior_maximal Metric.ball_subset_closedBall
        Metric.isOpen_ball (Metric.mem_ball_self one_pos))⟩
    have hc := (m.jets n i j).comp
      (show ContinuousOn (fun z : T × X => (z.1,dil s z.2)) (univ ×ˢ full) by
        exact (continuous_fst.prodMk ((dil s).continuous.comp continuous_snd)).continuousOn)
      (fun z hz => ⟨trivial,hm hz.2⟩)
    let L : (X [×n]→L[ℝ] ℝ) →L[ℝ] (X [×n]→L[ℝ] ℝ) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => dil s)
    apply (L.continuous.comp_continuousOn hc).congr
    intro z hz
    have h := m.smooth z.1 i j
    have h' := h.comp (dil s).contDiff.contDiffOn
      (show MapsTo (dil s) ((dil s) ⁻¹' full) full from fun _ hx => hx)
    exact (iteratedFDerivWithin_subset (n := n) hm hu hp
      (h'.of_le (by exact_mod_cast (ENat.natCast_lt_top n).le)) hz.2).trans
      ((dil s).iteratedFDerivWithin_comp_right h hu hp (hm hz.2)
        (by exact_mod_cast (ENat.natCast_lt_top n).le))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rescale (s : ℝ) (A : X → Covector E) (x : X) := s • A (dil s x)

theorem rescale_diff {A : X → Covector E} {x : X}
    (h : DifferentiableAt ℝ A (dil s x)) (v : X) :
    fderiv ℝ (rescale s A) x v = (s^2) • fderiv ℝ A (dil s x) v := by
  have d := (h.hasFDerivAt.comp x (dil s).hasFDerivAt).const_smul s
  rw [show fderiv ℝ (rescale s A) x = _ from d.fderiv]
  simp [dil, sq, smul_smul]

theorem rescale_field {A : X → One r} {x : X}
    (h : DifferentiableAt ℝ A (dil s x)) (i j : D) :
    field (rescale s A) x i j = (s^2) • field A (dil s x) i j := by
  rw [field, field, rescale_diff h, rescale_diff h]
  simp [rescale,smul_sub,smul_add,smul_smul,sq]

theorem rescale_mass (m : Metrics T) (t : T) (G : StructureGroup r)
    (hs : 0 < s) (hl : s < 1) {A : X → One r} (hA : ContDiffOn ℝ ∞ A ball) :
    mass (zoomMetric m hs hl) t G (rescale s A) =ᵐ[μ]
      fun x => s^4 * mass m t G A (dil s x) := by
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  have d := (ball.isOpen.contDiffOn_iff.mp hA
    (dil_maps hs hl (Metric.ball_subset_closedBall hx))).differentiableAt (by simp)
  change m.density t (dil s x) * NormalGauge.tensorSq m t G (dil s x)
    (field (rescale s A) x) / 2 = _
  have eq : NormalGauge.tensorSq m t G (dil s x) (field (rescale s A) x) =
      s^4 * NormalGauge.tensorSq m t G (dil s x) (field A (dil s x)) := by
    simp only [NormalGauge.tensorSq, rescale_field d, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [eq, mass]
  ring

theorem rescale_potential {A : X → One r} (hs : 0 < s) (hl : s < 1)
    (h : PotentialOn G ball A) : PotentialOn G full (rescale s A) := by
  refine ⟨(contDiffOn_const (c := s)).smul (h.1.comp (dil s).contDiff.contDiffOn (dil_maps hs hl)),
    fun x hx v => G.lie.smul_mem s (h.2 _ (dil_maps hs hl hx) v)⟩

theorem dil_map_measure (hs : 0 < s) :
    μ.map (dil s) = ENNReal.ofReal ((s^4)⁻¹) • volume.restrict (Metric.ball (0 : X) s) := by
  have hp : (dil s) ⁻¹' Metric.ball (0 : X) s = (ball : Set X) := by
    ext x
    change dist (s • x) 0 < s ↔ dist x 0 < 1
    rw [dist_zero_right,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    simpa using (show s * ‖x‖ < s * 1 ↔ ‖x‖ < 1 from mul_lt_mul_iff_right₀ hs)
  have he : (volume : Measure X).map (dil s) = ENNReal.ofReal ((s^4)⁻¹) • volume := by
    change (volume : Measure X).map (fun x : X => s • x) = _
    rw [Measure.map_addHaar_smul volume hs.ne']
    simp [X,P201Specs.Space,finrank_euclideanSpace,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le 4))]
  change Measure.map (dil s) (volume.restrict (ball : Set X)) = _
  rw [← hp, ← Measure.restrict_map (dil s).continuous.measurable Metric.isOpen_ball.measurableSet,
    he,Measure.restrict_smul]

theorem dil_integral (hs : 0 < s) (hl : s < 1) {f : X → ℝ}
    (hi : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) :
    Integrable (fun x => s^4 * f (dil s x)) μ ∧
    (∫ x, s^4 * f (dil s x) ∂μ) ≤ ∫ x, f x ∂μ := by
  have hd : MeasurableEmbedding (dil s) :=
    (Homeomorph.smulOfNeZero (s : ℝ) hs.ne' (α := X)).measurableEmbedding
  have hle : (volume.restrict (Metric.ball (0 : X) s)) ≤ μ :=
    Measure.restrict_mono_set volume (Metric.ball_subset_ball hl.le)
  constructor
  · refine Integrable.const_mul ((hd.integrable_map_iff).mp ?_) _
    rw [dil_map_measure hs]
    exact (hi.mono_measure hle).smul_measure ENNReal.ofReal_ne_top
  · rw [integral_const_mul, ← hd.integral_map, dil_map_measure hs, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀
      (pow_ne_zero 4 hs.ne'), one_mul]
    exact integral_mono_measure hle hn hi

private theorem derivative_dil (f : X → E) (s : ℝ) (x v : X) :
    fderiv ℝ (f ∘ dil s) x v = s • fderiv ℝ f (dil s x) v :=
  congrArg (fun L : X →L[ℝ] E => L v) (fderiv_comp_smul (f := f) (x := x) s)

private theorem derivative_scaled (f : X → E) (s : ℝ) (x v : X) :
    fderiv ℝ (fun y => s^2 • f (dil s y)) x v = s^3 • fderiv ℝ f (dil s x) v := by
  change (fderiv ℝ (s^2 • (f ∘ dil s)) x) v = _
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    derivative_dil, smul_smul, ← pow_succ]

theorem dil_equation {A b : X → One r} {g : X → Mat r} {U : Set X}
    (hs : 0 < s) (hu : MapsTo (dil s⁻¹) U ball) (hg : FrameOn G ball g)
    (hb : PotentialOn G ball b)
    (he : ∀ x ∈ (ball : Set X), ∀ v, fderiv ℝ g x v =
      g x * b x v - rescale s A x v * g x) :
    FrameOn G U (g ∘ dil s⁻¹) ∧ PotentialOn G U (rescale s⁻¹ b) ∧
    ∀ x ∈ U, ∀ v, fderiv ℝ (g ∘ dil s⁻¹) x v =
      g (dil s⁻¹ x) * rescale s⁻¹ b x v - A x v * g (dil s⁻¹ x) := by
  refine ⟨⟨hg.1.comp (dil s⁻¹).contDiff.contDiffOn hu,fun x hx => hg.2 _ (hu hx)⟩,
    ⟨(contDiffOn_const (c := s⁻¹)).smul (hb.1.comp (dil s⁻¹).contDiff.contDiffOn hu),
      fun x hx v => G.lie.smul_mem _ (hb.2 _ (hu hx) v)⟩,?_⟩
  intro x hx v
  refine (derivative_dil g s⁻¹ x v).trans ?_
  refine (congrArg (fun M : Mat r => s⁻¹ • M) (he _ (hu hx) v)).trans ?_
  have hx' : dil s (dil s⁻¹ x) = x := smul_inv_smul₀ hs.ne' x
  simp only [rescale, smul_apply, hx', smul_sub, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ hs.ne']

theorem rescale_flux (m : Metrics T) (t : T) (hs : 0 < s) (hl : s < 1)
    {A : X → One r} (hA : ContDiffOn ℝ ∞ A ball) (i j : D) :
    EqOn (flux (zoomMetric m hs hl) t (rescale s A) i j)
      (fun x => s^2 • flux m t A i j (dil s x)) ball := by
  intro x hx
  have hd := (ball.isOpen.contDiffOn_iff.mp hA
    (dil_maps hs hl (Metric.ball_subset_closedBall hx))).differentiableAt (by simp)
  simp only [flux, rescale_field hd, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    smul_comm _ _ _

theorem rescale_YM (m : Metrics T) (t : T) (hs : 0 < s) (hl : s < 1)
    {A : X → One r} (hA : ContDiffOn ℝ ∞ A ball) (h : YMEquation m t A) :
    YMEquation (zoomMetric m hs hl) t (rescale s A) := by
  intro x hx j
  have h0 := h (dil s x) (dil_maps hs hl (Metric.ball_subset_closedBall hx)) j
  apply Eq.trans _ (show s^3 • _ = (0 : Mat r) from
    (congrArg (fun M : Mat r => s^3 • M) h0).trans (smul_zero _))
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := rescale_flux m t hs hl hA i j
  have hd := (he.eventuallyEq_of_mem (ball.isOpen.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  rw [he hx,hd,smul_add]
  refine congrArg₂ (· + ·) (derivative_scaled (flux m t A i j) s x (vec i)) ?_
  simp only [rescale,smul_apply, smul_sub,
    smul_mul_assoc,mul_smul_comm,smul_smul, show s * s^2 = s^3 by ring,
    show s^2 * s = s^3 by ring]

end IndexGeometry.GEO12.GaugeCompact

namespace IndexGeometry.GEO12.GaugeCompact
open BoundaryHodge Gauge MeasureTheory
open GaugeClosed (Forms)
open GaugeBounds (SmoothRep Coulomb)
open GaugeSpaces (Connection GaugeMap Acts Coeff strength value)
open scoped NNReal ENNReal Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {T : Type} [TopologicalSpace T] {r : ℕ} {G : StructureGroup r}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem fluxSmooth (m : Metrics T) (t : T) {A : X → One r}
    (h : ContDiffOn ℝ ∞ A ball) (i j : D) :
    ContDiffOn ℝ ∞ (flux m t A i j) ball := by
  have d := ((Localization.densityFamily m).smooth t).mono
    (show (ball : Set X) ⊆ full from Metric.ball_subset_closedBall)
  have e (k l) := (m.smooth t k l).mono
    (show (ball : Set X) ⊆ full from Metric.ball_subset_closedBall)
  exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
    ((d.mul (e i k)).mul (e j l)).smul (fieldSmooth h k l)

private theorem changeAlgebra (g P Q dP dQ A b : Mat r) (h : g*Q = P*g)
    (hd : g*dQ + (g*b - A*g)*Q = P*(g*b - A*g) + dP*g) :
    g * (dQ + (b*Q - Q*b)) = (dP + (A*P - P*A))*g := by
  calc
    _ = (g*dQ + (g*b - A*g)*Q) + A*(g*Q) - (g*Q)*b := by noncomm_ring
    _ = _ := by rw [hd,h]; noncomm_ring

theorem changeYM (m : Metrics T) (t : T) {A b : X → One r} {g : X → Mat r}
    (hA : ContDiffOn ℝ ∞ A ball) (hb : ContDiffOn ℝ ∞ b ball) (hg : FrameOn G ball g)
    (he : ∀ x ∈ (ball : Set X), ∀ v, fderiv ℝ g x v = g x * b x v - A x v * g x)
    (hc : ∀ i j, ∀ᵐ x ∂μ, g x * field b x i j = field A x i j * g x)
    (hym : YMEquation m t A) : YMEquation m t b := by
  have H (i j : D) : EqOn (fun x => g x * field b x i j)
      (fun x => field A x i j * g x) ball :=
    Measure.eqOn_open_of_ae_eq (hc i j) ball.isOpen
      (productSmooth (LinearMap.mul ℝ (Mat r)) hg.1 (fieldSmooth hb i j)).continuousOn
      (productSmooth (LinearMap.mul ℝ (Mat r)) (fieldSmooth hA i j) hg.1).continuousOn
  have F (i j : D) : EqOn (fun x => g x * flux m t b i j x)
      (fun x => flux m t A i j x * g x) ball := by
    intro x hx
    simp only [flux,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      congrArg (fun z : Mat r => (m.density t x * m.inv t x i k * m.inv t x j l) • z) (H k l hx)
  intro x hx j
  have d {f : X → Mat r} (hf : ContDiffOn ℝ ∞ f ball) : DifferentiableAt ℝ f x :=
    (ball.isOpen.contDiffOn_iff.mp hf hx).differentiableAt (by simp)
  suffices aux : ∀ M : Mat r, g x * M = 0 → M = 0 by
    apply aux
    rw [Finset.mul_sum]
    apply Eq.trans _ (show _ * g x = (0 : Mat r) from
      (congrArg (fun M : Mat r => M * g x) (hym x hx j)).trans (zero_mul _))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply changeAlgebra _ _ _ _ _ _ _ (F i j hx)
    rw [← he x hx]
    have h := ((F i j).eventuallyEq_of_mem (ball.isOpen.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
    have h' := congrArg (fun L : Covector (Mat r) => L (vec i)) h
    exact (productDeriv (LinearMap.mul ℝ (Mat r)) (d hg.1)
      (d (fluxSmooth m t hb i j)) (vec i)).symm.trans
        (h'.trans (productDeriv (LinearMap.mul ℝ (Mat r))
          (d (fluxSmooth m t hA i j)) (d hg.1) (vec i)))
  intro M hm
  have h := congrArg (fun z => (g x)ᴴ * z) hm
  simpa only [← mul_assoc,(G.unitary _ (hg.2 x hx)).1,one_mul,mul_zero] using h

/-- Smooth Coulomb representatives with quantitative W¹³ control on the unit ball.
The original potential need only be smooth up to the boundary. -/
theorem closedBallGauge [CompactSpace T] (m : Metrics T) (G : StructureGroup r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ t : T, ∀ A : X → One r,
      PotentialOn G full A → YMEquation m t A → Integrable (mass m t G A) μ →
      (∫ x, mass m t G A x ∂μ) < ε →
      (∀ i j u v, ∀ᵐ x ∂μ, ‖field A x i j u v‖ ≤ B) →
      let q : ℝ≥0 := 3
      letI : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by norm_num [q]⟩
      ∃ (g : X → Mat r) (b : X → One r) (a : Forms r q),
        FrameOn G ball g ∧ PotentialOn G ball b ∧ YMEquation m t b ∧ Coulomb m t a ∧ ‖a‖ ≤ C ∧
        (∀ i, value (a i) =ᵐ[μ] fun x => b x (vec i)) ∧
        ∀ x ∈ (ball : Set X), ∀ v, fderiv ℝ g x v = g x * b x v - A x v * g x := by
  obtain ⟨δ,K,hδ,_,H⟩ := coulombThree m G
  let q : ℝ≥0 := 3
  let : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by norm_num [q]⟩
  refine ⟨δ^2,by positivity,fun B => ?_⟩
  let D₀ := (μ univ ^ (q : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal B).toReal
  refine ⟨K * D₀,fun t A hA hym hi hsmall hb => ?_⟩
  obtain ⟨w,hw,hs,he⟩ := Critical.liftConnection G q (fun i x => A x (vec i))
    (fun i => entrySmooth (component hA.1 i)) (fun x hx i => hA.2 x hx _)
  have h := hA.1.mono (show (ball : Set X) ⊆ full from Metric.ball_subset_closedBall)
  have heq := energy_eq m t h he (mass_nn m t (G := G) (A := A) ⟨h,fun x hx => hA.2 x (Metric.ball_subset_closedBall hx)⟩) hi
  obtain ⟨g,a,hg,hsg,hact,hsa,hco,hb'⟩ := H t w hw hs (smallEnergyNorm hδ heq hsmall)
    D₀ ENNReal.toReal_nonneg (by
      intro i j u v
      apply uniformLp
      · simp only [strength, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, value,
          GaugeSpaces.partialAt, Matrix.of_apply]
        fun_prop
      · filter_upwards [field_eq h he i j,hb i j u v] with x hx hx'
        rw [hx]
        exact hx')
  obtain ⟨f,b,hf,hb,ef,eb,eq⟩ := realizeGauge h hw he hg hsg hact hsa
  refine ⟨f,b,a,hf,hb,changeYM m t h hb.1 hf eq ?_ hym,hco,hb',eb,eq⟩
  intro i j
  filter_upwards [ef,field_eq h he i j,field_eq hb.1 eb i j,
    Support.GaugeBounds.covariance hg hact i j,ae_restrict_mem ball.isOpen.measurableSet]
      with x eg h1 h2 hc hx
  rw [← h1,← h2,hc,eg,← mul_assoc,← mul_assoc,(G.unitary _ (hf.2 x hx)).2,one_mul]
end IndexGeometry.GEO12.GaugeCompact

namespace IndexGeometry.GEO12.GaugeCompact
open BoundaryHodge Gauge MeasureTheory
open GaugeClosed (Forms)
open GaugeBounds (SmoothRep Coulomb)
open GaugeSpaces (Connection GaugeMap Acts Coeff strength value)
open scoped NNReal ENNReal Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {T : Type} [TopologicalSpace T] {r : ℕ} {G : StructureGroup r}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- One scale smaller than the input ball, the threshold does not depend on B. -/
theorem openBallGauge [CompactSpace T] (m : Metrics T) (G : StructureGroup r)
    {s : ℝ} (hs : 0 < s) (hl : s < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ t : T, ∀ A : X → One r,
      PotentialOn G ball A → YMEquation m t A → Integrable (mass m t G A) μ →
      (∫ x, mass m t G A x ∂μ) < ε →
      (∀ x ∈ Metric.ball (0 : X) s, ∀ i j u v, ‖field A x i j u v‖ ≤ B) →
      let q : ℝ≥0 := 3
      letI : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by norm_num [q]⟩
      ∃ (g : X → Mat r) (b : X → One r) (a : Forms r q),
        FrameOn G ball g ∧ PotentialOn G ball b ∧ YMEquation (zoomMetric m hs hl) t b ∧
        Coulomb (zoomMetric m hs hl) t a ∧ ‖a‖ ≤ C ∧
        (∀ i, value (a i) =ᵐ[μ] fun x => b x (vec i)) ∧
        ∀ x ∈ (ball : Set X), ∀ v, fderiv ℝ g x v = g x * b x v - rescale s A x v * g x := by
  obtain ⟨ε,hε,H⟩ := closedBallGauge (zoomMetric m hs hl) G
  refine ⟨ε,hε,fun B => ?_⟩
  obtain ⟨C,hC⟩ := H (s^2 * B)
  refine ⟨C,fun t A hA hym hi he hb => ?_⟩
  have eq := rescale_mass m t G hs hl hA.1
  obtain ⟨hI,hE⟩ := dil_integral hs hl hi (mass_nn m t hA)
  apply hC t (rescale s A) (rescale_potential hs hl hA) (rescale_YM m t hs hl hA.1 hym)
    (hI.congr eq.symm) ((integral_congr_ae eq).trans_lt (hE.trans_lt he))
  intro i j u v
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  have d := (ball.isOpen.contDiffOn_iff.mp hA.1
    (dil_maps hs hl (Metric.ball_subset_closedBall hx))).differentiableAt (by simp)
  have hy : dil s x ∈ Metric.ball (0 : X) s := by
    change dist x 0 < 1 at hx
    rw [dist_zero_right] at hx
    change dist (s • x) 0 < s
    rw [dist_zero_right, norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_lt_of_lt_one_right hs hx
  rw [rescale_field d, Matrix.smul_apply, norm_smul, Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hb _ hy i j u v) (sq_nonneg _)

open Support.GaugeClosed (Cap formCap embeddingCap mulK)
open P102.Sobolev (criticalExponent)

private theorem holder_12_3 :
    ENNReal.HolderTriple 12 ((3 : ℝ≥0) : ℝ≥0∞) (12/5) := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem holder_12_12 : ENNReal.HolderTriple 12 12 6 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem holder_6_12 : ENNReal.HolderTriple 6 12 4 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem exp_ge_one : (1 : ℝ≥0∞) ≤ 12/5 := by
  exact (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mpr (by norm_num)

local instance : Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12/5 : ℝ≥0∞)) := ⟨exp_ge_one⟩

private theorem embedThree :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : Forms r (3 : ℝ≥0)) i, Cap 12 (value (w i)) (L*‖w‖) := by
  have hc : (criticalExponent 4 3 : ℝ≥0∞) = 12 := by
    have h : criticalExponent 4 3 = 12 := by norm_num [criticalExponent]; apply NNReal.eq; norm_num
    simp [h]
  let : Fact (1 ≤ (criticalExponent 4 3 : ℝ≥0∞)) := ⟨by rw [hc]; norm_num⟩
  have H (q : ℝ≥0∞) [Fact (1 ≤ q)] (e : q = 12)
      (h : ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : Forms r (3 : ℝ≥0)) i, Cap q (value (w i)) (L*‖w‖)) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : Forms r (3 : ℝ≥0)) i, Cap 12 (value (w i)) (L*‖w‖) := by
    subst q
    exact h
  exact H _ hc (embeddingCap (r := r) 3 (by norm_num) (by norm_num))

def derivCoeff (A : X → One r) (i j : D) (x : X) := fderiv ℝ A x (vec i) (vec j)

/-- Bounds on the bilinear and cubic monomials of the Yang–Mills equation.
The cubic terms have the stronger exponent four on this finite-volume ball. -/
theorem monomialBounds (r : ℕ) (C : ℝ) :
    ∃ L : ℝ, ∀ (w : Forms r (3 : ℝ≥0)) (A : X → One r), ‖w‖ ≤ C →
      ContDiffOn ℝ ∞ A ball → (∀ i, value (w i) =ᵐ[μ] coeff A i) →
      ∀ i j k,
        Cap 12 (coeff A i) L ∧ Cap (3 : ℝ≥0) (derivCoeff A j k) C ∧
        Cap (12/5) (fun x => coeff A i x * derivCoeff A j k x) (mulK r * L * C) ∧
        Cap (12/5) (fun x => derivCoeff A j k x * coeff A i x) (mulK r * C * L) ∧
        Cap 4 (fun x => coeff A i x * coeff A j x * coeff A k x)
          (mulK r * (mulK r * L * L) * L) := by
  obtain ⟨N,hN,h⟩ := embedThree (r := r)
  refine ⟨N*C,fun w A hw hA he i j k => ?_⟩
  have hv (l : D) : Cap 12 (coeff A l) (N*C) := by
    intro u v
    obtain ⟨z,hz,b⟩ := (h w l).congr (he l) u v
    exact ⟨z,hz,b.trans (mul_le_mul_of_nonneg_left hw hN)⟩
  have hd : Cap (3 : ℝ≥0) (derivCoeff A j k) C := by
    apply (formCap hw k j).2.congr
    filter_upwards [weakPartial (component hA k) (he k) j,ae_restrict_mem ball.isOpen.measurableSet]
      with x hx hx'
    exact hx.trans (component_d (E := Mat r)
      ((ball.isOpen.contDiffOn_iff.mp hA hx').differentiableAt (by simp)) j k)
  let := holder_12_3
  let : ENNReal.HolderTriple ((3 : ℝ≥0) : ℝ≥0∞) 12 (12/5) := ENNReal.HolderTriple.symm
  let := holder_12_12
  let := holder_6_12
  exact ⟨hv i,hd,(hv i).mul hd,hd.mul (hv i),((hv i).mul (s := 6) (hv j)).mul (hv k)⟩

/-- Analytic subproblem on the original open unit ball. -/
def CurvatureEstimate (m : Metrics T) (G : StructureGroup r) : Prop :=
  ∃ δ B : ℝ, 0 < δ ∧ ∀ t (A : X → One r),
    PotentialOn G ball A → YMEquation m t A → Integrable (mass m t G A) μ →
    (∫ x, mass m t G A x ∂μ) < δ →
    ∀ x ∈ Metric.ball (0 : X) (3/4), ∀ i j u v, ‖field A x i j u v‖ ≤ B

/-- Interior bootstrap subproblem for a sequence already in Coulomb gauge. -/
def InteriorEstimate (m : Metrics T) (G : StructureGroup r) : Prop :=
  ∀ (C : ℝ) (t : ℕ → T) (b : ℕ → X → One r) (a : ℕ → Forms r (3 : ℝ≥0)),
    (∀ n, PotentialOn G ball (b n)) → (∀ n, YMEquation m (t n) (b n)) →
    (∀ n, Coulomb m (t n) (a n)) → (∀ n, ‖a n‖ ≤ C) →
    (∀ n i, value (a n i) =ᵐ[μ] coeff (b n) i) → BoundedJets ball b

theorem localBounds_of_estimates
    (hc : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
      (r : ℕ) (G : StructureGroup r), CurvatureEstimate m G)
    (hi : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
      (r : ℕ) (G : StructureGroup r), InteriorEstimate m G) :
    Specs.IndexGeometry.GEO12.GaugeCompact.localBounds := by
  intro T _ _ m r G
  let s : ℝ := 3/4
  have hs : 0 < s := by norm_num [s]
  have hl : s < 1 := by norm_num [s]
  obtain ⟨δ,B,hδ,hB⟩ := hc T m r G
  obtain ⟨ε,hε,H⟩ := openBallGauge m G hs hl
  obtain ⟨C,hC⟩ := H B
  refine ⟨min δ ε,lt_min hδ hε,fun t A h => ?_⟩
  have ht (n : ℕ) := hC (t n) (A n) (h n).1 (h n).2.1 (h n).2.2.1
    (lt_min_iff.mp (h n).2.2.2).2
    (hB _ _ (h n).1 (h n).2.1 (h n).2.2.1 (lt_min_iff.mp (h n).2.2.2).1)
  choose g b a hg hb hym hco hn he hd using ht
  have jets := hi T (zoomMetric m hs hl) r G C t b a hb hym hco hn he
  let U := Metric.ball (0 : X) (1/2)
  have hu : MapsTo (dil s⁻¹) U ball := by
    intro x hx
    change dist x 0 < 1/2 at hx
    change dist (s⁻¹ • x) 0 < 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs), inv_mul_lt_iff₀ hs]
    rw [dist_zero_right] at hx
    unfold s
    linarith
  refine ⟨fun n => g n ∘ dil s⁻¹, fun n => rescale s⁻¹ (b n), ?_,
    fun n => dil_equation hs hu (hg n) (hb n) (hd n)⟩
  have hjet := (pullBound (E := Mat r) (a := b) Metric.isOpen_ball ball.isOpen
    (dil s⁻¹).contDiff.contDiffOn hu (fun n => (hb n).1) jets).2
  have eq : (fun n x => (b n (dil s⁻¹ x)).comp (fderiv ℝ (dil s⁻¹) x)) =
      (fun n => rescale s⁻¹ (b n)) := by
    funext n x
    apply ContinuousLinearMap.ext
    intro v
    rw [(dil s⁻¹).fderiv]
    simp [rescale,dil]
  rw [eq] at hjet
  exact hjet

end IndexGeometry.GEO12.GaugeCompact

namespace IndexGeometry.GEO12.GaugeCompact
open BoundaryHodge Gauge MeasureTheory
open GaugeClosed (Forms)
open GaugeBounds (SmoothRep Coulomb)
open GaugeSpaces (Connection GaugeMap Acts Coeff strength value)
open scoped NNReal ENNReal Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {T : Type} [TopologicalSpace T] {r : ℕ} {G : StructureGroup r}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem zeroDivergence (w : D → X → ℂ) (h : ∀ i, ContDiffOn ℝ ∞ (w i) ball)
    (ht : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ →
      (∫ x, ∑ i, fderiv ℝ φ x (vec i) • w i x ∂μ) = 0) :
    ∀ x ∈ (ball : Set X), (∑ i, fderiv ℝ (w i) x (vec i)) = 0 := by
  let d := fun i x => fderiv ℝ (w i) x (vec i)
  have hd (i) : ContinuousOn (d i) ball :=
    ((h i).continuousOn_fderiv_of_isOpen ball.isOpen (by simp)).clm_apply continuousOn_const
  have hc : ContinuousOn (fun x => ∑ i, d i x) ball := continuousOn_finsetSum _ fun i _ => hd i
  have hl := hc.locallyIntegrableOn (μ := volume) ball.isOpen.measurableSet
  suffices he : (fun x => ∑ i, d i x) =ᵐ[μ] (fun _ => (0 : ℂ)) from
    fun _ hx => Measure.eqOn_open_of_ae_eq he ball.isOpen hc continuousOn_const hx
  apply (ae_restrict_iff' ball.isOpen.measurableSet).mpr
  apply ball.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
  intro φ hφ hp hs
  let test : TestFunction ball ℝ ⊤ := ⟨φ,hφ,hp,hs⟩
  let test' (i : D) : TestFunction ball ℝ ⊤ :=
    ⟨fun x => fderiv ℝ φ x (vec i),
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const,
      hp.fderiv_apply ℝ (vec i), (tsupport_fderiv_apply_subset ℝ _).trans hs⟩
  have hL (i) := (h i).continuousOn.locallyIntegrableOn (μ := volume) ball.isOpen.measurableSet
  have ia (i) : Integrable (fun x => φ x • d i x) volume := test.integrable_smul ((hd i).locallyIntegrableOn
    (μ := volume) ball.isOpen.measurableSet)
  have ib (i) : Integrable (fun x => fderiv ℝ φ x (vec i) • w i x) volume := (test' i).integrable_smul (hL i)
  have H (i) : (∫ x, φ x • d i x) = -(∫ x, fderiv ℝ φ x (vec i) • w i x) :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (v := vec i)
      (ib i) (ia i) (test.integrable_smul (hL i))
      (fun x _ => hφ.differentiable (by simp) x)
      (fun x hx => (ball.isOpen.contDiffOn_iff.mp (h i) (hs hx)).differentiableAt (by simp))
  simp only [Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ => ia i)]
  simp_rw [H]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => ib i)]
  have eq : (∫ x, ∑ i, fderiv ℝ φ x (vec i) • w i x ∂μ) =
      ∫ x, ∑ i, fderiv ℝ φ x (vec i) • w i x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro i _
    have hz : fderiv ℝ φ x (vec i) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ φ x (vec i))
        (fun h' => hx (hs (tsupport_fderiv_apply_subset ℝ _ h')))
    rw [hz,zero_smul]
  rw [← eq, ht φ hφ, neg_zero]

def raised (m : Metrics T) (t : T) (A : X → One r) (i : D) (u v : Fin r) (x : X) : ℂ :=
  (m.density t x : ℂ) * ∑ j, (m.inv t x i j : ℂ) * coeff A j x u v

theorem strongCoulomb (m : Metrics T) (t : T) {a : Forms r p} {A : X → One r}
    (hA : ContDiffOn ℝ ∞ A ball) (hc : Coulomb m t a)
    (he : ∀ i, value (a i) =ᵐ[μ] coeff A i) (u v : Fin r) :
    ∀ x ∈ (ball : Set X), (∑ i, fderiv ℝ (raised m t A i u v) x (vec i)) = 0 := by
  apply zeroDivergence
  · intro i
    have d := ((Localization.densityFamily m).smooth t).mono
      (show (ball : Set X) ⊆ full from Metric.ball_subset_closedBall)
    have e (j) := (m.smooth t i j).mono
      (show (ball : Set X) ⊆ full from Metric.ball_subset_closedBall)
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn d).mul (ContDiffOn.sum fun j _ =>
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (e j)).mul (entrySmooth (component hA j) u v))
  intro φ hφ
  refine Eq.trans (integral_congr_ae ?_) (hc u v φ hφ)
  filter_upwards [ae_all_iff.mpr he] with x hx
  simp only [raised, hx, Complex.real_smul, Finset.mul_sum, partialAt]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hv : P201Specs.coordinate 4 i = vec i := basis_vec i
  rw [hv]
  ring
end IndexGeometry.GEO12.GaugeCompact
namespace IndexGeometry.GEO12.GaugeCompact
open BoundaryHodge Gauge MeasureTheory
open GaugeClosed (Forms)
open GaugeBounds (SmoothRep Coulomb)
open GaugeSpaces (Connection GaugeMap Acts Coeff strength value)
open scoped NNReal ENNReal Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {T : Type} [TopologicalSpace T] {r : ℕ} {G : StructureGroup r}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : X}

private theorem pd_sum (i : D) {f : D → X → E} (h : ∀ k, DifferentiableAt ℝ (f k) x) :
    pd i (fun y => ∑ k, f k y) x = ∑ k, pd i (f k) x := by
  unfold pd
  rw [fderiv_fun_sum (fun k _ => h k), sum_apply]

private theorem pd_smul (i : D) {c : X → ℝ} {f : X → E}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => c y • f y) x = c x • pd i f x + pd i c x • f x := by
  unfold pd
  rw [fderiv_fun_smul hc hf]
  rfl

private theorem commutePartials {f : X → E} (h : ContDiffOn ℝ ∞ f ball) (hx : x ∈ (ball : Set X))
    (i j : D) : pd i (pd j f) x = pd j (pd i f) x :=
  pd_swap h hx i j

def current (m : Metrics T) (t : T) (A : X → One r) (i : D) (y : X) :=
  ∑ k, weight m t i k y • coeff A k y

private theorem smoothCurrent (m : Metrics T) (t : T) {A : X → One r}
    (h : ContDiffOn ℝ ∞ A ball) (i : D) : ContDiffOn ℝ ∞ (current m t A i) ball :=
  ContDiffOn.sum fun k _ => (smoothWeight m t i k).smul (component h k)

theorem matrixCoulomb (m : Metrics T) (t : T) {a : Forms r p} {A : X → One r}
    (hA : ContDiffOn ℝ ∞ A ball) (hc : Coulomb m t a)
    (he : ∀ i, value (a i) =ᵐ[μ] coeff A i) (hx : x ∈ (ball : Set X)) :
    (∑ i, pd i (current m t A i) x) = 0 := by
  ext u v
  change entryL u v (∑ i, pd i (current m t A i) x) = 0
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (strongCoulomb m t hA hc he u v x hx)
  intro i _
  have eq : raised m t A i u v = (entryL u v) ∘ current m t A i := by
    funext y
    simp only [Function.comp_apply, current, map_sum, map_smul, raised, weight,
      Finset.mul_sum, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    rfl
  rw [eq]
  exact congrArg (fun L : X →L[ℝ] ℂ => L (vec i))
    (((entryL u v).hasFDerivAt.comp x (atBall (smoothCurrent m t hA i) hx).hasFDerivAt).fderiv.symm)

private theorem pd_pd_sum (l i : D) {f : D → X → E} (h : ∀ k, ContDiffOn ℝ ∞ (f k) ball)
    (hx : x ∈ (ball : Set X)) :
    pd l (pd i (fun y => ∑ k, f k y)) x = ∑ k, pd l (pd i (f k)) x := by
  refine (pd_local hx (g := fun y => ∑ k, pd i (f k) y)
    (fun _ hy => pd_sum i fun k => atBall (h k) hy) l).trans ?_
  exact pd_sum l fun k => atBall (smoothPd (h k) i) hx

private theorem pd_pd_smul (l i : D) {c : X → ℝ} {f : X → E}
    (hc : ContDiffOn ℝ ∞ c ball) (hf : ContDiffOn ℝ ∞ f ball) (hx : x ∈ (ball : Set X)) :
    pd l (pd i (fun y => c y • f y)) x =
      c x • pd i (pd l f) x + (pd l c x • pd i f x +
      pd i c x • pd l f x + pd l (pd i c) x • f x) := by
  refine (pd_local hx (g := fun y => c y • pd i f y + pd i c y • f y)
    (fun _ hy => pd_smul i (atBall hc hy) (atBall hf hy)) l).trans ?_
  have hd := atBall (smoothPd hf i) hx
  have he := atBall (smoothPd hc i) hx
  have ha := atBall hc hx
  have hb := atBall hf hx
  have add : ∀ u v : X → E, DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
      pd l (fun y => u y + v y) x = pd l u x + pd l v x := by
    intro u v hu hv
    unfold pd
    rw [fderiv_fun_add hu hv]
    rfl
  rw [add (fun y => c y • pd i f y) (fun y => pd i c y • f y) (ha.smul hd) (he.smul hb), pd_smul l ha hd, pd_smul l he hb, commutePartials hf hx l i]
  abel

theorem differentiatedCoulomb (m : Metrics T) (t : T) {a : Forms r p} {A : X → One r}
    (hA : ContDiffOn ℝ ∞ A ball) (hc : Coulomb m t a)
    (he : ∀ i, value (a i) =ᵐ[μ] coeff A i) (hx : x ∈ (ball : Set X)) (l : D) :
    (∑ i, ∑ k, (weight m t i k x • pd i (pd l (coeff A k)) x +
      gaugeError m t A i k l x)) = 0 := by
  have h := pd_local (f := fun y => ∑ i, pd i (current m t A i) y) (g := fun _ => 0)
    hx (fun _ hy => matrixCoulomb m t hA hc he hy) l
  have hz : pd l (fun _ => (0 : Mat r)) x = 0 := by simp [pd]
  rw [hz, pd_sum l (fun i => atBall (smoothPd (smoothCurrent m t hA i) i) hx)] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro i _
  have hs (k) : ContDiffOn ℝ ∞ (fun y => weight m t i k y • coeff A k y) ball :=
    (smoothWeight m t i k).smul (component hA k)
  exact ((pd_pd_sum l i hs hx).trans (Finset.sum_congr rfl fun k _ =>
    pd_pd_smul l i (smoothWeight m t i k) (component hA k) hx)).symm

private theorem fieldDerivative {A : X → One r} (hA : ContDiffOn ℝ ∞ A ball)
    (hx : x ∈ (ball : Set X)) (i k l : D) :
    pd i (fun y => field A y k l) x =
      pd i (pd k (coeff A l)) x - pd i (pd l (coeff A k)) x + bracketDerivative A i k l x :=
  pd_field hA hx i k l

def mixed (m : Metrics T) (t : T) (A : X → One r) (l : D) (y : X) :=
  ∑ i, ∑ k, weight m t i k y • pd i (pd l (coeff A k)) y

private theorem pd_flux (m : Metrics T) (t : T) {A : X → One r}
    (hA : ContDiffOn ℝ ∞ A ball) (hx : x ∈ (ball : Set X)) (i j : D) :
    pd i (flux m t A i j) x =
      ∑ k, ∑ l, (m.inv t x j l • (weight m t i k x • pd i (pd k (coeff A l)) x -
        weight m t i k x • pd i (pd l (coeff A k)) x) + fluxError m t A i j k l x) := by
  let f (k l : D) (y : X) := fluxWeight m t i j k l y • field A y k l
  have hc (k l) : ContDiffOn ℝ ∞ (fluxWeight m t i j k l) ball :=
    (smoothWeight m t i k).mul ((m.smooth t j l).mono Metric.ball_subset_closedBall)
  have hf (k l) : ContDiffOn ℝ ∞ (f k l) ball := (hc k l).smul (fieldSmooth hA k l)
  refine (pd_sum (f := fun k y => ∑ l, f k l y) i (fun k =>
    atBall (ContDiffOn.sum fun l _ => hf k l) hx)).trans (Finset.sum_congr rfl ?_)
  intro k _
  refine (pd_sum i (fun l => atBall (hf k l) hx)).trans (Finset.sum_congr rfl ?_)
  intro l _
  refine (pd_smul i (atBall (hc k l) hx) (atBall (fieldSmooth hA k l) hx)).trans ?_
  rw [fieldDerivative hA hx, smul_add, add_assoc]
  unfold fluxError
  rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm (m.inv t x j l)]
  rfl

private theorem contract_inverse (M : Matrix D D ℝ) (h : M.PosDef)
    (u : D → E) (l : D) :
    (∑ j, M⁻¹ l j • ∑ k, M j k • u k) = u l := by
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul M h.det_pos.ne'.isUnit]
  simp [Matrix.one_apply, ite_smul]

omit [NormedSpace ℝ E] in
private theorem sum_last (f : D → D → D → E) :
    (∑ i, ∑ k, ∑ l, f i k l) = ∑ l, ∑ i, ∑ k, f i k l := by
  rw [Finset.sum_comm (f := fun l i => ∑ k, f i k l)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem contractedYM (m : Metrics T) (t : T) {A : X → One r}
    (hA : ContDiffOn ℝ ∞ A ball) (hy : YMEquation m t A)
    (hx : x ∈ (ball : Set X)) (b : D) :
    principal m t A b x - mixed m t A b x =
      -(∑ j, (m.inv t x)⁻¹ b j • ymError m t A j x) := by
  have H (j : D) : (∑ l, m.inv t x j l • (principal m t A l x - mixed m t A l x)) =
      -ymError m t A j x := by
    apply eq_neg_of_add_eq_zero_left
    have e := hy x hx j
    change (∑ i, (pd i (flux m t A i j) x +
      (coeff A i x * flux m t A i j x - flux m t A i j x * coeff A i x))) = 0 at e
    simp_rw [pd_flux m t hA hx, Finset.sum_add_distrib] at e
    rw [sum_last,add_assoc] at e
    unfold principal mixed ymError
    simp only [← Finset.sum_sub_distrib, Finset.smul_sum]
    exact e
  rw [← contract_inverse (m.inv t x) (m.positive t x (Metric.ball_subset_closedBall hx))
    (fun l => principal m t A l x - mixed m t A l x) b]
  simp_rw [H, smul_neg, Finset.sum_neg_distrib]

/-- In Coulomb gauge, each component solves a scalar principal elliptic
equation with density times the inverse metric as leading coefficient. -/
theorem ellipticEquation (m : Metrics T) (t : T) {a : Forms r p} {A : X → One r}
    (hA : ContDiffOn ℝ ∞ A ball) (hy : YMEquation m t A) (hc : Coulomb m t a)
    (he : ∀ i, value (a i) =ᵐ[μ] coeff A i) (hx : x ∈ (ball : Set X)) (l : D) :
    principal m t A l x = forcing m t A l x := by
  have e := differentiatedCoulomb m t hA hc he hx l
  simp only [Finset.sum_add_distrib] at e
  have h : mixed m t A l x = -(∑ i, ∑ k, gaugeError m t A i k l x) :=
    eq_neg_of_add_eq_zero_left e
  unfold forcing
  rw [← contractedYM m t hA hy hx l, h]
  abel

open Support.GaugeClosed (Cap mulK)
local instance capThree : Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance capTwelve : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance capSix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance capExp : Fact (1 ≤ (12/5 : ℝ≥0∞)) := ⟨exp_ge_one⟩

def UniformCap (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℕ → X → Mat r) : Prop :=
  ∃ B, ∀ n, Cap p (f n) B

namespace UniformCap
variable {f g : ℕ → X → Mat r} {q s : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ s)]

theorem add (h : UniformCap p f) (k : UniformCap p g) :
    UniformCap p (fun n y => f n y + g n y) := by
  obtain ⟨B,h⟩ := h
  obtain ⟨C,k⟩ := k
  exact ⟨B+C,fun n => (h n).add (k n)⟩

theorem sub (h : UniformCap p f) (k : UniformCap p g) :
    UniformCap p (fun n y => f n y - g n y) := by
  obtain ⟨B,h⟩ := h
  obtain ⟨C,k⟩ := k
  exact ⟨B+C,fun n => (h n).sub (k n)⟩

theorem mul [ENNReal.HolderTriple p q s] (h : UniformCap p f) (k : UniformCap q g) :
    UniformCap s (fun n y => f n y * g n y) := by
  obtain ⟨B,h⟩ := h
  obtain ⟨C,k⟩ := k
  exact ⟨mulK r * B * C, fun n => (h n).mul (k n)⟩

theorem sum {f : D → ℕ → X → Mat r} (h : ∀ i, UniformCap p (f i)) :
    UniformCap p (fun n y => ∑ i, f i n y) := by
  choose B hb using h
  refine ⟨∑ i, B i, fun n u v => ?_⟩
  choose a ha ba using fun i => hb i n u v
  refine ⟨∑ i, a i, (Lp.coeFn_fun_finsetSum _ a).trans ?_,
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ba i)⟩
  filter_upwards [ae_all_iff.mpr ha] with y hy
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hy i

theorem lower (h : UniformCap p f) (hq : q ≤ p) : UniformCap q f := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hn : μ univ ≠ 0 := by
    rw [show μ = volume.restrict (ball : Set X) from rfl, Measure.restrict_apply_univ]
    exact (Metric.measure_ball_pos volume (0 : X) one_pos).ne'
  let d := μ univ ^ (1 / q.toReal - 1 / p.toReal)
  have hd : d ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hn (measure_ne_top _ _)
  obtain ⟨B,h⟩ := h
  refine ⟨B*d.toReal,fun n u v => ?_⟩
  obtain ⟨a,ha,ba⟩ := h n u v
  have k := (Lp.memLp a).mono_exponent hq
  refine ⟨k.toLp _, k.coeFn_toLp.trans ha, ?_⟩
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp a).eLpNorm_lt_top.ne hd)
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (Lp.aestronglyMeasurable a))).trans ?_
  rw [ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [Lp.norm_def] using ba) ENNReal.toReal_nonneg

theorem smul {c : ℕ → X → ℝ} (h : UniformCap p f)
    (hc : ∀ n, ContinuousOn (c n) ball)
    (hb : ∃ B : ℝ, ∀ n y, y ∈ (ball : Set X) → ‖c n y‖ ≤ B) :
    UniformCap p (fun n y => c n y • f n y) := by
  obtain ⟨B,h⟩ := h
  obtain ⟨C,hb⟩ := hb
  refine ⟨(ENNReal.ofReal C).toReal * B, fun n u v => ?_⟩
  obtain ⟨a,ha,ba⟩ := h n u v
  let b (y : X) := c n y • a y
  have hm : AEStronglyMeasurable b μ :=
    ((hc n).aestronglyMeasurable ball.isOpen.measurableSet).smul (Lp.aestronglyMeasurable a)
  have hle : ∀ᵐ y ∂μ, ‖b y‖ ≤ C * ‖a y‖ := by
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with y hy
    rw [show b y = c n y • a y from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_right (hb n y hy) (norm_nonneg _)
  have h₁ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hle p
  have h₂ : ENNReal.ofReal C * eLpNorm a p μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp a).eLpNorm_lt_top.ne
  have k : MemLp b p μ := h₁.trans_lt (lt_top_iff_ne_top.mpr h₂)
  refine ⟨k.toLp _, k.coeFn_toLp.trans ?_, ?_⟩
  · filter_upwards [ha] with y hy
    exact congrArg (fun z : ℂ => c n y • z) hy
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono h₂ h₁).trans ?_
  rw [ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [Lp.norm_def] using ba) ENNReal.toReal_nonneg

end UniformCap

private theorem UniformCap.scale [CompactSpace T] {c : T → X → ℝ} {f : ℕ → X → Mat r}
    (h : UniformCap p f) (t : ℕ → T) (hc : ExtendsSmoothly c) :
    UniformCap p (fun n y => c (t n) y • f n y) := by
  obtain ⟨g,hg,he⟩ := hc
  apply h.smul
  · intro n
    exact (((hg.smooth (t n)).continuousOn).mono
      (show (ball : Set X) ⊆ full from Metric.ball_subset_closedBall)).congr (he _)
  obtain ⟨B,hB⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : X) 1)).exists_bound_of_continuousOn
    hg.cont
  refine ⟨B, fun n y hy => ?_⟩
  rw [he _ hy]
  exact hB (t n,y) ⟨trivial,Metric.ball_subset_closedBall hy⟩

/-- Uniform integrability of the full right hand side of the elliptic equation. -/
theorem forcingBound [CompactSpace T] (m : Metrics T) (t : ℕ → T)
    (a : ℕ → Forms r (3 : ℝ≥0)) (A : ℕ → X → One r) {C : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ C) (hs : ∀ n, ContDiffOn ℝ ∞ (A n) ball)
    (he : ∀ n i, value (a n i) =ᵐ[μ] coeff (A n) i) (l : D) :
    UniformCap (12/5) (fun n => forcing m (t n) (A n) l) := by
  let := holder_12_3
  let : ENNReal.HolderTriple ((3 : ℝ≥0) : ℝ≥0∞) 12 (12/5) := ENNReal.HolderTriple.symm
  let := holder_12_12
  obtain ⟨L,H⟩ := monomialBounds r C
  have u (i) : UniformCap 12 (fun n => coeff (A n) i) :=
    ⟨L,fun n => (H (a n) (A n) (ha n) (hs n) (he n) i i i).1⟩
  have v (i j) : UniformCap (3 : ℝ≥0) (fun n => pd i (coeff (A n) j)) := by
    refine ⟨C,fun n => ((H (a n) (A n) (ha n) (hs n) (he n) i i j).2.1).congr ?_⟩
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with y hy
    exact (component_d (E := Mat r) (atBall (hs n) hy) i j).symm
  have h3 : (12/5 : ℝ≥0∞) ≤ (3 : ℝ≥0) :=
    (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by norm_num)).mp (by norm_num)
  have F (i j) : UniformCap (3 : ℝ≥0) (fun n y => field (A n) y i j) := by
    have d (i j) : UniformCap (3 : ℝ≥0) (fun n => derivCoeff (A n) i j) :=
      ⟨C,fun n => (H (a n) (A n) (ha n) (hs n) (he n) i i j).2.1⟩
    exact ((d i j).sub (d j i)).add ((((u i).mul (s := 6) (u j)).sub
      ((u j).mul (u i))).lower (by norm_num))
  have J (i j) : UniformCap (3 : ℝ≥0) (fun n => flux m (t n) (A n) i j) :=
    UniformCap.sum fun k => UniformCap.sum fun b =>
      (F k b).scale t (extendFamily (fluxFamily m i j k b))
  have P (i k b) : UniformCap (12/5) (fun n => bracketDerivative (A n) i k b) :=
    (((u k).mul (v i b)).add ((v i k).mul (u b))).sub
      (((u b).mul (v i k)).add ((v i b).mul (u k)))
  have R (j) : UniformCap (12/5) (fun n => ymError m (t n) (A n) j) := by
    refine UniformCap.add (UniformCap.sum fun i => UniformCap.sum fun k =>
      UniformCap.sum fun b => ?_) (UniformCap.sum fun i => ?_)
    · have e := extendFamily (fluxFamily m i j k b)
      exact ((P i k b).scale t e).add (((F k b).lower h3).scale t (ExtendsSmoothly.diff e i))
    · exact ((u i).mul (J i j)).sub ((J i j).mul (u i))
  have W (i k) : UniformCap (12/5) (fun n => gaugeError m (t n) (A n) i k l) := by
    have e := extendFamily (weightFamily m i k)
    exact ((((v i k).lower h3).scale t (ExtendsSmoothly.diff e l)).add
      (((v l k).lower h3).scale t (ExtendsSmoothly.diff e i))).add
      (((u k).lower (h3.trans (by norm_num))).scale t (ExtendsSmoothly.diff (ExtendsSmoothly.diff e i) l))
  have Z : UniformCap (12/5) (fun _ _ => (0 : Mat r)) :=
    ⟨0,fun _ _ _ => ⟨0,Lp.coeFn_zero _ _ _,le_of_eq norm_zero⟩⟩
  have neg {f : ℕ → X → Mat r} (h : UniformCap (12/5) f) :
      UniformCap (12/5) (fun n y => -f n y) := by
    simpa only [zero_sub] using Z.sub h
  exact (neg (UniformCap.sum fun j => (R j).scale t
    (extendFamily (covariantFamily m l j)))).sub (UniformCap.sum fun i => UniformCap.sum (W i))

private theorem UniformCap.entryBound {f : ℕ → X → Mat r}
    (h : UniformCap (12/5) f) : GaugeInteriorFirst.EntryBound f := by
  obtain ⟨B,hB⟩ := h
  exact fun i j => ⟨B,fun n => hB n i j⟩

/-- The uniform Sobolev bound and Coulomb equation give both entrywise inputs
to the first interior estimate. The higher order estimate uses the same PDE. -/
theorem interiorEstimate [CompactSpace T] (m : Metrics T) (G : StructureGroup r) :
    InteriorEstimate m G := by
  intro C t b a hb hy hc ha he
  have hs (n) := (hb n).1
  have eq (n l) (x : X) (hx : x ∈ (ball : Set X)) :
      principal m (t n) (b n) l x = forcing m (t n) (b n) l x :=
    ellipticEquation m (t n) (hs n) (hy n) (hc n) (he n) hx l
  obtain ⟨L,H⟩ := monomialBounds r C
  have hu (l) : UniformCap 12 (fun n => coeff (b n) l) :=
    ⟨L,fun n => (H (a n) (b n) (ha n) (hs n) (he n) l l l).1⟩
  have hp : (12/5 : ℝ≥0∞) ≤ 12 :=
    (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num))
      (by norm_num)).mp (by norm_num)
  have first := GaugeInteriorFirst.control T m r t b hs eq
    (fun l => ((hu l).lower hp).entryBound)
    (fun l => (forcingBound m t a b ha hs he l).entryBound)
  exact GaugeInteriorHigher.bound T m r t b hs eq first

theorem localBounds : Specs.IndexGeometry.GEO12.GaugeCompact.localBounds :=
  localBounds_of_estimates GaugeCurvatureSup.bound
    (fun _ _ _ m _ G => interiorEstimate m G)

end IndexGeometry.GEO12.GaugeCompact
