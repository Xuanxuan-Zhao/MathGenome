import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrderSymbolClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolTriples
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrderChange

noncomputable section
namespace IndexGeometry.GEO12.OrderSymbolClass
open IndexGeometry.TOP05 RelativeKSpec SymbolSpec
open scoped Topology _root_.Manifold ContDiff
open Support.SymbolTriples
set_option maxHeartbeats 1200000
variable {M : Manifold}

section Coordinates
open Forget.Proof JointExpansions.AN19
variable (C : SymbolSpec.Model M)

def eta (p : S C) := C.dual (πs C p) (C.V.vector p.val.val)

lemma eta_ne (p : S C) : eta C p ≠ 0 := by
  intro he
  have h := (C.dual (πs C p)).injective (he.trans (map_zero _).symm)
  have h0 := Support.BundlePairs.norm_zero C.g p.val.val (fun hn => hn h)
  exact zero_ne_one (h0.symm.trans p.property)

lemma chartValue_cont (hM : Closed M) (a : M) (p : S C)
    (hp : πs C p ∈ chartDomain a) (i : Fin M.dim) :
    ContinuousAt (fun q => eta C q (chartBasis a (πs C q) i)) p := by
  let _ := hM.1
  have ho : IsOpen (chartDomain a) := isOpen_extChartAt_source a
  obtain ⟨ρ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (n := ⊤) ho.isClosed_compl (isClosed_singleton (x := πs C p)) (by simp [hp])
  have hs : tsupport ρ ⊆ chartDomain a := by
    intro y hy
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (h0.filter_mono (nhds_le_nhdsSet (show y ∈ (chartDomain a)ᶜ from hn)))) hy
  have hx := ρ.contMDiff.contMDiffOn.smul_section_of_tsupport ho hs
    (SymbolRules.chartFrame a i)
  have hc := Approx.value_cont C (fun y => ρ y • chartBasis a y i) hx.contMDiffOn
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [(πs C).continuous.continuousAt
    (h1.filter_mono (nhds_le_nhdsSet (Set.mem_singleton (πs C p))))] with q hq
  change eta C q _ = eta C q (ρ (πs C q) • _)
  rw [show ρ (πs C q) = 1 from hq,one_smul]

def factor (C : SymbolSpec.Model M) (g : RiemannianMetric M) (r : ℝ) (p : S C) :=
  Real.sqrt (eta C p (Geometry.sharp g _ (eta C p))) ^ r

lemma factor_pos (g : RiemannianMetric M) (r : ℝ) (p : S C) : 0 < factor C g r p :=
  Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (OrderChange.dualPos g (eta_ne C p))) r

lemma factor_cont (hM : Closed M) (g : RiemannianMetric M) (r : ℝ) :
    Continuous (factor C g r) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let a := πs C p
  have hm : πs C p ∈ chartDomain a := mem_extChartAt_source a
  have h : ContinuousAt (fun q => eta C q (Geometry.sharp g _ (eta C q))) p := by
    simp_rw [show ∀ q : S C, eta C q (Geometry.sharp g _ (eta C q)) = _ from
      fun q => (OrderChange.square_eq g (chartBasis a (πs C q)) (eta C q)).symm]
    unfold OrderChange.square ContinuousAt
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact (((OrderChange.gramSmooth g a hm i j).continuousAt.comp (πs C).continuous.continuousAt).mul
      (chartValue_cont C hM a p hm j)).mul (chartValue_cont C hM a p hm i)
  exact h.sqrt.rpow_const (Or.inl (Real.sqrt_pos.mpr (OrderChange.dualPos g (eta_ne C p))).ne')

end Coordinates
variable {C : SymbolSpec.Model M} {E F : B M}
lemma scaleAlong {Z : Type} [TopologicalSpace Z] (y : C(Z,M)) (Q : Summand F)
    (a : Z → ℂ) (ha : Continuous a) :
    Along (single F) (single F) y y (fun z v => a z • v) := by
  intro T _ x v hv
  have hc : Continuous (fun t => Q.i (y (x t)) (v t)) := Q.embed.comp hv
  have h := Q.retract.comp ((y.comp x).continuous.prodMk ((ha.comp x.continuous).smul hc))
  change Continuous (fun t => F.point (y (x t)) (Q.r _ (a (x t) • Q.i _ (v t)))) at h
  apply h.congr
  intro t
  dsimp only
  erw [map_smul,Q.left]
  rfl

def scalarIso {Z : Type} [TopologicalSpace Z] (y : C(Z,M)) (Q : Summand F)
    (a : Z → ℂ) (ha : Continuous a) (hn : ∀ z, a z ≠ 0) :
    Perturb.Iso F F y where
  e z := LinearEquiv.smulOfNeZero ℂ (F.Fiber _) (a z) (hn z)
  cont := scaleAlong y Q a ha
  back := scaleAlong y Q (fun z => (a z)⁻¹) (ha.inv₀ hn)

lemma positivePath (Q : Summand F) (u v : Seam C E F)
    (a : S C → ℝ) (ha : Continuous a) (hp : ∀ z, 0 < a z)
    (hv : ∀ p z, v.e p z = (a p : ℂ) • u.e p z) :
    ∃ H, Ends C H u v := by
  let y : C(S C × unitInterval,S C) := ContinuousMap.fst
  let b := fun z : S C × unitInterval => (1 - (z.2 : ℝ)) + (z.2 : ℝ) * a z.1
  have cb : Continuous b := by unfold b; fun_prop
  have hb (z) : 0 < b z := by
    unfold b
    by_cases h : (z.2 : ℝ) = 0
    · simp [h]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr z.2.property.2)
      (mul_pos (lt_of_le_of_ne z.2.property.1 (Ne.symm h)) (hp z.1))
  let i := scalarIso ((πs C).comp y) Q (fun z => (b z : ℂ))
    (Complex.continuous_ofReal.comp cb) (fun z => Complex.ofReal_ne_zero.mpr (hb z).ne')
  refine ⟨Transfer.comp (Transfer.pull u y) i,?_,?_⟩
  · intro p
    ext z
    change (↑((1 - (0:ℝ)) + 0 * a p) : ℂ) • u.e p z = u.e p z
    simp
  · intro p
    ext z
    change (↑((1 - (1:ℝ)) + 1 * a p) : ℂ) • u.e p z = v.e p z
    simpa only [sub_self,one_mul,zero_add] using (hv p z).symm

open TensorCalculus (coframe coframe_span coframe_smooth)

/-- A finite family of smooth one-forms separating tangent vectors. -/
lemma separating (hM : Closed M) :
    ∃ (J : Type) (_ : Fintype J) (L : J → ∀ x : M, Cotangent M x),
      (∀ j, CovectorFieldOn M Set.univ (L j)) ∧
      ∀ x (v : Tangent M x), v ≠ 0 → ∃ j, L j x v ≠ 0 := by
  classical
  let _ := hM.1
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (chartDomain (M := M)) (fun a => isOpen_extChartAt_source a)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun a => {x | 0 < ρ a x}) (fun a => isOpen_lt continuous_const (ρ a).contMDiff.continuous)
    (fun x hx => Set.mem_iUnion.mpr (ρ.exists_pos_of_mem hx))
  refine ⟨↥s × Fin M.dim,inferInstance,fun j x => ρ j.1.val x • coframe j.1.val j.2 x,?_,?_⟩
  · rintro ⟨⟨a,ha⟩,i⟩ U ho _ X hX x hx
    change ContMDiffWithinAt M.model 𝓘(ℝ,ℝ) ∞
      (fun y => ρ a y * coframe a i y (X y)) U x
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : x ∈ tsupport (ρ a)
    · have hv := ho.inter (isOpen_extChartAt_source (I := M.model) a)
      have hc := coframe_smooth (x := a) i _ hv Set.inter_subset_right X
        (ContMDiffOn.mono hX Set.inter_subset_left)
      exact (ρ a).contMDiff.contMDiffAt.mul (hc.contMDiffAt (hv.mem_nhds ⟨hx,hρ a h⟩))
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
      rw [show ρ a y = 0 from hy,zero_mul]
  · intro x v hn
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    have hd : x ∈ chartDomain a := hρ a (subset_tsupport _ (ne_of_gt hx))
    by_contra! he
    apply hn
    have hz (i) : coframe a i x v = 0 := by
      have eq : ρ a x * coframe a i x v = 0 := he (⟨a,ha⟩,i)
      exact (mul_eq_zero.mp eq).resolve_left (ne_of_gt hx)
    simpa only [hz,zero_smul,Finset.sum_const_zero] using (coframe_span hd v).symm

lemma metric_exists (hM : Closed M) : Nonempty (RiemannianMetric M) := by
  obtain ⟨J,inst,L,hL,sep⟩ := separating hM
  let G := fun x : M => ∑ j, (L j x).smulRight (L j x)
  have eval (x : M) (v w : Tangent M x) :
      G x v w = ∑ j, L j x v * L j x w := by
    simp only [G,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul]
  refine ⟨⟨G,?_,?_,?_⟩⟩
  · intro x v w
    rw [eval,eval]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro x v hn
    obtain ⟨j,hj⟩ := sep x v hn
    rw [eval]
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j,Finset.mem_univ _,mul_self_pos.mpr hj⟩
  · intro U ho X Y hX hY x hx
    simp_rw [eval]
    apply ContMDiffAt.contMDiffWithinAt
    apply ContMDiffAt.sum
    intro j _
    exact ((hL j U ho (Set.subset_univ _) X hX).contMDiffAt (ho.mem_nhds hx)).mul
      ((hL j U ho (Set.subset_univ _) Y hY).contMDiffAt (ho.mem_nhds hx))

theorem prove_comparison : comparison := by
  intro M hM
  obtain ⟨g⟩ := metric_exists hM
  refine ⟨g,?_⟩
  intro C D T m σ t ht
  obtain ⟨E,F,l,r,u,ht,hu⟩ := ht
  obtain ⟨Q⟩ := Support.SymbolTriples.bundles hM F
  let a := factor C g m
  have ca : Continuous a := factor_cont C hM g _
  have pa : ∀ p, 0 < a p := factor_pos C g _
  let v := Transfer.comp u (scalarIso (πs C) Q (fun p => (a p : ℂ))
    (Complex.continuous_ofReal.comp ca) (fun p => Complex.ofReal_ne_zero.mpr (pa p).ne'))
  have hv (p z) : v.e p z = (a p : ℂ) • u.e p z := rfl
  obtain ⟨H,ends⟩ := positivePath Q u v a ca pa hv
  have hw := Support.SymbolTriples.realize C v
  refine ⟨_,Support.SymbolTriples.path C ht hw H ends,E,F,l,r,v,hw,?_⟩
  intro p z
  erw [hv,hu]
  change (a p : ℂ) • r.identify _ (σ _ (eta C p) z) =
    r.identify _ (σ _ (eta C p) ((a p : ℂ) • z))
  rw [map_smul,map_smul]

end IndexGeometry.GEO12.OrderSymbolClass
