import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Extrinsic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MapEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Embedding

noncomputable section
open scoped Manifold ContDiff Topology
open Filter IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MapEnergy
open IndexGeometry.GEO12.Transport.Native IndexGeometry.GEO12.TensorCalculus
namespace IndexGeometry.GEO12.Extrinsic
variable {M N : Manifold} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smoothD {f : M → E} {X : TangentField M} {x : M}
    (hf : ContMDiffAt M.model 𝓘(ℝ, E) ∞ f x)
    (hX : ContMDiffAt M.model (M.model.prod 𝓘(ℝ, Model M)) ∞
      (fun y => (⟨y, X y⟩ : TangentBundle M.model M)) x) :
    ContMDiffAt M.model 𝓘(ℝ, E) ∞ (fun y => mvfderiv M.model f y (X y)) x := by
  have ht := hf.contMDiffAt_tangentMap (X := (⟨x, X x⟩ : TangentBundle M.model M))
    (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := ∞)).contMDiffAt.comp x
    (ht.comp x hX)


theorem Dsum {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → M → E) {x : M}
    (hf : ∀ i, MDifferentiableAt M.model 𝓘(ℝ,E) (f i) x) (v : Tangent M x) :
    mvfderiv M.model (fun y => ∑ i ∈ s, f i y) x v = ∑ i ∈ s, mvfderiv M.model (f i) x v := by
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | insert i s hi ih =>
    have h : MDifferentiableAt M.model 𝓘(ℝ,E) (fun y => ∑ j ∈ s, f j y) x := by
      apply (MDifferentiableAt.sum (t := s) (f := f) fun j _ => hf j).congr_of_eventuallyEq
      exact Eventually.of_forall fun y => (Finset.sum_apply _ _ _).symm
    simp only [Finset.sum_insert hi, mvfderiv_fun_add (hf i) h, add_apply, ih]

def liftCoord (a y : N) : Model N →L[ℝ] Tangent N y :=
  (mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model a) y).inverse

theorem expand (a y : N) (z : Model N) :
    liftCoord a y z = ∑ i, z i • coordField a i y := by
  have he (i) : coordField a i y = liftCoord a y (Pi.basisFun ℝ (Fin N.dim) i) := by
    unfold coordField extend
    rw [coord_basis]
    rfl
  simp only [he, ← map_smul, ← map_sum]
  exact congrArg (liftCoord a y) ((Pi.basisFun ℝ (Fin N.dim)).sum_repr z).symm

theorem projD {c : M → Model N} {x : M}
    (hc : MDifferentiableAt M.model 𝓘(ℝ, Model N) c x) (i : Fin N.dim) (v : Tangent M x) :
    mvfderiv M.model (fun y => c y i) x v = mvfderiv M.model c x v i := by
  let p : Model N →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change mvfderiv M.model (p ∘ c) x v = _
  rw [mvfderiv_comp_apply x p.hasMFDerivAt.mdifferentiableAt hc]
  change mfderiv 𝓘(ℝ,Model N) 𝓘(ℝ,ℝ) p (c x) _ = _
  rw [p.hasMFDerivAt.mfderiv]
  rfl

theorem productD {x : M} {c : M → Model N} (A : Fin N.dim → M → E)
    (hc : MDifferentiableAt M.model 𝓘(ℝ, Model N) c x)
    (hA : ∀ i, MDifferentiableAt M.model 𝓘(ℝ,E) (A i) x) (v : Tangent M x) :
    mvfderiv M.model (fun y => ∑ i, c y i • A i y) x v =
      (∑ i, c x i • mvfderiv M.model (A i) x v) +
      ∑ i, mvfderiv M.model c x v i • A i x := by
  have hp (i : Fin N.dim) : MDifferentiableAt M.model 𝓘(ℝ, ℝ) (fun y => c y i) x :=
    (ContinuousLinearMap.proj i : Model N →L[ℝ] ℝ).hasMFDerivAt.mdifferentiableAt.comp x hc
  rw [Dsum Finset.univ (fun i y => c y i • A i y) (fun i => (hp i).smul (hA i)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mvfderiv_fun_smul (hp i) (hA i), add_apply,
    ContinuousLinearMap.smulRight_apply, projD hc]
  rfl


theorem Dcongr {x : M} {f k : M → E} (he : f =ᶠ[𝓝 x] k) (v : Tangent M x) :
    mvfderiv M.model f x v = mvfderiv M.model k x v := by
  unfold mvfderiv
  rw [he.mfderiv_eq]
  rfl

variable {e : N → Ambient n} {u : M → N}

theorem Dcoord (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    (a : N) (i : Fin N.dim) {y : N} (hy : y ∈ (extChartAt N.model a).source) :
    MDifferentiableAt N.model 𝓘(ℝ, Ambient n)
      (fun z => mvfderiv N.model e z (coordField a i z)) y :=
  (smoothD (he y) ((extend_smooth a (basis a i)).contMDiffAt
    ((isOpen_extChartAt_source a).mem_nhds hy))).mdifferentiableAt (by simp)

theorem liftedD (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    (hu : Smooth M N u) {x : M} {c : M → Model N}
    (hc : MDifferentiableAt M.model 𝓘(ℝ, Model N) c x) (v : Tangent M x) :
    mvfderiv M.model (fun y => mvfderiv N.model e (u y) (liftCoord (u x) (u y) (c y))) x v =
    mvfderiv N.model (fun z => mvfderiv N.model e z (liftCoord (u x) z (c x))) (u x)
      (differential u x v) +
    mvfderiv N.model e (u x) (liftCoord (u x) (u x) (mvfderiv M.model c x v)) := by
  let A := fun (i : Fin N.dim) (z : N) => mvfderiv N.model e z (coordField (u x) i z)
  have ha (i) : MDifferentiableAt N.model 𝓘(ℝ, Ambient n) (A i) (u x) :=
    Dcoord he (u x) i (mem_extChartAt_source _)
  have du := (hu x).mdifferentiableAt (by simp)
  have hk : MDifferentiableAt N.model 𝓘(ℝ, Model N) (fun _ => c x) (u x) :=
    mdifferentiableAt_const
  simp only [expand, map_sum, map_smul]
  erw [productD (fun i => A i ∘ u) hc (fun i => (ha i).comp x du),
    productD A hk ha]
  simp only [mvfderiv_const, ContinuousLinearMap.zero_apply, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero, Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  erw [mvfderiv_comp_apply x (ha i) du]
  rfl

theorem componentDiff (hu : Smooth M N u) (x : M) (w : Tangent M x) :
    MDifferentiableAt M.model 𝓘(ℝ, Model N)
      (fun y => components (u x) (u y) (differential u y (extend x w y))) x := by
  let f := extChartAt N.model (u x)
  have hf : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ f (u x) :=
    contMDiffAt_extChartAt' (by simp)
  have hh := smoothD (hf.comp x (hu x)) ((extend_smooth x w).contMDiffAt
    ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source _)))
  apply (hh.mdifferentiableAt (by simp)).congr_of_eventuallyEq
  filter_upwards [(hu x).continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := N.model) (u x)).mem_nhds (mem_extChartAt_source _))] with y hy
  have hfy : ContMDiffAt N.model 𝓘(ℝ, Model N) ∞ f (u y) :=
    contMDiffAt_extChartAt' (by simpa using hy)
  exact (mvfderiv_comp_apply y (hfy.mdifferentiableAt (by simp))
    ((hu y).mdifferentiableAt (by simp)) (extend x w y)).symm


theorem hessian_comp (g : RiemannianMetric M) (h : RiemannianMetric N)
    (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e) (hu : Smooth M N u)
    (x : M) (v w : Tangent M x) :
    hessian g (e ∘ u) x v w =
      mvfderiv N.model e (u x) (mapHessian g h u x v w) +
      hessian h e (u x) (differential u x v) (differential u x w) := by
  let c := fun y => components (u x) (u y) (differential u y (extend x w y))
  have hc : c x = components (u x) (u x) (differential u x w) := by
    simp only [c, extend_self]
  have eq : (fun y => mvfderiv M.model (e ∘ u) y (extend x w y)) =ᶠ[𝓝 x]
      (fun y => mvfderiv N.model e (u y) (liftCoord (u x) (u y) (c y))) := by
    filter_upwards [(hu x).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := N.model) (u x)).mem_nhds (mem_extChartAt_source _))] with y hy
    rw [mvfderiv_comp_apply y ((he _).mdifferentiableAt (by simp))
      ((hu y).mdifferentiableAt (by simp))]
    have ht : u y ∈ (extChartAt N.model (u x)).source := hy
    exact congrArg (mvfderiv N.model e (u y))
      ((isInvertible_mfderiv_extChartAt ht).inverse_apply_eq.mpr rfl).symm
  unfold hessian
  rw [Dcongr eq, liftedD he hu (c := c) (componentDiff hu x w), hc,
    mvfderiv_comp_apply x ((he _).mdifferentiableAt (by simp))
      ((hu x).mdifferentiableAt (by simp))]
  simp only [mapHessian, pullbackDerivative, map_sub, map_add]
  rw [extend_self]
  have alg (a b c d : Ambient n) : a + b - c = (b + d - c) + (a - d) := by abel
  exact alg _ _ _ (mvfderiv N.model e (u x) (leviCivita h
    (extend (u x) (differential u x w)) (u x) (differential u x v)))

theorem composition : Specs.IndexGeometry.GEO12.Extrinsic.composition := by
  intro M N g h n e u he hu x
  simp only [vectorLaplacian, contract, tension, hessian_comp g h he hu, map_sum,
    map_smul, smul_add, Finset.sum_add_distrib]


def lengthG (h : RiemannianMetric N) (y : N) (v : Tangent N y) :=
  Real.sqrt (h.g y v v)

theorem lengthG_smul (h : RiemannianMetric N) (y : N) (v : Tangent N y) (r : ℝ) :
    lengthG h y (r • v) = ‖r‖ * lengthG h y v := by
  simp only [lengthG, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [Real.sqrt_mul (mul_self_nonneg r), Real.sqrt_mul_self_eq_abs, Real.norm_eq_abs]

variable (a : N) {K : Set N}
def given (h : RiemannianMetric N) (p : N × Model N) :=
  lengthG h p.1 (liftCoord a p.1 p.2)
def induced (e : N → Ambient n) (p : N × Model N) :=
  ‖mvfderiv N.model e p.1 (liftCoord a p.1 p.2)‖

theorem continuousGiven (h : RiemannianMetric N)
    (hs : K ⊆ (extChartAt N.model a).source) :
    ContinuousOn (given a h) (K ×ˢ Metric.sphere (0 : Model N) 1) := by
  unfold given lengthG
  apply ContinuousOn.sqrt
  simp only [expand, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  have hg := (h.smooth _ (isOpen_extChartAt_source a) _ _
    (extend_smooth a (basis a j)) (extend_smooth a (basis a i))).continuousOn
  have hc (k : Fin N.dim) : Continuous (fun p : N × Model N => p.2 k) :=
    (continuous_apply k).comp continuous_snd
  exact (hc i).continuousOn.mul ((hc j).continuousOn.mul
    (hg.comp continuous_fst.continuousOn (fun p (hp : p ∈ K ×ˢ Metric.sphere (0 : Model N) 1) => hs hp.1)))

theorem continuousInduced (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    (hs : K ⊆ (extChartAt N.model a).source) :
    ContinuousOn (induced a e) (K ×ˢ Metric.sphere (0 : Model N) 1) := by
  unfold induced
  apply ContinuousOn.norm
  simp only [expand, map_sum, map_smul]
  apply continuousOn_finsetSum
  intro i _
  apply ((continuous_apply i).comp continuous_snd).continuousOn.smul
  intro p hp
  exact ((Dcoord he a i (hs hp.1)).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt

theorem lift_ne {p : N × Model N} (hs : K ⊆ (extChartAt N.model a).source)
    (hp : p ∈ K ×ˢ Metric.sphere (0 : Model N) 1) : liftCoord a p.1 p.2 ≠ 0 := by
  intro hz
  have hm := (isInvertible_mfderiv_extChartAt (hs hp.1)).inverse_apply_eq.mp hz
  have hn : ‖p.2‖ = 1 := by simpa using hp.2
  have hp0 : p.2 = (0 : Model N) := hm.trans (map_zero _)
  rw [hp0, norm_zero] at hn
  exact zero_ne_one hn


private theorem boundRatio {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {f g : X → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hp : ∀ x ∈ s, 0 < g x) :
    ∃ C : ℝ, ∀ x ∈ s, f x ≤ C * g x := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (hf.div hg (fun x hx => (hp x hx).ne'))
  exact ⟨C, fun x hx => (div_le_iff₀ (hp x hx)).mp ((le_abs_self _).trans (hC x hx))⟩

private theorem chartBound (h : RiemannianMetric N)
    (he : ContMDiff N.model 𝓘(ℝ, Ambient n) ∞ e)
    (hi : ∀ x, Function.Injective (mfderiv N.model 𝓘(ℝ, Ambient n) e x))
    (hk : IsCompact K) (hs : K ⊆ (extChartAt N.model a).source) :
    ∃ C : ℝ, ∀ y ∈ K, ∀ v : Tangent N y,
      ‖mvfderiv N.model e y v‖ ≤ C * lengthG h y v ∧
      lengthG h y v ≤ C * ‖mvfderiv N.model e y v‖ := by
  let S := K ×ˢ Metric.sphere (0 : Model N) 1
  have sc : IsCompact S := hk.prod (isCompact_sphere _ _)
  have gp (p : N × Model N) (hp : p ∈ S) : 0 < given a h p :=
    Real.sqrt_pos.2 (h.positive _ _ (lift_ne a hs hp))
  have ip (p : N × Model N) (hp : p ∈ S) : 0 < induced a e p := by
    apply norm_pos_iff.mpr
    intro hz
    apply lift_ne a hs hp
    apply hi p.1
    rw [map_zero]
    exact hz
  obtain ⟨C,hC⟩ := boundRatio sc (continuousInduced a he hs) (continuousGiven a h hs) gp
  obtain ⟨D,hD⟩ := boundRatio sc (continuousGiven a h hs) (continuousInduced a he hs) ip
  refine ⟨max C D, fun y hy v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, lengthG]
  let z := components a y v
  have hz : liftCoord a y z = v :=
    (isInvertible_mfderiv_extChartAt (hs hy)).inverse_apply_eq.mpr rfl
  have hn : z ≠ 0 := by
    intro h0
    exact hv (hz.symm.trans (by rw [h0, map_zero]))
  let r := ‖z‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn)
  let p : N × Model N := (y, r • z)
  have hp : p ∈ S := by
    refine ⟨hy, ?_⟩
    simp [p, norm_smul, r, hn]
  have h1 := (hC p hp).trans (mul_le_mul_of_nonneg_right (le_max_left C D) (gp p hp).le)
  have h2 := (hD p hp).trans (mul_le_mul_of_nonneg_right (le_max_right C D) (ip p hp).le)
  have hr' := norm_pos_iff.mpr hr.ne'
  simp only [induced, given, p, map_smul, hz, norm_smul, lengthG_smul] at h1 h2
  rw [mul_left_comm (max C D)] at h1 h2
  exact ⟨le_of_mul_le_mul_left h1 hr', le_of_mul_le_mul_left h2 hr'⟩


theorem comparison : Specs.IndexGeometry.GEO12.Extrinsic.comparison := by
  intro N inst h n e he hi
  choose U hK hU hs using fun a : N =>
    exists_compact_subset (isOpen_extChartAt_source (I := N.model) a)
      (mem_extChartAt_source a)
  choose C hC using fun a => chartBound a h he hi (hK a) (hs a)
  obtain ⟨t,ht⟩ := CompactSpace.elim_nhds_subcover U
    (fun a => mem_interior_iff_mem_nhds.mp (hU a))
  obtain ⟨D,hD⟩ := (t.finite_toSet.image C).bddAbove
  refine ⟨max 1 D, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x v => ?_⟩
  have hx : x ∈ ⋃ a ∈ t, U a := by rw [ht]; trivial
  obtain ⟨a, ha, hax⟩ := Set.mem_iUnion₂.mp hx
  have hb : C a ≤ max 1 D :=
    le_trans (hD (Set.mem_image_of_mem C ha)) (le_max_right _ _)
  obtain ⟨h1,h2⟩ := hC a x hax v
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

end IndexGeometry.GEO12.Extrinsic
