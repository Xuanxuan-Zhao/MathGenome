import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.MetricVolume
import Mathlib.Analysis.Matrix.Order
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Realization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScale
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatCoordinateConnection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatVolumeDrift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HeatSpectrum
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.CompactSpectral.CompactNormalClassification
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Compactness.Definitions

noncomputable section
namespace IndexGeometry.GEO12.Heat.Spectrum
open scoped InnerProductSpace
open ExpandedFA
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inverseBasis (R : H →L[ℂ] H) (hc : IsCompactOperator R)
    (hs : IsSelfAdjoint R) (hi : Function.Injective R) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (r : ι → ℝ),
      (∀ i, r i ≠ 0 ∧ R (b i) = (r i : ℂ) • b i) ∧
      ∀ ε : ℝ, 0 < ε → {i | ε ≤ |r i|}.Finite := by
  obtain ⟨ι, hι, v, r, ho, he, hspan, _, _, _, hf⟩ :=
    CompactSpectral.CompactNormalClassification.selfAdjoint_expansion ℂ H R hs
      ((Compactness.compact_iff_isCompactOperator _).mpr hc)
  have hk : R.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hd : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [hspan, hk, Submodule.bot_orthogonal_eq_top]
  refine ⟨ι, hι, HilbertBasis.mk ho hd, r, ?_, hf⟩
  rw [HilbertBasis.coe_mk]
  exact he

theorem inverseGraph {ι : Type} (b : HilbertBasis ι ℂ H) (R : H →L[ℂ] H)
    (hs : IsSelfAdjoint R) (r : ι → ℝ)
    (he : ∀ i, r i ≠ 0 ∧ R (b i) = (r i : ℂ) • b i) (a : ℝ) (x y : H) :
    R (y + (a : ℂ) • x) = x ↔
    ∀ i, pairing y (b i) = ((r i)⁻¹ - a : ℝ) * pairing x (b i) := by
  have eq (u : H) : u = x ↔ ∀ i, pairing u (b i) = pairing x (b i) := by
    refine ⟨fun h i => h ▸ rfl, fun h => b.repr.injective ?_⟩
    apply lp.ext
    funext i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact h i
  rw [eq]
  apply forall_congr'
  intro i
  have hn : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (he i).1
  have hR : ⟪b i, R (y + (a : ℂ) • x)⟫_ℂ = ⟪R (b i), y + (a : ℂ) • x⟫_ℂ :=
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs) _ _).symm
  unfold pairing
  rw [hR, (he i).2, inner_smul_left, Complex.conj_ofReal, inner_add_right,
    inner_smul_right, Complex.ofReal_sub, Complex.ofReal_inv, sub_mul, eq_sub_iff_add_eq]
  exact ⟨fun h => by rw [← h, inv_mul_cancel_left₀ hn, h], fun h => by rw [h, mul_inv_cancel_left₀ hn]⟩

variable {M : Manifold} {E : SmoothBundle M ℂ}
  {A : Data E} {μ : Volume A.g} {Q : Presentation A μ H} {P : Sobolev.Partition E Set.univ}

theorem diagonalizeInverse (a : ℝ) (R : H →L[ℂ] H) (hc : IsCompactOperator R)
    (hs : IsSelfAdjoint R) (hi : Function.Injective R)
    (hg : ∀ x y, Graph A μ Q P x y ↔ R (y + (a : ℂ) • x) = x)
    (hd : ∀ x, (Q.dist x).val ∈ Sobolev.H P 2 → ∃ y, Graph A μ Q P x y)
    (hl : ∀ x y, Graph A μ Q P x y → ‖x‖^2 ≤ (pairing (y + (a : ℂ) • x) x).re) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (e : ι → ℝ),
      Diagonalizes A μ Q P b e ∧ (∀ i, Graph A μ Q P (b i) ((e i : ℂ) • b i)) ∧
      (∀ i, 1 ≤ e i + a) ∧ ∀ t : ℝ, {i | e i ≤ t}.Finite := by
  obtain ⟨ι, hι, b, r, he, hf⟩ := inverseBasis R hc hs hi
  let e := fun i => (r i)⁻¹ - a
  have add (i) : (e i : ℂ) • b i + (a : ℂ) • b i = (((r i)⁻¹ : ℝ) : ℂ) • b i := by
    rw [← add_smul, ← Complex.ofReal_add, show e i + a = _ from sub_add_cancel _ _]
  have ge (i) : Graph A μ Q P (b i) ((e i : ℂ) • b i) := by
    rw [hg, add, map_smul, (he i).2, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (he i).1, Complex.ofReal_one, one_smul]
  have lower (i) : 1 ≤ (r i)⁻¹ := by
    have h := hl _ _ (ge i)
    rw [add, pairing, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one i] at h
    simpa using h
  refine ⟨ι, hι, b, e, ⟨⟨1-a, ?_⟩, fun x => ⟨hd x, fun ⟨_,h⟩ => h.1⟩,
    fun x y => (hg x y).trans (inverseGraph b R hs r he a x y)⟩, ge, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact sub_le_sub (lower i) le_rfl
  · intro i
    simpa [e] using lower i
  · intro t
    apply (hf (max 1 (t+a))⁻¹ (by positivity)).subset
    intro i hi'
    change (r i)⁻¹ - a ≤ t at hi'
    have hp : 0 < (r i)⁻¹ := lt_of_lt_of_le zero_lt_one (lower i)
    have h := one_div_le_one_div_of_le hp ((sub_le_iff_le_add.mp hi').trans (le_max_right 1 _))
    simp only [one_div, inv_inv] at h
    exact h.trans (le_abs_self _)

/-- A right inverse for the shift on a symmetric single-valued graph
determines its entire graph and is self-adjoint. -/
theorem fromRightInverse (G : H → H → Prop) (a : ℝ) (R : H →L[ℂ] H)
    (hr : ∀ z, G (R z) (z - (a : ℂ) • R z))
    (hs : ∀ x y u v, G x y → G u v → ⟪y,u⟫_ℂ = ⟪x,v⟫_ℂ)
    (hu : ∀ x y v, G x y → G x v → y = v) :
    IsSelfAdjoint R ∧ Function.Injective R ∧
    ∀ x y, G x y ↔ R (y + (a : ℂ) • x) = x := by
  have aux (x y z) (h : G x y) : ⟪y + (a : ℂ) • x, R z⟫_ℂ = ⟪x,z⟫_ℂ := by
    have ht := hs _ _ _ _ h (hr z)
    rw [inner_sub_right, inner_smul_right] at ht
    rw [inner_add_left, inner_smul_left, Complex.conj_ofReal, ht, sub_add_cancel]
  have sym (w z : H) : ⟪R w,z⟫_ℂ = ⟪w,R z⟫_ℂ := by
    simpa only [sub_add_cancel] using (aux _ _ z (hr w)).symm
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr sym, ?_, ?_⟩
  · intro u v h
    have h' := hr u
    rw [h] at h'
    exact sub_left_inj.mp (hu _ _ _ h' (hr v))
  intro x y
  constructor
  · intro h
    apply ext_inner_right ℂ
    intro z
    rw [sym, aux _ _ _ h]
  · intro h
    have h' := hr (y + (a : ℂ) • x)
    rwa [h, add_sub_cancel_right] at h'

omit [CompleteSpace H] in
open MeasureTheory in
/-- A finite-rank point evaluation estimate suffices for summability.
The representing vectors may be chosen independently at each point. -/
theorem summableByEvaluation {X ι : Type} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (b : HilbertBasis ι ℂ H)
    (e : ι → ℝ) (a : ℝ) (m d : ℕ) (C : ℝ) (f : ι → X → ℝ)
    (hf : ∀ i, Integrable (f i) ν) (hn : ∀ i, ∫ x, f i x ∂ν = 1)
    (hev : ∀ x, ∃ v : Fin d → H, (∀ j, ‖v j‖ ≤ C) ∧
      ∀ i, ((e i + a) ^ m)⁻¹ ^ 2 * f i x ≤ ∑ j, ‖⟪b i, v j⟫_ℂ‖ ^ 2) :
    Summable (fun i => ((e i + a) ^ (2*m))⁻¹) := by
  let w := fun i => ((e i + a) ^ m)⁻¹ ^ 2
  suffices Summable w by
    simpa only [w, inv_pow, ← pow_mul, mul_comm m 2] using this
  apply summable_of_sum_le (c := ∫ _ : X, (∑ _ : Fin d, C^2) ∂ν)
    (fun i => sq_nonneg _)
  intro s
  have h (i) (_ : i ∈ s) : Integrable (fun x => w i * f i x) ν :=
    (hf i).const_mul _
  calc
    ∑ i ∈ s, w i = ∫ x, ∑ i ∈ s, w i * f i x ∂ν := by
      rw [integral_finsetSum s h]
      simp_rw [integral_const_mul, hn, mul_one]
    _ ≤ _ := by
      apply integral_mono (integrable_finsetSum _ h) (integrable_const _)
      intro x
      obtain ⟨v, hv, he⟩ := hev x
      refine (Finset.sum_le_sum (fun i (_ : i ∈ s) => he i)).trans ?_
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ =>
        (b.orthonormal.sum_inner_products_le (v j)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hv j) _)

open Set
open scoped Topology
variable (A)

private def quad (B : ∀ x, E.fiber x →ₗ[ℂ] E.fiber x) (p : M)
    (q : M × (Fin E.rank → ℂ)) : ℝ :=
  let v := B q.1 ((E.coord p q.1).symm q.2)
  (A.h.h q.1 v v).re

private theorem quad_cont (B : ∀ x, E.fiber x →ₗ[ℂ] E.fiber x) (p : M)
    (hb : ∀ s, E.SectionOn (E.patch p) s →
      E.SectionOn (E.patch p) (fun x => B x (s x))) :
    ContinuousOn (quad A B p) (E.patch p ×ˢ univ) := by
  let u := fun (i : Fin E.rank) (x : M) => B x ((E.coord p x).symm (Pi.single i 1))
  have hu (i) : E.SectionOn (E.patch p) (u i) :=
    hb (fun x => (E.coord p x).symm (Pi.single i 1)) fun a j => by
      rw [inter_comm]
      exact E.transition a p _ j
  have hc (i j) : ContinuousOn (fun x => A.h.h x (u j x) (u i x)) (E.patch p) :=
    (A.h.smooth _ (E.opened p) _ _ (hu j) (hu i)).continuousOn
  have expand (x : M) (z : Fin E.rank → ℂ) (v : E.fiber x) :
      A.h.h x (B x ((E.coord p x).symm z)) v = ∑ i, z i * A.h.h x (u i x) v := by
    let l : E.fiber x →ₗ[ℂ] ℂ :=
      { toFun := fun w => A.h.h x w v
        map_add' := fun _ _ => A.h.add x _ _ _
        map_smul' := fun _ _ => A.h.linear x _ _ _ }
    have hz : z = ∑ i, z i • (Pi.single i (1 : ℂ) : Fin E.rank → ℂ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    change l (B x ((E.coord p x).symm z)) = _
    conv => lhs; rw [hz]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  let f := fun q : M × (Fin E.rank → ℂ) =>
    (∑ i, q.2 i * star (∑ j, q.2 j * A.h.h q.1 (u j q.1) (u i q.1))).re
  have eq : quad A B p = f := by
    funext q
    unfold quad f
    dsimp only
    rw [expand]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [A.h.hermitian q.1 _ (u i q.1), expand]
  rw [eq]
  apply Complex.continuous_re.comp_continuousOn
  apply continuousOn_finsetSum
  intro i _
  apply ((continuous_apply i).comp continuous_snd).continuousOn.mul
  apply ContinuousOn.star
  apply continuousOn_finsetSum
  intro j _
  exact ((continuous_apply j).comp continuous_snd).continuousOn.mul ((hc i j).comp continuousOn_fst fun _ h => h.1)


private lemma scale_sq (x : M) (v : E.fiber x) (t : ℝ) :
    (A.h.h x ((t : ℂ) • v) ((t : ℂ) • v)).re = t^2 * (A.h.h x v v).re := by
  rw [A.h.linear, A.h.hermitian x _ v, A.h.linear]
  simp [pow_two, mul_assoc]

private theorem patchBound (p : M) (K : Set M) (hk : IsCompact K) (hp : K ⊆ E.patch p) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ v, (A.h.h x (A.V x v) (A.V x v)).re ≤ C * (A.h.h x v v).re := by
  let I := fun x : M => LinearMap.id (R := ℂ) (M := E.fiber x)
  let S := Metric.sphere (0 : Fin E.rank → ℂ) 1
  have sub : K ×ˢ S ⊆ E.patch p ×ˢ univ := Set.prod_mono hp (subset_univ _)
  have hpos (q) (hq : q ∈ K ×ˢ S) : 0 < quad A I p q := by
    apply A.h.positive
    change (E.coord p q.1).symm q.2 ≠ 0
    rw [map_ne_zero_iff _ (E.coord p q.1).symm.injective]
    intro h
    have ht := hq.2
    simp [S, h] at ht
  have hc := ((quad_cont A A.V p (A.smooth _ (E.opened p))).mono sub).div
    ((quad_cont A I p (fun _ h => h)).mono sub) (fun q h => (hpos q h).ne')
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_sphere _ _)).bddAbove_image hc
  refine ⟨C, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · have h0 : A.h.h x 0 0 = 0 := by simpa using A.h.linear x 0 0 0
    simp [hv,h0]
  let z := E.coord p x v
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr ((map_ne_zero_iff _ (E.coord p x).injective).mpr hv)
  let t := ‖z‖⁻¹
  have ht : 0 < t := inv_pos.mpr hz
  let q := (x, (t : ℂ) • z)
  have hq : q ∈ K ×ˢ S := by
    refine ⟨hx, ?_⟩
    simp [S, q, norm_smul, t, inv_mul_cancel₀ hz.ne']
  have hl := (div_le_iff₀ (hpos q hq)).mp
    (show quad A A.V p q / quad A I p q ≤ C from hC (mem_image_of_mem _ hq))
  simp only [quad,q,z,I,map_smul,LinearEquiv.symm_apply_apply,LinearMap.id_apply,
    scale_sq] at hl
  rw [mul_left_comm C] at hl
  exact le_of_mul_le_mul_left hl (sq_pos_of_pos ht)

theorem exists_shift : ∃ a, Shift A a := by
  let _ : CompactSpace M := A.closed.1
  choose K hk hi hp using fun p => exists_compact_subset (E.opened p) (E.covers p)
  choose C hC using fun p => patchBound A p (K p) (hk p) (hp p)
  obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover K (fun p => mem_interior_iff_mem_nhds.mp (hi p))
  obtain ⟨D,hD⟩ := (s.finite_toSet.image C).bddAbove
  let c := max D 0
  have hc : 0 ≤ c := le_max_right _ _
  refine ⟨1 + Real.sqrt c + 1, Real.sqrt c, Real.sqrt_nonneg _, lt_add_one _, ?_⟩
  intro x v
  have hx : x ∈ ⋃ p ∈ s, K p := by rw [hs]; trivial
  obtain ⟨p, hx⟩ := mem_iUnion.mp hx
  obtain ⟨hm,hx⟩ := mem_iUnion.mp hx
  have hn : 0 ≤ (A.h.h x v v).re := by
    by_cases h : v = 0
    · have h0 : A.h.h x 0 0 = 0 := by simpa using A.h.linear x 0 0 0
      simp [h,h0]
    exact (A.h.positive x v h).le
  rw [← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt ((hC p x hx v).trans
    (mul_le_mul_of_nonneg_right ((hD (mem_image_of_mem C hm)).trans (le_max_left _ _)) hn))

open MeasureTheory
local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M

/-- Apply the evaluation criterion directly to a smooth orthonormal family.
The functionals model components of evaluation of the inverse power in
orthonormal frames. No regularity in the frame choices is required. -/
theorem summableOfFunctionals {ι : Type} [IsFiniteMeasure μ.ν.μ]
    (b : HilbertBasis ι ℂ H) (e : ι → ℝ) (φ : ι → E.sections)
    (hr : ∀ i, Represents A μ (φ i).val (Q.dist (b i)).val)
    (a : ℝ) (m : ℕ) (C : ℝ)
    (hev : ∀ x, ∃ T : Fin E.rank → H →L[ℂ] ℂ, (∀ j, ‖T j‖ ≤ C) ∧
      ∀ i, ((e i + a)^m)⁻¹ ^ 2 * (A.h.h x ((φ i).val x) ((φ i).val x)).re ≤
        ∑ j, ‖T j (b i)‖ ^ 2) :
    Summable (fun i => ((e i + a) ^ (2*m))⁻¹) := by
  let g := fun i x => A.h.h x ((φ i).val x) ((φ i).val x)
  have hg (i) : ∫ x, g i x ∂μ.ν.μ = 1 := by
    have h := Q.inner _ _ _ _ (hr i) (hr i)
    simpa [g, Sobolev.l2Pair, pairing, inner_self_eq_norm_sq_to_K,
      b.orthonormal.norm_eq_one] using h.symm
  have hi (i) : Integrable (g i) μ.ν.μ := by
    by_contra h
    exact one_ne_zero ((hg i).symm.trans (integral_undef h))
  apply summableByEvaluation μ.ν.μ b e a m E.rank C (fun i x => (g i x).re)
  · exact fun i => (hi i).re
  · intro i
    simpa [hg i] using integral_re (hi i)
  intro x
  obtain ⟨T,ht,he⟩ := hev x
  refine ⟨fun j => (InnerProductSpace.toDual ℂ H).symm (T j), ?_, ?_⟩
  · intro j
    simpa using ht j
  intro i
  refine (he i).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_inner_symm, InnerProductSpace.toDual_symm_apply]


open Sobolev.Scale
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

set_option maxHeartbeats 1000000

theorem finiteDensity (hM : Closed M) {d : PositiveDensity M}
    (ν : Sobolev.DensityMeasure d) : IsFiniteMeasure ν.μ := by
  let _ : CompactSpace M := hM.1
  suffices IsLocallyFiniteMeasure ν.μ by infer_instance
  constructor
  intro a
  let c := openChart hM a
  obtain ⟨K,hK,ha,hsub⟩ := exists_compact_subset c.open_source
    (show a ∈ c.source from mem_extChartAt_source a)
  refine ⟨K,mem_interior_iff_mem_nhds.mp ha,?_⟩
  have hi := hK.image_of_continuousOn (c.continuousOn.mono hsub)
  have ht : c '' K ⊆ c.target := image_subset_iff.mpr (hsub.trans c.mapsTo)
  have hm := c.continuousOn.aemeasurable (μ := ν.μ) c.open_source.measurableSet
  have hle : ν.μ K ≤ Measure.map c (ν.μ.restrict c.source) (c '' K) := by
    rw [Measure.map_apply_of_aemeasurable hm hi.measurableSet,
      Measure.restrict_apply' c.open_source.measurableSet]
    exact measure_mono (subset_inter (subset_preimage_image _ _) hsub)
  apply lt_of_le_of_lt hle
  let r := fun y => Sobolev.rho d a (c.symm y)
  have he : Measure.map c (ν.μ.restrict c.source) =
      (volume.restrict c.target).withDensity (fun y => ENNReal.ofReal (r y)) := ν.formula a
  rw [he, withDensity_apply _ hi.measurableSet, Measure.restrict_restrict hi.measurableSet,
    inter_eq_left.mpr ht]
  have hc : ContinuousOn r (c '' K) :=
    ((rho_smooth d a).continuousOn.comp c.continuousOn_symm c.mapsTo_symm).mono ht
  have hr : Integrable r (volume.restrict (c '' K)) := hc.integrableOn_compact hi
  exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
    hr.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hi.measurableSet] with y hy
      exact (rho_pos d a (c.map_target (ht hy))).le)).mpr hr)

variable {A}

theorem smoothRep {w : Distn E μ.d} (f : E.sections) (hf : Regular μ.ν f.val w) :
    Represents A μ f.val w := by
  let _ : CompactSpace M := A.closed.1
  let _ := finiteDensity A.closed μ.ν
  refine ⟨fun a i => (f.property a i).continuousOn.aestronglyMeasurable
    ((isOpen_univ.inter (E.opened a)).measurableSet), ?_, hf⟩
  rw [Measure.restrict_univ]
  have hc := continuousOn_univ.mp
    (A.h.smooth _ isOpen_univ _ _ f.property f.property).continuousOn
  exact (Complex.continuous_re.comp hc).sqrt.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- An identification at order zero is enough to build the smooth
coordinates with the correct geometric inner product. -/
structure ChartZero (Q : Presentation A μ H) (P : Sobolev.Partition E univ) where
  Y : Sobolev.Scale.Model μ.d P 0
  e : Y.V ≃L[ℂ] H
  dist : ∀ x, (Y.e.symm (e.symm x)).val = (Q.dist x).val

namespace ChartZero
variable (Z : ChartZero Q P)
include Z

theorem coordinates :
    ∃ j : E.sections →ₗ[ℂ] H, Realization.L2Coordinates μ.ν A.h Z.Y Z.e j ∧
      ∀ f, Represents A μ f.val (Q.dist (j f)).val := by
  obtain ⟨e₀,j₀,h₀,_⟩ := Realization.coordinates A.closed μ.ν A.h Z.Y
  let k := e₀.symm.toLinearEquiv.toLinearMap.comp j₀
  let j := Z.e.toLinearEquiv.toLinearMap.comp k
  have he : Z.e.symm.toLinearEquiv.toLinearMap.comp j = k := by
    ext f
    exact Z.e.symm_apply_apply _
  have hr (f) : Represents A μ f.val (Q.dist (j f)).val := by
    apply smoothRep
    rw [← Z.dist]
    apply (h₀.2.2 f _).mpr
    exact (Z.e.symm_apply_apply _).symm
  exact ⟨j, ⟨by rw [he]; exact h₀, fun f v => Q.inner _ _ _ _ (hr f) (hr v)⟩,hr⟩

theorem act_add (x y : H) (a : ℂ) (f : Sobolev.DualField E) :
    (Q.dist (x + a • y)).val.act f = (Q.dist x).val.act f + a * (Q.dist y).val.act f := by
  rw [← Z.dist, ← Z.dist x, ← Z.dist y, map_add, map_smul, Z.Y.action]

theorem smul_mem {s : ℝ} {x : H} (hx : (Q.dist x).val ∈ Sobolev.H P s) (a : ℂ) :
    (Q.dist (a • x)).val ∈ Sobolev.H P s := by
  obtain ⟨X⟩ := model_exists (d := μ.d) A.closed P s
  let u : Space μ.d P s := ⟨_,hx⟩
  have hu : (Q.dist (a • x)).val = (X.e.symm (a • X.e u)).val := by
    apply action_ext
    intro f
    rw [← Z.dist, map_smul, Z.Y.smul_act, X.smul_act, Equiv.symm_apply_apply, Z.dist]
  rw [hu]
  exact Subtype.property _
end ChartZero

structure GeometricAction (A : Data E) (μ : Volume A.g) where
  D : Psi.Action E E
  value : ∀ f, (D f).val = L A f.val
  elliptic : Psi.Elliptic 2 D
  symmetric : ∀ f g, Sobolev.l2Pair μ.ν A.h univ (D f).val g.val =
    Sobolev.l2Pair μ.ν A.h univ f.val (D g).val
  lower : ∀ a, Shift A a → ∀ f : E.sections,
    (Sobolev.l2Pair μ.ν A.h univ f.val f.val).re ≤
      (Sobolev.l2Pair μ.ν A.h univ (D f).val f.val +
        (a : ℂ) * Sobolev.l2Pair μ.ν A.h univ f.val f.val).re

structure Resolution (Q : Presentation A μ H) (P : Sobolev.Partition E univ) where
  Z : ChartZero Q P
  B : GeometricAction A μ
  realization : ∃ T : Unbounded.Operator ℂ H H,
    FourVolumeAnalysis.AN09.SymmetricSpec.selfAdjoint T ∧
      ∀ x y, Graph A μ Q P x y ↔ (x,y) ∈ T.graph
  j : E.sections →ₗ[ℂ] H
  regular : ∀ (f : E.sections) x, Regular μ.ν f.val (Q.dist x).val ↔ j f = x
  inj : Function.Injective j
  smooth : ∀ f, Graph A μ Q P (j f) (j (B.D f))
  domain : ∀ x, (Q.dist x).val ∈ Sobolev.H P 2 → ∃ y, Graph A μ Q P x y
  unique : ∀ x y z, Graph A μ Q P x y → Graph A μ Q P x z → y = z
  gain : ∀ s : ℝ, ∀ x y, Graph A μ Q P x y → (Q.dist y).val ∈ Sobolev.H P s →
    (Q.dist x).val ∈ Sobolev.H P (s+2)
  lower : ∀ a, Shift A a → ∀ x y, Graph A μ Q P x y →
    ‖x‖^2 ≤ (pairing (y + (a : ℂ) • x) x).re
  inverse : ∀ a, Shift A a → ∃ R : H →L[ℂ] H, IsCompactOperator R ∧ IsSelfAdjoint R ∧
    Function.Injective R ∧ ∀ x y, Graph A μ Q P x y ↔ R (y + (a : ℂ) • x) = x

private theorem graphOfExtension {s : ℝ} (hs : s = 2 - (2 : ℝ))
    (B : GeometricAction A μ) (X : Sobolev.Scale.Model μ.d P 2)
    (Y : Sobolev.Scale.Model μ.d P s) (F : X.V →L[ℂ] Y.V)
    (h : Psi.ExtendsAction μ.ν X Y B.D F) (x : X.V) :
    Psi.DistributionGraph μ.ν P P 2 B.D (X.e.symm x).val (Y.e.symm (F x)).val := by
  subst s
  exact ⟨2,X,Y,F,x,h,rfl,rfl⟩

private theorem weakGraph (B : GeometricAction A μ)
    {j : E.sections →ₗ[ℂ] H} (hr : ∀ f, Represents A μ f.val (Q.dist (j f)).val)
    (x y : H) :
    Graph A μ Q P x y ↔ (Q.dist x).val ∈ Sobolev.H P 2 ∧
      ∀ f, ⟪y,j f⟫_ℂ = ⟪x,j (B.D f)⟫_ℂ := by
  apply and_congr_right
  intro _
  have aux (u v) (hu : Represents A μ u (Q.dist x).val)
      (hv : Represents A μ v (Q.dist y).val) (f : E.sections) :
      Sobolev.l2Pair μ.ν A.h univ v f.val = Sobolev.l2Pair μ.ν A.h univ u (L A f.val) ↔
        ⟪y,j f⟫_ℂ = ⟪x,j (B.D f)⟫_ℂ := by
    rw [← B.value, ← Q.inner _ _ _ _ hv (hr f), ← Q.inner _ _ _ _ hu (hr (B.D f))]
    unfold pairing
    rw [← inner_conj_symm y (j f), ← inner_conj_symm x (j (B.D f))]
    exact (starRingEnd ℂ).injective.eq_iff.symm
  constructor
  · intro h f
    obtain ⟨u,hu⟩ := (Q.dist x).property.2
    obtain ⟨v,hv⟩ := (Q.dist y).property.2
    exact (aux u v hu hv f).mp (h u v hu hv f)
  · intro h u v hu hv f
    exact (aux u v hu hv f).mpr (h f)

theorem resolve (Z : ChartZero Q P) (B : GeometricAction A μ) :
    Nonempty (Resolution Q P) := by
  obtain ⟨j,hj,hr⟩ := Z.coordinates
  obtain ⟨X⟩ := model_exists (d := μ.d) A.closed P 2
  obtain ⟨I,F,T,hin,_,hI,hF,_,hg,hw,hcl,hsa,_,_,hshift⟩ :=
    Realization.realization A.closed (by norm_num : (0:ℝ) < 2) B.elliptic
      μ.ν A.h B.symmetric X Z.Y Z.e j hj
  have hi (x) : (Q.dist (I x)).val = (X.e.symm x).val := (Z.dist _).symm.trans (hI x)
  have dom (u : H) (hu : (Q.dist u).val ∈ Sobolev.H P 2) : ∃ x, I x = u := by
    refine ⟨X.e ⟨_,hu⟩,Q.dist.injective (Subtype.ext ?_)⟩
    rw [hi, Equiv.symm_apply_apply]
  have eq (u v : H) : Graph A μ Q P u v ↔ (u,v) ∈ T.graph := by
    rw [weakGraph B hr]
    refine ⟨fun h => (hw _ _).mpr h.2, fun h => ⟨?_,(hw _ _).mp h⟩⟩
    obtain ⟨x,rfl,rfl⟩ := (hg _ _).mp h
    rw [hi]
    exact Subtype.property _
  have core (u v : H) : Graph A μ Q P u v ↔
      (u,v) ∈ closure (range fun f => (j f,j (B.D f))) := by rw [eq,hcl]; rfl
  have unique (x y z : H) (hy : Graph A μ Q P x y) (hz : Graph A μ Q P x z) : y = z := by
    obtain ⟨u,rfl,rfl⟩ := (hg _ _).mp ((eq _ _).mp hy)
    obtain ⟨v,hv,rfl⟩ := (hg _ _).mp ((eq _ _).mp hz)
    rw [hin hv]
  have sym (x y u v : H) (hx : Graph A μ Q P x y) (hu : Graph A μ Q P u v) :
      ⟪y,u⟫_ℂ = ⟪x,v⟫_ℂ := by
    let S := {p : H × H | ⟪y,p.1⟫_ℂ = ⟪x,p.2⟫_ℂ}
    have hc : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
    apply closure_minimal _ hc ((core _ _).mp hu)
    rintro _ ⟨f,rfl⟩
    exact ((weakGraph B hr _ _).mp hx).2 f
  have lower (a) (ha : Shift A a) (x y : H) (h : Graph A μ Q P x y) :
      ‖x‖^2 ≤ (pairing (y + (a : ℂ) • x) x).re := by
    let S := {p : H × H | ‖p.1‖^2 ≤ (⟪p.1,p.2 + (a : ℂ) • p.1⟫_ℂ).re}
    have hc : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
    apply closure_minimal _ hc ((core _ _).mp h)
    rintro _ ⟨f,rfl⟩
    change ‖j f‖^2 ≤ (⟪j f, j (B.D f) + (a : ℂ) • j f⟫_ℂ).re
    have h0 := B.lower a ha f
    rw [← hj.2, ← hj.2] at h0
    rw [inner_add_right,inner_smul_right]
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using h0
  have gr (x) : Graph A μ Q P (I x) (F x) :=
    (eq _ _).mpr ((hg _ _).mpr ⟨x,rfl,rfl⟩)
  refine ⟨⟨Z,B,⟨T,hsa,eq⟩,j,?_,?_,fun f => (core _ _).mpr (subset_closure ⟨f,rfl⟩),
    ?_, unique, ?_, lower, ?_⟩⟩
  · intro f x
    rw [← Z.dist, hj.1.2.2]
    exact Z.e.symm.injective.eq_iff
  · intro f g h
    exact hj.1.1 (congrArg Z.e.symm h)
  · intro x hx
    obtain ⟨u,rfl⟩ := dom x hx
    exact ⟨_,gr u⟩
  · intro s x y hxy hy
    obtain ⟨u,rfl,rfl⟩ := (hg _ _).mp ((eq _ _).mp hxy)
    obtain ⟨_,_,hest⟩ := (C01_04.elliptic A.closed B.elliptic μ.ν A.h A.h P P).2.1 s
    have hd := graphOfExtension (sub_self (2 : ℝ)).symm B X Z.Y _ hF u
    change Psi.DistributionGraph _ _ _ _ _ _ (Z.Y.e.symm (Z.e.symm (F u))).val at hd
    rw [Z.dist] at hd
    rw [hi]
    exact (hest _ _ hd hy).1
  · intro a ha
    obtain ⟨G,hc,hG,_⟩ := hshift a (fun x hx =>
      lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
        (fun h => hx (hin (h.trans (map_zero I).symm))))) (lower a ha _ _ (gr x)))
    refine ⟨I.comp G,hc,fromRightInverse _ _ _ ?_ sym unique⟩
    intro z
    change Graph _ _ _ _ (I (G z)) (z - (a : ℂ) • I (G z))
    rw [← eq_sub_iff_add_eq.mpr (hG z)]
    exact gr _

namespace Resolution
variable (W : Resolution Q P)
include W

lemma smoothEigen {x : H} {t : ℂ} (hx : Graph A μ Q P x (t • x)) :
    ∃ f : E.sections, Represents A μ f.val (Q.dist x).val ∧ L A f.val = t • f.val := by
  have all (k : ℕ) : (Q.dist x).val ∈ Sobolev.H P k := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, ← W.Z.dist]
      exact Subtype.property _
    | succ k ih =>
      apply (inclusion P (show ((k+1 : ℕ) : ℝ) ≤ (k:ℝ) + 2 by push_cast; linarith)).1
      exact W.gain _ _ _ hx (W.Z.smul_mem ih _)
  obtain ⟨f,hf⟩ := ((regularity M A.closed ℂ E μ.d μ.ν P).2.1 _).mp all
  let u : E.sections := ⟨f.val,f.property⟩
  have hu : W.j u = x := (W.regular u _).mp hf
  refine ⟨u,smoothRep u hf,?_⟩
  have he : W.B.D u = t • u := by
    apply W.inj
    rw [map_smul]
    apply W.unique _ _ _ (W.smooth u)
    rwa [hu]
  rw [← W.B.value,he]
  rfl

theorem smoothBasis :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (e : ι → ℝ)
      (φ : ι → E.sections), Diagonalizes A μ Q P b e ∧
      (∀ j, Represents A μ (φ j).val (Q.dist (b j)).val ∧
        L A (φ j).val = (e j : ℂ) • (φ j).val) ∧
      (∀ R : ℝ, {j | e j ≤ R}.Finite) ∧
      ∀ a, Shift A a → ∀ i, 1 ≤ e i + a := by
  obtain ⟨a,ha⟩ := exists_shift A
  obtain ⟨R,hc,hs,hi,hg⟩ := W.inverse a ha
  obtain ⟨ι,hι,b,e,hd,he,_,hf⟩ :=
    diagonalizeInverse a R hc hs hi hg W.domain (W.lower a ha)
  choose φ hφ using fun i => W.smoothEigen (he i)
  refine ⟨ι,hι,b,e,φ,hd,hφ,hf,?_⟩
  intro t ht i
  have h := W.lower t ht _ _ (he i)
  rw [← add_smul, ← Complex.ofReal_add, pairing, inner_smul_right,
    inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] at h
  simpa using h

lemma inversePowerMem {a : ℝ} {R : H →L[ℂ] H}
    (hg : ∀ x y, Graph A μ Q P x y ↔ R (y + (a : ℂ) • x) = x)
    (m : ℕ) (x : H) :
    (Q.dist ((R ^ m) x)).val ∈ Sobolev.H P (2 * (m:ℝ)) := by
  induction m generalizing x with
  | zero =>
    rw [Nat.cast_zero,mul_zero,← W.Z.dist]
    exact Subtype.property _
  | succ m ih =>
    let y := (R ^ m) x
    have hy := ih x
    have hu : (Q.dist (R y)).val ∈ Sobolev.H P (2 * (m:ℝ)) := by
      change (Q.dist ((R * R^m) x)).val ∈ _
      rw [← pow_succ', pow_succ]
      exact ih (R x)
    have he : Graph A μ Q P (R y) (y + (-(a:ℂ)) • R y) := by
      rw [hg,neg_smul,← sub_eq_add_neg,sub_add_cancel]
    obtain ⟨X⟩ := model_exists (d := μ.d) A.closed P (2 * (m:ℝ))
    let u := X.e ⟨_,hu⟩
    let v := X.e ⟨_,hy⟩
    have eq : (Q.dist (y + (-(a:ℂ)) • R y)).val =
        (X.e.symm (v + (-(a:ℂ)) • u)).val := by
      apply action_ext
      intro f
      rw [W.Z.act_add, X.action]
      simp only [v,u,Equiv.symm_apply_apply,y]
    rw [pow_succ', Nat.cast_succ,mul_add,mul_one]
    apply W.gain _ _ _ he
    rw [eq]
    exact Subtype.property _

theorem liftBounded {s : ℝ} (hs : 0 ≤ s) (X : Sobolev.Scale.Model μ.d P s)
    (T : H →L[ℂ] H) (ht : ∀ x, (Q.dist (T x)).val ∈ Sobolev.H P s) :
    ∃ S : H →L[ℂ] X.V, ∀ x, (X.e.symm (S x)).val = (Q.dist (T x)).val := by
  obtain ⟨J,_,hJ⟩ := model_inclusion W.Z.Y X hs
  let I := W.Z.e.toContinuousLinearMap.comp J
  have hi (x) : (Q.dist (I x)).val = (X.e.symm x).val := by
    rw [← W.Z.dist]
    change (W.Z.Y.e.symm (W.Z.e.symm (W.Z.e (J x)))).val = _
    rw [ContinuousLinearEquiv.symm_apply_apply, hJ]
  have hin : Function.Injective I := by
    intro x y h
    apply X.e.symm.injective
    apply Subtype.ext
    rw [← hi, ← hi, h]
  let F := fun x => X.e ⟨_,ht x⟩
  have hf (x) : I (F x) = T x := by
    apply Q.dist.injective
    apply Subtype.ext
    rw [hi]
    simp [F]
  let G : H →ₗ[ℂ] X.V := {
    toFun := F
    map_add' := fun x y => hin (by simp only [map_add,hf])
    map_smul' := fun a x => hin (by simp only [hf,map_smul,RingHom.id_apply]) }
  have he : (G.graph : Set (H × X.V)) = {p | T p.1 = I p.2} := by
    ext p
    change p.2 = G p.1 ↔ T p.1 = I p.2
    rw [← hf, hin.eq_iff,eq_comm]
    rfl
  have hc : IsClosed (G.graph : Set (H × X.V)) := by
    rw [he]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  refine ⟨ContinuousLinearMap.ofIsClosedGraph hc, fun x => ?_⟩
  exact (hi (F x)).symm.trans (by rw [hf])

omit W in
lemma powerOnEigen {a t : ℝ} {x : H} {R : H →L[ℂ] H}
    (hg : ∀ u v, Graph A μ Q P u v ↔ R (v + (a : ℂ) • u) = u)
    (hx : Graph A μ Q P x ((t : ℂ) • x)) (hp : 1 ≤ t + a) (m : ℕ) :
    (R ^ m) x = (((t + a : ℝ) : ℂ)^m)⁻¹ • x := by
  have h := (hg _ _).mp hx
  rw [← add_smul, ← Complex.ofReal_add, map_smul] at h
  have hn : ((t+a : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one hp).ne'
  have he : R x = ((t+a : ℝ) : ℂ)⁻¹ • x := by
    exact (inv_smul_smul₀ hn (R x)).symm.trans (congrArg _ h)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he,
      smul_smul, pow_succ', mul_inv_rev]

theorem powerLift (a : ℝ) (ha : Shift A a) (m : ℕ)
    (X : Sobolev.Scale.Model μ.d P (2 * (m : ℝ))) :
    ∃ S : H →L[ℂ] X.V, ∀ (x : H) (t : ℝ), Graph A μ Q P x ((t : ℂ) • x) →
      1 ≤ t + a → ∃ u : X.V, (X.e.symm u).val = (Q.dist x).val ∧
        S x = (((t+a : ℝ) : ℂ)^m)⁻¹ • u := by
  obtain ⟨R,_,_,_,hg⟩ := W.inverse a ha
  obtain ⟨S,hs⟩ := W.liftBounded (by positivity) X (R^m) (W.inversePowerMem hg m)
  refine ⟨S,fun x t hx hp => ?_⟩
  let z := ((t+a : ℝ) : ℂ)^m
  have hn : z ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr (by linarith))
  refine ⟨z • S x,?_,(inv_smul_smul₀ hn (S x)).symm⟩
  apply action_ext
  intro f
  rw [X.smul_act, hs, powerOnEigen hg hx hp, ← W.Z.dist, map_smul,
    W.Z.Y.smul_act, W.Z.dist]
  exact mul_inv_cancel_left₀ hn _

end Resolution

/-- Local Sobolev estimate, only on smooth sections. -/
def LocalBounds (μ : Volume A.g) (P : Sobolev.Partition E univ) : Prop :=
  ∀ (s : ℝ) (X : Sobolev.Scale.Model μ.d P s) (k : ℕ), (k : ℝ) + M.dim / 2 < s →
    ∀ (p : M) (i : Fin E.rank) (B : Set (Sobolev.X M)), IsCompact B →
    B ⊆ Sobolev.domain E p univ →
    ∃ C : ℝ, 0 < C ∧ ∀ f : E.sections, ∀ x : X.V, Regular μ.ν f.val (X.e.symm x).val →
      ∀ z ∈ B, ‖iteratedFDeriv ℝ k (localEntry f p i) z‖ ≤ C * ‖x‖

namespace Resolution
variable (W : Resolution Q P)
include W

theorem polynomial (hb : LocalBounds (A := A) μ P) (a : ℝ) (ha : Shift A a)
    (p : M) (i : Fin E.rank) (B : Set (Sobolev.X M)) (hc : IsCompact B)
    (hB : B ⊆ Sobolev.domain E p univ) (k : ℕ) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ ∀ (x : H) (t : ℝ) (f : E.sections),
      ‖x‖ = 1 → Graph A μ Q P x ((t : ℂ) • x) → 1 ≤ t + a →
      Represents A μ f.val (Q.dist x).val → ∀ z ∈ B,
        ‖iteratedFDeriv ℝ k (localEntry f p i) z‖ ≤ C * (t+a)^m := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((k : ℝ) + M.dim / 2)
  obtain ⟨X⟩ := model_exists (d := μ.d) A.closed P (2 * (m : ℝ))
  obtain ⟨D,hD,hd⟩ := hb _ X k (by linarith [(Nat.cast_nonneg (α := ℝ) m)]) p i B hc hB
  obtain ⟨S,hs⟩ := W.powerLift a ha m X
  refine ⟨D * (‖S‖ + 1),m,by positivity,?_⟩
  intro x t f hx hg hp hr z hz
  obtain ⟨u,hu,he⟩ := hs x t hg hp
  have hn : ((t+a : ℝ) : ℂ)^m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr (by linarith))
  have he' : u = ((t+a : ℝ) : ℂ)^m • S x := by rw [he,smul_inv_smul₀ hn]
  refine (hd f u (by rw [hu]; exact hr.2.2) z hz).trans ?_
  have hl := S.le_opNorm x
  rw [hx,mul_one] at hl
  rw [he',norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < t+a),
    mul_comm ((t+a)^m),mul_assoc D (‖S‖+1)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
    (pow_nonneg (by linarith) m)) hD.le

end Resolution

private lemma metricControl (A : Data E) (p : M) (K : Set M)
    (hk : IsCompact K) (hp : K ⊆ E.patch p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v, (A.h.h x v v).re ≤
      C^2 * ∑ i, ‖E.coord p x v i‖^2 := by
  let I := fun x : M => LinearMap.id (R := ℂ) (M := E.fiber x)
  let S := Metric.sphere (0 : Fin E.rank → ℂ) 1
  have sub : K ×ˢ S ⊆ E.patch p ×ˢ univ := Set.prod_mono hp (subset_univ _)
  obtain ⟨D,hD⟩ := (hk.prod (isCompact_sphere _ _)).bddAbove_image
    ((quad_cont A I p (fun _ h => h)).mono sub)
  refine ⟨Real.sqrt (max D 0),Real.sqrt_nonneg _,fun x hx v => ?_⟩
  rw [Real.sq_sqrt (le_max_right _ _)]
  by_cases hv : v = 0
  · have h0 : A.h.h x 0 0 = 0 := by simpa using A.h.linear x 0 0 0
    simp [hv,h0]
  let z := E.coord p x v
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr ((map_ne_zero_iff _ (E.coord p x).injective).mpr hv)
  let t := ‖z‖⁻¹
  let q := (x, (t : ℂ) • z)
  have hq : q ∈ K ×ˢ S := by
    refine ⟨hx, ?_⟩
    simp [S, q, norm_smul, t, inv_mul_cancel₀ hz.ne']
  have hl : quad A I p q ≤ D := hD (mem_image_of_mem _ hq)
  simp only [quad,q,z,I,map_smul,LinearEquiv.symm_apply_apply,LinearMap.id_apply,
    scale_sq,t,inv_pow] at hl
  have hL := (inv_mul_le_iff₀ (sq_pos_of_pos hz)).mp hl
  rw [mul_comm] at hL
  refine hL.trans (mul_le_mul (le_max_left _ _) ?_ (sq_nonneg _) (le_max_right _ _))
  apply (Real.le_sqrt (norm_nonneg z) (Finset.sum_nonneg fun i _ => sq_nonneg _)).mp
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)).mpr
  exact Finset.single_le_sum (f := fun j => ‖z j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private lemma localEval (hb : LocalBounds (A := A) μ P) {s : ℝ}
    (X : Sobolev.Scale.Model μ.d P s) (hs : (M.dim:ℝ)/2 < s)
    (p : M) (K : Set M) (hk : IsCompact K) (hp : K ⊆ Sobolev.patch E p) :
    ∃ C : ℝ, ∀ x ∈ K, ∃ T : Fin E.rank → X.V →L[ℂ] ℂ,
      (∀ i, ‖T i‖ ≤ C) ∧ ∀ (f : E.sections) (u : X.V),
        Regular μ.ν f.val (X.e.symm u).val →
        (A.h.h x (f.val x) (f.val x)).re ≤ ∑ i, ‖T i u‖^2 := by
  let c := openChart A.closed p
  have hk' := hk.image_of_continuousOn (c.continuousOn.mono (fun x hx => (hp hx).1))
  have hsub : c '' K ⊆ Sobolev.domain E p univ :=
    image_mono (show K ⊆ Sobolev.patch E p ∩ univ from subset_inter hp (subset_univ K))
  obtain ⟨D,hD,hd⟩ := metricControl A p K hk (fun _ hx => (hp hx).2)
  obtain ⟨j,hj,hr⟩ := Quantize.smoothMap A.closed μ.ν X
  choose C hC h using fun i => hb s X 0 (by simpa using hs) p i _ hk' hsub
  obtain ⟨B,hB⟩ := (finite_range (fun i => D * C i)).bddAbove
  refine ⟨B,fun x hx => ?_⟩
  let F : Fin E.rank → E.sections →ₗ[ℂ] ℂ := fun i =>
    (D : ℂ) • ((LinearMap.proj i).comp
      ((E.coord p x).toLinearMap.comp ((LinearMap.proj x).comp E.sections.subtype)))
  have he (i) (f : E.sections) : ‖F i f‖ = D * ‖E.coord p x (f.val x) i‖ := by
    change ‖(D:ℂ) • E.coord p x (f.val x) i‖ = _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hD]
  have hl (i) (f : E.sections) : ‖F i f‖ ≤ D * C i * ‖j f‖ := by
    rw [he,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hD
    have ht := h i f _ ((hr f _).mpr rfl) _ (mem_image_of_mem c hx)
    rw [norm_iteratedFDeriv_zero] at ht
    change ‖E.coord p (c.symm (c x)) (f.val (c.symm (c x))) i‖ ≤ _ at ht
    rwa [c.left_inv (hp hx).1] at ht
  refine ⟨fun i => (F i).extendOfNorm j,fun i =>
    (LinearMap.opNorm_extendOfNorm_le hj (mul_nonneg hD (hC i).le) (hl i)).trans
      (hB (mem_range_self i)),?_⟩
  intro f u hu
  rw [← (hr f u).mp hu]
  refine (hd x hx _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [LinearMap.extendOfNorm_eq hj ⟨_,hl i⟩,he,mul_pow]

theorem globalEval (hb : LocalBounds (A := A) μ P) {s : ℝ}
    (X : Sobolev.Scale.Model μ.d P s) (hs : (M.dim:ℝ)/2 < s) :
    ∃ C : ℝ, ∀ x, ∃ T : Fin E.rank → X.V →L[ℂ] ℂ,
      (∀ i, ‖T i‖ ≤ C) ∧ ∀ (f : E.sections) (u : X.V),
        Regular μ.ν f.val (X.e.symm u).val →
        (A.h.h x (f.val x) (f.val x)).re ≤ ∑ i, ‖T i u‖^2 := by
  let _ : CompactSpace M := A.closed.1
  choose K hk hi hp using fun p => exists_compact_subset
    ((isOpen_extChartAt_source p).inter (E.opened p))
    (show p ∈ Sobolev.patch E p from ⟨mem_extChartAt_source p,E.covers p⟩)
  choose C hC using fun p => localEval hb X hs p (K p) (hk p) (hp p)
  obtain ⟨J,hJ⟩ := CompactSpace.elim_nhds_subcover K (fun p => mem_interior_iff_mem_nhds.mp (hi p))
  obtain ⟨B,hB⟩ := (J.finite_toSet.image C).bddAbove
  refine ⟨B,fun x => ?_⟩
  have hx : x ∈ ⋃ p ∈ J, K p := by rw [hJ]; trivial
  obtain ⟨p,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hm,hx⟩ := mem_iUnion.mp hx
  obtain ⟨T,ht,he⟩ := hC p x hx
  exact ⟨T,fun i => (ht i).trans (hB (mem_image_of_mem C hm)),he⟩

namespace Resolution
variable (W : Resolution Q P)
include W

theorem summability (hb : LocalBounds (A := A) μ P) (a : ℝ) (ha : Shift A a)
    {ι : Type} (b : HilbertBasis ι ℂ H) (e : ι → ℝ) (φ : ι → E.sections)
    (hr : ∀ i, Represents A μ (φ i).val (Q.dist (b i)).val)
    (hg : ∀ i, Graph A μ Q P (b i) ((e i : ℂ) • b i)) (hp : ∀ i, 1 ≤ e i + a)
    (m : ℕ) (hm : M.dim < 4 * m) :
    Summable (fun i => ((e i + a) ^ (2*m))⁻¹) := by
  obtain ⟨X⟩ := model_exists (d := μ.d) A.closed P (2 * (m : ℝ))
  have hs : (M.dim:ℝ)/2 < 2 * (m:ℝ) := by
    have h : (M.dim : ℝ) < 4 * (m:ℝ) := by exact_mod_cast hm
    linarith
  obtain ⟨D,hd⟩ := globalEval hb X hs
  obtain ⟨S,hS⟩ := W.powerLift a ha m X
  let _ := finiteDensity A.closed μ.ν
  apply summableOfFunctionals A b e φ hr a m (D * ‖S‖)
  intro x
  obtain ⟨T,ht,he⟩ := hd x
  refine ⟨fun j => (T j).comp S,fun j =>
    ((T j).opNorm_comp_le S).trans (mul_le_mul_of_nonneg_right (ht j) (norm_nonneg S)),?_⟩
  intro i
  obtain ⟨u,hu,heq⟩ := hS _ _ (hg i) (hp i)
  refine (mul_le_mul_of_nonneg_left (he (φ i) u (by rw [hu]; exact (hr i).2.2))
    (sq_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [ContinuousLinearMap.comp_apply,heq,map_smul,norm_smul,norm_inv,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_of_lt_of_le zero_lt_one (hp i)),mul_pow]

theorem spectrum (hb : LocalBounds (A := A) μ P) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (e : ι → ℝ)
      (φ : ι → E.sections), Diagonalizes A μ Q P b e ∧
      (∀ j, Represents A μ (φ j).val (Q.dist (b j)).val ∧
        L A (φ j).val = (e j : ℂ) • (φ j).val) ∧
      (∀ R : ℝ, {j | e j ≤ R}.Finite) ∧
      ∀ a, Shift A a → Estimates e φ a := by
  obtain ⟨ι,hι,b,e,φ,hd,hr,hf,hp⟩ := W.smoothBasis
  have hg (i) : Graph A μ Q P (b i) ((e i : ℂ) • b i) := by
    have h := W.smooth (φ i)
    have hi := (W.regular _ _).mp (hr i).1.2.2
    have he : W.B.D (φ i) = (e i : ℂ) • φ i :=
      Subtype.ext ((W.B.value _).trans (hr i).2)
    rwa [he,map_smul,hi] at h
  refine ⟨ι,hι,b,e,φ,hd,hr,hf,fun a ha => ⟨hp a ha,
    W.summability hb a ha b e φ (fun i => (hr i).1) hg (hp a ha),?_⟩⟩
  intro p i B hc hB k
  obtain ⟨C,m,hC,h⟩ := W.polynomial hb a ha p i B hc hB k
  exact ⟨C,m,hC,fun j => h _ _ _ (b.orthonormal.norm_eq_one j) (hg j) (hp a ha j) (hr j).1⟩

end Resolution

theorem spectrum_of_geometry
    (action : ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g),
      Nonempty (GeometricAction A μ))
    (zero : ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g)
      (P : Sobolev.Partition E univ) {H : Type}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (Q : Presentation A μ H), Nonempty (ChartZero Q P))
    (bounds : ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g)
      (P : Sobolev.Partition E univ), LocalBounds (A := A) μ P) : Spec := by
  intro M E A
  refine ⟨exists_shift A,?_⟩
  intro μ P H _ _ _ Q
  obtain ⟨B⟩ := action A μ
  obtain ⟨Z⟩ := zero A μ P Q
  obtain ⟨W⟩ := resolve Z B
  exact W.spectrum (bounds A μ P)


open private localized_eq component_eq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleRegularity

private lemma componentBound (hM : Closed M) {d : PositiveDensity M}
    (ν : Sobolev.DensityMeasure d) (P : Sobolev.Partition E univ)
    (k : ℕ) (s : ℝ) (h : (k:ℝ) + M.dim / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space d P s) (f : E.sections),
      Regular ν f.val u.val → ∀ j i y, y ∈ Sobolev.domain E (P.center j) univ →
      ‖iteratedFDeriv ℝ k (Sobolev.component P f.val j i) y‖ ≤
        C * (Sobolev.hNorm P s u.val).toReal := by
  obtain ⟨C,hC,hb⟩ := cutoff_embedding (P := P) (d := d) hM k s h
  let R := (max 1 ‖(piEquiv M).symm.toContinuousLinearMap‖)^k
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨1 + ‖scalarProjection ℂ‖ * (C * R),by positivity,?_⟩
  intro u f hu j i y hy
  let p := P.center j
  obtain ⟨g,hg,ht,hd⟩ := hb u j i
  obtain ⟨w,hw,he⟩ := smooth_fieldSection hM (E := E) ⟨f.val,f.property⟩ p i
  have hr := regular_repr hM P ν u ⟨f.val,f.property⟩ hu
  have pair (φ : JointExpansions.AN19.TestSpace (coordOpen E hM p)) :
      (localActions hM u.val).val p i φ = JointExpansions.AN19.testPairing w φ := by
    obtain ⟨v,hv,_,eq⟩ := hr p i φ
    refine eq.trans (integral_congr_ae ?_)
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · have hx' := φ.tsupport_subset hx
      exact congrArg (· * φ x) ((hv ⟨x,hx'⟩).trans (he ⟨x,hx'⟩).symm)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have eq := localized_eq ((localActions hM u.val).val p i) (localCut hM P j)
    w g hw.continuousOn hg.continuous pair (fun φ => (ht φ).2)
  have ec : Sobolev.component P f.val j i =ᶠ[𝓝 y] readPart (scalarProjection ℂ) g := by
    apply component_eq hM P f.val j i g _ y hy
    intro x hx
    have hz := (bundleChart E hM p).map_source ((bundleSource E hM p x).mpr hx)
    have hw' := he ⟨_,hz⟩
    change w _ = Sobolev.complexify (E.coord p _ (f.val _) i) at hw'
    rw [(bundleChart E hM p).left_inv ((bundleSource E hM p x).mpr hx)] at hw'
    change w (bundleChart E hM p x) = _ at hw'
    rw [eq hz]
    dsimp only
    rw [hw']
    exact congrArg (_ * ·) (localCut_apply hM P j x hx)
  rw [(ec.iteratedFDeriv ℝ k).self_of_nhds]
  refine (projection_derivative (M := M) (K := ℂ) k g hg _ (by positivity) hd k le_rfl y).trans ?_
  change ‖scalarProjection ℂ‖ * (C * (Sobolev.hNorm P s u.val).toReal * R) ≤ _
  linarith only [ENNReal.toReal_nonneg (a := Sobolev.hNorm P s u.val)]

private lemma adaptedPartition (hM : Closed M) (P : Sobolev.Partition E univ)
    (p : M) (K : Set M) (hk : IsClosed K) (hp : K ⊆ Sobolev.patch E p) :
    ∃ (U : Sobolev.Partition E univ) (j : Fin U.count), U.center j = p ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, U.cut j y = 1 := by
  classical
  let _ := hM.1
  let a : Fin (P.count + 1) → M := Fin.cons p P.center
  let V : Fin (P.count + 1) → Set M :=
    Fin.cons (Sobolev.patch E p) (fun i => Sobolev.patch E (P.center i) ∩ Kᶜ)
  have op (p : M) : IsOpen (Sobolev.patch E p) :=
    (isOpen_extChartAt_source p).inter (E.opened p)
  have ho (i) : IsOpen (V i) := by
    cases i using Fin.cases with
    | zero => simpa [V] using op p
    | succ i => simpa [V] using (op (P.center i)).inter hk.isOpen_compl
  have cov : univ ⊆ ⋃ i, V i := by
    intro x _
    by_cases hx : x ∈ K
    · exact mem_iUnion.mpr ⟨0,by simpa [V] using hp hx⟩
    obtain ⟨i,hi⟩ : ∃ i, P.cut i x ≠ 0 := by
      by_contra! h
      simpa [h] using P.unity x (mem_univ _)
    have hm := P.subordinate i (subset_tsupport _ hi)
    exact mem_iUnion.mpr ⟨i.succ,by simpa [V] using
      (show x ∈ Sobolev.patch E (P.center i) ∩ Kᶜ from ⟨hm,hx⟩)⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ V ho cov
  have sub (i) : V i ⊆ Sobolev.patch E (a i) := by
    cases i using Fin.cases with
    | zero => simp [V,a]
    | succ i => simp [V,a]
  have unity (x : M) : ∑ i, ρ i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  let U : Sobolev.Partition E univ := ⟨P.count+1,a,fun i => ρ i,
    fun i => (ρ i).contMDiff.contMDiffOn, fun i x _ => ρ.nonneg i x,
    fun i => (hρ i).trans (sub i), fun x _ => unity x⟩
  refine ⟨U, (0 : Fin (P.count + 1)), by simp [U,a], ?_⟩
  intro x hx
  have hzero (i : Fin P.count) : ∀ᶠ y in 𝓝 x, ρ i.succ y = 0 := by
    have hn : x ∉ tsupport (ρ i.succ) := by
      intro hh
      have hv := hρ i.succ hh
      simp [V,hx] at hv
    filter_upwards [isClosed_tsupport (ρ i.succ) |>.isOpen_compl |>.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  filter_upwards [Filter.eventually_all.mpr hzero] with y hy
  have hu := unity y
  rw [Fin.sum_univ_succ] at hu
  simpa [hy] using hu

theorem localBounds (A : Data E) (μ : Volume A.g) (P : Sobolev.Partition E univ) :
    LocalBounds (A := A) μ P := by
  intro s X k hs p i B hb hB
  let c := openChart A.closed p
  have ht : B ⊆ c.target := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hB hy
    exact c.map_source hx.1.1
  let K := c.symm '' B
  have hk : IsCompact K := hb.image_of_continuousOn (c.continuousOn_symm.mono ht)
  have hp : K ⊆ Sobolev.patch E p := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hB hy
    exact (c.left_inv hx.1.1).symm ▸ hx.1
  obtain ⟨U,j,hj,hu⟩ := adaptedPartition A.closed P p K hk.isClosed hp
  obtain ⟨C,hC,hf⟩ := componentBound A.closed μ.ν U k s hs
  obtain ⟨he,D,hD,hd⟩ := norms M A.closed ℂ E μ.d P U s
  refine ⟨C * D,mul_pos hC hD,?_⟩
  intro f x hr z hz
  have hx := (X.e.symm x).property
  let u : Space μ.d U s := ⟨(X.e.symm x).val,by rw [← he]; exact hx⟩
  have eq : localEntry f p i =ᶠ[𝓝 z] Sobolev.component U f.val j i := by
    have hc := c.continuousOn_symm.continuousAt (c.open_target.mem_nhds (ht hz))
    filter_upwards [hc (hu _ (mem_image_of_mem c.symm hz))] with y hy
    simp only [Sobolev.component,hj,localEntry]
    change _ = (U.cut j (c.symm y) : ℂ) * _
    rw [show U.cut j (c.symm y) = 1 from hy,Complex.ofReal_one,one_mul]
    rw [hj]
  rw [(eq.iteratedFDeriv ℝ k).self_of_nhds,mul_assoc]
  refine (hf u f hr j i z (by rw [hj]; exact hB hz)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hle := (hd _ hx).2
  rw [X.norm,Equiv.apply_symm_apply] at hle
  have ht' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) hle
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal (norm_nonneg _)] at ht'

theorem continuousTest (hM : Closed M) {d : PositiveDensity M} {s : ℝ}
    (X : Sobolev.Scale.Model d P s) (f : Sobolev.DualField E) (hf : Sobolev.Test E univ f) :
    Continuous (fun x => (X.e.symm x).val.act f) := by
  let _ : CompactSpace (bundleAtlas E hM).Base := hM.1
  let F : X.V →ₗ[ℂ] ℂ := {
    toFun x := (X.e.symm x).val.act f
    map_add' := fun x y => X.add_act x y f
    map_smul' := fun c x => X.smul_act c x f }
  change Continuous F
  apply continuous_of_continuousAt_zero F
  have eq : (F : X.V → ℂ) = fun x =>
      assembleTest (d := d) hM P f (localActions hM (X.e.symm x).val) hf := by
    funext x
    exact reconstruct hM _ P f hf
  rw [eq]
  unfold assembleTest
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro i _
  obtain ⟨G,hG,he⟩ := eval_cont (localization hM P) (frames E hM) s
    (P.center i.1) i.2 (splitTest (d := d) hM P f hf i.1 i.2)
  have h := hG.continuousAt.comp (coord_cont_zero hM X)
  simp only [Function.comp_def,he] at h
  exact h


open scoped _root_.Manifold ContDiff ComplexConjugate

private def gramMap (h : E.Metric) (p x : M) :
    (Fin E.rank → ℂ) →ₗ[ℂ] (Fin E.rank → ℂ) where
  toFun z i := h.h x ((E.coord p x).symm z) (basisField E p i x)
  map_add' z w := by funext i; simp only [map_add,Pi.add_apply,h.add]
  map_smul' c z := by funext i; simp only [map_smul,Pi.smul_apply,h.linear,smul_eq_mul,RingHom.id_apply]

private lemma gramMap_eval (h : E.Metric) (p x : M) (z : Fin E.rank → ℂ)
    (f : Module.Dual ℂ (E.fiber x)) (he : ∀ i, gramMap h p x z i = conj (f (basisField E p i x)))
    (v : E.fiber x) : h.h x v ((E.coord p x).symm z) = f v := by
  let L : Module.Dual ℂ (E.fiber x) := {
    toFun w := h.h x w ((E.coord p x).symm z)
    map_add' := fun _ _ => h.add x _ _ _
    map_smul' := fun _ _ => h.linear x _ _ _ }
  have eq (i) : L (basisField E p i x) = f (basisField E p i x) := by
    change h.h _ _ _ = _
    rw [h.hermitian,show h.h x ((E.coord p x).symm z) (basisField E p i x) = _ from he i]
    simp
  have sum : v = ∑ i, E.coord p x v i • basisField E p i x := by
    apply (E.coord p x).injective
    rw [map_sum]
    ext i
    simp [Finset.sum_apply,Pi.single_apply,basisField]
  change L v = f v
  rw [sum,map_sum,map_sum]
  simp only [map_smul,eq]

private def gramEquiv (h : E.Metric) (p x : M) :
    (Fin E.rank → ℂ) ≃L[ℂ] (Fin E.rank → ℂ) :=
  let G := gramMap h p x
  have hi : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    have he : G z = 0 := hz
    by_contra hn
    have hv : (E.coord p x).symm z ≠ 0 :=
      (map_ne_zero_iff _ (E.coord p x).symm.injective).mpr hn
    have h0 := gramMap_eval h p x z 0 (by intro i; change G z i = _; simp [he])
      ((E.coord p x).symm z)
    have hh := h.positive _ _ hv
    rw [h0] at hh
    simp at hh
  (LinearEquiv.ofBijective G ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv

private def toOperator (r : ℕ) :
    (Fin r → Fin r → ℂ) →L[ℝ] ((Fin r → ℂ) →L[ℝ] (Fin r → ℂ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun m => (LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of m))).restrictScalars ℝ
    map_add' := by
      intro m n
      ext z i
      change ((Matrix.of (m+n)).mulVec z) i = _ + _
      rw [show Matrix.of (m+n) = Matrix.of m + Matrix.of n from rfl,Matrix.add_mulVec]
      rfl
    map_smul' := by
      intro c m
      ext z i
      change ((Matrix.of (c • m)).mulVec z) i = _
      rw [show Matrix.of (c • m) = c • Matrix.of m from rfl,Matrix.smul_mulVec]
      rfl }

private lemma gramSmooth (h : E.Metric) (p : M) :
    ContMDiffOn M.model 𝓘(ℝ, (Fin E.rank → ℂ) →L[ℝ] (Fin E.rank → ℂ)) ∞
      (fun x => ((gramEquiv h p x).restrictScalars ℝ).toContinuousLinearMap) (E.patch p) := by
  let g := fun x i j => h.h x (basisField E p j x) (basisField E p i x)
  have hs (i) : E.SectionOn (E.patch p) (basisField E p i) := by
    intro a l
    rw [inter_comm]
    exact E.transition a p _ l
  have hg : ContMDiffOn M.model 𝓘(ℝ, Fin E.rank → Fin E.rank → ℂ) ∞ g (E.patch p) :=
    contMDiffOn_pi_module_iff.mpr fun i => contMDiffOn_pi_module_iff.mpr fun j =>
      h.smooth _ (E.opened p) _ _ (hs j) (hs i)
  apply ((toOperator E.rank).contDiff.contMDiff.comp_contMDiffOn hg).congr
  intro x _
  apply ContinuousLinearMap.ext
  intro z
  funext i
  change gramMap h p x z i = ((Matrix.of (g x)).mulVec z) i
  change h.h x ((E.coord p x).symm z) _ = ∑ j, g x i j * z j
  apply scalar_ext
  rw [metric_expand h p,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearEquiv.apply_symm_apply,map_mul,mul_comm]


theorem dualSection (h : E.Metric) (f : Sobolev.DualField E)
    (hf : Sobolev.Test E univ f) :
    ∃ u : E.sections, ∀ x v, h.h x v (u.val x) = f x v := by
  let b := fun (p x : M) i => conj (f x (basisField E p i x))
  let z := fun p x => (gramEquiv h p x).symm (b p x)
  let u := fun x => (E.coord x x).symm (z x x)
  have he (x : M) (v : E.fiber x) : h.h x v (u x) = f x v :=
    gramMap_eval h x x (z x x) (f x) (fun i =>
      congrFun ((gramEquiv h x x).apply_symm_apply (b x x)) i) v
  refine ⟨⟨u,?_⟩,he⟩
  intro p i
  have eq (x) : E.coord p x (u x) = z p x := by
    apply (gramEquiv h p x).injective
    unfold z
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext l
    change h.h x ((E.coord p x).symm (E.coord p x (u x))) (basisField E p l x) = _
    rw [LinearEquiv.symm_apply_apply,h.hermitian,he]
    rfl
  simp only [eq,univ_inter]
  have hb : ContMDiffOn M.model 𝓘(ℝ, Fin E.rank → ℂ) ∞ (b p) (E.patch p) :=
    contMDiffOn_pi_module_iff.mpr fun j =>
      Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn (hf.2.2 p (Pi.single j 1))
  suffices ContMDiffOn M.model 𝓘(ℝ, Fin E.rank → ℂ) ∞ (z p) (E.patch p) from
    contMDiffOn_pi_module_iff.mp this i
  have hs := gramSmooth h p
  have hg : ContMDiffOn M.model 𝓘(ℝ, (Fin E.rank → ℂ) →L[ℝ] (Fin E.rank → ℂ)) ∞
      (fun x => ((gramEquiv h p x).restrictScalars ℝ).toContinuousLinearMap.inverse)
      (E.patch p) := fun x hx =>
    (contDiffAt_map_inverse ((gramEquiv h p x).restrictScalars ℝ)).contMDiffAt.comp_contMDiffWithinAt
      x (hs x hx)
  simp only [ContinuousLinearMap.inverse_equiv] at hg
  exact hg.clm_apply hb

theorem smoothVectors (Q : Presentation A μ H) (P : Sobolev.Partition E univ) :
    ∃ j : E.sections → H, ∀ f, Represents A μ f.val (Q.dist (j f)).val := by
  have h (f : E.sections) : ∃ x, Represents A μ f.val (Q.dist x).val := by
    obtain ⟨u,hu,_⟩ := smooth_regular A.closed P μ.ν ⟨f.val,f.property⟩
    have hr := smoothRep (A := A) (μ := μ) f hu
    let v : ↥(Sobolev.L2 μ.ν A.h univ) := ⟨u,isOpen_univ,f.val,hr⟩
    refine ⟨Q.dist.symm v,?_⟩
    rw [Equiv.apply_symm_apply]
    exact hr
  exact Classical.axiomOfChoice h

theorem testFunctional (Q : Presentation A μ H) (P : Sobolev.Partition E univ)
    (f : Sobolev.DualField E) (hf : Sobolev.Test E univ f) :
    ∃ u : E.sections, ∃ v : H, Represents A μ u.val (Q.dist v).val ∧
      ∀ x, (Q.dist x).val.act f = ⟪v,x⟫_ℂ := by
  obtain ⟨u,hu⟩ := dualSection A.h f hf
  obtain ⟨j,hj⟩ := smoothVectors Q P
  refine ⟨u,j u,hj u,fun x => ?_⟩
  obtain ⟨w,hw⟩ := (Q.dist x).property.2
  change _ = pairing x (j u)
  rw [Q.inner _ _ _ _ hw (hj u), hw.2.2 f hf]
  simp only [Sobolev.l2Pair,Sobolev.regularAction,hu]

theorem chartZero (Q : Presentation A μ H) (P : Sobolev.Partition E univ) :
    Nonempty (ChartZero Q P) := by
  obtain ⟨Y⟩ := model_exists (d := μ.d) A.closed P 0
  obtain ⟨e,j,hj,hpair⟩ := Realization.coordinates A.closed μ.ν A.h Y
  obtain ⟨k,hk⟩ := smoothVectors Q P
  have unique (f : E.sections) (x : H) (hx : Represents A μ f.val (Q.dist x).val) :
      k f = x := Q.dist.injective (Subtype.ext (regular_unique (hk f).2.2 hx.2.2))
  have ext (x y : H) (h : ∀ g, ⟪k g,x⟫_ℂ = ⟪k g,y⟫_ℂ) : x = y := by
    apply Q.dist.injective
    apply Subtype.ext
    apply action_ext
    intro f
    by_cases hf : Sobolev.Test E univ f
    · obtain ⟨g,v,hv,he⟩ := testFunctional Q P f hf
      rw [he,he,← unique _ _ hv,h]
    rw [(Q.dist x).val.outside f hf,(Q.dist y).val.outside f hf]
  have eq (f g : E.sections) : ⟪k g,k f⟫_ℂ = ⟪j g,j f⟫_ℂ :=
    (Q.inner _ _ _ _ (hk f) (hk g)).trans (hpair f g).symm
  let K : E.sections →ₗ[ℂ] H := {
    toFun := k
    map_add' f g := ext _ _ (fun w => by rw [eq, map_add, inner_add_right, inner_add_right,eq,eq])
    map_smul' c f := ext _ _ (fun w => by
      simp only [RingHom.id_apply,inner_smul_right,eq,map_smul]) }
  have hd : DenseRange j := by
    have h := e.surjective.denseRange.comp hj.2.1 e.continuous
    change DenseRange (fun f => e (e.symm (j f))) at h
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  have hn (f : E.sections) : ‖K f‖ = ‖j f‖ := by
    change ‖k f‖ = ‖j f‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),eq,← norm_eq_sqrt_re_inner]
  let T := K.extendOfIsometry hd hn
  have ht (f) : T (j f) = k f := K.extendOfIsometry_eq hd hn f
  have sur : Function.Surjective T := by
    intro x
    refine ⟨T.toContinuousLinearMap.adjoint x, ext _ _ ?_⟩
    intro f
    rw [← ht, T.inner_map_map]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  let U := (LinearIsometryEquiv.ofSurjective T sur).toContinuousLinearEquiv
  have he (y : Y.V) : (Y.e.symm (e.symm y)).val = (Q.dist (U y)).val := by
    apply action_ext
    intro f
    by_cases hf : Sobolev.Test E univ f
    · obtain ⟨g,v,hv,hg⟩ := testFunctional Q P f hf
      have hc : Continuous (fun y => (Q.dist (U y)).val.act f) := by
        simp_rw [hg]
        exact continuous_const.inner U.continuous
      apply hd.induction_on (p := fun y => (Y.e.symm (e.symm y)).val.act f =
        (Q.dist (U y)).val.act f) y (isClosed_eq
          ((continuousTest A.closed Y f hf).comp e.symm.continuous) hc)
      intro u
      change _ = (Q.dist (T (j u))).val.act f
      rw [ht]
      exact congrArg (fun w : Distn E μ.d => w.act f)
        (regular_unique ((hj.2.2 u _).mpr rfl) (hk u).2.2)
    rw [Sobolev.Distribution.outside _ f hf,Sobolev.Distribution.outside _ f hf]
  refine ⟨⟨Y,e.trans U,fun x => ?_⟩⟩
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using! he (U.symm x)

theorem spectrum_of_action
    (action : ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g),
      Nonempty (GeometricAction A μ)) : Spec :=
  spectrum_of_geometry action (by intro M E A μ P H _ _ _ Q; exact chartZero Q P) localBounds

private theorem metricNonneg (h : E.Metric) (x : M) (v : E.fiber x) :
    0 ≤ (h.h x v v).re := by
  by_cases hv : v = 0
  · have hz : h.h x 0 0 = 0 := by simpa using h.linear x 0 0 0
    simp [hv,hz]
  exact (h.positive _ _ hv).le

theorem shiftPointwise {a : ℝ} (ha : Shift A a) (x : M) (v : E.fiber x) :
    (A.h.h x v v).re ≤ (A.h.h x (A.V x v) v).re + a * (A.h.h x v v).re := by
  obtain ⟨c,hc,hca,hv⟩ := ha
  have hp := metricNonneg A.h x v
  have hw := metricNonneg A.h x (A.V x v)
  have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hv x v) 2
  rw [Real.sq_sqrt hw,mul_pow,Real.sq_sqrt hp] at ht
  have ha' : (1 + c) * (A.h.h x v v).re ≤ a * (A.h.h x v v).re :=
    mul_le_mul_of_nonneg_right hca.le hp
  by_cases h : c = 0
  · rw [h] at ht
    have hz : A.V x v = 0 := by
      by_contra hn
      have hh : 0 < (A.h.h x (A.V x v) (A.V x v)).re := A.h.positive x _ hn
      linarith
    have h0 : A.h.h x 0 v = 0 := by simpa using A.h.linear x 0 0 v
    rw [hz,h0,Complex.zero_re]
    rw [h] at ha'
    linarith
  have hs := metricNonneg A.h x (A.V x v + (c:ℂ) • v)
  rw [A.h.add, A.h.hermitian x _ (A.V x v), A.h.add, A.h.linear,
    A.h.hermitian x _ ((c:ℂ) • v), A.h.add, A.h.linear] at hs
  rw [A.h.hermitian x ((c:ℂ) • v) (A.V x v),A.h.hermitian x ((c:ℂ) • v) v,
    A.h.linear,A.h.linear] at hs
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hs
  rw [← A.symmetric x v v] at hs
  have hmul : 0 ≤ c * ((A.h.h x (A.V x v) v).re + c * (A.h.h x v v).re) := by
    linarith
  have := nonneg_of_mul_nonneg_right hmul (lt_of_le_of_ne hc (Ne.symm h))
  linarith

def potential (A : Data E) : Psi.Action E E where
  toFun f := ⟨_,A.smooth univ isOpen_univ f.val f.property⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact map_add (A.V x) (f.val x) (g.val x)
  map_smul' a f := by
    apply Subtype.ext
    funext x
    exact map_smul (A.V x) a (f.val x)

def potentialCoeff (A : Data E) (p x : M) : Matrix (Fin E.rank) (Fin E.rank) ℂ :=
  fun i j => E.coord p x (A.V x (basisField E p j x)) i

private lemma potentialFormula (A : Data E) (p x : M) (v : E.fiber x) (i : Fin E.rank) :
    E.coord p x (A.V x v) i =
      ∑ j, potentialCoeff A p x i j * E.coord p x v j := by
  have h : v = ∑ j, E.coord p x v j • basisField E p j x := by
    apply (E.coord p x).injective
    rw [map_sum]
    ext l
    simp [Finset.sum_apply,Pi.single_apply,basisField]
  conv => lhs; rw [h]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,potentialCoeff]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def withPotential (A : Data E) (D : DifferentialOperator E E 2) :
    DifferentialOperator E E 2 where
  act := D.act + potential A
  coeff p x k w := D.coeff p x k w + if k = 0 then potentialCoeff A p x else 0
  smooth := by
    intro p k hk w i j
    simp only [Matrix.add_apply]
    apply (D.smooth p k hk w i j).add
    split_ifs
    · have hs : E.SectionOn (E.patch p) (basisField E p j) := by
        intro q l
        rw [inter_comm]
        exact E.transition q p _ l
      exact ((A.smooth _ (E.opened p) _ hs) p i).mono (fun _ h => ⟨h.1.2,h.2⟩)
    exact contMDiffOn_const
  formula := by
    intro p x hx f i
    change E.coord p x ((D.act f).val x + A.V x (f.val x)) i = _
    rw [map_add,Pi.add_apply,D.formula p x hx f i,potentialFormula]
    simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
    congr 1
    symm
    rw [Finset.sum_eq_single 0]
    · simp [SymbolRules.jetZero hx.1.1]
    · intro k _ hk
      simp [hk]
    · simp

theorem ellipticPotential (A : Data E) (D : DifferentialOperator E E 2) (hd : D.Elliptic) :
    Psi.Elliptic 2 (withPotential A D).act := by
  have hp := LocalCalculus.differential A.closed (withPotential A D)
  norm_num at hp
  refine ⟨_,hp,fun x ξ hξ => ?_⟩
  have eq : (withPotential A D).symbolMatrix x ξ = D.symbolMatrix x ξ := by
    ext i j
    simp [DifferentialOperator.symbolMatrix,withPotential]
  unfold DifferentialOperator.symbol
  rw [eq]
  exact (E.coord x x).symm.bijective.comp ((hd x ξ hξ).comp (E.coord x x).bijective)

private theorem pairInt (A : Data E) (μ : Volume A.g) (f g : E.sections) :
    Integrable (fun x => A.h.h x (f.val x) (g.val x)) μ.ν.μ := by
  let _ : CompactSpace M := A.closed.1
  let _ := finiteDensity A.closed μ.ν
  exact (continuousOn_univ.mp (A.h.smooth _ isOpen_univ _ _ f.property
    g.property).continuousOn).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem pairAdd (A : Data E) (μ : Volume A.g) (f g w : E.sections) :
    Sobolev.l2Pair μ.ν A.h univ (f.val + g.val) w.val =
      Sobolev.l2Pair μ.ν A.h univ f.val w.val + Sobolev.l2Pair μ.ν A.h univ g.val w.val := by
  simp only [Sobolev.l2Pair, Measure.restrict_univ, Pi.add_apply,A.h.add]
  exact integral_add (pairInt A μ f w) (pairInt A μ g w)

private theorem pairAddRight (A : Data E) (μ : Volume A.g) (f g w : E.sections) :
    Sobolev.l2Pair μ.ν A.h univ w.val (f.val + g.val) =
      Sobolev.l2Pair μ.ν A.h univ w.val f.val + Sobolev.l2Pair μ.ν A.h univ w.val g.val := by
  have add (x : M) (u v z : E.fiber x) : A.h.h x z (u + v) = A.h.h x z u + A.h.h x z v := by
    rw [A.h.hermitian, A.h.add, star_add, ← A.h.hermitian, ← A.h.hermitian]
  simp only [Sobolev.l2Pair, Measure.restrict_univ, Pi.add_apply,add]
  exact integral_add (pairInt A μ w f) (pairInt A μ w g)

theorem shiftIntegral (A : Data E) (μ : Volume A.g) (f : E.sections) {a : ℝ} (ha : Shift A a) :
    (Sobolev.l2Pair μ.ν A.h univ f.val f.val).re ≤
      (Sobolev.l2Pair μ.ν A.h univ (potential A f).val f.val).re +
        a * (Sobolev.l2Pair μ.ν A.h univ f.val f.val).re := by
  simp only [Sobolev.l2Pair,Measure.restrict_univ]
  have eq (g : E.sections) : (∫ x, A.h.h x (g.val x) (f.val x) ∂μ.ν.μ).re =
      ∫ x, (A.h.h x (g.val x) (f.val x)).re ∂μ.ν.μ := (integral_re (pairInt A μ g f)).symm
  have hi (g : E.sections) : Integrable (fun x => (A.h.h x (g.val x) (f.val x)).re) μ.ν.μ := (pairInt A μ g f).re
  rw [eq f,eq (potential A f),
    ← integral_const_mul,← integral_add (hi (potential A f))
      ((hi f).const_mul a)]
  exact integral_mono (hi f)
    ((hi (potential A f)).add ((hi f).const_mul a))
    (fun x => shiftPointwise ha x _)

structure RoughAction (A : Data E) (μ : Volume A.g) where
  D : DifferentialOperator E E 2
  value : ∀ f, (D.act f).val = Geometry.roughLaplacian A.g A.D f.val
  elliptic : D.Elliptic
  symmetric : ∀ f g, Sobolev.l2Pair μ.ν A.h univ (D.act f).val g.val =
    Sobolev.l2Pair μ.ν A.h univ f.val (D.act g).val
  nonneg : ∀ f, 0 ≤ (Sobolev.l2Pair μ.ν A.h univ (D.act f).val f.val).re

def RoughAction.addPotential (B : RoughAction A μ) : GeometricAction A μ where
  D := (withPotential A B.D).act
  value f := by
    change (B.D.act f).val + (potential A f).val = _
    rw [B.value]
    rfl
  elliptic := ellipticPotential A B.D B.elliptic
  symmetric f g := by
    change Sobolev.l2Pair _ _ _ ((B.D.act f).val + (potential A f).val) _ =
      Sobolev.l2Pair _ _ _ _ ((B.D.act g).val + (potential A g).val)
    rw [pairAdd A μ,pairAddRight A μ,B.symmetric]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => A.symmetric x _ _)
  lower a ha f := by
    change _ ≤ (Sobolev.l2Pair μ.ν A.h univ ((B.D.act f).val + (potential A f).val) f.val + _).re
    rw [pairAdd A μ,Complex.add_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    linarith only [B.nonneg f,shiftIntegral A μ f ha]

theorem spectrum_of_rough
    (rough : ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g),
      Nonempty (RoughAction A μ)) : Spec := by
  apply spectrum_of_action
  intro M E A μ
  obtain ⟨B⟩ := rough A μ
  exact ⟨B.addPotential⟩


open Geometry in
theorem elliptic_of_leading (g : RiemannianMetric M) (D : DifferentialOperator E E 2)
    (lead : ∀ x w i j, D.coeff x x 2 w i j =
      -(((gram g x (chartBasis x x))⁻¹ (w 0) (w 1) : ℝ) : ℂ) *
        (1 : Matrix (Fin E.rank) (Fin E.rank) ℂ) i j) :
    D.Elliptic := by
  intro x ξ hξ
  let G := gram g x (chartBasis x x)
  let z := fun i => ξ (chartBasis x x i)
  have hz : z ≠ 0 := by
    intro he
    apply hξ
    exact (chartBasis x x).ext fun i => congrFun he i
  have hg : G.PosDef := SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef
    (g.g x) (g.symm x) (g.positive x) (chartBasis x x)
  let t := ∑ i, ∑ j, G⁻¹ i j * z i * z j
  have hp : 0 < t := by
    have h := hg.inv.dotProduct_mulVec_pos hz
    simpa only [t,dotProduct,Matrix.mulVec,Finset.mul_sum,Finset.sum_mul,Pi.star_apply,star_trivial,
      mul_assoc,mul_left_comm,mul_comm] using h
  have eq : D.symbolMatrix x ξ =
      (t : ℂ) • (1 : Matrix (Fin E.rank) (Fin E.rank) ℂ) := by
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul]
    unfold t DifferentialOperator.symbolMatrix
    simp only [Complex.ofReal_sum,Finset.sum_mul]
    let F := fun w : Fin M.dim × Fin M.dim => ((G⁻¹ w.1 w.2 * z w.1 * z w.2 : ℝ) : ℂ) * (1 : Matrix (Fin E.rank) (Fin E.rank) ℂ) i j
    refine Eq.trans ?_ (Fintype.sum_prod_type F)
    rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin M.dim)) F]
    apply Finset.sum_congr rfl
    intro w _
    simp only [F,lead,RCLike.re_to_complex,RCLike.im_to_complex,Complex.re_add_im, Fin.prod_univ_two,
      finTwoArrowEquiv,G,z,Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
    exact Or.inl (Or.inl (mul_comm _ _))
  rw [eq]
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have act (v : Fin E.rank → ℂ) :
      Matrix.toLin' ((t : ℂ) • (1 : Matrix (Fin E.rank) (Fin E.rank) ℂ)) v = (t : ℂ) • v := by
    rw [Matrix.toLin'_apply,Matrix.smul_mulVec,Matrix.one_mulVec]
  constructor
  · intro v w he
    rw [act,act] at he
    exact smul_right_injective _ hn he
  · exact fun v => ⟨(t : ℂ)⁻¹ • v,by rw [act,smul_inv_smul₀ hn]⟩

private lemma realGramPSD {ι : Type} [Fintype ι] (h : E.Metric) (x : M)
    (v : ι → E.fiber x) :
    (Matrix.of (fun i j => (h.h x (v i) (v j)).re)).PosSemidef := by
  have sym (u w) : (h.h x u w).re = (h.h x w u).re := by
    rw [h.hermitian]; rfl
  let f (w : E.fiber x) : E.fiber x →ₗ[ℂ] ℂ := {
    toFun := fun u => h.h x u w
    map_add' := fun _ _ => h.add x _ _ _
    map_smul' := fun _ _ => h.linear x _ _ _ }
  have expand (w : E.fiber x) (z : ι → ℝ) :
      (h.h x (∑ i, (z i : ℂ) • v i) w).re = ∑ i, z i * (h.h x (v i) w).re := by
    change (f w _).re = _
    rw [map_sum,Complex.re_sum]
    simp only [map_smul, smul_eq_mul, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    rfl
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    exact sym (v j) (v i)
  intro z
  have hn := metricNonneg h x (∑ i, (z i : ℂ) • v i)
  rw [expand] at hn
  refine hn.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [sym,expand]
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.star_apply,star_trivial]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [sym,mul_comm]

open Geometry in
theorem energyNonneg (A : Data E) (x : M) (v : Fin M.dim → E.fiber x) :
    0 ≤ ∑ i, ∑ j, (gram A.g x (basis x))⁻¹ i j * (A.h.h x (v i) (v j)).re := by
  have hg : (gram A.g x (basis x)).PosDef :=
    SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef
      (A.g.g x) (A.g.symm x) (A.g.positive x) (basis x)
  have hm := hg.inv.posSemidef.hadamard (realGramPSD A.h x v)
  simpa [Matrix.mulVec,dotProduct,Matrix.hadamard_apply] using
    hm.dotProduct_mulVec_nonneg (fun _ => 1)

open Geometry

def energyDensity (A : Data E) (f g : E.sections) (x : M) : ℂ :=
  ∑ i, ∑ j, (((gram A.g x (basis x))⁻¹ i j : ℝ) : ℂ) *
    A.h.h x (covD A.D f.val x (basis x i)) (covD A.D g.val x (basis x j))

theorem energyDensity_conj (A : Data E) (f g : E.sections) (x : M) :
    conj (energyDensity A f g x) = energyDensity A g f x := by
  have hg : (gram A.g x (basis x)).PosDef :=
    SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef
      (A.g.g x) (A.g.symm x) (A.g.positive x) (basis x)
  unfold energyDensity
  simp only [map_sum,map_mul,Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : (gram A.g x (basis x))⁻¹ j i = (gram A.g x (basis x))⁻¹ i j :=
    hg.inv.isHermitian.apply i j
  rw [he,A.h.hermitian x (covD A.D f.val x (basis x j))]
  rfl

theorem energyIntegral_nonneg (A : Data E) (μ : Volume A.g) (f : E.sections) :
    0 ≤ (∫ x, energyDensity A f f x ∂μ.ν.μ).re := by
  by_cases hi : Integrable (energyDensity A f f) μ.ν.μ
  · have eq : (∫ x, energyDensity A f f x ∂μ.ν.μ).re =
        ∫ x, (energyDensity A f f x).re ∂μ.ν.μ := (integral_re hi).symm
    rw [eq]
    apply integral_nonneg
    intro x
    simpa only [energyDensity, Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] using!
      energyNonneg A x (fun i => covD A.D f.val x (basis x i))
  rw [integral_undef hi]
  exact le_rfl

theorem rough_of_formula (A : Data E) (μ : Volume A.g) (D : DifferentialOperator E E 2)
    (value : ∀ f, (D.act f).val = roughLaplacian A.g A.D f.val)
    (lead : ∀ x w i j, D.coeff x x 2 w i j =
      -(((gram A.g x (chartBasis x x))⁻¹ (w 0) (w 1) : ℝ) : ℂ) *
        (1 : Matrix (Fin E.rank) (Fin E.rank) ℂ) i j)
    (green : ∀ f g : E.sections, Sobolev.l2Pair μ.ν A.h univ
        (roughLaplacian A.g A.D f.val) g.val = ∫ x, energyDensity A f g x ∂μ.ν.μ) :
    Nonempty (RoughAction A μ) := by
  refine ⟨⟨D,value,elliptic_of_leading A.g D lead,?_,?_⟩⟩
  · intro f g
    have h : Sobolev.l2Pair μ.ν A.h univ f.val (D.act g).val =
        conj (Sobolev.l2Pair μ.ν A.h univ (D.act g).val f.val) := by
      unfold Sobolev.l2Pair
      rw [← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => A.h.hermitian x _ _)
    rw [h,value,value,green,green,← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (energyDensity_conj A g f x).symm)
  intro f
  rw [value,green]
  exact energyIntegral_nonneg A μ f


open SymbolRules
open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules

def secondCoeff (A : Data E) (p x : M) (w : Fin 2 → Fin M.dim) : ℂ :=
  -(((gram A.g x (chartBasis p x))⁻¹ (w 0) (w 1) : ℝ) : ℂ)

open scoped Matrix.Norms.Operator in
theorem secondSmooth (A : Data E) (p : M) (w : Fin 2 → Fin M.dim) (x : M)
    (hx : x ∈ chartDomain p) :
    ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (fun y => secondCoeff A p y w) x := by
  let V := Fin M.dim
  let T := fun y => gram A.g y (chartBasis p y)
  let L : (V → V → ℝ) →L[ℝ] Matrix V V ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  let R : Matrix V V ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap _ _ (w 0) (w 1))
  have ht : ContMDiffAt M.model 𝓘(ℝ, V → V → ℝ) ∞ (fun y i j => T y i j) x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    exact (A.g.smooth _ (isOpen_extChartAt_source p) _ _ (chartFrame p i)
      (chartFrame p j) x hx).contMDiffAt ((isOpen_extChartAt_source p).mem_nhds hx)
  have hg : (T x).PosDef :=
    SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef
      (A.g.g x) (A.g.symm x) (A.g.positive x) (chartBasis p x)
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (T x) := by
    obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det (T x)).mpr
      (isUnit_iff_ne_zero.mpr hg.det_pos.ne')
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have h : ContDiffAt ℝ ∞ (R ∘ Ring.inverse ∘ L) (fun i j => T x i j) :=
    R.contDiff.contDiffAt.comp _ (ContDiffAt.comp (f := L) _ hinv L.contDiff.contDiffAt)
  simp only [secondCoeff,Matrix.nonsing_inv_eq_ringInverse]
  exact (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x
    (h.contMDiffAt.comp x ht)).neg

def secondTerm (A : Data E) (p : M) (i : Fin E.rank) (f : E.sections) (x : M) : ℂ :=
  ∑ w : Fin 2 → Fin M.dim, secondCoeff A p x w * jetEntry E p x f w i

def Remainder (A : Data E) : Prop :=
  ∀ p i, Expr E p (operatorPatch E E p) 1 (fun f x =>
    E.coord p x (roughLaplacian A.g A.D f.val x) i - secondTerm A p i f x)

theorem roughExpr (A : Data E) (h : Remainder A) (p : M) (i : Fin E.rank) :
    Expr E p (operatorPatch E E p) 2 (fun f x =>
      E.coord p x (roughLaplacian A.g A.D f.val x) i) := by
  have ht : Expr E p (operatorPatch E E p) 2 (secondTerm A p i) :=
    Expr.sum _ fun w _ => (Expr.atom le_rfl w i).mul (fun _ hx => secondSmooth A p w _ hx.1.1)
  exact (((h p i).mono (by decide : 1 ≤ 2)).add ht).congr fun _ _ _ => sub_add_cancel _ _

theorem roughSmooth (A : Data E) (h : Remainder A) (f : E.sections) :
    E.SectionOn univ (roughLaplacian A.g A.D f.val) := by
  intro p i x hx
  let u := roughLaplacian A.g A.D f.val
  have eq (y : M) : E.coord p y (u y) i =
      ∑ j, E.coord x y (u y) j * E.coord p y (basisField E x j y) i := by
    have he : u y = ∑ j, E.coord x y (u y) j • basisField E x j y := by
      apply (E.coord x y).injective
      rw [map_sum]
      ext l
      simp [Finset.sum_apply,Pi.single_apply,basisField]
    conv => lhs; rw [he]
    simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  let _ := smoothMul ℂ
  apply ContMDiffAt.contMDiffWithinAt
  change ContMDiffAt _ _ _ (fun y => E.coord p y (u y) i) x
  simp_rw [eq]
  apply contMDiffAt_finsetSum
  intro j _
  have hs := (roughExpr A h x j).smoothAt A.closed (patchOpen E E x)
    inter_subset_left f (patch_self E E x)
  exact hs.mul ((E.transition p x (Pi.single j 1) i x ⟨hx.2,E.covers x⟩).contMDiffAt
    (((E.opened p).inter (E.opened x)).mem_nhds ⟨hx.2,E.covers x⟩))

def roughMap (A : Data E) (h : Remainder A) : Psi.Action E E where
  toFun f := ⟨_,roughSmooth A h f⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    apply (E.coord x x).injective
    change _ = E.coord x x (roughLaplacian A.g A.D f.val x + roughLaplacian A.g A.D g.val x)
    rw [map_add]
    funext i
    exact ((roughExpr A h x i).linear A.closed (patch_self E E x)
      (patch_self E E x).1 f g 1).1
  map_smul' c f := by
    apply Subtype.ext
    funext x
    apply (E.coord x x).injective
    change _ = E.coord x x (c • roughLaplacian A.g A.D f.val x)
    rw [map_smul]
    funext i
    exact ((roughExpr A h x i).linear A.closed (patch_self E E x)
      (patch_self E E x).1 f f c).2

theorem roughDifferential (A : Data E) (h : Remainder A) :
    ∃ D : DifferentialOperator E E 2,
      (∀ f, (D.act f).val = roughLaplacian A.g A.D f.val) ∧
      ∀ x w i j, D.coeff x x 2 w i j =
        secondCoeff A x x w * (1 : Matrix (Fin E.rank) (Fin E.rank) ℂ) i j := by
  choose c hc he using fun p i => (h p i).coefficients
  let d := fun (p x : M) (k : ℕ) (w : Fin k → Fin M.dim) =>
    if hk : k = 2 then secondCoeff A p x (hk ▸ w) • (1 : Matrix (Fin E.rank) (Fin E.rank) ℂ)
    else Matrix.of fun i j => c p i x k w j
  refine ⟨⟨roughMap A h,d,?_,?_⟩,fun _ => rfl,?_⟩
  · intro p k _ w i j
    by_cases hk : k = 2
    · subst k
      simp only [d,dite_eq_left,Matrix.smul_apply,smul_eq_mul]
      let _ := smoothMul ℂ
      intro x hx
      exact ((secondSmooth A p w x hx.1.1).mul contMDiffAt_const).contMDiffWithinAt
    simp only [d,dite_eq_right hk,Matrix.of_apply]
    exact fun x hx => (hc p i k w j x hx).contMDiffWithinAt
  · intro p x hx f i
    have h0 := he p i f x hx
    change E.coord p x (roughLaplacian A.g A.D f.val x) i = _
    rw [sub_eq_iff_eq_add.mp h0,Finset.sum_range_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold expansion
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≠ 2 := (Finset.mem_range.mp hk).ne
      simp only [d,dite_eq_right hk',Matrix.of_apply]
    · simp [secondTerm,d, Matrix.one_apply]
  intro x w i j
  simp [d]

def Green (A : Data E) (μ : Volume A.g) : Prop :=
  ∀ f g : E.sections, Sobolev.l2Pair μ.ν A.h univ
    (roughLaplacian A.g A.D f.val) g.val = ∫ x, energyDensity A f g x ∂μ.ν.μ

theorem spectrum_of_local_formula
    (local_formula : ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E), Remainder A)
    (parts : ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g), Green A μ) :
    Spec := by
  apply spectrum_of_rough
  intro M E A μ
  obtain ⟨D,hd,hl⟩ := roughDifferential A (local_formula A)
  exact rough_of_formula A μ D hd hl (parts A μ)

section LocalConnection
variable {p x : M}

set_option backward.isDefEq.respectTransparency false in
theorem part_eq_mfderiv {K : Type} [RCLike K] (hc : Closed M)
    (hx : x ∈ chartDomain p) {f : M → K} (hf : ContMDiffAt M.model 𝓘(ℝ,K) ∞ f x)
    (i : Fin M.dim) :
    part p i f x = (@id K (mfderiv M.model 𝓘(ℝ,K) f x (chartBasis p x i))) := by
  have h : x ∈ chartDomain x := mem_extChartAt_source x
  have hr : Set.range M.model ∈ 𝓝 (extChartAt M.model x x) :=
    Filter.mem_of_superset (chartTarget hc h) (extChartAt_target_subset_range x)
  rw [partChange hc h hx hf i, basisDerivative hc hx i]
  unfold mfderiv
  rw [ite_eq_left (hf.mdifferentiableAt (by simp)), fderivWithin_of_mem_nhds hr]
  let v := part p i (extChartAt M.model x) x
  change ∑ j, v j • part x j f x =
    fderiv ℝ (writtenInExtChartAt M.model 𝓘(ℝ,K) x f) (extChartAt M.model x x) v
  have hv : v = ∑ j, v j • (Pi.single j 1 : Model M) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [hv, map_sum]
  simp only [map_smul, writtenInExtChartAt, extChartAt_model_space_eq_id]
  rfl

def localD (A : Data E) (p : M) (i : Fin M.dim) (s : Sec E) : Sec E :=
  bundleNabla A.D (fun y => chartBasis p y i) s

theorem localDSmooth (A : Data E) (i : Fin M.dim) {s : Sec E}
    (hs : E.SectionOn (operatorPatch E E p) s) :
    E.SectionOn (operatorPatch E E p) (localD A p i s) :=
  A.D.smooth _ (patchOpen E E p) s _ hs
    (ContMDiffOn.mono (chartFrame p i) fun _ hy => hy.1.1)

theorem localBasisSmooth (E : SmoothBundle M ℂ) (p : M) (j : Fin E.rank) :
    E.SectionOn (operatorPatch E E p) (basisField E p j) := by
  intro a l
  exact (E.transition a p _ l).mono fun _ h => ⟨h.2,h.1.2⟩

theorem localColumn {s : Sec E} (hs : E.SectionOn (operatorPatch E E p) s)
    (j : Fin E.rank) : ScalarOn M (operatorPatch E E p) (fun y => E.coord p y (s y) j) :=
  (hs p j).mono fun _ h => ⟨h,h.2⟩

theorem localDSum (A : Data E) (i : Fin M.dim) (hx : x ∈ operatorPatch E E p)
    (s : Fin E.rank → Sec E) (hs : ∀ j, E.SectionOn (operatorPatch E E p) (s j))
    (t : Finset (Fin E.rank)) :
    E.SectionOn (operatorPatch E E p) (fun y => ∑ j ∈ t, s j y) ∧
    localD A p i (fun y => ∑ j ∈ t, s j y) x = ∑ j ∈ t, localD A p i (s j) x := by
  have ho := patchOpen E E p
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : E.SectionOn (operatorPatch E E p) (fun _ => 0) := by
      intro a l
      simp only [map_zero,Pi.zero_apply]
      exact contMDiffOn_const
    refine ⟨hz, ?_⟩
    have he := A.D.add _ ho _ _ hz hz x hx
    simp only [add_zero] at he
    have hv := LinearMap.congr_fun he (chartBasis p x i)
    change localD A p i (fun _ => 0) x = localD A p i (fun _ => 0) x + localD A p i (fun _ => 0) x at hv
    exact add_left_cancel (hv.symm.trans (add_zero _).symm)
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    constructor
    · intro a l
      simp only [map_add,Pi.add_apply]
      exact ((hs j) a l).add (ih.1 a l)
    rw [← ih.2]
    unfold localD bundleNabla covD
    rw [A.D.add _ ho _ _ (hs j) ih.1 x hx]
    rfl

def matrixTerm (A : Data E) (p : M) (i : Fin M.dim) (l : Fin E.rank) (s : Sec E) (x : M) :=
  ∑ j, E.coord p x (localD A p i (basisField E p j) x) l * E.coord p x (s x) j

theorem localDFormula (A : Data E) (i : Fin M.dim) (l : Fin E.rank)
    {s : Sec E} (hs : E.SectionOn (operatorPatch E E p) s) (hx : x ∈ operatorPatch E E p) :
    E.coord p x (localD A p i s x) l =
      part p i (fun y => E.coord p y (s y) l) x + matrixTerm A p i l s x := by
  let _ := smoothMul ℂ
  let u (j : Fin E.rank) (y : M) := E.coord p y (s y) j • basisField E p j y
  have hu (j : Fin E.rank) : E.SectionOn (operatorPatch E E p) (u j) := by
    intro a k
    simp only [u,map_smul,Pi.smul_apply,smul_eq_mul]
    exact ((localColumn hs j).mono inter_subset_left).mul (localBasisSmooth E p j a k)
  have he : s = fun y => ∑ j, u j y := by
    funext y
    apply (E.coord p y).injective
    rw [map_sum]
    ext k
    simp [u,Finset.sum_apply,Pi.single_apply,basisField]
  have ho := patchOpen E E p
  have hc (j : Fin E.rank) : localD A p i (u j) x =
      part p i (fun y => E.coord p y (s y) j) x • basisField E p j x +
      E.coord p x (s x) j • localD A p i (basisField E p j) x := by
    rw [part_eq_mfderiv A.closed hx.1.1 ((localColumn hs j x hx).contMDiffAt (ho.mem_nhds hx))]
    exact A.D.leibniz _ ho _ _ (localColumn hs j) (localBasisSmooth E p j) x hx _
  conv => lhs; rw [he, (localDSum A i hx u hu Finset.univ).2]
  simp only [map_sum, Finset.sum_apply,hc,map_add,Pi.add_apply,map_smul,Pi.smul_apply,
    smul_eq_mul,Finset.sum_add_distrib]
  congr 1
  · simp [basisField,Pi.single_apply]
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem globalLocal (p : M) (s : E.sections) :
    E.SectionOn (operatorPatch E E p) s.val :=
  fun a l => (s.property a l).mono fun _ h => ⟨mem_univ _,h.2⟩

theorem matrixExpr (A : Data E) (i : Fin M.dim) (l : Fin E.rank)
    {m : ℕ} {s : E.sections → Sec E}
    (hs : ∀ j, Expr E p (operatorPatch E E p) m (fun f y => E.coord p y (s f y) j)) :
    Expr E p (operatorPatch E E p) m (fun f => matrixTerm A p i l (s f)) := by
  unfold matrixTerm
  exact Expr.sum _ fun j _ => (hs j).mul (fun x hx =>
    (localColumn (localDSmooth A i (localBasisSmooth E p j)) l x hx).contMDiffAt
      ((patchOpen E E p).mem_nhds hx))

theorem localDExpr (A : Data E) (p : M) (i : Fin M.dim) (l : Fin E.rank) :
    Expr E p (operatorPatch E E p) 1 (fun f y => E.coord p y (localD A p i f.val y) l) := by
  have h (j : Fin E.rank) : Expr E p (operatorPatch E E p) 0
      (fun f y => E.coord p y (f.val y) j) := Expr.coordinates (fun _ hx => hx.1.1) j
  exact (((h l).diff A.closed (patchOpen E E p) (fun _ hx => hx.1)
    (fun _ hx => hx.1.1) i).add ((matrixExpr A i l (s := fun f => f.val) h).mono
      (by decide : 0 ≤ 1))).congr fun f _ hx => (localDFormula A i l (globalLocal p f) hx).symm


theorem localSecondExpr (A : Data E) (p : M) (w : Fin 2 → Fin M.dim) (l : Fin E.rank) :
    Expr E p (operatorPatch E E p) 1 (fun f y =>
      E.coord p y (localD A p (w 0) (localD A p (w 1) f.val) y) l -
        jetEntry E p y f w l) := by
  have ho := patchOpen E E p
  have hm := matrixExpr A (p := p) (w 1) l (m := 0) (s := fun f => f.val)
    (fun j => Expr.coordinates (fun _ hx => hx.1.1) j)
  have hn := matrixExpr A (p := p) (w 0) l (s := fun f => localD A p (w 1) f.val)
    (localDExpr A p (w 1))
  apply ((hm.diff A.closed ho (fun _ hx => hx.1) (fun _ hx => hx.1.1) (w 0)).add hn).congr
  intro f x hx
  have he : (fun y => E.coord p y (localD A p (w 1) f.val y) l) =ᶠ[𝓝 x]
      fun y => jetEntry E p y f (Fin.tail w) l + matrixTerm A p (w 1) l f.val y := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [localDFormula A _ _ (globalLocal p f) hy, jetSucc A.closed hy.1]
    have hz : (fun z => jetEntry E p z f (Fin.tail (Fin.tail w)) l) =ᶠ[𝓝 y]
        fun z => E.coord p z (f.val z) l := by
      filter_upwards [ho.mem_nhds hy] with z hz using jetZero hz.1.1 f _ l
    unfold part
    rw [(hz.comp_tendsto (symmTendsto A.closed hy.1.1)).fderiv_eq]
    rfl
  have dj := (inChart A.closed hx.1.1
    (jetSmooth A.closed hx.1 f (Fin.tail w) l)).differentiableAt (by simp)
  have dm := (inChart A.closed hx.1.1
    (hm.smoothAt A.closed ho (fun _ h => h.1) f hx)).differentiableAt (by simp)
  dsimp only
  rw [localDFormula A _ _ (localDSmooth A _ (globalLocal p f)) hx, jetSucc A.closed hx.1]
  unfold part
  rw [(he.comp_tendsto (symmTendsto A.closed hx.1.1)).fderiv_eq]
  have hd := congrArg (fun L : Model M →L[ℝ] ℂ => L (Pi.single (w 0) 1))
    (dj.hasFDerivAt.add dm.hasFDerivAt).fderiv
  dsimp only [Function.comp_def] at hd ⊢
  erw [hd]
  rw [_root_.add_apply]
  abel


def driftCoeff (A : Data E) (μ : Volume A.g) (p : M) (w : Fin 2 → Fin M.dim) (x : M) : ℂ :=
  ((densityAt μ.d p x : ℂ))⁻¹ * part p (w 0)
    (fun y => (densityAt μ.d p y : ℂ) * secondCoeff A p y w) x

theorem driftSmooth (A : Data E) (μ : Volume A.g) (w : Fin 2 → Fin M.dim)
    (hx : x ∈ chartDomain p) :
    ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (driftCoeff A μ p w) x := by
  let _ := smoothMul ℂ
  have hd : ContMDiffAt M.model 𝓘(ℝ, ℂ) ∞ (fun y => (densityAt μ.d p y : ℂ)) x :=
    densityAtSmooth (K := ℂ) μ.d hx
  have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (densityAt μ.d p x : ℂ) :=
    contDiffAt_id.inv (Complex.ofReal_ne_zero.mpr (μ.d.positive x _).ne')
  exact (hi.contMDiffAt.comp x hd).mul (partSmooth A.closed hx
    (hd.mul (secondSmooth A p w x hx)) (w 0))

def chartLap (A : Data E) (μ : Volume A.g) (p : M) (s : Sec E) (x : M) : E.fiber x :=
  ∑ w : Fin 2 → Fin M.dim,
    (secondCoeff A p x w • localD A p (w 0) (localD A p (w 1) s) x +
    driftCoeff A μ p w x • localD A p (w 1) s x)

def ChartFormula (A : Data E) (μ : Volume A.g) : Prop :=
  ∀ p (f : E.sections) x, x ∈ operatorPatch E E p →
    roughLaplacian A.g A.D f.val x = chartLap A μ p f.val x

theorem remainder_of_chart (A : Data E) (μ : Volume A.g) (h : ChartFormula A μ) :
    Remainder A := by
  intro p l
  have he (w : Fin 2 → Fin M.dim) := ((localSecondExpr A p w l).mul
    (fun y hy => secondSmooth A p w y hy.1.1)).add
    ((localDExpr A p (w 1) l).mul (fun _ hy => driftSmooth A μ w hy.1.1))
  apply (Expr.sum Finset.univ (fun w _ => he w)).congr
  intro f x hx
  simp only [h p f x hx,chartLap,secondTerm,map_sum,Finset.sum_apply,map_add,Pi.add_apply,
    map_smul,Pi.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  ring


theorem realContraction (g : RiemannianMetric M) (x : M) (b c : Frame M x)
    (B : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ) :
    ∑ i, ∑ j, (gram g x b)⁻¹ i j * B (b i) (b j) =
    ∑ i, ∑ j, (gram g x c)⁻¹ i j * B (c i) (c j) := by
  let G : LinearMap.BilinForm ℝ (Tangent M x) := g.g x
  have hn : G.Nondegenerate := by
    constructor <;> intro v hv <;> exact Classical.byContradiction fun h => (g.positive x v h).ne' (hv v)
  let T := (G.toDual hn).symm.toLinearMap.comp B
  have ht (e : Frame M x) : LinearMap.trace ℝ _ T =
      ∑ i, ∑ j, (gram g x e)⁻¹ i j * B (e i) (e j) := by
    have hg : (gram g x e).PosDef :=
      SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef (g.g x) (g.symm x) (g.positive x) e
    let C := Matrix.of fun i j => B (e j) (e i)
    have he : gram g x e * LinearMap.toMatrix e e T = C := by
      ext i j : 1
      have h : G (T (e j)) (e i) = B (e j) (e i) :=
        LinearMap.BilinForm.apply_toDual_symm_apply (hB := hn) _ _
      change _ = B (e j) (e i)
      rw [← h,show G (T (e j)) (e i) = g.g x (e i) (T (e j)) from g.symm x _ _]
      conv => rhs; rw [← e.sum_repr (T (e j))]
      simp only [Matrix.mul_apply,Geometry.gram,Matrix.of_apply,LinearMap.toMatrix_apply,
        map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hm : LinearMap.toMatrix e e T = (gram g x e)⁻¹ * C := by
      rw [← he,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
        Matrix.one_mul]
    rw [LinearMap.trace_eq_matrix_trace ℝ e,hm]
    simp [Matrix.trace,Matrix.mul_apply,C]
  exact (ht b).symm.trans (ht c)

theorem contraction (g : RiemannianMetric M) (x : M) (b c : Frame M x)
    (B : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℂ) :
    ∑ i, ∑ j, ((gram g x b)⁻¹ i j : ℂ) * B (b i) (b j) =
    ∑ i, ∑ j, ((gram g x c)⁻¹ i j : ℂ) * B (c i) (c j) := by
  have h (L : ℂ →ₗ[ℝ] ℝ) := realContraction g x b c ((LinearMap.llcomp ℝ (Tangent M x) ℂ ℝ L).comp B)
  apply Complex.ext
  · simpa [Complex.re_sum] using h Complex.reLm
  · simpa [Complex.im_sum] using h Complex.imLm


theorem covD_add (A : Data E) (f : Sec E) (x : M) (u v : Tangent M x) :
    covD A.D f x (u + v) = covD A.D f x u + covD A.D f x v :=
  map_add (A.D.D f x) _ _

theorem covD_smul (A : Data E) (f : Sec E) (x : M) (a : ℝ) (u : Tangent M x) :
    covD A.D f x (a • u) = (a : ℂ) • covD A.D f x u :=
  map_smul (A.D.D f x) a u

def energyForm (A : Data E) (f g : Sec E) (x : M) :
    Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℂ := by
  refine LinearMap.mk₂ ℝ (fun u v => A.h.h x (covD A.D f x u) (covD A.D g x v)) ?_ ?_ ?_ ?_
  · intro u v w
    rw [covD_add A,A.h.add]
  · intro a u v
    rw [covD_smul A,A.h.linear,Complex.real_smul]
  · intro u v w
    rw [covD_add A,A.h.hermitian,A.h.add,star_add,← A.h.hermitian,← A.h.hermitian]
  · intro a u v
    rw [covD_smul A,A.h.hermitian,A.h.linear,star_mul,← A.h.hermitian,Complex.star_def,
      Complex.conj_ofReal,Complex.real_smul,mul_comm]

theorem chartEnergy (A : Data E) (f g : E.sections) (p x : M) :
    ∑ i, ∑ j, ((gram A.g x (chartBasis p x))⁻¹ i j : ℂ) *
      A.h.h x (localD A p i f.val x) (localD A p j g.val x) = energyDensity A f g x :=
  contraction A.g x (chartBasis p x) (basis x) (energyForm A f.val g.val x)


def fluxForm (A : Data E) (f g : Sec E) (χ : M → ℂ) (x : M) :
    Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℂ := by
  refine LinearMap.mk₂ ℝ (fun u v => (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) χ x u)) *
    A.h.h x (covD A.D f x v) (g x)) ?_ ?_ ?_ ?_
  · intro u v w
    rw [map_add]
    exact add_mul (R := ℂ) _ _ _
  · intro a u v
    rw [map_smul,Complex.real_smul]
    exact mul_assoc (a : ℂ) _ _
  · intro u v w
    rw [covD_add A,A.h.add,mul_add]
  · intro a u v
    rw [covD_smul A,A.h.linear,Complex.real_smul,mul_left_comm]

def flux (A : Data E) (f g : E.sections) (χ : M → ℂ) (x : M) : ℂ :=
  ∑ i, ∑ j, ((gram A.g x (basis x))⁻¹ i j : ℂ) *
    fluxForm A f.val g.val χ x (basis x i) (basis x j)

theorem part_mul (hc : Closed M) (hx : x ∈ chartDomain p) (i : Fin M.dim)
    {f g : M → ℂ} (hf : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ f x)
    (hg : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ g x) :
    part p i (fun y => f y * g y) x = f x * part p i g x + part p i f x * g x := by
  have df := (inChart hc hx hf).differentiableAt (by simp)
  have dg := (inChart hc hx hg).differentiableAt (by simp)
  have he := congrArg (fun L : Model M →L[ℝ] ℂ => L (Pi.single i 1))
    (df.hasFDerivAt.mul dg.hasFDerivAt).fderiv
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Function.comp_apply, (extChartAt M.model p).left_inv hx] at he
  rw [mul_comm (part p i f x)]
  exact he


def current (A : Data E) (μ : Volume A.g) (p : M) (f g : E.sections)
    (χ : M → ℂ) (w : Fin 2 → Fin M.dim) (y : M) :=
  χ y * (((densityAt μ.d p y : ℂ) * secondCoeff A p y w) *
    A.h.h y (localD A p (w 1) f.val y) (g.val y))

theorem currentSmooth (A : Data E) (μ : Volume A.g) (f g : E.sections)
    {χ : M → ℂ} (w : Fin 2 → Fin M.dim) (hx : x ∈ operatorPatch E E p)
    (hχ : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ χ x) :
    ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (current A μ p f g χ w) x := by
  let _ := smoothMul ℂ
  have h := A.h.smooth _ (patchOpen E E p) _ _ (localDSmooth A (w 1) (globalLocal p f))
    (globalLocal p g)
  exact hχ.mul (((densityAtSmooth (K := ℂ) μ.d hx.1.1).mul
    (secondSmooth A p w x hx.1.1)).mul ((h x hx).contMDiffAt ((patchOpen E E p).mem_nhds hx)))

def contribution (A : Data E) (μ : Volume A.g) (p : M) (f : E.sections)
    (w : Fin 2 → Fin M.dim) (x : M) : E.fiber x :=
  secondCoeff A p x w • localD A p (w 0) (localD A p (w 1) f.val) x +
    driftCoeff A μ p w x • localD A p (w 1) f.val x

theorem currentPart (A : Data E) (μ : Volume A.g) (f g : E.sections)
    {χ : M → ℂ} (w : Fin 2 → Fin M.dim) (hx : x ∈ operatorPatch E E p)
    (hχ : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ χ x) :
    part p (w 0) (current A μ p f g χ w) x = (densityAt μ.d p x : ℂ) *
      (χ x * (A.h.h x (contribution A μ p f w x) (g.val x) +
        secondCoeff A p x w * A.h.h x (localD A p (w 1) f.val x) (localD A p (w 0) g.val x)) +
      secondCoeff A p x w * fluxForm A f.val g.val χ x
        (chartBasis p x (w 0)) (chartBasis p x (w 1))) := by
  let _ := smoothMul ℂ
  have ho := patchOpen E E p
  have hs := localDSmooth A (w 1) (globalLocal p f)
  have ht := globalLocal p g
  have hh := (A.h.smooth _ ho _ _ hs ht x hx).contMDiffAt (ho.mem_nhds hx)
  have hd := (densityAtSmooth (K := ℂ) μ.d hx.1.1).mul (secondSmooth A p w x hx.1.1)
  have hm := A.metric _ ho _ _ hs ht x hx (chartBasis p x (w 0))
  have hz : (densityAt μ.d p x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (μ.d.positive x _).ne'
  unfold current
  erw [part_mul A.closed hx.1.1 _ hχ (hd.mul hh),part_mul A.closed hx.1.1 _ hd hh,
    part_eq_mfderiv A.closed hx.1.1 hh, hm,part_eq_mfderiv A.closed hx.1.1 hχ,
    contribution,A.h.add,A.h.linear,A.h.linear,driftCoeff]
  simp only [Pi.mul_def,fluxForm,LinearMap.mk₂_apply,localD,bundleNabla]
  field_simp
  ring!


theorem negativeContraction (A : Data E) (p x : M)
    (B : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℂ) :
    ∑ w : Fin 2 → Fin M.dim, secondCoeff A p x w *
      B (chartBasis p x (w 0)) (chartBasis p x (w 1)) =
    -(∑ i, ∑ j, ((gram A.g x (basis x))⁻¹ i j : ℂ) * B (basis x i) (basis x j)) := by
  rw [← contraction A.g x (chartBasis p x) (basis x) B]
  let F := fun t : Fin M.dim × Fin M.dim =>
    ((gram A.g x (chartBasis p x))⁻¹ t.1 t.2 : ℂ) *
      B (chartBasis p x t.1) (chartBasis p x t.2)
  rw [← Fintype.sum_prod_type F,← Equiv.sum_comp (finTwoArrowEquiv (Fin M.dim)) F,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun w _ => neg_mul _ _

theorem currentSum (A : Data E) (μ : Volume A.g) (f g : E.sections)
    {χ : M → ℂ} (hx : x ∈ operatorPatch E E p)
    (hχ : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ χ x) :
    ∑ w : Fin 2 → Fin M.dim, part p (w 0) (current A μ p f g χ w) x =
      (densityAt μ.d p x : ℂ) *
        (χ x * (A.h.h x (chartLap A μ p f.val x) (g.val x) - energyDensity A f g x)
          - flux A f g χ x) := by
  have he : ∑ w : Fin 2 → Fin M.dim, secondCoeff A p x w *
      A.h.h x (localD A p (w 1) f.val x) (localD A p (w 0) g.val x) =
      -energyDensity A f g x := by
    refine (negativeContraction A p x (energyForm A f.val g.val x).flip).trans ?_
    apply congrArg Neg.neg
    rw [Finset.sum_comm]
    have hg : (gram A.g x (basis x)).PosDef :=
      SmoothManifolds.MetricVolumeResults.bilinear_gram_posDef
        (A.g.g x) (A.g.symm x) (A.g.positive x) (basis x)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h : (gram A.g x (basis x))⁻¹ j i = (gram A.g x (basis x))⁻¹ i j :=
      hg.inv.isHermitian.apply i j
    rw [h]
    rfl
  let L : E.fiber x →ₗ[ℂ] ℂ :=
    { toFun := fun u => A.h.h x u (g.val x)
      map_add' := fun u v => A.h.add x u v _
      map_smul' := fun a u => A.h.linear x a u _ }
  have hh : ∑ w, A.h.h x (contribution A μ p f w x) (g.val x) =
      A.h.h x (chartLap A μ p f.val x) (g.val x) :=
    (map_sum L (fun w => contribution A μ p f w x) Finset.univ).symm
  simp only [fun w => currentPart A μ f g w hx hχ, ← Finset.mul_sum,Finset.sum_add_distrib]
  rw [hh,he,negativeContraction]
  simp only [flux,sub_eq_add_neg]


theorem rawIntegral (A : Data E) (μ : Volume A.g) (p : M) (F q : M → ℂ)
    (hf : ∀ x ∉ chartDomain p, F x = 0)
    (he : ∀ x ∈ chartDomain p, (densityAt μ.d p x : ℂ) * F x = q x)
    (hi : Integrable (chartLift p q)) :
    Integrable F μ.ν.μ ∧ (∫ x, F x ∂μ.ν.μ) = raw p q := by
  let G := chartLift p q ∘ (WithLp.ofLp : Eucl M → Model M)
  have hp := PiLp.volume_preserving_ofLp (Fin M.dim)
  have hi' : Integrable G := (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hg : ∀ y ∉ (Sobolev.chart p).target, G (WithLp.toLp 2 y) = 0 := by
    intro y hy
    exact Set.indicator_of_notMem hy _
  have h : ∀ x ∈ (Sobolev.chart p).source,
      (Sobolev.rho μ.d p x : ℂ) * F x = G (WithLp.toLp 2 (Sobolev.chart p x)) := by
    intro x hx
    change _ = chartLift p q (extChartAt M.model p x)
    rw [liftAt _ hx,rho_adapted μ.d p hx]
    exact he x hx
  obtain ⟨hiF,eq⟩ := density_integral A.closed μ.ν p F G hf hg h hi'
  exact ⟨hiF,eq.trans (hp.integral_comp (MeasurableEquiv.toLp 2 (Sobolev.X M)).symm.measurableEmbedding
    (chartLift p q))⟩


theorem flux_vanish (A : Data E) (f g : E.sections) {χ : M → ℂ} (hx : x ∉ tsupport χ) :
    flux A f g χ x = 0 := by
  have h : χ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hd := h.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℂ))
  rw [mfderiv_const,ContinuousLinearMap.comp_zero] at hd
  have hz (u : Tangent M x) : @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) χ x u) = 0 := by rw [hd]; rfl
  simp only [flux,fluxForm,LinearMap.mk₂_apply,hz,zero_mul,mul_zero,Finset.sum_const_zero]

def localError (A : Data E) (μ : Volume A.g) (p : M) (f g : E.sections)
    (χ : M → ℂ) (x : M) :=
  χ x * (A.h.h x (chartLap A μ p f.val x) (g.val x) - energyDensity A f g x)
    - flux A f g χ x

theorem localGreen (A : Data E) (μ : Volume A.g) (p : M) (f g : E.sections)
    {χ : M → ℂ} (hχ : ContMDiff M.model 𝓘(ℝ,ℂ) ∞ χ)
    (hs : tsupport χ ⊆ operatorPatch E E p) :
    Integrable (localError A μ p f g χ) μ.ν.μ ∧
    (∫ x, localError A μ p f g χ x ∂μ.ν.μ) = 0 := by
  let := A.closed.1
  have hc : IsCompact (tsupport χ) := (isClosed_tsupport χ).isCompact
  have ht : tsupport χ ⊆ chartDomain p := fun _ hx => (hs hx).1.1
  have h (w : Fin 2 → Fin M.dim) : SupportedIn p (tsupport χ) (current A μ p f g χ w) :=
    ⟨hc,ht,fun y hy => currentSmooth A μ f g w (hs hy) (hχ y),
      fun y _ hy => by simp [current,image_eq_zero_of_notMem_tsupport hy]⟩
  let q (w : Fin 2 → Fin M.dim) := part p (w 0) (current A μ p f g χ w)
  have hq (w) : SupportedIn p (tsupport χ) (q w) := (h w).derivative A.closed _
  have hu := SupportedIn.sum (p := q) Finset.univ hc ht (fun w _ => hq w)
  have hz (y : M) (hy : y ∉ tsupport χ) : localError A μ p f g χ y = 0 := by
    simp only [localError,flux_vanish A f g hy,image_eq_zero_of_notMem_tsupport hy,zero_mul,sub_zero]
  have he : ∀ y ∈ chartDomain p, (densityAt μ.d p y : ℂ) * localError A μ p f g χ y =
      ∑ w, q w y := by
    intro y hy
    by_cases hb : y ∈ tsupport χ
    · exact (currentSum A μ f g (hs hb) (hχ y)).symm
    rw [hz y hb, mul_zero,hu.vanishes y hy hb]
  obtain ⟨hi,eq⟩ := rawIntegral A μ p _ _ (fun y hy => hz y (mt (@ht y) hy)) he
    (hu.integrable A.closed)
  refine ⟨hi,eq.trans ?_⟩
  rw [raw_sum A.closed (p := q) Finset.univ (fun w _ => hq w)]
  exact Finset.sum_eq_zero fun w _ => (h w).rawDerivativeZero A.closed _


theorem fluxUnity (A : Data E) (f g : E.sections) {ι : Type} [Fintype ι]
    (χ : ι → M → ℂ) (hs : ∀ i, ContMDiff M.model 𝓘(ℝ,ℂ) ∞ (χ i))
    (hu : ∀ x, ∑ i, χ i x = 1) (x : M) :
    ∑ i, flux A f g (χ i) x = 0 := by
  classical
  have hc (z : ℂ) : flux A f g (fun _ => z) x = 0 := by
    have hz (u : Tangent M x) : @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (fun _ : M => z) x u) = 0 := by rw [mfderiv_const]; rfl
    simp only [flux,fluxForm,LinearMap.mk₂_apply,hz,zero_mul,mul_zero,Finset.sum_const_zero]
  have h (t : Finset ι) : ∑ i ∈ t, flux A f g (χ i) x = flux A f g (∑ i ∈ t, χ i) x := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change 0 = flux A f g (fun _ => 0) x
      exact (hc _).symm
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi, ih]
      have ht : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (∑ j ∈ t, χ j) x := by
        rw [show (∑ j ∈ t, χ j) = fun y => ∑ j ∈ t, χ j y by ext1 y; rw [Finset.sum_apply]]
        exact contMDiffAt_finsetSum fun j _ => hs j x
      have hd := mfderiv_add ((hs i x).mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
      have he (u : Tangent M x) : @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (χ i + ∑ j ∈ t, χ j) x u) =
          @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (χ i) x u) + @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (∑ j ∈ t, χ j) x u) := by
        rw [hd]; rfl
      simp only [flux,fluxForm,LinearMap.mk₂_apply,he,
        add_mul,mul_add,Finset.sum_add_distrib]
  rw [h,show ∑ i, χ i = fun _ => 1 by ext1 y; rw [Finset.sum_apply,hu]]
  exact hc _

theorem green_of_chart (A : Data E) (μ : Volume A.g) (h : ChartFormula A μ) :
    Green A μ := by
  intro f g
  obtain ⟨P⟩ := partition_exists A.closed E
  let χ (i : Fin P.count) (y : M) := (P.cut i y : ℂ)
  have hs (i) : ContMDiff M.model 𝓘(ℝ,ℂ) ∞ (χ i) :=
    fun y => ContMDiffAt.clm_apply (contMDiffAt_const (c := Complex.ofRealCLM))
      (contMDiffOn_univ.mp (P.smooth i) y)
  have hu (x : M) : ∑ i, χ i x = 1 := by
    simp only [χ,← Complex.ofReal_sum,P.unity x (mem_univ _),Complex.ofReal_one]
  have ht (i) : tsupport (χ i) ⊆ operatorPatch E E (P.center i) := by
    have hh : tsupport (χ i) ⊆ tsupport (P.cut i) :=
      closure_mono fun x hx => fun he => hx (by simp [χ,he])
    exact fun x hx => ⟨P.subordinate i (hh hx),(P.subordinate i (hh hx)).2⟩
  let F := fun x => A.h.h x (roughLaplacian A.g A.D f.val x) (g.val x)
  have he : (fun x => F x - energyDensity A f g x) =
      fun x => ∑ i, localError A μ (P.center i) f g (χ i) x := by
    funext x
    simp only [localError, Finset.sum_sub_distrib, fluxUnity A f g χ hs hu x, sub_zero]
    conv => lhs; rw [← one_mul (F x - _),← hu x,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x ∈ tsupport (χ i)
    · simp only [F,h _ f x (ht i hx)]
    simp only [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have hl (i) := localGreen A μ (P.center i) f g (hs i) (ht i)
  have hi : Integrable F μ.ν.μ := pairInt A μ
    ⟨_,roughSmooth A (remainder_of_chart A μ h) f⟩ g
  have hj : Integrable (fun x => F x - energyDensity A f g x) μ.ν.μ := by
    rw [he]
    exact integrable_finsetSum _ (fun i _ => (hl i).1)
  have hk : Integrable (energyDensity A f g) μ.ν.μ := by
    simpa only [Pi.sub_def,sub_sub_cancel] using hi.sub hj
  simp only [Sobolev.l2Pair,Measure.restrict_univ]
  apply sub_eq_zero.mp
  change (∫ x, F x ∂μ.ν.μ) - _ = 0
  rw [← integral_sub hi hk,he,integral_finsetSum _ (fun i _ => (hl i).1)]
  exact Finset.sum_eq_zero fun i _ => (hl i).2

theorem roughAction_of_chart (A : Data E) (μ : Volume A.g) (h : ChartFormula A μ) :
    Nonempty (RoughAction A μ) := by
  obtain ⟨D,hd,hl⟩ := roughDifferential A (remainder_of_chart A μ h)
  exact rough_of_formula A μ D hd hl (green_of_chart A μ h)

theorem spectrum_of_chart
    (h : ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g),
      ChartFormula A μ) : Spec :=
  spectrum_of_rough (fun A μ => roughAction_of_chart A μ (h A μ))


theorem chartLapSmooth (A : Data E) (μ : Volume A.g) (p : M) (f : E.sections) :
    E.SectionOn (operatorPatch E E p) (chartLap A μ p f.val) := by
  let _ := smoothMul ℂ
  intro a l x hx
  apply ContMDiffAt.contMDiffWithinAt
  simp only [chartLap,map_sum,Finset.sum_apply,map_add,Pi.add_apply,map_smul,Pi.smul_apply,
    smul_eq_mul]
  apply contMDiffAt_finsetSum
  intro w _
  have h := localDSmooth A (w 1) (globalLocal p f)
  have hn := ((patchOpen E E p).inter (E.opened a)).mem_nhds hx
  exact ((secondSmooth A p w x hx.1.1.1).mul
    (((localDSmooth A (w 0) h) a l x hx).contMDiffAt hn)).add
      ((driftSmooth A μ w hx.1.1.1).mul ((h a l x hx).contMDiffAt hn))

theorem chartLapOverlap (A : Data E) (μ : Volume A.g) (p q : M) (f : E.sections)
    (x : M) (hp : x ∈ operatorPatch E E p) (hq : x ∈ operatorPatch E E q) :
    chartLap A μ p f.val x = chartLap A μ q f.val x := by
  let _ := smoothMul ℂ
  obtain ⟨b,-,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (((patchOpen E E p).inter (patchOpen E E q)).mem_nhds ⟨hp,hq⟩)
  let v := chartLap A μ p f.val x - chartLap A μ q f.val x
  obtain ⟨g,hg⟩ := extendScalarColumn E x v (fun _ => 1)
    (Filter.Eventually.of_forall fun _ => contMDiffAt_const)
  have hgx : g.val x = v := by simpa using hg.self_of_nhds
  let H (r : M) (y : M) := A.h.h y (chartLap A μ r f.val y) (g.val y)
  let d (y : M) := (densityAt μ.d p y : ℂ) * (H p y - H q y)
  have ht : tsupport b ⊆ chartDomain p := fun _ hy => (hb hy).1.1.1
  have hs (r y : M) (hy : y ∈ operatorPatch E E r) :
      ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (H r) y :=
    (A.h.smooth _ (patchOpen E E r) _ _ (chartLapSmooth A μ r f) (globalLocal r g)
      y hy).contMDiffAt ((patchOpen E E r).mem_nhds hy)
  have hd (y) (hy : y ∈ tsupport b) : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ d y := by
    unfold d
    simp only [sub_eq_add_neg,← neg_one_mul (H q _)]
    exact (densityAtSmooth (K := ℂ) μ.d (ht hy)).mul
      ((hs p y (hb hy).1).add (contMDiffAt_const.mul (hs q y (hb hy).2)))
  let χ (y : M) := (b y : ℂ) * star (d y)
  have hχ : ContMDiff M.model 𝓘(ℝ,ℂ) ∞ χ := by
    intro y
    by_cases hy : y ∈ tsupport b
    · have hc : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun z => (b z : ℂ)) y :=
        ContMDiffAt.clm_apply (contMDiffAt_const (c := Complex.ofRealCLM)) b.contMDiffAt
      exact hc.mul (smoothStar (hd y hy))
    apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [isClosed_tsupport b |>.isOpen_compl |>.mem_nhds hy] with z hz
    simp [χ,image_eq_zero_of_notMem_tsupport (show z ∉ tsupport b from hz)]
  have hc : tsupport χ ⊆ tsupport b := by
    apply closure_mono
    intro y hy
    exact fun he => hy (by simp [χ,he])
  obtain ⟨hi,hi'⟩ := localGreen A μ p f g hχ (fun _ hy => (hb (hc hy)).1)
  obtain ⟨hj,hj'⟩ := localGreen A μ q f g hχ (fun _ hy => (hb (hc hy)).2)
  let F (y) := localError A μ p f g χ y - localError A μ q f g χ y
  have he (y : M) : F y = χ y * (H p y - H q y) := by
    unfold F localError H
    ring
  have hz (y : M) (hy : y ∉ tsupport b) : χ y = 0 := by
    simp [χ,image_eq_zero_of_notMem_tsupport hy]
  have hs' : SupportedIn p (tsupport b) (fun y => d y * χ y) :=
    ⟨b.hasCompactSupport,ht,fun y hy => (hd y hy).mul (hχ y),
      fun y _ hy => by rw [hz y hy,mul_zero]⟩
  have hh : (∫ y, F y ∂μ.ν.μ) = raw p (fun y => d y * χ y) := by
    refine (rawIntegral A μ p F _ ?_ ?_ (hs'.integrable A.closed)).2
    · intro y hy
      rw [he,hz y (mt (@ht y) hy),zero_mul]
    intro y _
    rw [he]
    unfold d
    ring
  have hzero : d x = 0 := by
    apply raw_detect A.closed hp.1.1 b ht hd
    change raw p (fun y => d y * χ y) = 0
    rw [← hh]
    unfold F
    rw [integral_sub hi hj,hi',hj',sub_zero]
  have hden : (densityAt μ.d p x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (μ.d.positive x _).ne'
  have heq : H p x - H q x = 0 := (mul_eq_zero.mp hzero).resolve_left hden
  apply sub_eq_zero.mp
  change v = 0
  by_contra hv
  have hpos := A.h.positive x v hv
  have hpair : A.h.h x v v = 0 := by
    apply Eq.trans (show A.h.h x v v = A.h.h x v (g.val x) by rw [hgx])
    unfold v
    rw [sub_eq_add_neg,← neg_one_smul ℂ (chartLap A μ q f.val x),A.h.add,A.h.linear,
      neg_one_mul,← sub_eq_add_neg]
    exact heq
  rw [hpair,map_zero] at hpos
  exact lt_irrefl _ hpos

theorem chartFormula_of_center (A : Data E) (μ : Volume A.g)
    (center : ∀ (f : E.sections) (x : M),
      roughLaplacian A.g A.D f.val x = chartLap A μ x f.val x) :
    ChartFormula A μ := by
  intro p f x hx
  exact (center f x).trans (chartLapOverlap A μ x p f x (patch_self E E x) hx)

theorem spectrum_of_center
    (center : ∀ {M : Manifold} {E : SmoothBundle M ℂ} (A : Data E) (μ : Volume A.g)
      (f : E.sections) (x : M), roughLaplacian A.g A.D f.val x = chartLap A μ x f.val x) :
    Spec :=
  spectrum_of_chart (fun A μ => chartFormula_of_center A μ (center A μ))

/-- Locality allows the inner coordinate derivative to be replaced on the
whole patch before the outer covariant derivative is evaluated. -/
private lemma centeredSecond (A : Data E) (f : E.sections) (x : M) (i j : Fin M.dim) :
    covD A.D (bundleNabla A.D (coordField x j) f.val) x (basis x i) =
      localD A x i (localD A x j f.val) x := by
  have he (y : M) (hy : y ∈ operatorPatch E E x) :
      bundleNabla A.D (coordField x j) f.val y = localD A x j f.val y := by
    unfold localD bundleNabla
    rw [HeatCoordinateConnection.coord_eq x j y hy.1.1]
  have ht := localDSmooth A j (globalLocal x f)
  have hs : E.SectionOn (operatorPatch E E x) (bundleNabla A.D (coordField x j) f.val) := by
    intro a l
    apply (ht a l).congr
    intro y hy
    rw [he y hy.1]
  have hd := A.D.locality _ (patchOpen E E x) _ _ hs ht he x (patch_self E E x)
  change _ = covD A.D (localD A x j f.val) x (chartBasis x x i)
  rw [HeatCoordinateConnection.center]
  exact LinearMap.congr_fun hd _

private lemma covD_sum_basis (A : Data E) (f : Sec E) (x : M) (c : Fin M.dim → ℝ) :
    covD A.D f x (∑ k, c k • basis x k) = ∑ k, (c k : ℂ) • localD A x k f x := by
  have he : covD A.D f x (∑ k, c k • basis x k) = ∑ k, covD A.D f x (c k • basis x k) :=
    map_sum (A.D.D f x) (fun k => c k • basis x k) Finset.univ
  rw [he]
  simp only [covD_smul A, localD, bundleNabla, HeatCoordinateConnection.center]

private lemma contractDrift {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    (H : ι → ι → ℝ) (Γ : ι → ι → ι → ℝ) (d : ι → ι → ℂ) (v : ι → V)
    (h : ∀ k, ∑ i, d i k = ((∑ i, ∑ j, H i j * Γ k i j : ℝ) : ℂ)) :
    ∑ i, ∑ k, d i k • v k =
      ∑ i, ∑ j, (H i j : ℂ) • (∑ k, (Γ k i j : ℂ) • v k) := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h, Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The first derivative term from the volume density equals the
Levi-Civita correction in the negative trace of the Hessian. -/
theorem chartDrift (A : Data E) (μ : Volume A.g) (f : Sec E) (x : M) :
    ∑ i, ∑ k, driftCoeff A μ x ![i,k] x • localD A x k f x =
      ∑ i, ∑ j, ((gram A.g x (basis x))⁻¹ i j : ℂ) •
        covD A.D f x (leviCivita A.g (coordField x j) x (basis x i)) := by
  obtain ⟨hb, -, hc⟩ := HeatCoordinateConnection.centeredConnection A μ x
  let G := fun y => gram A.g y (chartBasis x y)
  let H := (G x)⁻¹
  let Γ := fun k i j => ∑ l, H k l *
    ((part x i (fun y => G y j l) x + part x j (fun y => G y l i) x -
      part x l (fun y => G y i j) x) / 2)
  have hg : chartBasis x x = basis x := DFunLike.ext _ _ hb
  have hΓ (i j) : leviCivita A.g (coordField x j) x (basis x i) =
      ∑ k, Γ k i j • basis x k := hc i j
  simp only [hΓ, covD_sum_basis]
  rw [← hg]
  exact contractDrift H Γ (fun i k => driftCoeff A μ x ![i,k] x)
    (fun k => localD A x k f x) (volumeDrift A μ x)

/-- The geometric rough Laplacian is the volume divergence expression
in the chart centered at the evaluation point. -/
theorem roughLaplacian_center (A : Data E) (μ : Volume A.g) (f : E.sections) (x : M) :
    roughLaplacian A.g A.D f.val x = chartLap A μ x f.val x := by
  let F := fun w => contribution A μ x f w x
  change _ = ∑ w, F w
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin M.dim)).symm F, Fintype.sum_prod_type]
  have hb : chartBasis x x = basis x := DFunLike.ext _ _ (HeatCoordinateConnection.center x)
  simp only [F, contribution, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, secondCoeff, hb, neg_smul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, chartDrift, roughLaplacian, centeredSecond,
    smul_sub, Finset.sum_sub_distrib]
  abel

/-- The self-adjoint operator with this weak graph and the compact
inverses of all admissible shifts, in any presentation of L². -/
theorem exists_resolution (Q : Presentation A μ H) (P : Sobolev.Partition E univ) :
    Nonempty (Resolution Q P) := by
  have h := chartFormula_of_center A μ (roughLaplacian_center A μ)
  obtain ⟨B⟩ := roughAction_of_chart A μ h
  obtain ⟨Z⟩ := chartZero Q P
  exact resolve Z B.addPotential

/-- The spectral basis and estimates used in GEO-12, C03.01. -/
theorem exists_basis : Spec := spectrum_of_center roughLaplacian_center

end LocalConnection
end IndexGeometry.GEO12.Heat.Spectrum
