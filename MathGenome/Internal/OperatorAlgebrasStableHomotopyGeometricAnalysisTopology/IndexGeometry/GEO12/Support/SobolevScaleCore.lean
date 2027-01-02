import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevEmbedding
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C01_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14ReflexiveExamples
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SobolevScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ClosedDuality

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace IndexGeometry.GEO12.Sobolev.Scale
open JointExpansions.AN19 JointExpansions.AN19.ClosedDuality

theorem coreTransport : Specs.IndexGeometry.GEO12.SobolevScale.transport := by
  intro M E P d C h
  obtain ⟨F, hact, hs⟩ := h
  have hall : ∀ w : DistributionSection C.B, ScalarRange C w := by
    intro w i j φ _
    exact ⟨w.val i j φ, Complex.ext rfl rfl⟩
  let f := F.trans (Equiv.subtypeUnivEquiv hall)
  let e : ∀ s, Space d P s ≃ ClosedSobolev C.B s :=
    fun s => Equiv.subtypeEquiv f (hs s).1
  refine ⟨e, fun s u => ⟨hact u.val, (hs s).2 u (e s u) rfl⟩, ?_⟩
  intro s
  let c := fun u => coords C.L (e s u)
  have hr : range (coords (B := C.B) (s := s) C.L) = range c := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(e s).symm x, by simp [c]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨e s x,rfl⟩
  obtain ⟨hi,V,hV,hR⟩ := ClosedDuality.complete C.B s C.L
  refine ⟨hi.comp (e s).injective, ⟨V,hV,hR.trans hr⟩, ?_, ?_⟩
  · intro u ε hε
    obtain ⟨v,hv,hclose⟩ := (ClosedDuality.density C.B s C.L).2 (e s u) ε hε
    exact ⟨(e s).symm v, by simpa using hv, by simpa using hclose⟩
  · intro G μ
    obtain ⟨D, ⟨b,hb,hbound⟩,hlin,hpair⟩ := ClosedDuality.duality G μ s C.L
    let changeRange : ↥(range (coords (B := C.B) (s := s) C.L)) ≃ ↥(range c) :=
      Equiv.subtypeEquivRight (fun y => Set.ext_iff.mp hr y)
    refine ⟨((e (-s)).trans D).trans changeRange, ⟨b,hb,?_⟩, ?_, ?_⟩
    · intro v
      rw [ClosedDuality.norm]
      exact hbound (e (-s) v)
    · exact fun v w z a => hlin _ _ _ a
    · exact fun u v => hpair (e s u) (e (-s) v)

end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale

private theorem lowerWeight {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    {d : PositiveDensity M} {U : Set M} (P : Partition E U)
    {s t : ℝ} (hst : s ≤ t) (u : Distribution E d U) (j : Fin P.count) (i : Fin E.rank)
    (h : MemLp (weighted P t u j i) 2 volume) :
    MemLp (weighted P s u j i) 2 volume ∧
    eLpNorm (weighted P s u j i) 2 volume ≤ eLpNorm (weighted P t u j i) 2 volume := by
  let w : X M → ℝ := fun ξ => 1 + ∑ l, ξ l ^ 2
  have h1 (ξ : X M) : 1 ≤ w ξ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hp (ξ) := lt_of_lt_of_le zero_lt_one (h1 ξ)
  have hw : Continuous w := by unfold w; fun_prop
  have hm : AEStronglyMeasurable (weighted P s u j i) volume := by
    have hc : Continuous (fun ξ => ((w ξ ^ (s / 2 - t / 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hw.rpow_const fun ξ => Or.inl (hp ξ).ne')
    have he : weighted P s u j i = fun ξ =>
        ((w ξ ^ (s / 2 - t / 2) : ℝ) : ℂ) * weighted P t u j i ξ := by
      funext ξ
      rw [Real.rpow_sub (hp ξ), Complex.ofReal_div]
      unfold weighted
      rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (hp ξ) (t / 2)).ne')]
    rw [he]
    exact hc.aestronglyMeasurable.mul h.aestronglyMeasurable
  have hle (ξ) : ‖weighted P s u j i ξ‖ ≤ ‖weighted P t u j i ξ‖ := by
    simp only [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [abs_of_pos (Real.rpow_pos_of_pos (hp ξ) _), abs_of_pos (Real.rpow_pos_of_pos (hp ξ) _)]
    exact Real.rpow_le_rpow_of_exponent_le (h1 ξ) (div_le_div_of_nonneg_right hst (by norm_num))
  exact ⟨h.mono hm (Filter.Eventually.of_forall hle), eLpNorm_mono hm hle⟩

theorem coreInclusion : Specs.IndexGeometry.GEO12.SobolevScale.inclusion := by
  intro M K _ E d U P s t hst
  constructor
  · rintro u ⟨ho,hc,hi,h⟩
    exact ⟨ho,hc,hi,fun j i => (lowerWeight P hst u j i (h j i)).1⟩
  · rintro u ⟨_,_,_,h⟩
    apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (by exact bot_le) (lowerWeight P hst u j i (h j i)).2 _

end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
open JointExpansions.AN19 JointExpansions.AN19.ClosedDuality
open JointExpansions.AN19.CoordinateSobolev
open JointExpansions.AN19.SobolevCore
open P102.U4 (WholeTests testToSchwartz SmoothChart)
open JointAnalysis.AN11 (localize_spec)
open private synth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
variable {n r : ℕ} {A : SmoothAtlas n} {i j : A.Index} {s : ℝ}

/-- A single localized L² bound suffices for this chart change. The original
distribution need not yet have the claimed order on the rest of the chart. -/
private theorem movePiece (B : FrameBundle A r) (a b : Fin r)
    (χ : TestSpace (JointExpansions.AN19.patch A i))
    (θ : TestSpace (JointExpansions.AN19.patch A j))
    (u : DistributionSpace (JointExpansions.AN19.patch A j))
    {g : Hilbert n} (hg : Piece s u θ g) (φ : WholeTests n ℂ) :
    synth s (block s B a b χ (larger θ) g) (testToSchwartz n ℂ φ) =
      u (moveTest B i j a b (partTest χ θ φ) (part_supp χ θ φ)) := by
  let F := changeChart A j i
  let c := frameCut B a b χ (larger θ)
  let q := localMul (F.transportTest c) (φ ∘ F.invFun)
    (φ.contDiff.comp_contDiffOn F.inv_smooth)
  let ψ : WholeTests n ℂ := ⟨q, q.contDiff, q.hasCompactSupport, subset_univ _⟩
  refine ((pull_operator F c s).choose_spec.2 g _).trans ((hg ψ).trans ?_)
  erw [(localize_spec u θ).2 ψ]
  congr 1
  apply TestFunction.ext
  intro y
  change F.transportTest c y * φ (transition A i j y) * θ y = _
  rw [moveTest_eq, SmoothChart.transportTest_apply, SmoothChart.transportFunction]
  change (overlap A i j).indicator (fun z =>
    absJacobian (transition A i j) z • c (transition A i j z)) y * _ * _ = _
  by_cases hy : y ∈ overlap A i j
  · rw [indicator_of_mem hy, indicator_of_mem hy, Complex.real_smul]
    have hx := transition_mem i j hy
    change _ * (crossCut χ (larger θ) (transition A i j y) *
      B.S i j (transition A j i (transition A i j y)) a b) * _ * _ =
      _ * (φ (transition A i j y) * crossCut χ θ (transition A i j y)) * _
    rw [cross_apply, cross_apply, indicator_of_mem hx, indicator_of_mem hx, transition_inv i j y hy]
    by_cases ht : y ∈ tsupport θ
    · rw [larger_eq θ y ht]
      ring
    · simp [image_eq_zero_of_notMem_tsupport ht]
  · simp only [indicator_of_notMem hy, zero_mul]

theorem finiteLocalization_iff {B : FrameBundle A r} (L : FiniteLocalization A)
    (w : DistributionSection B) :
    memManifoldLocalSobolev s w ↔ ∀ k b, MemLp
      (sobolevWeight s (localizedFourier (w.val (L.idx k) b) (L.cut k))) 2 volume := by
  refine ⟨fun h k b => h _ b _, ?_⟩
  intro h i a χ
  let g := fun k b => (h k b).toLp _
  let z := ∑ k, ∑ b, block s B a b χ (larger (L.cut k)) (g k b)
  suffices hz : Piece s (w.val i a) χ z from hz.raw.choose
  intro φ
  unfold z
  erw [synth_sum, (localize_spec _ χ).2 φ, ← part_sum L χ φ, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [synth_sum, glue_move w i (L.idx k) a _ (part_supp χ (L.cut k) φ)]
  exact Finset.sum_congr rfl fun b _ =>
    movePiece B a b χ (L.cut k) _ (piece_raw _ _ (h k b)) φ

end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
open JointExpansions.AN19 JointExpansions.AN19.ClosedDuality JointExpansions.AN19.SobolevCore
variable {n r : ℕ} {A : SmoothAtlas n}

def relocalize (B : FrameBundle A r) (s : ℝ) (L J : FiniteLocalization A) :
    Ambient L r →L[ℝ] Ambient J r where
  toFun z := WithLp.toLp 2 fun i => factor n • reconstruct L s B i.2 (J.cut i.1) z
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp [reconstruct, smul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, RingHom.id_apply]
    rw [smul_comm a]
    congr 1
    unfold reconstruct
    simp only [PiLp.smul_apply, smul_comm _ a, map_smul, Finset.smul_sum]
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin J.count × Fin r => Hilbert n)).comp
    (continuous_pi fun i => (reconstruct_cont L s B i.2 (J.cut i.1)).const_smul (factor n))

variable [CompactSpace A.Base]

theorem relocalize_coords {B : FrameBundle A r} {s : ℝ} (L J : FiniteLocalization A)
    (u : ClosedSobolev B s) :
    relocalize B s L J (coords L u) = coords J u := by
  apply PiLp.ext
  intro i
  exact congrArg (fun x : Hilbert n => factor n • x) (reconstruct_coords L u i.2 (J.cut i.1))

theorem localizationNorms (B : FrameBundle A r) (s : ℝ) (L J : FiniteLocalization A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ClosedSobolev B s,
      ‖coords J u‖ ≤ C * ‖coords L u‖ ∧ ‖coords L u‖ ≤ C * ‖coords J u‖ := by
  obtain ⟨a,ha,h⟩ := (relocalize B s L J).bound
  obtain ⟨b,_,g⟩ := (relocalize B s J L).bound
  refine ⟨max a b, ha.trans_le (le_max_left _ _), fun u => ⟨?_,?_⟩⟩
  · exact (relocalize_coords L J u ▸ h (coords L u) : ‖coords J u‖ ≤ a * ‖coords L u‖).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (relocalize_coords J L u ▸ g (coords J u) : ‖coords L u‖ ≤ b * ‖coords J u‖).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
open JointExpansions.AN19
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : IndexGeometry.GEO12.PositiveDensity M} {P : Partition E univ}

private theorem act_neg (u : Distn E d) (f : DualField E) : u.act (-f) = -u.act f := by
  have hneg (g : DualField E) : (-1 : K) • g = -g := by funext x; apply LinearMap.ext; intro v; simp
  by_cases h : Test E univ f
  · simpa only [hneg, neg_one_mul] using u.linear (-1) f h
  by_cases h' : Test E univ (-f)
  · simpa [hneg] using (congrArg Neg.neg (u.linear (-1) (-f) h')).symm
  rw [u.outside _ h, u.outside _ h', neg_zero]

private theorem phase_eq (ξ y : X M) :
    Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin M.dim,
      (y j : ℂ) * ((frequencyScale M.dim (WithLp.toLp 2 ξ) j : ℝ) : ℂ)) =
      (Real.cos (frequency ξ y) : ℂ) - Complex.I * Real.sin (frequency ξ y) := by
  have hs : (∑ j : Fin M.dim, (y j : ℂ) *
      ((frequencyScale M.dim (WithLp.toLp 2 ξ) j : ℝ) : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (frequency ξ y : ℂ) := by
    simp only [frequency, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ * (((2 * Real.pi)⁻¹ * ξ j : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul]
    ring
  rw [hs]
  have he : -2 * (Real.pi : ℂ) * Complex.I *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (frequency ξ y : ℂ)) =
      ((-(frequency ξ y) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [he, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

private theorem transformAt (C : Comparison P) (u : Distn E d)
    (w : DistributionSection C.B) (h : Matches C u w)
    (j : Fin P.count) (i : Fin E.rank) (ξ : X M)
    (χ : TestSpace (JointExpansions.AN19.patch C.A (C.idx (P.center j))))
    (hχ : ∀ x ∈ Sobolev.patch E (P.center j),
      χ (WithLp.toLp 2 (chart (P.center j) x)) = (P.cut j x : ℂ)) :
    localizedFourier (w.val (C.idx (P.center j)) i) χ (WithLp.toLp 2 ξ) =
      transform P u j i ξ := by
  let a := P.center j
  let η := frequencyScale M.dim (WithLp.toLp 2 ξ)
  let e := JointAnalysis.AN11.Expected.planeWaveValue (WithLp.toLp 2
    (fun l : Fin M.dim => (η l : ℂ)))
  let φ := P102.U4.coefficientTestProduct ⟨e.val, e.property.1.mono (subset_univ _)⟩ χ
  have he (x : M) (hx : x ∈ Sobolev.patch E a) :
      φ (WithLp.toLp 2 (chart a x)) =
        ((Real.cos (frequency ξ (chart a x)) : ℂ) -
        Complex.I * Real.sin (frequency ξ (chart a x))) * P.cut j x := by
    change e.val _ * χ _ = _
    rw [hχ x hx]
    exact congrArg (· * (P.cut j x : ℂ)) (phase_eq ξ (chart a x))
  have hr : liftTest E d a i (fun _ => 1) (fun y => ((φ (WithLp.toLp 2 y)).re : K)) =
      liftTest E d a i (P.cut j) (fun y => (Real.cos (frequency ξ y) : K)) := by
    funext x
    by_cases hx : x ∈ Sobolev.patch E a
    · simp only [liftTest, ite_eq_left hx, he x hx]
      simp [RCLike.ofReal_mul, -Complex.ofReal_cos, -Complex.ofReal_sin]
      congr 1
      ring
    · simp [liftTest, hx]
  have hi : liftTest E d a i (fun _ => 1) (fun y => ((φ (WithLp.toLp 2 y)).im : K)) =
      -liftTest E d a i (P.cut j) (fun y => (Real.sin (frequency ξ y) : K)) := by
    funext x
    by_cases hx : x ∈ Sobolev.patch E a
    · simp only [liftTest, ite_eq_left hx, he x hx, Pi.neg_apply]
      simp [RCLike.ofReal_mul, -Complex.ofReal_cos, -Complex.ofReal_sin]
      apply LinearMap.ext
      intro v
      simp only [LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    · simp [liftTest, hx]
  change w.val (C.idx a) i φ = _
  rw [h a i φ]
  dsimp only
  rw [hr, hi, act_neg]
  have hn (z : K) : complexify (-z) = -complexify z := by
    apply Complex.ext <;> simp [complexify]
  rw [hn, mul_neg, ← sub_eq_add_neg]
  simp only [transform, indicator_univ, a]

theorem transform_match (C : Comparison P) (u : Distn E d)
    (w : DistributionSection C.B) (h : Matches C u w)
    (j : Fin P.count) (i : Fin E.rank) (ξ : X M) :
    localizedFourier (w.val (C.L.idx (C.enum j)) i) (C.L.cut (C.enum j))
      (WithLp.toLp 2 ξ) = transform P u j i ξ := by
  have aux (b : C.A.Index) (hb : b = C.idx (P.center j))
      (χ : TestSpace (JointExpansions.AN19.patch C.A b))
      (hχ : ∀ x ∈ Sobolev.patch E (P.center j),
        χ (WithLp.toLp 2 (chart (P.center j) x)) = (P.cut j x : ℂ)) :
      localizedFourier (w.val b i) χ (WithLp.toLp 2 ξ) = transform P u j i ξ := by
    subst b
    exact transformAt C u w h j i ξ χ hχ
  exact aux _ (C.center j) _ (C.cutoff j)

theorem weighted_match (C : Comparison P) (u : Distn E d)
    (w : DistributionSection C.B) (h : Matches C u w)
    (j : Fin P.count) (i : Fin E.rank) (s : ℝ) :
    sobolevWeight s (localizedFourier (w.val (C.L.idx (C.enum j)) i)
      (C.L.cut (C.enum j))) = weighted P s u j i ∘ WithLp.ofLp := by
  funext ξ
  have hξ := transform_match C u w h j i ξ.ofLp
  have hn : ‖ξ‖ ^ 2 = ∑ l, ξ l ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2]
  unfold sobolevWeight JointExpansions.AN19.rho
  rw [hn, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Complex.real_smul]
  rw [show (1:ℝ) / 2 * s = s / 2 by ring]
  exact congrArg (_ * ·) hξ

theorem match_mem (hM : Closed M) (C : Comparison P) (u : Distn E d)
    (w : DistributionSection C.B) (h : Matches C u w) (s : ℝ) :
    u ∈ H P s ↔ memManifoldLocalSobolev s w := by
  rw [finiteLocalization_iff C.L]
  constructor
  · intro hu k i
    obtain ⟨j,rfl⟩ := C.enum.surjective k
    rw [weighted_match C u w h]
    exact (hu.2.2.2 j i).comp_measurePreserving (PiLp.volume_preserving_ofLp _)
  · intro hw
    have := hM.1
    have hi := M.model.interior_union_boundary_eq_univ (M := M.carrier)
    rw [hM.2, union_empty] at hi
    refine ⟨isOpen_univ, isCompact_univ, hi.ge, ?_⟩
    intro j i
    have hm := hw (C.enum j) i
    rw [weighted_match C u w h] at hm
    exact hm.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin M.dim))

open SobolevCore ClosedDuality

theorem match_norm (C : Comparison P) {s : ℝ} (u : Space d P s)
    (w : ClosedSobolev C.B s) (h : Matches C u.val w.val) :
    ‖coords C.L w‖ = factor M.dim * (hNorm P s u.val).toReal := by
  have hp : 0 < factor M.dim := by unfold factor; positivity
  have ht (j i) := (u.property.2.2.2 j i).eLpNorm_ne_top
  rw [ClosedDuality.norm]
  unfold closedSobolevNorm hNorm
  rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq hp.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [← Equiv.sum_comp C.enum, ENNReal.toReal_sum (fun j _ =>
    ENNReal.sum_ne_top.mpr fun i _ => ENNReal.pow_ne_top (ht j i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.pow_ne_top (ht j i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold localSobolevSeminorm sobolevFourierNorm lpNorm euclideanVolume
  rw [weighted_match C u.val w.val h, eLpNorm_comp_measurePreserving
    (u.property.2.2.2 j i).aestronglyMeasurable (PiLp.volume_preserving_ofLp _),
    ENNReal.toReal_pow, mul_pow]
  rfl

theorem identifies_of_matches (hM : Closed M) (C : Comparison P)
    (F : Distn E d ≃ {w : DistributionSection C.B // ScalarRange C w})
    (h : ∀ u, Matches C u (F u).val) : Identifies d C := by
  refine ⟨F, h, fun s => ⟨fun u => match_mem hM C u _ (h u) s, ?_⟩⟩
  intro u w he
  apply match_norm
  rw [← he]
  exact h u.val

end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M} {P : Partition E univ}

theorem partition_exists (hM : Closed M) (E : SmoothBundle M K) :
    Nonempty (Partition E univ) := by
  classical
  have := hM.1
  have ho (a : M) : IsOpen (patch E a) :=
    (isOpen_extChartAt_source a).inter (E.opened a)
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (patch E) ho
    (fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source x, E.covers x⟩)
  let e := S.equivFin.symm
  let a := fun j => (e j).val
  have hc : univ ⊆ ⋃ j, patch E (a j) := by
    intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨h,hy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨e.symm ⟨y,h⟩, by simpa [a] using hy⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun j => patch E (a j)) (fun j => ho _) hc
  exact ⟨⟨S.card,a,fun j => ρ j,fun j => (ρ j).contMDiff.contMDiffOn,
    fun j x _ => ρ.nonneg j x,hρ,fun x hx => by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx⟩⟩

theorem hNorm_finite {s : ℝ} (u : Space d P s) : hNorm P s u.val ≠ ⊤ := by
  apply ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
  exact ENNReal.sum_ne_top.mpr fun j _ => ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.pow_ne_top (u.property.2.2.2 j i).eLpNorm_ne_top

end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
open scoped _root_.Manifold ContDiff
open JointExpansions.AN19 (SmoothAtlas FrameBundle FiniteLocalization)
variable {M : Manifold} {K : Type} [RCLike K] (E : SmoothBundle M K)
  (hM : Closed M)
abbrev Eucl (M : Manifold) := EuclideanSpace ℝ (Fin M.dim)
def piEquiv (M : Manifold) : Eucl M ≃L[ℝ] X M :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

include hM in
theorem openTarget (a : M) : IsOpen (chart a).target := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  let x := (chart a).symm y
  have hi : M.model.IsInteriorPoint x := by
    change x ∈ M.model.interior M
    have he := M.model.interior_union_boundary_eq_univ (M := M.carrier)
    rw [hM.2, union_empty] at he
    rw [he]
    exact mem_univ _
  have hx : x ∈ (chart a).source := (chart a).map_target hy
  have h : chart a x ∈ interior (chart a).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ a) (by simpa only [chart, extChartAt_source] using hx)).mp hi
  rw [show chart a x = y from (chart a).right_inv hy] at h
  exact mem_interior_iff_mem_nhds.mp h

def openChart (a : M) : OpenPartialHomeomorph M (X M) where
  toPartialEquiv := chart a
  open_source := isOpen_extChartAt_source a
  open_target := openTarget hM a
  continuousOn_toFun := continuousOn_extChartAt a
  continuousOn_invFun := continuousOn_extChartAt_symm a

def bundleChart (a : M) : OpenPartialHomeomorph M (Eucl M) :=
  ((openChart hM a).trans (piEquiv M).symm.toHomeomorph.toOpenPartialHomeomorph).restrOpen
    (E.patch a) (E.opened a)

theorem bundleSource (a x : M) : x ∈ (bundleChart E hM a).source ↔ x ∈ patch E a :=
  ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,mem_univ _⟩,h.2⟩⟩

theorem chartSmooth (a : M) : ContMDiffOn M.model 𝓘(ℝ, Eucl M) ∞ (bundleChart E hM a)
    (bundleChart E hM a).source :=
  ((piEquiv M).symm.contDiff.contMDiff.contMDiffOn (s := univ)).comp
    (contMDiffOn_extChartAt.mono fun _ hx => by
      have h : _ ∈ (chart a).source := hx.1.1
      simpa only [chart, extChartAt_source] using h) (fun _ _ => mem_univ _)

theorem invSmooth (a : M) : ContMDiffOn 𝓘(ℝ, Eucl M) M.model ∞ (bundleChart E hM a).symm
    (bundleChart E hM a).target :=
  (contMDiffOn_extChartAt_symm a).comp (piEquiv M).contDiff.contMDiff.contMDiffOn
    (fun _ hx => hx.1.2)

def bundleAtlas : SmoothAtlas M.dim where
  Base := M
  paracompact := by have := hM.1; infer_instance
  Index := M
  chart := bundleChart E hM
  cover x := ⟨x, (bundleSource E hM x x).mpr ⟨mem_extChartAt_source x,E.covers x⟩⟩
  smooth i j := ((chartSmooth E hM i).comp ((invSmooth E hM j).mono inter_subset_left)
    (fun _ hx => hx.2)).contDiffOn

def scalarHom (K : Type) [RCLike K] : K →+* ℂ where
  toFun := complexify
  map_one' := by apply Complex.ext <;> simp [complexify]
  map_zero' := by apply Complex.ext <;> simp [complexify]
  map_add' := by intros; apply Complex.ext <;> simp [complexify]
  map_mul' := by intros; apply Complex.ext <;> simp [complexify, RCLike.mul_re, RCLike.mul_im]

theorem smoothComplexify : ContDiff ℝ ∞ (complexify (K := K)) := by
  have he : complexify (K := K) = fun z : K =>
      (RCLike.reCLM z : ℂ) + (RCLike.imCLM z : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [complexify]
  rw [he]
  have hc : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  fun_prop

def changeFrame (a b x : M) :=
  (E.coord a x).toLinearMap.comp (E.coord b x).symm.toLinearMap

def matrixAt (a b x : M) :=
  (scalarHom K).mapMatrix (LinearMap.toMatrix' (changeFrame E a b x))

theorem matrixAt_apply (a b x : M) (v : E.fiber x) :
    (matrixAt E a b x).mulVec (fun i => complexify (E.coord b x v i)) =
      fun i => complexify (E.coord a x v i) := by
  funext i
  refine ((scalarHom K).map_mulVec (LinearMap.toMatrix' (changeFrame E a b x))
    (E.coord b x v) i).symm.trans ?_
  rw [LinearMap.toMatrix'_mulVec]
  simp only [changeFrame, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rfl

theorem matrixAt_mul (a b c x : M) :
    matrixAt E a b x * matrixAt E b c x = matrixAt E a c x := by
  unfold matrixAt
  rw [← map_mul, ← LinearMap.toMatrix'_comp]
  have he : (changeFrame E a b x).comp (changeFrame E b c x) = changeFrame E a c x := by
    apply LinearMap.ext
    intro v
    simp [changeFrame]
  rw [he]

def frames : FrameBundle (bundleAtlas E hM) E.rank where
  S a b t := matrixAt E a b ((bundleChart E hM b).symm t)
  smooth a b i j := by
    have hc := (E.transition a b (Pi.single j 1) i)
    have hh : ContMDiffOn 𝓘(ℝ, Eucl M) M.model ∞ (bundleChart E hM b).symm
        (JointExpansions.AN19.overlap (bundleAtlas E hM) a b) :=
      (invSmooth E hM b).mono inter_subset_left
    have hm : MapsTo (bundleChart E hM b).symm
        (JointExpansions.AN19.overlap (bundleAtlas E hM) a b) (E.patch a ∩ E.patch b) :=
      fun _ hx => ⟨hx.2.2, ((bundleChart E hM b).map_target hx.1).2⟩
    exact smoothComplexify.comp_contDiffOn (ContMDiffOn.comp hc hh hm).contDiffOn
  unit a t _ := by
    have he (x : M) : changeFrame E a a x = LinearMap.id := by
      apply LinearMap.ext
      intro v
      simp [changeFrame]
    unfold matrixAt
    rw [he, LinearMap.toMatrix'_id, map_one]
  cocycle a b c t hb _ := by
    let x := (bundleChart E hM c).symm t
    have he : (bundleChart E hM b).symm (JointExpansions.AN19.transition
        (bundleAtlas E hM) b c t) = x := (bundleChart E hM b).left_inv hb.2
    rw [he]
    exact matrixAt_mul E a b c x

variable {E} (P : Partition E univ)
open JointExpansions.AN19 (TestSpace)

def cutFun (j : Fin P.count) : Eucl M → ℂ :=
  let e := bundleChart E hM (P.center j)
  e.target.indicator (fun y => (P.cut j (e.symm y) : ℂ))

theorem cutSupp (j : Fin P.count) : IsCompact (tsupport (cutFun hM P j)) ∧
    tsupport (cutFun hM P j) ⊆ (bundleChart E hM (P.center j)).target := by
  have := hM.1
  let e := bundleChart E hM (P.center j)
  have hs : tsupport (P.cut j) ⊆ e.source :=
    fun x hx => (bundleSource E hM _ x).mpr (P.subordinate j hx)
  have hc := (isClosed_tsupport (P.cut j)).isCompact.image_of_continuousOn
    (e.continuousOn.mono hs)
  have hi : tsupport (cutFun hM P j) ⊆ e '' tsupport (P.cut j) := by
    apply closure_minimal _ hc.isClosed
    intro y hy
    change e.target.indicator (fun y => (P.cut j (e.symm y) : ℂ)) y ≠ 0 at hy
    have ht : y ∈ e.target := by
      by_contra hh
      exact hy (indicator_of_notMem hh _)
    rw [indicator_of_mem ht] at hy
    exact ⟨e.symm y, subset_tsupport _ (Complex.ofReal_ne_zero.mp hy), e.right_inv ht⟩
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hi,
    hi.trans (image_subset_iff.mpr fun _ hx => e.map_source (hs hx))⟩

def localCut (j : Fin P.count) :
    TestSpace (JointExpansions.AN19.patch (bundleAtlas E hM) (P.center j)) := by
  refine ⟨cutFun hM P j, ?_, (cutSupp hM P j).1, (cutSupp hM P j).2⟩
  let e := bundleChart E hM (P.center j)
  have hf : ContDiffOn ℝ ∞ (cutFun hM P j) e.target := by
    have hc := ContMDiffOn.comp (P.smooth j) (invSmooth E hM (P.center j))
      (fun _ _ => mem_univ _)
    exact ((Complex.ofRealCLM.contDiff).comp_contDiffOn hc.contDiffOn).congr
      (fun _ hy => indicator_of_mem hy (fun y => (P.cut j (e.symm y) : ℂ)))
  apply contMDiff_iff_contDiff.mp
  exact contMDiff_of_tsupport fun _ hy =>
    hf.contMDiffOn.contMDiffAt (e.open_target.mem_nhds ((cutSupp hM P j).2 hy))

theorem localCut_apply (j : Fin P.count) (x : M) (hx : x ∈ patch E (P.center j)) :
    localCut hM P j (WithLp.toLp 2 (chart (P.center j) x)) = (P.cut j x : ℂ) := by
  let e := bundleChart E hM (P.center j)
  have hs := (bundleSource E hM _ x).mpr hx
  change e.target.indicator (fun y => (P.cut j (e.symm y) : ℂ)) (e x) = _
  rw [indicator_of_mem (e.map_source hs), e.left_inv hs]

def localization : FiniteLocalization (bundleAtlas E hM) where
  count := P.count
  idx := P.center
  cut := localCut hM P
  nonneg j y := by
    let e := bundleChart E hM (P.center j)
    change (e.target.indicator (fun y => (P.cut j (e.symm y) : ℂ)) y).im = 0 ∧
      0 ≤ (e.target.indicator (fun y => (P.cut j (e.symm y) : ℂ)) y).re
    by_cases hy : y ∈ e.target
    · rw [indicator_of_mem hy]
      exact ⟨rfl, P.nonneg j _ (mem_univ _)⟩
    · simp [indicator_of_notMem hy]
  unity x := by
    have hu := congrArg Complex.ofReal (P.unity x (mem_univ _))
    rw [Complex.ofReal_sum, Complex.ofReal_one] at hu
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hu
    by_cases hx : x ∈ (bundleChart E hM (P.center j)).source
    · erw [indicator_of_mem hx]
      exact localCut_apply hM P j x ((bundleSource E hM _ _).mp hx)
    · erw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport
        (show x ∉ tsupport (P.cut j) from fun h =>
          hx ((bundleSource E hM _ _).mpr (P.subordinate j h))), Complex.ofReal_zero]

def comparisonData : Comparison P where
  A := bundleAtlas E hM
  compact := hM.1
  base := Homeomorph.refl _
  idx := Equiv.refl _
  B := frames E hM
  L := localization hM P
  enum := Equiv.refl _
  source := bundleSource E hM
  chartEq _ _ _ := rfl
  frame a b x _ hx v := by
    change (matrixAt E a b ((bundleChart E hM b).symm (bundleChart E hM b x))).mulVec _ = _
    rw [(bundleChart E hM b).left_inv ((bundleSource E hM _ x).mpr hx)]
    exact matrixAt_apply E a b x v
  center _ := rfl
  cutoff := localCut_apply hM P
end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
open JointExpansions.AN19 (DistributionSection ClosedSobolev)
open JointExpansions.AN19.ClosedDuality JointExpansions.AN19.SobolevCore
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M}

/-- For partition independence only the forward construction of chart
distributions is needed. The atlas and frame bundle are independent of P. -/
theorem norms_of_localActions (hM : Closed M) (P Q : Partition E univ) (s : ℝ)
    (h : ∀ u : Distn E d, ∃ w : DistributionSection (frames E hM),
      Matches (comparisonData hM P) u w) :
    H (d := d) P s = H Q s ∧ Equivalent (H (d := d) P s) (hNorm P s) (hNorm Q s) := by
  have he (u : Distn E d) : u ∈ H P s ↔ u ∈ H Q s := by
    obtain ⟨w, hw⟩ := h u
    exact (match_mem hM (comparisonData hM P) u w hw s).trans
      (match_mem hM (comparisonData hM Q) u w hw s).symm
  have : CompactSpace (bundleAtlas E hM).Base := hM.1
  obtain ⟨C,hC,hb⟩ := localizationNorms (frames E hM) s (localization hM Q) (localization hM P)
  refine ⟨Set.ext he, C, hC, ?_⟩
  intro u hu
  obtain ⟨w, hw⟩ := h u
  let z : ClosedSobolev (frames E hM) s :=
    ⟨w, (match_mem hM (comparisonData hM P) u w hw s).mp hu⟩
  have hP : ‖coords (localization hM P) z‖ = factor M.dim * (hNorm P s u).toReal :=
    match_norm (comparisonData hM P) ⟨u,hu⟩ z hw
  have hQ : ‖coords (localization hM Q) z‖ = factor M.dim * (hNorm Q s u).toReal :=
    match_norm (comparisonData hM Q) ⟨u,(he u).mp hu⟩ z hw
  have hp : 0 < factor M.dim := by unfold factor; positivity
  have aux (x y : ℝ≥0∞) (hx : x ≠ ⊤) (hy : y ≠ ⊤)
      (hb : factor M.dim * x.toReal ≤ C * (factor M.dim * y.toReal)) :
      x ≤ ENNReal.ofReal C * y := by
    rw [mul_left_comm] at hb
    have hxy := (mul_le_mul_iff_right₀ hp).mp hb
    simpa only [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hx,
      ENNReal.ofReal_toReal hy] using ENNReal.ofReal_le_ofReal hxy
  have ht := hb z
  rw [hP,hQ] at ht
  have h1 := hNorm_finite (d := d) (P := P) (s := s) ⟨u,hu⟩
  have h2 := hNorm_finite (d := d) (P := Q) (s := s) ⟨u,(he u).mp hu⟩
  exact ⟨aux _ _ h1 h2 ht.1,aux _ _ h2 h1 ht.2⟩
end IndexGeometry.GEO12.Sobolev.Scale
open Bundle
namespace IndexGeometry.GEO12.Sobolev.Scale
open scoped _root_.Manifold ContDiff
variable {M : Manifold} (d : PositiveDensity M) (a : M)
abbrev tangentTriv (a : M) := trivializationAt (X M) (TangentSpace M.model) a
abbrev stdBasis (M : Manifold) := Pi.basisFun ℝ (Fin M.dim)

theorem tangentBase : (tangentTriv a).baseSet = (chart a).source := by
  rw [chart, extChartAt_source]
  exact TangentBundle.trivializationAt_baseSet _

open scoped Classical in
def adaptedBasis (x : M) : Frame M x :=
  if h : x ∈ (tangentTriv a).baseSet then (tangentTriv a).basisAt (stdBasis M) h
  else stdBasis M

theorem adapted_smooth : FrameOn M (chart a).source (adaptedBasis a) := by
  intro i
  unfold VectorFieldOn
  rw [← tangentBase]
  apply ((tangentTriv a).contMDiffOn_localFrame_baseSet (I := M.model) ∞ (stdBasis M) i).congr
  intro x hx
  simp only [adaptedBasis, Trivialization.localFrame_apply_of_mem_baseSet _ _ hx]
  erw [dite_eq_left hx]

theorem adapted_matrix {x : M} (hx : x ∈ (chart a).source) :
    (adaptedBasis a x).toMatrix (stdBasis M) =
      LinearMap.toMatrix (stdBasis M) (stdBasis M) (tangentCoordChange M.model x a x).toLinearMap := by
  have h : x ∈ (tangentTriv a).baseSet := by rw [tangentBase]; exact hx
  have hc := hx
  rw [chart, extChartAt_source] at hc
  apply Matrix.ext
  intro i j
  erw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, adaptedBasis, dite_eq_left h,
    Trivialization.basisAt]
  have he := TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := M.model) hc
  have hm := DFunLike.congr_fun he (stdBasis M j)
  erw [Trivialization.continuousLinearMapAt_apply_of_mem _ _ h] at hm
  exact congrArg (fun v => (stdBasis M).repr v i) hm

theorem rho_adapted {x : M} (hx : x ∈ (chart a).source) :
    rho d a x = d.value x (adaptedBasis a x) := by
  have he := d.change x (adaptedBasis a x) (stdBasis M)
  erw [adapted_matrix a hx, LinearMap.det_toMatrix] at he
  have hp := d.positive x (stdBasis M)
  erw [he] at hp
  unfold rho
  erw [he, mul_comm, mul_div_cancel_right₀ _ (left_ne_zero_of_mul hp.ne')]

theorem rho_smooth : ScalarOn M (chart a).source (rho d a) :=
  ContMDiffOn.congr (d.smooth _ (isOpen_extChartAt_source a) _ (adapted_smooth a))
    fun _ hx => rho_adapted d a hx

theorem rho_pos {x : M} (hx : x ∈ (chart a).source) : 0 < rho d a x := by
  rw [rho_adapted d a hx]
  exact d.positive _ _
end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
variable {M : Manifold} {K : Type} [RCLike K] (E : SmoothBundle M K)
  (hM : Closed M) (d : PositiveDensity M)
open JointExpansions.AN19 (overlap transition absJacobian)

theorem jacobian {a b : M} {y : Eucl M} (hy : y ∈ overlap (bundleAtlas E hM) a b) :
    absJacobian (transition (bundleAtlas E hM) a b) y =
    |(tangentCoordChange M.model b a ((bundleChart E hM b).symm y)).toLinearMap.det| := by
  let x := (bundleChart E hM b).symm y
  have hb : x ∈ (chart b).source := ((bundleChart E hM b).map_target hy.1).1.1
  have ha : x ∈ (chart a).source := hy.2.1.1
  have he : chart b x = piEquiv M y :=
    congrArg (piEquiv M) ((bundleChart E hM b).right_inv hy.1)
  have hr := Filter.mem_of_superset ((openTarget hM b).mem_nhds ((chart b).map_source hb))
    (extChartAt_target_subset_range (I := M.model) b)
  have hd := (hasFDerivWithinAt_tangentCoordChange (I := M.model)
    (x := b) (y := a) (z := x) ⟨hb,ha⟩).hasFDerivAt hr
  change HasFDerivAt _ _ (chart b x) at hd
  rw [he] at hd
  have hg := (piEquiv M).symm.hasFDerivAt.comp y
    (hd.comp y (piEquiv M).hasFDerivAt)
  unfold absJacobian
  exact congrArg abs ((congrArg (fun f : Eucl M →L[ℝ] Eucl M => f.toLinearMap.det)
    hg.fderiv).trans (LinearMap.det_conj (tangentCoordChange M.model b a x).toLinearMap
      (piEquiv M).symm.toLinearEquiv))

theorem rho_change {a b x : M} (ha : x ∈ (chart a).source) (hb : x ∈ (chart b).source) :
    rho d b x = rho d a x * |(tangentCoordChange M.model b a x).toLinearMap.det| := by
  have hdet : (tangentCoordChange M.model x a x).toLinearMap.det =
      (tangentCoordChange M.model b a x).toLinearMap.det *
      (tangentCoordChange M.model x b x).toLinearMap.det := by
    rw [← LinearMap.det_comp]
    apply congrArg LinearMap.det
    apply LinearMap.ext
    intro v
    exact (tangentCoordChange_comp (I := M.model) (v := v)
      (w := x) (x := b) (y := a) (z := x) ⟨⟨mem_extChartAt_source x,hb⟩,ha⟩).symm
  have hn : |(tangentCoordChange M.model x a x).toLinearMap.det| ≠ 0 :=
    fun hz => (rho_pos d a ha).ne' (by unfold rho; rw [hz, div_zero])
  rw [hdet, abs_mul] at hn
  unfold rho
  rw [hdet, abs_mul, mul_comm |(tangentCoordChange M.model b a x).toLinearMap.det|, div_mul_eq_div_div,
    div_mul_cancel₀ _ (left_ne_zero_of_mul hn)]

def atlasDensity : JointExpansions.AN19.PositiveDensity (bundleAtlas E hM) where
  weight a y := rho d a ((bundleChart E hM a).symm y)
  smooth a := (ContMDiffOn.comp (rho_smooth d a) (invSmooth E hM a)
    (fun _ hy => ((bundleChart E hM a).map_target hy).1.1)).contDiffOn
  positive a _ hy := rho_pos d a ((bundleChart E hM a).map_target hy).1.1
  glue a b y hy := by
    have he : (bundleChart E hM a).symm (transition (bundleAtlas E hM) a b y) =
        (bundleChart E hM b).symm y := (bundleChart E hM a).left_inv hy.2
    rw [he, jacobian E hM hy]
    exact rho_change d hy.2.1.1 ((bundleChart E hM b).map_target hy.1).1.1
end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
open scoped _root_.Manifold ContDiff
variable {M : Manifold} {K : Type} [RCLike K] (E : SmoothBundle M K)
  (hM : Closed M) (d : PositiveDensity M)
include hM in
theorem lift_is_test (a : M) (i : Fin E.rank) (φ : X M → K)
    (hφ : TestOn (domain E a univ) φ) :
    Test E univ (liftTest E d a i (fun _ => 1) φ) := by
  let F := liftTest E d a i (fun _ => 1) φ
  let L := (chart a).symm '' tsupport φ
  have ht (y) (hy : y ∈ tsupport φ) : y ∈ (chart a).target ∧
      (chart a).symm y ∈ patch E a := by
    obtain ⟨x,⟨hx,_⟩,rfl⟩ := hφ.2.2 hy
    exact ⟨(chart a).map_source hx.1, by rwa [(chart a).left_inv hx.1]⟩
  have hc : IsCompact L := hφ.2.1.image_of_continuousOn
    ((continuousOn_extChartAt_symm a).mono fun y hy => (ht y hy).1)
  have hs : supp F ⊆ L := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    change F x ≠ 0 at hx
    by_cases h : x ∈ patch E a
    · refine ⟨chart a x, subset_tsupport _ ?_, (chart a).left_inv h.1⟩
      intro hz
      exact hx (by simp only [F, liftTest, ite_eq_left h, hz, mul_zero, zero_smul])
    · exact (hx (by simp only [F,liftTest,ite_eq_right h])).elim
  have hi := M.model.interior_union_boundary_eq_univ (M := M.carrier)
  rw [hM.2,union_empty] at hi
  refine ⟨hc.of_isClosed_subset isClosed_closure hs, by simp [hi], ?_⟩
  intro b v
  apply contMDiffOn_of_locally_contMDiffOn
  intro x _
  by_cases hx : x ∈ L
  · have ha : x ∈ patch E a := by
      obtain ⟨y,hy,rfl⟩ := hx
      exact (ht y hy).2
    refine ⟨patch E a, (isOpen_extChartAt_source a).inter (E.opened a), ha, ?_⟩
    let S := E.patch b ∩ patch E a
    have hr : ContMDiffOn M.model 𝓘(ℝ, ℝ) ∞ (fun y => 1 / rho d a y) S :=
      contMDiffOn_const.div₀ ((rho_smooth d a).mono fun _ hy => hy.2.1)
        (fun _ hy => (rho_pos d a hy.2.1).ne')
    have hp : ContMDiffOn M.model 𝓘(ℝ, K) ∞ (φ ∘ chart a) S :=
      hφ.1.contMDiff.contMDiffOn.comp (contMDiffOn_extChartAt.mono fun _ hy => by
        have h : _ ∈ (chart a).source := hy.2.1
        simpa only [chart,extChartAt_source] using h) (t := univ) (fun _ _ => mem_univ _)
    have hq := (RCLike.ofRealCLM (K := K)).contDiff.contMDiff.comp_contMDiffOn hr
    have mul {f g : M → K} (hf : ScalarOn M S f) (hg : ScalarOn M S g) :
        ContMDiffOn M.model 𝓘(ℝ,K) ∞ (fun z => f z * g z) S :=
      (show ContDiff ℝ ∞ (fun p : K × K => p.1 * p.2) from
        contDiff_fst.mul contDiff_snd).contMDiff.comp_contMDiffOn
          (ContMDiffOn.prodMk_space hf hg)
    apply (mul (mul hq hp) (ContMDiffOn.mono (E.transition a b v i)
      (fun _ hy => ⟨hy.2.2,hy.1⟩))).congr
    intro y hy
    simp only [liftTest, ite_eq_left hy.2]
    rfl
  · refine ⟨Lᶜ,hc.isClosed.isOpen_compl,hx,contMDiffOn_const (c := (0 : K)) |>.congr ?_⟩
    intro y hy
    have hz : F y = 0 := by
      by_contra hh
      exact hy.2 (hs (subset_closure hh))
    exact congrArg (fun f : Module.Dual K (E.fiber y) => f ((E.coord b y).symm v)) hz
end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
open scoped _root_.Manifold ContDiff
open JointExpansions.AN19 (TestSpace DistributionSpace)
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M} (hM : Closed M) (u : Distn E d) (a : M) (i : Fin E.rank)

abbrev coordOpen (E : SmoothBundle M K) (hM : Closed M) (a : M) :=
  JointExpansions.AN19.patch (bundleAtlas E hM) a

theorem coord_subset : piEquiv M '' (coordOpen E hM a : Set (Eucl M)) ⊆ domain E a univ := by
  rintro _ ⟨y,hy,rfl⟩
  let c := bundleChart E hM a
  refine ⟨c.symm y, ⟨(bundleSource E hM a _).mp (c.map_target hy), mem_univ _⟩, ?_⟩
  exact congrArg (piEquiv M) (c.right_inv hy)

def readPart (T : ℂ →L[ℝ] K) (φ : Eucl M → ℂ) : X M → K :=
  T ∘ φ ∘ (piEquiv M).symm

theorem readPart_test (T : ℂ →L[ℝ] K) (φ : TestSpace (coordOpen E hM a)) :
    TestOn (piEquiv M '' tsupport φ) (readPart T φ) := by
  have hc := φ.hasCompactSupport.image (piEquiv M).continuous
  have hs : tsupport (readPart T φ) ⊆ piEquiv M '' tsupport φ := by
    apply closure_minimal _ hc.isClosed
    intro y hy
    refine ⟨(piEquiv M).symm y, subset_tsupport _ ?_, (piEquiv M).apply_symm_apply y⟩
    intro hz
    exact hy (by simp [readPart,hz])
  exact ⟨T.contDiff.comp (φ.contDiff.comp (piEquiv M).symm.contDiff),
    hc.of_isClosed_subset isClosed_closure hs, hs⟩

def chartPart (T : ℂ →L[ℝ] K) (φ : TestSpace (coordOpen E hM a)) :=
  u.act (liftTest E d a i (fun _ => 1) (readPart T φ))

theorem part_test (T : ℂ →L[ℝ] K) (φ : TestSpace (coordOpen E hM a)) :
    Test E univ (liftTest E d a i (fun _ => 1) (readPart T φ)) := by
  obtain ⟨h1,h2,h3⟩ := readPart_test hM a T φ
  exact lift_is_test E hM d a i _ ⟨h1,h2,h3.trans
    ((image_mono φ.tsupport_subset).trans (coord_subset hM a))⟩

theorem chartPart_add (T : ℂ →L[ℝ] K) (φ ψ : TestSpace (coordOpen E hM a)) :
    chartPart hM u a i T (φ + ψ) = chartPart hM u a i T φ + chartPart hM u a i T ψ := by
  unfold chartPart
  rw [← u.add _ _ (part_test hM a i T φ) (part_test hM a i T ψ)]
  congr 1
  funext x
  by_cases hx : x ∈ patch E a <;> simp [liftTest, hx, readPart, mul_add, add_smul]

theorem readPart_bound (T : ℂ →L[ℝ] K) (D : TopologicalSpace.Compacts (Eucl M))
    (n : ℕ) (φ : ContDiffMapSupportedIn (Eucl M) ℂ ⊤ D) :
    let G := (piEquiv M).symm.toContinuousLinearMap
    let S := ContDiffMapSupportedIn.supSeminorm ℂ (Eucl M) ℂ ⊤ D n
    ∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j (readPart T φ) y‖ ≤ ‖T‖ * (S φ * (max 1 ‖G‖)^n) := by
  intro G S
  have hS : 0 ≤ S φ := by positivity
  intro j hj y
  change ‖iteratedFDeriv ℝ j (T ∘ ⇑φ ∘ G) y‖ ≤ _
  refine (T.norm_iteratedFDeriv_comp_left
    (φ.contDiff.comp G.contDiff).contDiffAt (by simp)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [G.iteratedFDeriv_comp_right φ.contDiff y (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  refine mul_le_mul ?_ ?_ (by positivity) hS
  · exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
      ((Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℂ (Eucl M) ℂ ⊤ D)
        (Finset.mem_Iic.mpr hj)) φ)
  · simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (pow_le_pow_left₀ (norm_nonneg G) (le_max_right 1 _) j).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)

set_option maxHeartbeats 350000 in
theorem chartPart_cont (T : ℂ →L[ℝ] K) (D : TopologicalSpace.Compacts (Eucl M))
    (hD : (D : Set (Eucl M)) ⊆ coordOpen E hM a) :
    Continuous (chartPart hM u a i T ∘ TestFunction.ofSupportedIn hD) := by
  let G := (piEquiv M).symm.toContinuousLinearMap
  have hi := M.model.interior_union_boundary_eq_univ (M := M.carrier)
  rw [hM.2,union_empty] at hi
  obtain ⟨n,C,hC,hb⟩ := u.bound a i _ (D.isCompact.image (piEquiv M).continuous)
    (by rw [hi,inter_univ]; exact (image_mono hD).trans (coord_subset hM a))
  let S := ContDiffMapSupportedIn.supSeminorm ℂ (Eucl M) ℂ ⊤ D n
  let L := AddMonoidHom.mk' (chartPart hM u a i T ∘
    TestFunction.ofSupportedIn (F := ℂ) (n := ⊤) hD)
    (fun φ ψ => chartPart_add hM u a i T (TestFunction.ofSupportedIn hD φ) (TestFunction.ofSupportedIn hD ψ))
  apply continuous_of_tendsto_nhds_zero L
  have hs : Continuous S :=
    (ContDiffMapSupportedIn.withSeminorms' ℂ (Eucl M) ℂ ⊤ D).continuous_seminorm n
  let b := fun φ => C * (‖T‖ * (S φ * (max 1 ‖G‖)^n))
  have hc : Continuous b := by unfold b; fun_prop
  apply squeeze_zero_norm (a := b) _ (by simpa [b] using hc.continuousAt (x := 0) |>.tendsto)
  intro φ
  obtain ⟨hp,hq,hr⟩ := readPart_test hM a T (TestFunction.ofSupportedIn hD φ)
  have hS : 0 ≤ S φ := by positivity
  exact hb (readPart T φ) ⟨hp,hq,hr.trans (image_mono φ.tsupport_subset)⟩ (‖T‖ * (S φ * (max 1 ‖G‖)^n)) (by positivity) (readPart_bound T D n φ)

def chartPartCLM (T : ℂ →L[ℝ] K) : TestSpace (coordOpen E hM a) →L[ℝ] K :=
  TestFunction.mkCLM ℝ (chartPart hM u a i T) (chartPart_add hM u a i T) (by
    intro c φ
    unfold chartPart
    rw [RCLike.real_smul_eq_coe_mul, ← u.linear _ _ (part_test hM a i T φ)]
    congr 1
    funext x
    by_cases hx : x ∈ patch E a
    · have he (z : ℂ) : T ((c : ℂ) * z) = (c : K) * T z := by
        rw [← Complex.real_smul, map_smul, RCLike.real_smul_eq_coe_mul]
      simp [liftTest,hx,readPart,Complex.real_smul,he,smul_smul,mul_left_comm]
    · simp [liftTest,hx]) (chartPart_cont hM u a i T)

def complexifyCLM (K : Type) [RCLike K] : K →L[ℝ] ℂ where
  toFun := complexify
  map_add' := (scalarHom K).map_add
  map_smul' r z := by
    apply Complex.ext <;> simp [complexify,RCLike.real_smul_eq_coe_mul]
  cont := smoothComplexify.continuous

def extendAction {V : Type} [AddCommGroup V] [Module ℝ V] [Module ℂ V]
    [IsScalarTower ℝ ℂ V] [TopologicalSpace V] [ContinuousConstSMul ℂ V]
    (F : V →L[ℝ] ℂ) : V →L[ℂ] ℂ where
  toFun φ := F φ - Complex.I * F (Complex.I • φ)
  map_add' φ ψ := by simp only [smul_add, map_add]; ring
  map_smul' c φ := by
    have eq (ψ : V) : c • ψ = c.re • ψ + c.im • (Complex.I • ψ) := by
      conv => lhs; rw [← Complex.re_add_im c,add_smul,mul_smul]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c.re, RCLike.real_smul_eq_coe_smul (K := ℂ) c.im]
      rfl
    rw [smul_comm Complex.I c,eq,eq]
    simp only [map_add,map_smul,smul_smul,Complex.I_mul_I,neg_smul,one_smul,map_neg,
      Complex.real_smul, RingHom.id_apply,smul_eq_mul]
    conv => rhs; lhs; rw [← Complex.re_add_im c]
    ring_nf
    rw [Complex.I_sq]
    ring
  cont := by fun_prop

def chartDistribution : DistributionSpace (coordOpen E hM a) :=
  extendAction ((complexifyCLM K).comp
    (chartPartCLM hM u a i (RCLike.ofRealCLM.comp Complex.reCLM)))


theorem chartDistribution_apply (φ : TestSpace (coordOpen E hM a)) :
    chartDistribution hM u a i φ =
      let A := fun (f : ℂ → ℝ) => complexify (u.act
        (liftTest E d a i (fun _ => 1) (fun y => (f (φ (WithLp.toLp 2 y)) : K))))
      A Complex.re + Complex.I * A Complex.im := by
  let T : ℂ →L[ℝ] K := RCLike.ofRealCLM.comp Complex.reCLM
  let J : ℂ →L[ℝ] K := RCLike.ofRealCLM.comp Complex.imCLM
  have he : chartPart hM u a i T (Complex.I • φ) = -chartPart hM u a i J φ := by
    unfold chartPart
    rw [← act_neg]
    congr 1
    funext x
    by_cases hx : x ∈ patch E a
    · apply LinearMap.ext; intro v; simp [liftTest,hx,readPart,T,J,Complex.mul_re,LinearMap.smul_apply,smul_eq_mul,RCLike.algebraMap_eq_ofReal]
    · simp [liftTest,hx]
  change (scalarHom K) (chartPart hM u a i T φ) -
      Complex.I * (scalarHom K) (chartPart hM u a i T (Complex.I • φ)) = _
  rw [he,map_neg,mul_neg,sub_neg_eq_add]
  rfl

include hM in
theorem global_test (f : DualField E)
    (hf : ∀ b v, ScalarOn M (E.patch b) (fun x => f x ((E.coord b x).symm v))) :
    Test E univ f := by
  have : CompactSpace M := hM.1
  have hi := M.model.interior_union_boundary_eq_univ (M := M.carrier)
  rw [hM.2,union_empty] at hi
  exact ⟨isClosed_closure.isCompact, by simp [hi], hf⟩

include hM in
theorem test_add {f g : DualField E} (hf : Test E univ f) (hg : Test E univ g) :
    Test E univ (f + g) :=
  global_test hM _ fun b v => (ContMDiffOn.add (hf.2.2 b v) (hg.2.2 b v))

include hM in
theorem test_scale {f : DualField E} (hf : Test E univ f) (c : K) :
    Test E univ (c • f) :=
  global_test hM _ fun b v =>
    (ContinuousLinearMap.lsmul ℝ K c).contDiff.contMDiff.comp_contMDiffOn (hf.2.2 b v)

include hM in
theorem test_sum {ι : Type} (s : Finset ι) (f : ι → DualField E)
    (hf : ∀ j, Test E univ (f j)) :
    Test E univ (∑ j ∈ s, f j) ∧ u.act (∑ j ∈ s, f j) = ∑ j ∈ s, u.act (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : Test E univ (0 : DualField E) := global_test hM _
      (fun b v => contMDiffOn_const (c := (0 : K)))
    exact ⟨hz, by simpa using u.linear 0 0 hz⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,u.add _ _ (hf j) ih.1,ih.2]
    exact ⟨test_add hM (hf j) ih.1,rfl⟩

theorem scalar_ext {x y : K} (h : scalarHom K x = scalarHom K y) : x = y :=
  (scalarHom K).injective h

include hM in
theorem compare_actions {f g p q : DualField E}
    (hf : Test E univ f) (hg : Test E univ g) (hp : Test E univ p) (hq : Test E univ q)
    (he : ∀ x v, scalarHom K (f x v) + Complex.I * scalarHom K (g x v) =
      scalarHom K (p x v) + Complex.I * scalarHom K (q x v)) :
    scalarHom K (u.act f) + Complex.I * scalarHom K (u.act g) =
      scalarHom K (u.act p) + Complex.I * scalarHom K (u.act q) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with h|h
  · have hz (z : K) : RCLike.im z = 0 := by
      simpa [h] using (RCLike.mul_im_I_ax z).symm
    have eq (x) (v : E.fiber x) : f x v = p x v ∧ g x v = q x v := by
      have hh := Complex.ext_iff.mp (he x v)
      simp [scalarHom,complexify,Complex.mul_re,Complex.mul_im,hz] at hh
      constructor <;> apply scalar_ext <;> apply Complex.ext <;>
        simp [scalarHom,complexify,hz,hh]
    rw [show f = p from funext fun x => LinearMap.ext fun v => (eq x v).1,
      show g = q from funext fun x => LinearMap.ext fun v => (eq x v).2]
  · have hi : scalarHom K RCLike.I = Complex.I := by
      apply Complex.ext <;> simp [scalarHom,complexify,h]
    have eq : f + (RCLike.I : K) • g = p + (RCLike.I : K) • q := by
      funext x
      apply LinearMap.ext
      intro v
      apply scalar_ext
      simpa only [Pi.add_apply,Pi.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,map_add,map_mul,hi] using he x v
    have hh := congrArg (scalarHom K) (congrArg u.act eq)
    rwa [u.add _ _ hf (test_scale hM hg _),u.add _ _ hp (test_scale hM hq _),
      u.linear _ _ hg,u.linear _ _ hq,map_add,map_add,map_mul,map_mul,hi] at hh


def partField (φ : TestSpace (coordOpen E hM a)) (f : ℂ → ℝ) :=
  liftTest E d a i (fun _ => 1) (fun y => (f (φ (WithLp.toLp 2 y)) : K))

def value (φ : TestSpace (coordOpen E hM a)) (x : M) (v : E.fiber x) : ℂ :=
  scalarHom K (partField (d := d) hM a i φ Complex.re x v) +
    Complex.I * scalarHom K (partField (d := d) hM a i φ Complex.im x v)

theorem scalar_real (K : Type) [RCLike K] (r : ℝ) :
    scalarHom K (r : K) = (r : ℂ) := by
  apply Complex.ext <;> simp [scalarHom,complexify]

theorem value_in (φ : TestSpace (coordOpen E hM a)) (x : M) (v : E.fiber x)
    (hx : x ∈ patch E a) :
    value (d := d) hM a i φ x v =
      φ (bundleChart E hM a x) * complexify (E.coord a x v i) / (rho d a x : ℂ) := by
  simp only [value,partField,liftTest,ite_eq_left hx,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.proj_apply,map_mul,scalar_real,
    Complex.ofReal_div,Complex.ofReal_one]
  let z := φ (bundleChart E hM a x)
  let w := complexify (E.coord a x v i)
  let r : ℂ := rho d a x
  change 1 / r * z.re * w + Complex.I * (1 / r * z.im * w) = z * w / r
  conv => rhs; rw [← Complex.re_add_im z]
  ring

theorem value_out (φ : TestSpace (coordOpen E hM a)) (x : M) (v : E.fiber x)
    (hx : x ∉ patch E a) : value (d := d) hM a i φ x v = 0 := by
  simp [value,partField,liftTest,hx]

open JointExpansions.AN19 (overlap transition absJacobian)
open JointExpansions.AN19.ClosedDuality (moveTest moveTest_eq)

theorem overlap_at (b x : M) (hb : x ∈ patch E b) :
    bundleChart E hM b x ∈ overlap (bundleAtlas E hM) a b ↔ x ∈ patch E a := by
  have hs := (bundleSource E hM b x).mpr hb
  change (_ ∈ (bundleChart E hM b).target ∧
    (bundleChart E hM b).symm (bundleChart E hM b x) ∈ (bundleChart E hM a).source) ↔ _
  rw [(bundleChart E hM b).left_inv hs,and_iff_right ((bundleChart E hM b).map_source hs),
    bundleSource]

set_option maxHeartbeats 500000 in
theorem value_move (b : M) (φ : TestSpace (coordOpen E hM a))
    (h : tsupport φ ⊆ overlap (bundleAtlas E hM) b a) (x : M) (v : E.fiber x) :
    value (d := d) hM a i φ x v =
      ∑ j, value (d := d) hM b j (moveTest (frames E hM) a b i j φ h) x v := by
  by_cases hb : x ∈ patch E b
  · by_cases ha : x ∈ patch E a
    · have ho := (overlap_at hM a b x hb).mpr ha
      have hi := (bundleChart E hM b).left_inv ((bundleSource E hM b x).mpr hb)
      let y := bundleChart E hM b x
      let J := absJacobian (transition (bundleAtlas E hM) a b) y
      have ht : transition (bundleAtlas E hM) a b y = bundleChart E hM a x :=
        congrArg (bundleChart E hM a) hi
      have hs : (frames E hM).S a b y = matrixAt E a b x :=
        congrArg (matrixAt E a b) hi
      have hr : (rho d b x : ℂ) = (rho d a x : ℂ) * J := by
        unfold J y
        rw [jacobian E hM ho,hi,rho_change d ha.1 hb.1,Complex.ofReal_mul]
      have hn : (J : ℂ) ≠ 0 := right_ne_zero_of_mul
        (hr ▸ (Complex.ofReal_ne_zero.mpr (rho_pos d b hb.1).ne') :
          (rho d a x : ℂ) * J ≠ 0)
      rw [value_in hM a i φ x v ha, ← congrFun (matrixAt_apply E a b x v) i]
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      erw [value_in hM b j _ x v hb,congrFun (moveTest_eq (frames E hM) a b i j φ h) (bundleChart E hM b x),indicator_of_mem ho,hs,ht,hr]
      change _ = _ * (J : ℂ) * _ / _
      rw [mul_right_comm _ (J : ℂ), mul_div_mul_right _ _ hn]
      ring
    · have ho := mt (overlap_at hM a b x hb).mp ha
      rw [value_out hM a i φ x v ha]
      symm
      apply Finset.sum_eq_zero
      intro j _
      erw [value_in hM b j _ x v hb,congrFun (moveTest_eq (frames E hM) a b i j φ h) (bundleChart E hM b x),indicator_of_notMem ho,zero_mul,zero_div]
  · rw [Finset.sum_eq_zero (fun j _ => value_out hM b j _ x v hb)]
    by_cases ha : x ∈ patch E a
    · have hz := image_eq_zero_of_notMem_tsupport
        (mt (fun hy => (overlap_at hM b a x ha).mp (h hy)) hb)
      rw [value_in hM a i φ x v ha,hz,zero_mul,zero_div]
    · exact value_out hM a i φ x v ha


theorem partField_re (φ : TestSpace (coordOpen E hM a)) :
    Test E univ (partField (d := d) hM a i φ Complex.re) :=
  part_test hM a i ((RCLike.ofRealCLM (K := K)).comp Complex.reCLM) φ

theorem partField_im (φ : TestSpace (coordOpen E hM a)) :
    Test E univ (partField (d := d) hM a i φ Complex.im) :=
  part_test hM a i ((RCLike.ofRealCLM (K := K)).comp Complex.imCLM) φ

theorem chart_glue (b : M) (φ : TestSpace (coordOpen E hM a))
    (h : tsupport φ ⊆ overlap (bundleAtlas E hM) b a) :
    chartDistribution hM u a i φ =
      ∑ j, chartDistribution hM u b j (moveTest (frames E hM) a b i j φ h) := by
  let ψ := fun j => moveTest (frames E hM) a b i j φ h
  let F := fun j => partField (d := d) hM b j (ψ j) Complex.re
  let G := fun j => partField (d := d) hM b j (ψ j) Complex.im
  have hf := test_sum hM u Finset.univ F (fun j => partField_re hM b j (ψ j))
  have hg := test_sum hM u Finset.univ G (fun j => partField_im hM b j (ψ j))
  have H := compare_actions hM u (partField_re hM a i φ) (partField_im hM a i φ)
    hf.1 hg.1 (by
      intro x v
      simp only [Finset.sum_apply,LinearMap.sum_apply,map_sum,Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact value_move hM a i b φ h x v)
  rw [hf.2,hg.2,map_sum,map_sum,Finset.mul_sum,← Finset.sum_add_distrib] at H
  simp only [chartDistribution_apply]
  exact H

def localActions : JointExpansions.AN19.DistributionSection (frames E hM) where
  val a i := chartDistribution hM u a i
  glue a b i φ h := ⟨_,fun j => moveTest_eq (frames E hM) a b i j φ h,
    chart_glue hM u a i b φ h⟩

theorem matched (P : Partition E univ) :
    Matches (comparisonData hM P) u (localActions hM u) :=
  fun a i φ => chartDistribution_apply hM u a i φ

theorem coreNorms : Specs.IndexGeometry.GEO12.SobolevScale.norms := by
  intro M hM K _ E d P Q s
  exact norms_of_localActions hM P Q s fun u => ⟨localActions hM u, matched hM u P⟩

theorem localActions_range (P : Partition E univ) :
    ScalarRange (comparisonData hM P) (localActions hM u) := by
  intro a i φ hφ
  change chartDistribution hM u a i φ ∈ _
  erw [chartDistribution_apply hM u a i φ]
  have hz : partField (d := d) hM a i φ Complex.im = 0 := by
    funext x
    by_cases hx : x ∈ patch E a <;> simp [partField,liftTest,hx]
    exact Or.inl (Or.inr (hφ _))
  have hu : u.act 0 = 0 := by simpa using u.linear 0 _ (partField_im (d := d) hM a i φ)
  refine ⟨u.act (partField (d := d) hM a i φ Complex.re), ?_⟩
  change _ = _ + Complex.I * scalarHom K (u.act (partField (d := d) hM a i φ Complex.im))
  rw [hz,hu,map_zero,mul_zero,add_zero]
  rfl

theorem matches_unique (P : Partition E univ)
    {w : JointExpansions.AN19.DistributionSection (frames E hM)}
    (hw : Matches (comparisonData hM P) u w) : w = localActions hM u := by
  have he : w.val = (localActions hM u).val := by
    funext a i
    apply ContinuousLinearMap.ext
    intro φ
    exact (hw a i φ).trans (matched hM u P a i φ).symm
  cases w
  cases h : localActions hM u
  rw [h] at he
  cases he
  rfl

variable (P : Partition E univ) (f : DualField E) (hf : Test E univ f)

def dualCoeff (a : M) (i : Fin E.rank) (y : Eucl M) : ℂ :=
  let x := (bundleChart E hM a).symm y
  (rho d a x : ℂ) * complexify (f x ((E.coord a x).symm (Pi.single i 1)))

def splitTest (hf : Test E univ f) (j : Fin P.count) (i : Fin E.rank) :
    TestSpace (coordOpen E hM (P.center j)) := by
  let b := P.center j
  have hr := ContMDiffOn.comp (rho_smooth d b) (invSmooth E hM b)
    (fun _ hy => ((bundleChart E hM b).map_target hy).1.1)
  have hc := ContMDiffOn.comp (hf.2.2 b (Pi.single i 1)) (invSmooth E hM b)
    (fun _ hy => ((bundleChart E hM b).map_target hy).2)
  have hs : ContDiffOn ℝ ∞ (dualCoeff (d := d) hM f b i) (bundleChart E hM b).target :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hr.contDiffOn).mul
      (smoothComplexify.comp_contDiffOn hc.contDiffOn)
  exact P102.U4.coefficientTestProduct ⟨_,hs⟩ (localCut hM P j)

include hf in
theorem splitValue (j : Fin P.count) (x : M) (v : E.fiber x) :
    ∑ i, value (d := d) hM (P.center j) i (splitTest (d := d) hM P f hf j i) x v =
      (P.cut j x : ℂ) * scalarHom K (f x v) := by
  let b := P.center j
  by_cases hx : x ∈ patch E b
  · let e := E.coord b x
    have hv : ∑ i, e v i • e.symm (Pi.single i 1) = v := by
      apply e.injective
      rw [map_sum]
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    have he : scalarHom K (f x v) =
        ∑ i, scalarHom K (e v i) * scalarHom K (f x (e.symm (Pi.single i 1))) := by
      conv => lhs; rw [← hv]
      simp only [map_sum,map_smul,smul_eq_mul,map_mul]
    rw [he,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [value_in hM _ _ _ _ _ hx]
    change dualCoeff (d := d) hM f b i (bundleChart E hM b x) *
      localCut hM P j (WithLp.toLp 2 (chart (P.center j) x)) *
      scalarHom K (e v i) / (rho d b x : ℂ) = _
    rw [localCut_apply hM P j x hx]
    unfold dualCoeff
    rw [(bundleChart E hM b).left_inv ((bundleSource E hM b x).mpr hx)]
    have hn := Complex.ofReal_ne_zero.mpr (rho_pos d b hx.1).ne'
    change (rho d b x : ℂ) * scalarHom K (f x (e.symm (Pi.single i 1))) * _ * _ / _ = _
    field_simp
  · have hz : P.cut j x = 0 :=
      image_eq_zero_of_notMem_tsupport (mt (fun h => P.subordinate j h) hx)
    rw [hz,Complex.ofReal_zero,zero_mul]
    exact Finset.sum_eq_zero fun i _ => value_out hM _ _ _ x v hx


def assembleTest (w : JointExpansions.AN19.DistributionSection (frames E hM))
    (hf : Test E univ f) : ℂ :=
  ∑ p : Fin P.count × Fin E.rank,
    w.val (P.center p.1) p.2 (splitTest (d := d) hM P f hf p.1 p.2)

include hf in
theorem reconstruct :
    scalarHom K (u.act f) = assembleTest (d := d) hM P f (localActions hM u) hf := by
  let ψ := fun p : Fin P.count × Fin E.rank => splitTest (d := d) hM P f hf p.1 p.2
  let F := fun p : Fin P.count × Fin E.rank =>
    partField (d := d) hM (P.center p.1) p.2 (ψ p) Complex.re
  let G := fun p : Fin P.count × Fin E.rank =>
    partField (d := d) hM (P.center p.1) p.2 (ψ p) Complex.im
  have hF := test_sum hM u Finset.univ F (fun p => partField_re hM _ _ (ψ p))
  have hG := test_sum hM u Finset.univ G (fun p => partField_im hM _ _ (ψ p))
  have hz : Test E univ (0 : DualField E) := global_test hM _
    (fun b v => contMDiffOn_const (c := (0 : K)))
  have hu : u.act 0 = 0 := by simpa using u.linear 0 _ hf
  have H := compare_actions hM u hf hz hF.1 hG.1 (by
    intro x v
    simp only [Pi.zero_apply,LinearMap.zero_apply,map_zero,mul_zero,add_zero,
      Finset.sum_apply,LinearMap.sum_apply,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    change _ = ∑ p : Fin P.count × Fin E.rank,
      value (d := d) hM (P.center p.1) p.2 (ψ p) x v
    rw [Fintype.sum_prod_type]
    simp only [ψ,splitValue,← Finset.sum_mul,← Complex.ofReal_sum,P.unity x (mem_univ x),
      Complex.ofReal_one,one_mul])
  rw [hu,map_zero,mul_zero,add_zero,hF.2,hG.2,map_sum,map_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib] at H
  refine H.trans (Finset.sum_congr rfl fun p _ => ?_)
  exact (chartDistribution_apply hM u _ _ (ψ p)).symm

include P in
theorem localActions_injective : Function.Injective (localActions (E := E) (d := d) hM) := by
  intro u v huv
  have he : u.act = v.act := by
    funext f
    by_cases hf : Test E univ f
    · apply scalar_ext
      rw [reconstruct hM u P f hf,reconstruct hM v P f hf,huv]
    · rw [u.outside _ hf,v.outside _ hf]
  cases u
  cases v
  cases he
  rfl

def toCharts (u : Distn E d) :
    {w : JointExpansions.AN19.DistributionSection (frames E hM) //
      ScalarRange (comparisonData hM P) w} :=
  ⟨localActions hM u,localActions_range hM u P⟩

theorem identifies_of_surjective
    (hs : Function.Surjective (toCharts (d := d) hM P)) :
    Identifies d (comparisonData hM P) := by
  have hi : Function.Injective (toCharts (d := d) hM P) :=
    fun _ _ e => localActions_injective hM P (congrArg Subtype.val e)
  exact identifies_of_matches hM _ (Equiv.ofBijective _ ⟨hi,hs⟩) fun u => matched hM u P

end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
open scoped _root_.Manifold ContDiff
open JointExpansions.AN19 (TestSpace DistributionSpace DistributionSection overlap transition absJacobian)
open JointExpansions.AN19.ClosedDuality
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M} (hM : Closed M) (P : Partition E univ)
  (w : DistributionSection (frames E hM)) (hw : ScalarRange (comparisonData hM P) w)

theorem split_apply (f : DualField E) (hf : Test E univ f) (j : Fin P.count)
    (i : Fin E.rank) (y : Eucl M) :
    splitTest (d := d) hM P f hf j i y =
      let x := (bundleChart E hM (P.center j)).symm y
      (rho d (P.center j) x : ℂ) *
        scalarHom K (f x ((E.coord (P.center j) x).symm (Pi.single i 1))) *
        localCut hM P j y := rfl

include hw in
theorem assemble_range (f : DualField E) (hf : Test E univ f) :
    assembleTest (d := d) hM P f w hf ∈ range (scalarHom K) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with h|h
  · have hz (z : K) : RCLike.im z = 0 := by
      simpa [h] using (RCLike.mul_im_I_ax z).symm
    have hm (p : Fin P.count × Fin E.rank) :
        ∃ z : K, scalarHom K z =
          w.val (P.center p.1) p.2 (splitTest (d := d) hM P f hf p.1 p.2) := by
      apply hw
      intro y
      erw [split_apply hM P f hf p.1 p.2 y]
      have hc : (localCut hM P p.1 y).im = 0 := by
        change (cutFun hM P p.1 y).im = 0
        simp [cutFun,indicator]; split <;> simp
      simp [Complex.mul_im,hc,scalarHom,complexify,hz]
    choose z he using hm
    exact ⟨∑ p, z p, by rw [map_sum]; exact Finset.sum_congr rfl fun p _ => he p⟩
  · let z := assembleTest (d := d) hM P f w hf
    have hi : scalarHom K RCLike.I = Complex.I := by
      apply Complex.ext <;> simp [scalarHom,complexify,h]
    exact ⟨(z.re : K) + (z.im : K) * RCLike.I, by
      rw [map_add,map_mul,scalar_real,scalar_real,hi,Complex.re_add_im]⟩

open scoped Classical in
def inverseAction (hw : ScalarRange (comparisonData hM P) w) (f : DualField E) : K :=
  if hf : Test E univ f then (assemble_range (d := d) hM P w hw f hf).choose else 0

theorem inverse_apply (f : DualField E) (hf : Test E univ f) :
    scalarHom K (inverseAction (d := d) hM P w hw f) = assembleTest (d := d) hM P f w hf := by
  rw [inverseAction,dite_eq_left hf]
  exact (assemble_range (d := d) hM P w hw f hf).choose_spec

theorem inverse_add (f g : DualField E) (hf : Test E univ f) (hg : Test E univ g) :
    inverseAction (d := d) hM P w hw (f + g) =
      inverseAction (d := d) hM P w hw f + inverseAction (d := d) hM P w hw g := by
  apply scalar_ext
  rw [map_add,inverse_apply _ _ _ _ _ (test_add hM hf hg),inverse_apply _ _ _ _ _ hf,
    inverse_apply _ _ _ _ _ hg]
  unfold assembleTest
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← map_add]
  congr 1
  apply TestFunction.ext
  intro y
  simp only [split_apply,Pi.add_apply,LinearMap.add_apply,map_add,mul_add,add_mul,
    FunLike.coe_add]

theorem inverse_linear (c : K) (f : DualField E) (hf : Test E univ f) :
    inverseAction (d := d) hM P w hw (c • f) =
      c * inverseAction (d := d) hM P w hw f := by
  apply scalar_ext
  rw [map_mul,inverse_apply _ _ _ _ _ (test_scale hM hf c),inverse_apply _ _ _ _ _ hf]
  unfold assembleTest
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← smul_eq_mul,← map_smul]
  congr 1
  apply TestFunction.ext
  intro y
  simp [split_apply,smul_eq_mul]
  ring

section
open JointExpansions.AN19 (SmoothAtlas FiniteLocalization)
variable {n : ℕ} {A : SmoothAtlas n} {a b : A.Index}
  (χ : TestSpace (JointExpansions.AN19.patch A a))
  (η : TestSpace (JointExpansions.AN19.patch A b))

def crop : TestSpace (JointExpansions.AN19.patch A a) :=
  ⟨crossCut χ η, (crossCut χ η).contDiff, (crossCut χ η).hasCompactSupport,
    (crossCut χ η).tsupport_subset.trans fun _ h => h.1⟩

theorem crop_support : tsupport (crop χ η) ⊆ overlap A b a :=
  (crossCut χ η).tsupport_subset

theorem crop_sum (L : FiniteLocalization A) : ∑ j, crop χ (L.cut j) = χ := by
  apply TestFunction.ext
  intro x
  let ev : TestSpace (JointExpansions.AN19.patch A a) →+ ℂ :=
    ⟨⟨fun ψ => ψ x,rfl⟩,fun _ _ => rfl⟩
  refine (map_sum ev (fun j => crop χ (L.cut j)) Finset.univ).trans ?_
  change ∑ j, crossCut χ (L.cut j) x = χ x
  by_cases hx : x ∈ (A.chart a).target
  · conv_rhs => rw [← mul_one (χ x),← L.unity ((A.chart a).symm x),Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cross_apply]
    by_cases hy : (A.chart a).symm x ∈ (A.chart (L.idx k)).source
    · rw [indicator_of_mem (show x ∈ overlap A (L.idx k) a from ⟨hx,hy⟩),indicator_of_mem hy]
      rfl
    · rw [indicator_of_notMem (show x ∉ overlap A (L.idx k) a from fun h => hy h.2),
        indicator_of_notMem hy,mul_zero]
  · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (χ.tsupport_subset h))
    simp [cross_apply,indicator,hz]

theorem crop_at {y : JointExpansions.AN19.E n} (hy : y ∈ overlap A a b) :
    crop χ η (transition A a b y) = χ (transition A a b y) * η y := by
  have hi : (A.chart a).symm (transition A a b y) = (A.chart b).symm y :=
    (A.chart a).left_inv hy.2
  have ho : transition A a b y ∈ overlap A b a :=
    ⟨(A.chart a).map_source hy.2, by rw [mem_preimage,hi]; exact (A.chart b).map_target hy.1⟩
  change crossCut χ η _ = _
  rw [cross_apply,indicator_of_mem ho]
  change _ * η (A.chart b ((A.chart a).symm (transition A a b y))) = _
  rw [hi,(A.chart b).right_inv hy.1]
end

variable (a : M) (i : Fin E.rank)
theorem domain_to_coord :
    (piEquiv M).symm '' Sobolev.domain E a univ ⊆ coordOpen E hM a := by
  rintro _ ⟨_,⟨x,⟨hx,_⟩,rfl⟩,rfl⟩
  exact (bundleChart E hM a).map_source ((bundleSource E hM a x).mpr hx)

def pushTest (φ : X M → K) (hφ : TestOn (Sobolev.domain E a univ) φ) :
    TestSpace (coordOpen E hM a) := by
  let ψ := (complexifyCLM K) ∘ φ ∘ piEquiv M
  have hc := hφ.2.1.image (piEquiv M).symm.continuous
  have hs : tsupport ψ ⊆ (piEquiv M).symm '' tsupport φ := by
    apply closure_minimal _ hc.isClosed
    intro y hy
    refine ⟨piEquiv M y, subset_tsupport _ ?_, (piEquiv M).symm_apply_apply y⟩
    intro hz
    exact hy (by simp [ψ,hz])
  exact ⟨ψ,(complexifyCLM K).contDiff.comp (hφ.1.comp (piEquiv M).contDiff),
    hc.of_isClosed_subset isClosed_closure hs,
    hs.trans ((image_mono hφ.2.2).trans (domain_to_coord hM a))⟩

theorem norm_scalarHom (z : K) : ‖scalarHom K z‖ = ‖z‖ := by
  have he : ‖scalarHom K z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,RCLike.norm_sq_eq_def]
    rfl
  nlinarith [norm_nonneg z,norm_nonneg (scalarHom K z)]

set_option maxHeartbeats 550000 in
theorem split_lift (φ : X M → K) (hφ : TestOn (Sobolev.domain E a univ) φ)
    (j : Fin P.count) (l : Fin E.rank) :
    splitTest (d := d) hM P _ (lift_is_test E hM d a i φ hφ) j l =
      moveTest (frames E hM) a (P.center j) i l
        (crop (pushTest hM a φ hφ) (localCut hM P j))
        (crop_support _ _) := by
  apply TestFunction.ext
  intro y
  let b := P.center j
  let x := (bundleChart E hM b).symm y
  let χ := pushTest hM a φ hφ
  let η := localCut hM P j
  erw [split_apply,congrFun (moveTest_eq (frames E hM) a b i l (crop χ η)
    (crop_support χ η)) y]
  dsimp only
  by_cases ho : y ∈ overlap (bundleAtlas E hM) a b
  · have ha : x ∈ patch E a := (bundleSource E hM a x).mp ho.2
    have hb : x ∈ patch E b := (bundleSource E hM b x).mp ((bundleChart E hM b).map_target ho.1)
    let J := absJacobian (transition (bundleAtlas E hM) a b) y
    have hr : (rho d b x : ℂ) = (rho d a x : ℂ) * J := by
      unfold J
      rw [jacobian E hM ho,rho_change d ha.1 hb.1,Complex.ofReal_mul]
    have hn := Complex.ofReal_ne_zero.mpr (rho_pos d a ha.1).ne'
    erw [indicator_of_mem ho,crop_at χ η ho]
    change (rho d b x : ℂ) * scalarHom K
      (liftTest E d a i (fun _ => 1) φ x ((E.coord b x).symm (Pi.single l 1))) * η y = _
    simp only [liftTest,ite_eq_left ha,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,
      LinearEquiv.coe_coe,LinearMap.proj_apply,map_mul,scalar_real,Complex.ofReal_div,
      Complex.ofReal_one,hr]
    let z := scalarHom K (E.coord a x ((E.coord b x).symm (Pi.single l 1)) i)
    change _ = z * (scalarHom K (φ (chart a x)) * η y) * (J : ℂ)
    dsimp only [z]
    field_simp
  · erw [indicator_of_notMem ho]
    by_cases ht : y ∈ (bundleChart E hM b).target
    · have ha : x ∉ patch E a := fun hx => ho ⟨ht,(bundleSource E hM a x).mpr hx⟩
      change _ * scalarHom K (liftTest E d a i _ φ x _) * _ = _
      simp [liftTest,ha]
    · have hz : η y = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (η.tsupport_subset h)
      exact mul_eq_zero_of_right _ hz

theorem assemble_lift (φ : X M → K) (hφ : TestOn (Sobolev.domain E a univ) φ) :
    assembleTest (d := d) hM P _ w (lift_is_test E hM d a i φ hφ) =
      w.val a i (pushTest hM a φ hφ) := by
  unfold assembleTest
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← crop_sum (pushTest hM a φ hφ) (localization hM P),map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [glue_move w a (P.center j) i _ (crop_support (pushTest hM a φ hφ) (localCut hM P j))]
  exact Finset.sum_congr rfl fun l _ => congrArg (w.val (P.center j) l)
    (split_lift (d := d) hM P a i φ hφ j l)

theorem localBound {n : ℕ} {Ω : TopologicalSpace.Opens (JointExpansions.AN19.E n)}
    (T : DistributionSpace Ω) (D : TopologicalSpace.Compacts (JointExpansions.AN19.E n))
    (hD : (D : Set (JointExpansions.AN19.E n)) ⊆ (Ω : Set (JointExpansions.AN19.E n))) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : TestSpace Ω, tsupport ψ ⊆ D →
      ∀ B : ℝ, 0 ≤ B → (∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j ψ y‖ ≤ B) →
      ‖T ψ‖ ≤ C * B := by
  let L := T.comp (TestFunction.ofSupportedInCLM ℂ hD)
  let q := (normSeminorm ℂ ℂ).comp L.toLinearMap
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℂ _ ℂ ⊤ D) q L.continuous.norm
  refine ⟨s.sup id,C,C.coe_nonneg,?_⟩
  intro ψ hψ B hB hb
  let f : ContDiffMapSupportedIn _ ℂ ⊤ D := ⟨ψ,ψ.contDiff,fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hψ h))⟩
  refine (hc f).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  refine Seminorm.finset_sup_apply_le hB fun j hj => ?_
  exact (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ hB j f).mpr
    fun y _ => hb j (Finset.le_sup (f := id) hj) y

theorem push_bound (φ : X M → K) (hφ : TestOn (Sobolev.domain E a univ) φ)
    (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j φ y‖ ≤ B) :
    ∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j (pushTest hM a φ hφ) y‖ ≤
      ‖complexifyCLM K‖ * (B * (max 1 ‖(piEquiv M).toContinuousLinearMap‖)^m) := by
  intro j hj y
  let G := (piEquiv M).toContinuousLinearMap
  change ‖iteratedFDeriv ℝ j (complexifyCLM K ∘ φ ∘ G) y‖ ≤ _
  refine ((complexifyCLM K).norm_iteratedFDeriv_comp_left
    (hφ.1.comp G.contDiff).contDiffAt (by simp)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [G.iteratedFDeriv_comp_right hφ.1 y (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  refine mul_le_mul (hb j hj _) ?_ (by positivity) hB
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (pow_le_pow_left₀ (norm_nonneg G) (le_max_right 1 _) j).trans
    (pow_le_pow_right₀ (le_max_left _ _) hj)

def fromCharts (hw : ScalarRange (comparisonData hM P) w) : Distn E d where
  act := inverseAction (d := d) hM P w hw
  outside f hf := by simp [inverseAction,hf]
  add := inverse_add hM P w hw
  linear := inverse_linear hM P w hw
  bound a i L hL hsub := by
    have hi := M.model.interior_union_boundary_eq_univ (M := M.carrier)
    rw [hM.2,union_empty] at hi
    rw [hi,inter_univ] at hsub
    let D : TopologicalSpace.Compacts (Eucl M) :=
      ⟨(piEquiv M).symm '' L,hL.image (piEquiv M).symm.continuous⟩
    obtain ⟨m,C,hC,hc⟩ := localBound (w.val a i) D
      ((image_mono hsub).trans (domain_to_coord hM a))
    let R := max 1 ‖(piEquiv M).toContinuousLinearMap‖
    refine ⟨m,C * ‖complexifyCLM K‖ * R^m,by unfold R; positivity,?_⟩
    intro φ hφ B hB hb
    have ht : TestOn (Sobolev.domain E a univ) φ :=
      ⟨hφ.1,hφ.2.1,hφ.2.2.trans hsub⟩
    have hs : tsupport (pushTest hM a φ ht) ⊆ D := by
      apply closure_minimal _ D.isCompact.isClosed
      intro y hy
      refine ⟨piEquiv M y,hφ.2.2 (subset_tsupport _ ?_), (piEquiv M).symm_apply_apply y⟩
      intro hz
      apply hy
      change complexifyCLM K (φ (piEquiv M y)) = 0
      rw [hz,map_zero]
    rw [← norm_scalarHom, inverse_apply _ _ _ _ _ (lift_is_test E hM d a i φ ht),
      assemble_lift]
    exact (hc _ hs _ (by positivity) (push_bound hM a φ ht m B hB hb)).trans_eq (by
      unfold R; ring)

theorem fromCharts_lift (φ : X M → K) (hφ : TestOn (Sobolev.domain E a univ) φ) :
    scalarHom K ((fromCharts (d := d) hM P w hw).act (liftTest E d a i (fun _ => 1) φ)) =
      w.val a i (pushTest hM a φ hφ) :=
  (inverse_apply (d := d) hM P w hw _ (lift_is_test E hM d a i φ hφ)).trans
    (assemble_lift hM P w a i φ hφ)

theorem fromCharts_matches :
    Matches (comparisonData hM P) (fromCharts (d := d) hM P w hw) w := by
  intro a i φ
  let R : ℂ →L[ℝ] K := RCLike.ofRealCLM.comp Complex.reCLM
  let J : ℂ →L[ℝ] K := RCLike.ofRealCLM.comp Complex.imCLM
  have ht (T : ℂ →L[ℝ] K) :
      TestOn (Sobolev.domain E a univ) (readPart T φ) := by
    obtain ⟨h1,h2,h3⟩ := readPart_test hM a T φ
    exact ⟨h1,h2,h3.trans ((image_mono φ.tsupport_subset).trans (coord_subset hM a))⟩
  let u := fromCharts (d := d) hM P w hw
  change w.val a i φ = scalarHom K (u.act (liftTest E d a i (fun _ => 1) (readPart R φ))) +
    Complex.I * scalarHom K (u.act (liftTest E d a i (fun _ => 1) (readPart J φ)))
  erw [fromCharts_lift hM P w hw a i _ (ht R),fromCharts_lift hM P w hw a i _ (ht J),
    ← smul_eq_mul,← map_smul,← map_add]
  apply congrArg (w.val a i)
  apply TestFunction.ext
  intro y
  change φ y = scalarHom K ((φ y).re : K) + Complex.I * scalarHom K ((φ y).im : K)
  rw [scalar_real,scalar_real,mul_comm,Complex.re_add_im]

theorem toCharts_surjective : Function.Surjective (toCharts (d := d) hM P) := by
  rintro ⟨v,hv⟩
  refine ⟨fromCharts hM P v hv, Subtype.ext ?_⟩
  exact (matches_unique hM _ P (fromCharts_matches hM P v hv)).symm

theorem coreComparison : Specs.IndexGeometry.GEO12.SobolevScale.comparison := by
  intro M hM K _ E d
  exact ⟨partition_exists hM E,fun P =>
    ⟨comparisonData hM P,identifies_of_surjective hM P (toCharts_surjective hM P)⟩⟩
end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
open scoped ENNReal ComplexConjugate
open JointExpansions.AN19 JointExpansions.AN19.ClosedDuality
open JointExpansions.AN19.CoordinateSobolev JointExpansions.AN19.SobolevCore
open P102.U4 (testToSchwartz zeroExtension)
open private synth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore

variable {K : Type} [RCLike K]

def projectScalar (K : Type) [RCLike K] (z : ℂ) : K :=
  (z.re : K) + (z.im : K) * RCLike.I

theorem project_re (z : ℂ) : RCLike.re (projectScalar K z) = z.re := by
  simp [projectScalar]

theorem project_conj (z : ℂ) : conj (projectScalar K z) = projectScalar K (conj z) := by
  simp [projectScalar]

theorem project_mul (r : K) (z : ℂ) :
    projectScalar K (scalarHom K r * z) = r * projectScalar K z := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := K) with h|h
  · have hz : RCLike.im r = 0 := by simpa [h] using (RCLike.mul_im_I_ax r).symm
    have he : (RCLike.re r : K) = r := by simpa [h] using RCLike.re_add_im r
    simp [projectScalar,scalarHom,complexify,Complex.mul_re,h,hz,he]
  · have hi : scalarHom K RCLike.I = Complex.I := by
      apply Complex.ext <;> simp [scalarHom,complexify,h]
    have he (x : ℂ) : scalarHom K (projectScalar K x) = x := by
      rw [projectScalar,map_add,map_mul,scalar_real,scalar_real,hi,Complex.re_add_im]
    apply scalar_ext
    rw [he,map_mul,he]

theorem scalar_closed : IsClosed (range (scalarHom K)) := by
  have he : range (scalarHom K) = {z | scalarHom K (projectScalar K z) = z} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact congrArg (scalarHom K) (RCLike.re_add_im x)
    · exact fun h => ⟨_,h⟩
  rw [he]
  have hc : Continuous (projectScalar K) := by
    unfold projectScalar
    have h : Continuous ((↑) : ℝ → K) := RCLike.ofRealCLM.continuous
    fun_prop
  exact isClosed_eq ((complexifyCLM K).continuous.comp hc) continuous_id

@[instance_reducible] def ambientIP (K : Type) [RCLike K] (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : InnerProductSpace K V where
  toModule := Module.compHom V (scalarHom K)
  norm_smul_le r v := by
    change ‖scalarHom K r • v‖ ≤ _
    rw [norm_smul,norm_scalarHom]
  inner x y := projectScalar K (inner ℂ x y)
  norm_sq_eq_re_inner x := by rw [project_re]; exact @InnerProductSpace.norm_sq_eq_re_inner ℂ V _ _ _ x
  conj_inner_symm x y := by rw [project_conj,inner_conj_symm]
  add_left x y z := by
    rw [inner_add_left]
    simp [projectScalar,add_mul,add_add_add_comm]
  smul_left x y r := by
    have he : conj (scalarHom K r) = scalarHom K (conj r) := by
      apply Complex.ext <;> simp [scalarHom,complexify]
    change projectScalar K (inner ℂ (scalarHom K r • x) y) = _
    rw [inner_smul_left,he,project_mul]

theorem eval_cont {n r : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] (L : FiniteLocalization A)
    (B : FrameBundle A r) (s : ℝ) (a : A.Index) (i : Fin r)
    (φ : TestSpace (JointExpansions.AN19.patch A a)) :
    ∃ F : Ambient L r → ℂ, Continuous F ∧
      ∀ v : ClosedSobolev B s, F (coords L v) = v.val.val a i φ := by
  let ψ := zeroExtension ℂ le_top φ
  refine ⟨_,(synth_cont s (testToSchwartz n ℂ ψ)).comp
    (reconstruct_cont L s B i (larger φ)),?_⟩
  intro v
  rw [Function.comp_apply,reconstruct_coords]
  exact (piece_raw _ (larger φ) (v.property a i _) ψ).trans
    (localize_one _ _ φ (larger_eq φ))

variable {M : Manifold} {E : SmoothBundle M K} {d : IndexGeometry.GEO12.PositiveDensity M}
  {P : Partition E univ}

theorem scalarRange_closed (C : Comparison P) (s : ℝ) :
    IsClosed {z : Ambient C.L E.rank | ∃ v : ClosedSobolev C.B s,
      coords C.L v = z ∧ ScalarRange C v.val} := by
  obtain ⟨_,V,hV,hR⟩ := ClosedDuality.complete C.B s C.L
  rw [hR] at hV
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨v,rfl⟩ := hV.closure_subset_iff.mpr (show {z | ∃ v : ClosedSobolev C.B s,
    coords C.L v = z ∧ ScalarRange C v.val} ⊆ range (coords (B := C.B) (s := s) C.L)
      from fun _ ⟨u,hu,_⟩ => ⟨u,hu⟩) hz
  refine ⟨v,rfl,?_⟩
  intro a i φ hφ
  obtain ⟨F,hF,h⟩ := eval_cont C.L C.B s a i φ
  rw [← h v]
  apply closure_minimal _ ((scalar_closed (K := K)).preimage hF) hz
  rintro _ ⟨u,rfl,hu⟩
  rw [mem_preimage,h u]
  exact hu a i φ hφ

theorem makeModel {s : ℝ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (c : Space d P s → V)
    (hi : Function.Injective c) (hc : IsClosed (range c)) (hz : (0 : V) ∈ range c)
    (hn : ∀ u, hNorm P s u.val = ENNReal.ofReal ‖c u‖)
    (hl : ∀ u v, ∀ a b : K, ∃ w, c w = scalarHom K a • c u + scalarHom K b • c v ∧
      ∀ f, w.val.act f = a * u.val.act f + b * v.val.act f) :
    Nonempty (Model d P s) := by
  let : InnerProductSpace K V := ambientIP K V
  let W : Submodule K V := {
    carrier := range c
    zero_mem' := hz
    add_mem' := by
      rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      obtain ⟨w,hw,_⟩ := hl u v 1 1
      exact ⟨w,by simpa using hw⟩
    smul_mem' := by
      rintro a _ ⟨u,rfl⟩
      obtain ⟨w,hw,_⟩ := hl u u a 0
      exact ⟨w,by change c w = scalarHom K a • c u; simpa using hw⟩ }
  let : CompleteSpace W := hc.completeSpace_coe
  let e : Space d P s ≃ W := Equiv.ofInjective c hi
  have he (x : W) : c (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  refine ⟨⟨W,e,?_,hn⟩⟩
  intro x y a f
  obtain ⟨w,hw,ha⟩ := hl (e.symm x) (e.symm y) 1 a
  rw [map_one,one_smul,he,he] at hw
  have eq : e.symm (x + a • y) = w := hi ((he _).trans hw.symm)
  rw [eq,ha,one_mul]

local instance compactAtlas (E : SmoothBundle M K) (hM : Closed M) :
    CompactSpace (bundleAtlas E hM).Base := hM.1

variable (hM : Closed M) (Q : Partition E univ) (s : ℝ)

def chartMember (u : Space d Q s) : ClosedSobolev (frames E hM) s :=
  ⟨localActions hM u.val,(match_mem hM (comparisonData hM Q) u.val _
    (matched hM u.val Q) s).mp u.property⟩

theorem chartMember_injective : Function.Injective (chartMember (d := d) hM Q s) :=
  fun _ _ h => Subtype.ext (localActions_injective hM Q (congrArg Subtype.val h))

theorem chartMember_exists (v : ClosedSobolev (frames E hM) s)
    (hv : ScalarRange (comparisonData hM Q) v.val) :
    ∃ u : Space d Q s, chartMember hM Q s u = v := by
  obtain ⟨u,hu⟩ := toCharts_surjective (d := d) hM Q ⟨v.val,hv⟩
  have he : localActions hM u = v.val := congrArg Subtype.val hu
  have h : Matches (comparisonData hM Q) u v.val := he ▸ matched hM u Q
  exact ⟨⟨u,(match_mem hM (comparisonData hM Q) u _ h s).mpr v.property⟩,Subtype.ext he⟩

def scaledCoords (u : Space d Q s) : Ambient (localization hM Q) E.rank :=
  (factor M.dim)⁻¹ • coords (localization hM Q) (chartMember hM Q s u)

theorem scaledCoords_norm (u : Space d Q s) :
    hNorm Q s u.val = ENNReal.ofReal ‖scaledCoords hM Q s u‖ := by
  have he : ‖coords (localization hM Q) (chartMember hM Q s u)‖ =
      factor M.dim * (hNorm Q s u.val).toReal :=
    match_norm (comparisonData hM Q) u _ (matched hM u.val Q)
  have hp : 0 < factor M.dim := by unfold factor; positivity
  rw [scaledCoords,norm_smul,Real.norm_of_nonneg (by positivity),he,
    inv_mul_cancel_left₀ hp.ne',ENNReal.ofReal_toReal (hNorm_finite u)]

theorem scaledCoords_closed : IsClosed (range (scaledCoords (d := d) hM Q s)) := by
  have hp : 0 < factor M.dim := by unfold factor; positivity
  let C := comparisonData hM Q
  let F : Ambient (localization hM Q) E.rank → Ambient C.L E.rank := fun z => factor M.dim • z
  have he : range (scaledCoords (d := d) hM Q s) =
      F ⁻¹' {z | ∃ v : ClosedSobolev C.B s, coords C.L v = z ∧ ScalarRange C v.val} := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨chartMember hM Q s u,(smul_inv_smul₀ hp.ne' _).symm, localActions_range hM u.val Q⟩
    · rintro ⟨v,hv,h⟩
      obtain ⟨u,rfl⟩ := chartMember_exists (d := d) hM Q s v h
      refine ⟨u,?_⟩
      change (factor M.dim)⁻¹ • coords C.L (chartMember hM Q s u) = z
      erw [hv]
      exact inv_smul_smul₀ hp.ne' z
  rw [he]
  exact (scalarRange_closed C s).preimage (continuous_id.const_smul (factor M.dim))

include Q in
theorem action_comb (u v t : Distn E d) (a b : K)
    (he : ∀ j i, (localActions hM t).val j i =
      scalarHom K a • (localActions hM u).val j i +
      scalarHom K b • (localActions hM v).val j i)
    (f : DualField E) : t.act f = a * u.act f + b * v.act f := by
  by_cases hf : Test E univ f
  · apply scalar_ext
    rw [map_add,map_mul,map_mul,reconstruct hM t Q f hf,reconstruct hM u Q f hf,
      reconstruct hM v Q f hf]
    unfold assembleTest
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    erw [he (Q.center p.1) p.2]
    rfl
  · simp [u.outside f hf,v.outside f hf,t.outside f hf]

theorem scaledCoords_comb (u v : Space d Q s) (a b : K) :
    ∃ t : Space d Q s, scaledCoords hM Q s t =
        scalarHom K a • scaledCoords hM Q s u + scalarHom K b • scaledCoords hM Q s v ∧
      ∀ f, t.val.act f = a * u.val.act f + b * v.val.act f := by
  let : CompactSpace (bundleAtlas E hM).Base := hM.1
  let U := chartMember hM Q s u
  let V := chartMember hM Q s v
  let W := combine U V (scalarHom K a) (scalarHom K b)
  have hW : ScalarRange (comparisonData hM Q) W.val := by
    intro j i φ hφ
    obtain ⟨x,hx⟩ := localActions_range hM u.val Q j i φ hφ
    obtain ⟨y,hy⟩ := localActions_range hM v.val Q j i φ hφ
    refine ⟨a*x + b*y,?_⟩
    change scalarHom K (a*x + b*y) = scalarHom K a * (localActions hM u.val).val j i φ +
      scalarHom K b * (localActions hM v.val).val j i φ
    change scalarHom K x = _ at hx
    change scalarHom K y = _ at hy
    rw [map_add,map_mul,map_mul,hx,hy]
    rfl
  obtain ⟨t,ht⟩ := chartMember_exists (d := d) hM Q s W hW
  refine ⟨t,?_,action_comb hM Q _ _ _ _ _ ?_⟩
  · unfold scaledCoords
    rw [ht]
    unfold W
    rw [coords_combine,smul_add,smul_comm (scalarHom K a),
      smul_comm (scalarHom K b)]
  · intro j i
    exact congrArg (fun z : ClosedSobolev (frames E hM) s => z.val.val j i) ht

include hM in
theorem model_exists : Nonempty (Model d Q s) := by
  have hp : 0 < factor M.dim := by unfold factor; positivity
  refine makeModel (scaledCoords (d := d) hM Q s) ?_ (scaledCoords_closed hM Q s)
    ?_ (scaledCoords_norm hM Q s) (scaledCoords_comb hM Q s)
  · intro u v h
    apply chartMember_injective hM Q s
    apply coords_injective (localization hM Q)
    exact (smul_right_injective _ (inv_ne_zero hp.ne')) h
  · have hz : ScalarRange (comparisonData hM Q) (zeroSection (frames E hM) s).val :=
      fun _ _ _ _ => ⟨0,(scalarHom K).map_zero⟩
    obtain ⟨u,_⟩ := chartMember_exists (d := d) hM Q s _ hz
    obtain ⟨v,hv,_⟩ := scaledCoords_comb hM Q s u u 0 0
    exact ⟨v,by simpa using hv⟩

theorem action_ext {u v : Distn E d} (h : ∀ f, u.act f = v.act f) : u = v := by
  have he := funext h
  cases u
  cases v
  cases he
  rfl

variable {s t : ℝ}

theorem Model.zero_act (R : Model d P s) (f : DualField E) :
    (R.e.symm 0).val.act f = 0 := by
  have h := R.action 0 0 1 f
  simpa using h.symm

theorem Model.add_act (R : Model d P s) (x y : R.V) (f : DualField E) :
    (R.e.symm (x+y)).val.act f = (R.e.symm x).val.act f + (R.e.symm y).val.act f := by
  simpa using R.action x y 1 f

theorem Model.smul_act (R : Model d P s) (a : K) (x : R.V) (f : DualField E) :
    (R.e.symm (a • x)).val.act f = a * (R.e.symm x).val.act f := by
  simpa [R.zero_act] using R.action 0 x a f

theorem model_inclusion (R : Model d P s) (S : Model d P t) (h : s ≤ t) :
    ∃ T : S.V →L[K] R.V, ‖T‖ ≤ 1 ∧
      ∀ x, (R.e.symm (T x)).val = (S.e.symm x).val := by
  let F := fun x : S.V => R.e ⟨(S.e.symm x).val,(coreInclusion P h).1 (S.e.symm x).property⟩
  have he (x) : (R.e.symm (F x)).val = (S.e.symm x).val := by simp [F]
  let L : S.V →ₗ[K] R.V := {
    toFun := F
    map_add' x y := by
      apply R.e.symm.injective
      apply Subtype.ext
      apply action_ext
      intro f
      rw [he,R.add_act,he,he,S.add_act]
    map_smul' a x := by
      apply R.e.symm.injective
      apply Subtype.ext
      apply action_ext
      intro f
      rw [he,RingHom.id_apply,R.smul_act,he,S.smul_act] }
  have hb (x) : ‖L x‖ ≤ 1 * ‖x‖ := by
    have hn := (coreInclusion P h).2 _ (S.e.symm x).property
    have hr := R.norm (R.e.symm (F x))
    rw [he,R.e.apply_symm_apply] at hr
    rw [hr,S.norm (S.e.symm x),S.e.apply_symm_apply] at hn
    rw [one_mul]
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg x)).mp hn
  exact ⟨L.mkContinuous 1 hb,ContinuousLinearMap.opNorm_le_bound _ zero_le_one hb,he⟩

end IndexGeometry.GEO12.Sobolev.Scale

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace IndexGeometry.GEO12.Sobolev.Scale

theorem weak_selection {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (x : ℕ → V) (hx : ∀ n, x n ∈ Metric.closedBall (0 : V) 1) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ v ∈ Metric.closedBall (0 : V) 1,
      ∀ T : V →L[ℝ] ℂ, Tendsto (fun n => T (x (k n) - v)) atTop (𝓝 0) := by
  have hb := (Metric.isBounded_closedBall (x := (0 : V)) (r := 1)).subset
    (range_subset_iff.mpr hx)
  obtain ⟨k,hk,v,hv⟩ := JointAnalysis.AN08.C01_04.weakSubsequence ℝ V
    (ExpandedFA.P1.C14ReflexiveExamples.hilbert_reflexive ℝ V) x hb
  have he (f : V →L[ℝ] ℝ) : Tendsto (fun n => f (x (k n))) atTop (𝓝 (f v)) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ V).flip f).tendsto _).comp hv
  refine ⟨k,hk,v,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    by_cases hz : ‖v‖ = 0
    · simp [hz]
    obtain ⟨f,hf,hfv⟩ := exists_dual_vector ℝ v hz
    have hle : ‖f v‖ ≤ 1 := le_of_tendsto (he f).norm (Eventually.of_forall fun n =>
      (f.le_opNorm _).trans (by simpa [hf] using hx (k n)))
    simpa [hfv] using hle
  · intro T
    have hr := (he (Complex.reCLM.comp T)).sub_const (T v).re
    have hi := (he (Complex.imCLM.comp T)).sub_const (T v).im
    have h := hr.ofReal.add (hi.ofReal.mul_const Complex.I)
    simpa [map_sub,Complex.ofReal_sub,sub_mul,sub_add_sub_comm,Complex.re_add_im] using h

variable {M : Manifold}

theorem low_freq (F : ℕ → X M → ℂ) (hc : ∀ n, Continuous (F n))
    (ht : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 0))
    (D : Set (X M)) (hD : IsCompact D) (C : ℝ) (hb : ∀ n, ∀ y ∈ D, ‖F n y‖ ≤ C) :
    Tendsto (fun n => eLpNorm (D.indicator (F n)) 2 volume) atTop (𝓝 0) := by
  let μ := (volume : Measure (X M)).restrict D
  have hm : IsFiniteMeasure μ := ⟨by simpa [μ] using hD.measure_lt_top (μ := volume)⟩
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n y => ‖F n y‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
    (fun _ => (ENNReal.ofReal C) ^ (2 : ℝ))
    (fun n => (ENNReal.continuous_rpow_const.comp (hc n).enorm).measurable)
    (fun n => (ae_restrict_mem hD.measurableSet).mono fun y hy =>
      ENNReal.rpow_le_rpow (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb n y hy))
        (by norm_num))
    (by rw [lintegral_const]; finiteness)
    (Eventually.of_forall fun y => by simpa using (ht y).enorm.ennrpow_const 2)
  simp only [lintegral_zero] at h
  simp_rw [eLpNorm_indicator_eq_eLpNorm_restrict hD.measurableSet.nullMeasurableSet]
  have he (n) : eLpNorm (F n) 2 μ =
      (∫⁻ y, ‖F n y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hc n).aestronglyMeasurable]
    norm_num
  change Tendsto (fun n => eLpNorm (F n) 2 μ) _ _
  simp_rw [he]
  simpa using h.ennrpow_const (1 / 2)

theorem low_uniform {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (T : X M → V →L[ℝ] ℂ) (hc : ∀ v, Continuous fun ξ => T ξ v)
    (x : ℕ → V) (hx : ∀ n, ‖x n‖ ≤ 2) (D : Set (X M)) (hD : IsCompact D) :
    ∃ C : ℝ, ∀ n, ∀ ξ ∈ D, ‖T ξ (x n)‖ ≤ C := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun y : D => T y) (fun v => by
    obtain ⟨B,hB⟩ := hD.exists_bound_of_continuousOn (hc v).continuousOn
    exact ⟨B,fun y => hB y y.property⟩)
  exact ⟨C * 2,fun n ξ hξ => ((T ξ).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hx n) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hC ⟨ξ,hξ⟩) (by norm_num)))⟩

variable {K : Type} [RCLike K] {E : SmoothBundle M K} {d : PositiveDensity M}
    {P : Partition E univ} {s t : ℝ}

theorem freq_decay (hs : s < t) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ENNReal.ofReal (R ^ (s/2 - t/2)) * 2 ≤ ε ∧
      ∀ ξ : X M, ξ ∉ Metric.closedBall 0 R →
        (1 + ∑ j, ξ j ^ 2 : ℝ) ^ (s/2 - t/2) ≤ R ^ (s/2 - t/2) := by
  have h : Tendsto (fun R : ℝ => R ^ (s/2 - t/2)) atTop (𝓝 0) := by
    rw [← neg_sub]
    exact tendsto_rpow_neg_atTop (by linarith)
  have he : Tendsto (fun R : ℝ => ENNReal.ofReal (R ^ (s/2 - t/2)) * 2) atTop (𝓝 0) := by
    simp_rw [mul_two]
    simpa using (ENNReal.tendsto_ofReal h).add (ENNReal.tendsto_ofReal h)
  obtain ⟨R,hR,hb⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((ENNReal.tendsto_nhds_zero.mp he) ε hε)).exists
  refine ⟨R,hR,hb,fun ξ hξ => Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by linarith)⟩
  by_contra! hlt
  apply hξ
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ R)).mpr fun j => ?_
  have hh : ξ j ^ 2 ≤ ∑ i, ξ i ^ 2 := Finset.single_le_sum
    (f := fun i => ξ i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [sq_nonneg (ξ j - 1),sq_nonneg (ξ j + 1)]

theorem weight_tendsto (hs : s < t) (u : ℕ → Distn E d) (j : Fin P.count) (i : Fin E.rank)
    (hb : ∀ n, eLpNorm (weighted P t (u n) j i) 2 volume ≤ 2)
    (hc : ∀ n, Continuous (weighted P s (u n) j i))
    (hl : ∀ R : ℝ, Tendsto (fun n => eLpNorm
      ((Metric.closedBall 0 R).indicator (weighted P s (u n) j i)) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (weighted P s (u n) j i) 2 volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨R,hR,hbR,hξ⟩ := freq_decay (M := M) hs (ε/2) (ENNReal.half_pos hε.ne')
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hl R) _ (ENNReal.half_pos hε.ne')] with n hn
  let D : Set (X M) := Metric.closedBall 0 R
  let f := weighted P s (u n) j i
  have hd : MeasurableSet D := measurableSet_closedBall
  have he : f = D.indicator f + Dᶜ.indicator f := by
    funext y
    by_cases hy : y ∈ D <;> simp [hy]
  have hh : eLpNorm (Dᶜ.indicator f) 2 volume ≤ ε / 2 := by
    refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hc n).aestronglyMeasurable.indicator hd.compl) ?_ 2)
      (le_trans (mul_le_mul_right (hb n) _) hbR)
    filter_upwards with ξ
    by_cases hy : ξ ∈ D
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hy),norm_zero]
      positivity
    rw [indicator_of_mem (show ξ ∈ Dᶜ from hy)]
    let W := 1 + ∑ k, ξ k ^ 2
    have hp : 0 < W := by unfold W; positivity
    have hw : W ^ (s/2) ≤ R ^ (s/2 - t/2) * W ^ (t/2) := by
      have hh : W ^ (s/2 - t/2) ≤ _ := hξ ξ hy
      rw [Real.rpow_sub hp] at hh
      exact (div_le_iff₀ (by positivity)).mp hh
    unfold W at hp
    simp only [weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hp _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  change eLpNorm f 2 volume ≤ _
  rw [he]
  exact (eLpNorm_add_le (by norm_num)).trans ((add_le_add hn hh).trans_eq (ENNReal.add_halves ε))

open JointExpansions.AN19 (TestSpace localizedFourier frequencyScale)
open JointExpansions.AN19.ClosedDuality
open JointExpansions.AN19.SobolevCore (factor)
attribute [local instance] compactAtlas
variable (hM : Closed M) (R : Model d P t)
include hM in
theorem coord_cont_zero :
    ContinuousAt (fun x : R.V => coords (localization hM P) (chartMember hM P t (R.e.symm x))) 0 := by
  let F := fun x : R.V => coords (localization hM P) (chartMember hM P t (R.e.symm x))
  have he (x : R.V) : ‖F x‖ = factor M.dim * ‖x‖ := by
    have hh : ‖F x‖ = factor M.dim * (hNorm P t (R.e.symm x).val).toReal :=
      match_norm (comparisonData hM P) (R.e.symm x) _ (matched hM _ P)
    rw [hh,R.norm,R.e.apply_symm_apply,ENNReal.toReal_ofReal (norm_nonneg _)]
  have hz : F 0 = 0 := norm_eq_zero.mp (by rw [he,norm_zero,mul_zero])
  change Tendsto F (𝓝 0) (𝓝 (F 0))
  rw [hz,tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [he]
  simpa using (continuous_norm.tendsto (0 : R.V)).const_mul (factor M.dim)

include hM in
theorem transform_cont_zero (j : Fin P.count) (i : Fin E.rank) (ξ : X M) :
    ContinuousAt (fun x : R.V => transform P (R.e.symm x).val j i ξ) 0 := by
  let C := comparisonData hM P
  let η := frequencyScale M.dim (WithLp.toLp 2 ξ)
  let e := JointAnalysis.AN11.Expected.planeWaveValue (WithLp.toLp 2
    (fun l : Fin M.dim => (η l : ℂ)))
  let φ := P102.U4.coefficientTestProduct ⟨e.val, e.property.1.mono (subset_univ _)⟩
    (C.L.cut (C.enum j))
  obtain ⟨F,hF,he⟩ := eval_cont C.L C.B t (C.L.idx (C.enum j)) i φ
  let G := fun x : R.V => coords (localization hM P) (chartMember hM P t (R.e.symm x))
  have eq : (fun x : R.V => transform P (R.e.symm x).val j i ξ) = F ∘ G := by
    funext x
    exact (transform_match C _ _ (matched hM (R.e.symm x).val P) j i ξ).symm.trans
      (he (chartMember hM P t (R.e.symm x))).symm
  rw [eq]
  exact hF.continuousAt.comp (coord_cont_zero hM R)

include hM in
theorem weighted_cont (s : ℝ) (u : Distn E d) (j : Fin P.count) (i : Fin E.rank) :
    Continuous (weighted P s u j i) := by
  let C := comparisonData hM P
  have hc := (localized_rep ((localActions hM u).val (C.L.idx (C.enum j)) i)
    (C.L.cut (C.enum j))).choose_spec.2.2
  have ht : Continuous (transform P u j i) := by
    exact (hc.comp (piEquiv M).symm.continuous).congr
      (fun ξ => transform_match C u _ (matched hM u P) j i ξ)
  unfold weighted
  exact (Complex.continuous_ofReal.comp (Continuous.rpow_const (by fun_prop)
    (fun _ => Or.inl (by positivity)))).mul ht

include hM in
theorem weighted_eval (s : ℝ) (j : Fin P.count) (i : Fin E.rank) (ξ : X M) :
    let := InnerProductSpace.rclikeToReal K R.V
    ∃ T : R.V →L[ℝ] ℂ, ∀ x, T x = weighted P s (R.e.symm x).val j i ξ := by
  let := InnerProductSpace.rclikeToReal K R.V
  let F := fun x : R.V => weighted P s (R.e.symm x).val j i ξ
  let L : R.V →ₗ[ℝ] ℂ := {
    toFun := F
    map_add' x y := by
      unfold F weighted transform
      simp only [R.add_act,show complexify (K := K) = ⇑(scalarHom K) from rfl,map_add]
      ring
    map_smul' r x := by
      have he : r • x = (r : K) • x := rfl
      unfold F weighted transform
      simp only [he,R.smul_act,show complexify (K := K) = ⇑(scalarHom K) from rfl,
        map_mul,scalar_real,RingHom.id_apply,Complex.real_smul]
      ring }
  refine ⟨⟨L,continuous_of_continuousAt_zero L ?_⟩,fun _ => rfl⟩
  exact continuousAt_const.mul (transform_cont_zero hM R j i ξ)

theorem hNorm_component (u : Distn E d) (j : Fin P.count) (i : Fin E.rank) :
    eLpNorm (weighted P s u j i) 2 volume ≤ hNorm P s u := by
  have h : eLpNorm (weighted P s u j i) 2 volume ^ 2 ≤
      ∑ j, ∑ i, eLpNorm (weighted P s u j i) 2 volume ^ 2 :=
    (Finset.single_le_sum (f := fun i => eLpNorm (weighted P s u j i) 2 volume ^ 2)
      (fun _ _ => bot_le) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun j => ∑ i, eLpNorm (weighted P s u j i) 2 volume ^ 2)
          (fun _ _ => bot_le) (Finset.mem_univ j))
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_natCast_mul, Nat.cast_ofNat, show (2 : ℝ) * (1/2) = 1 by norm_num,
    ENNReal.rpow_one] at hh
  exact hh

include hM in
theorem weak_to_lower (hs : s < t) (x : ℕ → R.V) (hx : ∀ n, ‖x n‖ ≤ 2)
    (hw : letI := InnerProductSpace.rclikeToReal K R.V
          ∀ T : R.V →L[ℝ] ℂ, Tendsto (fun n => T (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => hNorm P s (R.e.symm (x n)).val) atTop (𝓝 0) := by
  let := InnerProductSpace.rclikeToReal K R.V
  let u := fun n => (R.e.symm (x n)).val
  have ht (j : Fin P.count) (i : Fin E.rank) :
      Tendsto (fun n => eLpNorm (weighted P s (u n) j i) 2 volume) atTop (𝓝 0) := by
    refine weight_tendsto hs u j i ?_ (fun n => weighted_cont hM s _ _ _) ?_
    · intro n
      refine (hNorm_component _ _ _).trans ?_
      unfold u
      rw [R.norm,R.e.apply_symm_apply]
      simpa using ENNReal.ofReal_le_ofReal (hx n)
    · intro r
      choose T hT using weighted_eval hM R s j i
      have hc (v) : Continuous (fun ξ => T ξ v) := by
        simp_rw [hT]
        exact weighted_cont hM s _ _ _
      obtain ⟨C,hC⟩ := low_uniform T hc x hx _ (isCompact_closedBall 0 r)
      refine low_freq _ (fun n => weighted_cont hM s _ _ _) ?_ _ (isCompact_closedBall _ _) C ?_
      · intro y
        simpa only [hT,u] using hw (T y)
      · simpa only [hT,u] using hC
  have hi (j : Fin P.count) : Tendsto
      (fun n => ∑ i, eLpNorm (weighted P s (u n) j i) 2 volume ^ 2) atTop (𝓝 0) := by
    simpa [ENNReal.rpow_ofNat] using tendsto_finsetSum Finset.univ (fun i _ => (ht j i).ennrpow_const 2)
  have hh := (tendsto_finsetSum Finset.univ (fun j _ => hi j)).ennrpow_const (1 / 2)
  simpa [u,hNorm] using hh

include hM in
theorem compact_inclusion (S : Model d P s) (hs : s < t) :
    ∃ T : R.V →L[K] S.V, IsCompactOperator T ∧
      ∀ x, (S.e.symm (T x)).val = (R.e.symm x).val := by
  obtain ⟨T,_,he⟩ := model_inclusion S R hs.le
  refine ⟨T,?_,he⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap zero_lt_one).mpr
  refine ⟨_,IsSeqCompact.isCompact ?_,Subset.rfl⟩
  intro z hz
  choose x hx hT using hz
  let := InnerProductSpace.rclikeToReal K R.V
  obtain ⟨k,hk,v,hv,hw⟩ := weak_selection x hx
  refine ⟨T v,⟨v,hv,rfl⟩,k,hk,?_⟩
  have hb (n) : ‖x (k n) - v‖ ≤ 2 := by
    have h1 := hx (k n)
    rw [Metric.mem_closedBall,dist_zero_right] at hv h1
    exact (norm_sub_le _ _).trans (by linarith)
  have ht := weak_to_lower hM R hs _ hb hw
  have eq (n) : hNorm P s (R.e.symm (x (k n) - v)).val =
      ENNReal.ofReal ‖z (k n) - T v‖ := by
    rw [← he,S.norm,S.e.apply_symm_apply,map_sub]
    exact congrArg (fun y => ENNReal.ofReal ‖y - T v‖) (hT (k n))
  simp_rw [eq] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def,ENNReal.toReal_ofReal] using
    (ENNReal.tendsto_toReal (a := 0) (by simp)).comp ht

include hM in
theorem compact_scale (P : Partition E univ) (d : PositiveDensity M) :
    ∃ R : ∀ s, Model d P s,
      ∀ s t : ℝ, s < t → ∃ T : (R t).V →L[K] (R s).V, IsCompactOperator T ∧
        ∀ x, ((R s).e.symm (T x)).val = ((R t).e.symm x).val := by
  let R := fun s => Classical.choice (model_exists (d := d) hM P s)
  exact ⟨R,fun s t h => compact_inclusion hM (R t) (R s) h⟩

end IndexGeometry.GEO12.Sobolev.Scale

namespace IndexGeometry.GEO12.Sobolev.Scale
open JointExpansions.AN19 JointExpansions.AN19.ClosedDuality
open JointExpansions.AN19.SobolevCore
open private norm_eq coord_eq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open JointAnalysis.AN11 (localize)
open P102.U4 (WholeTests testToSchwartz)

theorem local_embedding (n k : ℕ) (s : ℝ) (h : (k : ℝ) + n / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : TopologicalSpace.Opens (JointExpansions.AN19.E n))
      (v : DistributionSpace Ω) (χ : TestSpace Ω),
      MemLp (sobolevWeight s (localizedFourier v χ)) 2 volume →
      ∃ f : JointExpansions.AN19.E n → ℂ, ContDiff ℝ k f ∧
        (∀ φ : WholeTests n ℂ, Integrable (fun x => f x * φ x) ∧
          localize v χ φ = testPairing f φ) ∧
        ∀ j : ℕ, j ≤ k → ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤
          C * (eLpNorm (sobolevWeight s (localizedFourier v χ)) 2 volume).toReal := by
  obtain ⟨C,hC,hb⟩ := SobolevEmbedding.embedding n k s h
  have hp : 0 < factor n := by unfold factor; positivity
  refine ⟨C * factor n,by positivity,?_⟩
  intro Ω v χ hv
  obtain ⟨T,ht,hi,_⟩ := localized_rep v χ
  have hr : isSobolevRepresentative s T (localizedFourier v χ) := ⟨hv,hi⟩
  let u : SobolevSpace n s := ⟨T,_,hr⟩
  obtain ⟨f,hf,he,hf'⟩ := hb u
  refine ⟨f,hf,fun φ => ⟨(he (testToSchwartz n ℂ φ)).1,
    (ht φ).symm.trans (he (testToSchwartz n ℂ φ)).2⟩,?_⟩
  intro j hj x
  apply (hf' j hj x).trans_eq
  have hs (g : Hilbert n) : ‖factor n • g‖ = ‖factor n‖ * ‖g‖ := norm_smul _ _
  erw [norm_eq u,coord_eq (u := u) hr,hs,Real.norm_of_nonneg hp.le,
    Lp.norm_def,mul_assoc]
  exact congrArg (fun r : ENNReal => C * (factor n * r.toReal)) (eLpNorm_congr_ae hv.coeFn_toLp)

variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : IndexGeometry.GEO12.PositiveDensity M} {P : Partition E univ}

theorem cutoff_embedding (hM : Closed M) (k : ℕ) (s : ℝ)
    (h : (k : ℝ) + M.dim / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space d P s) (j : Fin P.count) (i : Fin E.rank),
      ∃ f : Eucl M → ℂ, ContDiff ℝ k f ∧
        (∀ φ : WholeTests M.dim ℂ, Integrable (fun x => f x * φ x) ∧
          localize ((localActions hM u.val).val (P.center j) i) (localCut hM P j) φ =
            testPairing f φ) ∧
        ∀ m : ℕ, m ≤ k → ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤
          C * (hNorm P s u.val).toReal := by
  obtain ⟨C,hC,hb⟩ := local_embedding M.dim k s h
  refine ⟨C,hC,?_⟩
  intro u j i
  let v := chartMember hM P s u
  obtain ⟨f,hf,he,hf'⟩ := hb _ _ _ (v.property (P.center j) i (localCut hM P j))
  refine ⟨f,hf,he,?_⟩
  intro m hm x
  refine (hf' m hm x).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (hNorm_finite u) ?_) hC.le)
  erw [weighted_match (comparisonData hM P) _ _ (matched hM u.val P) j i s,
    eLpNorm_comp_measurePreserving (u.property.2.2.2 j i).aestronglyMeasurable
      (PiLp.volume_preserving_ofLp _)]
  exact hNorm_component _ _ _

def scalarProjection (K : Type) [RCLike K] : ℂ →L[ℝ] K where
  toFun := projectScalar K
  map_add' z w := by simp [projectScalar,add_mul,add_add_add_comm]
  map_smul' r z := by
    simp [projectScalar,RCLike.real_smul_eq_coe_mul,mul_assoc]
  cont := by
    unfold projectScalar
    have h : Continuous ((↑) : ℝ → K) := RCLike.ofRealCLM.continuous
    fun_prop

theorem projection_derivative (k : ℕ) (f : Eucl M → ℂ) (hf : ContDiff ℝ k f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ m ≤ k, ∀ y, ‖iteratedFDeriv ℝ m f y‖ ≤ B) :
    let G := (piEquiv M).symm.toContinuousLinearMap
    ∀ m ≤ k, ∀ y, ‖iteratedFDeriv ℝ m (readPart (scalarProjection K) f) y‖ ≤
      ‖scalarProjection K‖ * (B * (max 1 ‖G‖)^k) := by
  intro G m hm y
  change ‖iteratedFDeriv ℝ m (scalarProjection K ∘ f ∘ G) y‖ ≤ _
  have hmk : (m : WithTop ℕ∞) ≤ k := by exact_mod_cast hm
  refine ((scalarProjection K).norm_iteratedFDeriv_comp_left
    (hf.comp G.contDiff).contDiffAt hmk).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [G.iteratedFDeriv_comp_right hf y hmk]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  refine mul_le_mul (hb m hm _) ?_ (by positivity) hB
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (pow_le_pow_left₀ (norm_nonneg G) (le_max_right 1 _) m).trans
    (pow_le_pow_right₀ (le_max_left _ _) hm)

theorem all_orders_local (hM : Closed M) (u : Distn E d) (hu : ∀ k : ℕ, u ∈ H P k)
    (a : M) (i : Fin E.rank) :
    ∃ f : Eucl M → ℂ, ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f (coordOpen E hM a : Set _) ∧
      ∀ φ : TestSpace (coordOpen E hM a), Integrable (fun x => f x * φ x) ∧
        (localActions hM u).val a i φ = testPairing f φ :=
  SobolevEmbedding.localSmooth _ fun k =>
    ((match_mem hM (comparisonData hM P) u _ (matched hM u P) k).mp (hu k)) a i

end IndexGeometry.GEO12.Sobolev.Scale
open Set MeasureTheory
namespace IndexGeometry.GEO12.Sobolev.Scale
open scoped _root_.Manifold ContDiff
open JointExpansions.AN19 (TestSpace BundleSection SmoothSection RepresentsSection DistributionSection testPairing)
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M} (hM : Closed M) (P : Partition E univ)
local instance baseMeas' (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

include hM in
theorem density_integral (ν : DensityMeasure d) (a : M) (F : M → ℂ) (G : Eucl M → ℂ)
    (hF : ∀ x ∉ (chart a).source, F x = 0)
    (hG : ∀ y ∉ (chart a).target, G (WithLp.toLp 2 y) = 0)
    (he : ∀ x ∈ (chart a).source, (rho d a x : ℂ) * F x = G (WithLp.toLp 2 (chart a x)))
    (hi : Integrable G) :
    Integrable F ν.μ ∧ (∫ x, F x ∂ν.μ) = ∫ y, G y := by
  let c := openChart hM a
  let g := F ∘ c.symm
  let r := fun y => ENNReal.ofReal (rho d a (c.symm y))
  have hr : AEMeasurable r (volume.restrict c.target) :=
    (((rho_smooth d a).continuousOn.comp c.continuousOn_symm c.mapsTo_symm).aemeasurable
      c.open_target.measurableSet).ennreal_ofReal
  have ht : ∀ᵐ y ∂volume.restrict c.target, r y < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hc : AEMeasurable c (ν.μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have e : (fun y => (r y).toReal • g y) =ᵐ[volume.restrict c.target] G ∘ WithLp.toLp 2 := by
    filter_upwards [ae_restrict_mem c.open_target.measurableSet] with y hy
    have h := he _ (c.map_target hy)
    change _ = G (WithLp.toLp 2 (c (c.symm y))) at h
    rw [c.right_inv hy] at h
    simp only [g,r,Function.comp_apply,ENNReal.toReal_ofReal (rho_pos d a (c.map_target hy)).le,
      Complex.real_smul,h]
  have ef : g ∘ c =ᵐ[ν.μ.restrict c.source] F := by
    filter_upwards [ae_restrict_mem c.open_source.measurableSet] with x hx
    exact congrArg F (c.left_inv hx)
  have eq : Measure.map c (ν.μ.restrict c.source) = (volume.restrict c.target).withDensity r :=
    ν.formula a
  have hp := PiLp.volume_preserving_toLp (Fin M.dim)
  have hg : Integrable g (Measure.map c (ν.μ.restrict c.source)) := by
    rw [eq,integrable_withDensity_iff_integrable_smul₀' hr ht]
    exact ((hp.integrable_comp hi.aestronglyMeasurable).mpr hi).integrableOn.congr e.symm
  refine ⟨(integrableOn_iff_integrable_of_support_subset (s := c.source)
    (fun x hx => by by_contra hh; exact hx (hF x hh))).mp
      ((hg.comp_aemeasurable hc).congr ef), ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.source) hF,
    ← integral_congr_ae ef]
  change (∫ x in c.source, g (c x) ∂ν.μ) = _
  rw [← integral_map hc hg.aestronglyMeasurable,eq,
    integral_withDensity_eq_integral_toReal_smul₀ hr ht,integral_congr_ae e]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.target) (f := G ∘ WithLp.toLp 2) hG]
  exact hp.integral_comp (MeasurableEquiv.toLp 2 (X M)).measurableEmbedding G

def fieldSection (v : Field E) : BundleSection (frames E hM) where
  val a y i := let x := (bundleChart E hM a).symm y
               complexify (E.coord a x (v x) i)
  glue a b t y e := by
    change (bundleChart E hM a).symm y = (bundleChart E hM b).symm t at e
    dsimp only
    rw [e]
    exact (matrixAt_apply E a b _ _).symm

theorem smooth_fieldSection (v : E.Section) : SmoothSection (fieldSection hM v.val) := by
  intro a i
  have hs := (v.property a i).comp (invSmooth E hM a)
    (fun _ hy => ⟨mem_univ _,((bundleChart E hM a).map_target hy).2⟩)
  exact ⟨_,smoothComplexify.comp_contDiffOn hs.contDiffOn,fun _ => rfl⟩

theorem value_integral (ν : DensityMeasure d) (v : Field E)
    (w : DistributionSection (frames E hM)) (hw : RepresentsSection (fieldSection hM v) w)
    (a : M) (i : Fin E.rank) (φ : TestSpace (coordOpen E hM a)) :
    Integrable (fun x => value (d := d) hM a i φ x (v x)) ν.μ ∧
    (∫ x, value (d := d) hM a i φ x (v x) ∂ν.μ) = w.val a i φ := by
  obtain ⟨f,hf,hi,he⟩ := hw a i φ
  rw [he]
  apply density_integral hM ν a _ (fun y => f y * φ y) _ _ _ hi
  · intro x hx
    exact value_out hM a i φ x _ (fun h => hx h.1)
  · intro y hy
    have hn : WithLp.toLp 2 y ∉ tsupport φ :=
      fun h => hy (φ.tsupport_subset h).1.2
    rw [image_eq_zero_of_notMem_tsupport hn,mul_zero]
  · intro x hx
    let c := bundleChart E hM a
    by_cases hp : x ∈ patch E a
    · have hs := (bundleSource E hM a x).mpr hp
      have h := hf ⟨_,c.map_source hs⟩
      change f (c x) = complexify (E.coord a (c.symm (c x)) (v _) i) at h
      rw [c.left_inv hs] at h
      rw [value_in hM a i φ x _ hp]
      change (rho d a x : ℂ) * (φ (c x) * _ / _) = f (c x) * φ (c x)
      rw [h]
      have hn := Complex.ofReal_ne_zero.mpr (rho_pos d a hx).ne'
      field_simp
    · have hn : c x ∉ tsupport φ := by
        intro h
        have ht : c.symm (c x) ∈ E.patch a := (φ.tsupport_subset h).2
        change (chart a).symm (chart a x) ∈ E.patch a at ht
        rw [(chart a).left_inv hx] at ht
        exact hp ⟨hx,ht⟩
      change _ = f (c x) * φ (c x)
      rw [value_out hM a i φ x _ hp,image_eq_zero_of_notMem_tsupport hn,mul_zero,mul_zero]

theorem represents_range (ν : DensityMeasure d) (v : Field E)
    (w : DistributionSection (frames E hM)) (hw : RepresentsSection (fieldSection hM v) w) :
    ScalarRange (comparisonData hM P) w := by
  intro a i φ hφ
  have hz : partField (d := d) hM a i φ Complex.im = 0 := by
    funext x
    by_cases hx : x ∈ patch E a <;> simp [partField,liftTest,hx]
    exact Or.inl (Or.inr (hφ _))
  obtain ⟨hi,he⟩ := value_integral hM ν v w hw a i φ
  let g := fun x => partField (d := d) hM a i φ Complex.re x (v x)
  have eq : (fun x => value (d := d) hM a i φ x (v x)) = fun x => scalarHom K (g x) := by
    funext x
    simp [value,hz,g]
  rw [eq] at hi he
  have hg : Integrable g ν.μ := by
    apply ((scalarProjection K).integrable_comp hi).congr
    exact Filter.Eventually.of_forall fun x => RCLike.re_add_im _
  refine ⟨∫ x, g x ∂ν.μ,?_⟩
  exact ((complexifyCLM K).integral_comp_comm hg).symm.trans he

include P in
theorem represents_regular (ν : DensityMeasure d) (v : Field E) (u : Distn E d)
    (hw : RepresentsSection (fieldSection hM v) (localActions hM u)) :
    Regular ν v u := by
  intro f hf
  let F := fun (p : Fin P.count × Fin E.rank) (x : M) =>
    value (d := d) hM (P.center p.1) p.2 (splitTest (d := d) hM P f hf p.1 p.2) x (v x)
  have hi (p : Fin P.count × Fin E.rank) := value_integral hM ν v _ hw (P.center p.1) p.2
    (splitTest (d := d) hM P f hf p.1 p.2)
  have he (x : M) : ∑ p, F p x = scalarHom K (f x (v x)) := by
    rw [Fintype.sum_prod_type]
    unfold F
    simp only [splitValue,← Finset.sum_mul,← Complex.ofReal_sum,P.unity x (mem_univ x),
      Complex.ofReal_one,one_mul]
  have eq := reconstruct hM u P f hf
  have hh : scalarHom K (u.act f) = ∫ x, ∑ p, F p x ∂ν.μ := by
    rw [eq,integral_finsetSum _ (fun p _ => (hi p).1)]
    exact Finset.sum_congr rfl fun p _ => (hi p).2.symm
  have hI : Integrable (fun x => ∑ p, F p x) ν.μ :=
    integrable_finsetSum _ fun p _ => (hi p).1
  have ht := (scalarProjection K).integral_comp_comm hI
  rw [← hh] at ht
  unfold regularAction
  rw [Measure.restrict_univ]
  refine (RCLike.re_add_im (u.act f)).symm.trans (ht.symm.trans ?_)
  apply integral_congr_ae
  filter_upwards with x
  rw [he]
  exact RCLike.re_add_im _

theorem regular_unique {ν : DensityMeasure d} {v : Field E} {u z : Distn E d}
    (hu : Regular ν v u) (hz : Regular ν v z) : u = z := by
  have h : u.act = z.act := by
    funext f
    by_cases hf : Test E univ f
    · exact (hu f hf).trans (hz f hf).symm
    · rw [u.outside f hf,z.outside f hf]
  cases u
  cases z
  cases h
  rfl

include hM in
theorem smooth_regular (ν : DensityMeasure d) (v : E.Section) :
    ∃ u : Distn E d, Regular ν v.val u ∧ ∀ s, u ∈ H P s := by
  let : CompactSpace (bundleAtlas E hM).Base := hM.1
  have hs (s : ℝ) : ∃ u : Distn E d, Regular ν v.val u ∧ u ∈ H P s := by
    obtain ⟨w,hw⟩ := JointExpansions.AN19.ClosedDuality.smooth_inclusion s _
      (smooth_fieldSection hM v)
    have hr := represents_range hM P ν v.val w.val hw
    let u := fromCharts (d := d) hM P w.val hr
    have hm := fromCharts_matches (d := d) hM P w.val hr
    refine ⟨u,?_,(match_mem hM (comparisonData hM P) u w.val hm s).mpr w.property⟩
    apply represents_regular hM P
    rwa [← matches_unique hM u P hm]
  obtain ⟨u,hu,_⟩ := hs 0
  refine ⟨u,hu,fun s => ?_⟩
  obtain ⟨z,hz,ht⟩ := hs s
  rwa [regular_unique hu hz]
end IndexGeometry.GEO12.Sobolev.Scale
