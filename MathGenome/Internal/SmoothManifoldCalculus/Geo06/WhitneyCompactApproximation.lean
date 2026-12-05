import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.WhitneyCompactApproximation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.WhitneyProperEmbedding

namespace Geo06.WhitneyCompactApproximation

open Specs.Geo06.WhitneyCompactApproximation
open Specs.Geo06.WhitneyProjectionDirections
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
  _root_.SmoothManifolds.GoodProjectionData _root_.SmoothManifolds.ProjectiveData
open Set Filter
open scoped Topology

universe u

private noncomputable def firstCoordinates {q d : ℕ} (h : q ≤ d) :
    Euclidean d →L[ℝ] Euclidean q :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (i.castLE h))

private theorem norm_firstCoordinates_le {q d : ℕ} (h : q ≤ d) (z : Euclidean d) :
    ‖firstCoordinates h z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i =>
    norm_le_pi_norm z (i.castLE h)

/-- The projection onto the first coordinates along the line with direction
vector `(s, 1)`. Its difference from deletion is the last coordinate times
the slope. -/
private noncomputable def obliqueProjection {d : ℕ} (s : Euclidean d) :
    Euclidean (d + 1) →L[ℝ] Euclidean d :=
  firstCoordinates (Nat.le_succ d) -
    (ContinuousLinearMap.proj (Fin.last d)).smulRight s

private theorem orthogonal_eq_of_oblique_eq {d : ℕ} (L : RealProjectiveSpace d)
    (hL : L ∈ projectiveLocus (Fin.last d)) {z w : Euclidean (d + 1)}
    (h : obliqueProjection (projectiveRatios (Fin.last d) L) z =
      obliqueProjection (projectiveRatios (Fin.last d) L) w) :
    projection L z = projection L w := by
  rw [← sub_eq_zero, ← map_sub, SmoothManifolds.GoodProjections.projection_eq_zero_iff]
  have hdir := SmoothManifolds.GoodProjections.insertOne_ratios_mem (Fin.last d)
    (directionSubmodule L) L (show directionSubmodule L ≤ directionSubmodule L from le_rfl) hL
  have hdiff : z - w = (z (Fin.last d) - w (Fin.last d)) •
      insertOne (Fin.last d) (projectiveRatios (Fin.last d) L) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [insertOne]
    · have hj := congrFun h j
      change z j.castSucc - z (Fin.last d) * projectiveRatios (Fin.last d) L j =
        w j.castSucc - w (Fin.last d) * projectiveRatios (Fin.last d) L j at hj
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, insertOne,
        Fin.insertNth_last', Fin.snoc_castSucc]
      rw [sub_mul]
      linarith
  rw [hdiff]
  exact (directionSubmodule L).smul_mem _ hdir

section Atlas

variable {n q d : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {A : Set (ModelChart n a M)}

private theorem exists_small_slope [T2Space M] [SecondCountableTopology M]
    (hA : IsContDiffAtlas ⊤ A) (e : M → Euclidean (d + 1))
    (he : IsContDiffImmersionIntoValue ⊤ A e) (hi : Function.Injective e)
    (hd : 2 * n + 1 < d + 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : RealProjectiveSpace d, L ∈ projectiveLocus (Fin.last d) ∧
      ‖projectiveRatios (Fin.last d) L‖ < δ ∧
      Function.Injective (projectedMap L e) ∧
      IsContDiffImmersionIntoValue ⊤ A (projectedMap L e) := by
  let O := projectiveLocus (Fin.last d) ∩ projectiveRatios (Fin.last d) ⁻¹' Metric.ball 0 δ
  have hO : IsOpen O := (SmoothManifolds.Projective.continuousOn_ratios _).isOpen_inter_preimage
    (SmoothManifolds.Projective.isOpen_locus _) Metric.isOpen_ball
  have hne : O.Nonempty := by
    refine ⟨projectiveInverse (Fin.last d) 0, SmoothManifolds.Projective.inverse_mem_locus _ _, ?_⟩
    simp [Metric.mem_ball, hδ]
  obtain ⟨L, hL, hgood⟩ :=
    (WhitneyProjectionDirections.injective_immersion_directions_dense e hA le_top he hi hd
      ⊥ bot_ne_top).inter_open_nonempty O hO hne
  exact ⟨L, hL.1, by simpa [Metric.mem_ball] using hL.2, hgood.2.1, hgood.2.2⟩

private theorem approximate_one_coordinate [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (hA : IsContDiffAtlas ⊤ A) (e : M → Euclidean (d + 1))
    (he : IsContDiffImmersionIntoValue ⊤ A e) (hi : Function.Injective e)
    (hd : 2 * n + 1 < d + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → Euclidean d, IsContDiffImmersionIntoValue ⊤ A g ∧ Function.Injective g ∧
      ∀ p, ‖g p - firstCoordinates (Nat.le_succ d) (e p)‖ < ε := by
  obtain ⟨B, hB⟩ := (isCompact_range he.1).isBounded.exists_norm_le
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨L, hL, hs, hLi, hLm⟩ := exists_small_slope hA e he hi hd (div_pos hε hC)
  let s := projectiveRatios (Fin.last d) L
  let P := obliqueProjection s
  let J : ProjectionSpace L →L[ℝ] Euclidean (d + 1) := (ProjectionSpace L).subtypeL
  have hJ : Function.Injective J := Subtype.val_injective
  have horth : IsContDiffImmersionIntoValue ⊤ A (fun x => projection L (e x)) := by
    refine ⟨J.continuous.comp hLm.1, fun p c hc hp => ?_⟩
    obtain ⟨U, hU, hpU, F, hF, hEq, hD⟩ := hLm.2 p c hc hp
    have hDF := ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨U, hU, hpU, J ∘ F, J.contDiff.comp_contDiffOn hF, hEq.fun_comp J, ?_⟩
    rw [(J.hasFDerivAt.comp _ hDF).fderiv]
    exact hJ.comp hD
  have hreg := ((WhitneyProjectionDirections.euclidean_immersion_iff
    (show (1 : ℕ∞) ≤ ⊤ from le_top)).mp he).1
  have horthD := ((WhitneyProjectionDirections.euclidean_immersion_iff
    (show (1 : ℕ∞) ≤ ⊤ from le_top)).mp horth).2
  have hP : IsContDiffImmersionIntoValue ⊤ A (fun p => P (e p)) := by
    apply (WhitneyProjectionDirections.euclidean_immersion_iff
      (show (1 : ℕ∞) ≤ ⊤ from le_top)).mpr
    refine ⟨fun p => ⟨P.continuous.continuousAt.comp (hreg p).1, ?_⟩, ?_⟩
    · intro c hc hp
      obtain ⟨U, hU, hpU, F, hF, hEq⟩ := (hreg p).2 c hc hp
      exact ⟨U, hU, hpU, P ∘ F, P.contDiff.comp_contDiffOn hF, hEq.fun_comp P⟩
    · intro p c hc hp v w hvw
      apply horthD p c hc hp
      rw [SmoothManifolds.GoodProjections.coordinateDerivative_postcomp c e p hp
        ((hreg p).2 c hc hp)] at hvw ⊢
      exact orthogonal_eq_of_oblique_eq L hL hvw
  refine ⟨fun p => P (e p), hP, fun p p' h => hLi (Subtype.ext
    (orthogonal_eq_of_oblique_eq L hL h)), fun p => ?_⟩
  have hlast : ‖e p (Fin.last d)‖ ≤ C :=
    (norm_le_pi_norm (e p) _).trans ((hB _ (mem_range_self p)).trans (le_max_left _ _))
  change ‖P (e p) - firstCoordinates (Nat.le_succ d) (e p)‖ < ε
  have herr : P (e p) - firstCoordinates (Nat.le_succ d) (e p) =
      -(e p (Fin.last d) • s) := by
    change (firstCoordinates _ (e p) - e p (Fin.last d) • s) -
      firstCoordinates _ (e p) = _
    abel
  rw [herr, norm_neg, norm_smul]
  calc
    ‖e p (Fin.last d)‖ * ‖s‖ ≤ C * ‖s‖ := mul_le_mul_of_nonneg_right hlast (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hs hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Small errors from successive deletions add because coordinate restriction
is norm nonincreasing in the coordinate norm. -/
private theorem approximate_prefix [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    (hA : IsContDiffAtlas ⊤ A) (hq : 2 * n + 1 ≤ q) :
    ∀ k : ℕ, ∀ e : M → Euclidean (q + k),
      IsContDiffImmersionIntoValue ⊤ A e → Function.Injective e →
      ∀ ε : ℝ, 0 < ε → ∃ g : M → Euclidean q,
        IsContDiffImmersionIntoValue ⊤ A g ∧ Function.Injective g ∧
        ∀ p, ‖g p - firstCoordinates (Nat.le_add_right q k) (e p)‖ < ε := by
  intro k
  induction k with
  | zero =>
    intro e he hi ε hε
    exact ⟨e, he, hi, fun p => by
      change ‖e p - e p‖ < ε
      simpa using hε⟩
  | succ k ih =>
    intro e he hi ε hε
    obtain ⟨e', he', hi', hstep⟩ := approximate_one_coordinate hA e he hi
      (Nat.lt_succ_of_le (hq.trans (Nat.le_add_right q k))) (ε := ε / 2) (by positivity)
    obtain ⟨g, hg, hgi, hgerr⟩ := ih e' he' hi' (ε / 2) (by positivity)
    refine ⟨g, hg, hgi, fun p => ?_⟩
    have hcomp : firstCoordinates (Nat.le_add_right q k)
        (firstCoordinates (Nat.le_succ (q + k)) (e p)) =
        firstCoordinates (Nat.le_add_right q (k + 1)) (e p) := by
      funext i
      rfl
    have hsmall : ‖firstCoordinates (Nat.le_add_right q k) (e' p) -
        firstCoordinates (Nat.le_add_right q (k + 1)) (e p)‖ < ε / 2 := by
      rw [← hcomp, ← map_sub]
      exact (norm_firstCoordinates_le _ _).trans_lt (hstep p)
    calc
      ‖g p - firstCoordinates (Nat.le_add_right q (k + 1)) (e p)‖ ≤
          ‖g p - firstCoordinates (Nat.le_add_right q k) (e' p)‖ +
          ‖firstCoordinates (Nat.le_add_right q k) (e' p) -
            firstCoordinates (Nat.le_add_right q (k + 1)) (e p)‖ := by
            simpa only [dist_eq_norm] using dist_triangle (g p)
              (firstCoordinates (Nat.le_add_right q k) (e' p))
              (firstCoordinates (Nat.le_add_right q (k + 1)) (e p))
      _ < ε / 2 + ε / 2 := add_lt_add (hgerr p) hsmall
      _ = ε := by ring

private noncomputable def lastCoordinates (q d : ℕ) :
    Euclidean (q + d) →L[ℝ] Euclidean d :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (j.natAdd q))

/-- The graph with the added embedding coordinates has injective full
derivatives, as its projection onto those coordinates is the immersion. -/
private theorem append_immersion {f : M → Euclidean q} {e : M → Euclidean d}
    (hf : ∀ p, ManifoldContDiffToEuclideanAt ⊤ A f p)
    (he : IsContDiffImmersionIntoValue ⊤ A e) :
    IsContDiffImmersionIntoValue ⊤ A (fun p => Fin.append (f p) (e p)) := by
  have hf' : Continuous f := continuous_iff_continuousAt.mpr fun p => (hf p).1
  refine ⟨(Fin.continuous_append q d).comp (hf'.prodMk he.1), fun p c hc hp => ?_⟩
  obtain ⟨U, hU, hpU, F, hF, hEqF⟩ := (hf p).2 c hc hp
  obtain ⟨V, hV, hpV, G, hG, hEqG, hInj⟩ := he.2 p c hc hp
  let K : Euclidean n → Euclidean (q + d) := fun x => Fin.append (F x) (G x)
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K (U ∩ V) := by
    apply contDiffOn_pi.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [K, Fin.append_left, Function.comp_def, ContinuousLinearMap.proj_apply] using
        ((ContinuousLinearMap.proj j).contDiff.comp_contDiffOn (hF.mono inter_subset_left))
    · simpa only [K, Fin.append_right, Function.comp_def, ContinuousLinearMap.proj_apply] using
        ((ContinuousLinearMap.proj j).contDiff.comp_contDiffOn (hG.mono inter_subset_right))
  have hW := hU.inter hV
  have hpW : (c p).val ∈ U ∩ V := ⟨hpU, hpV⟩
  refine ⟨U ∩ V, hW, hpW, K, hK, ?_, ?_⟩
  · filter_upwards [hEqF, hEqG] with x hxF hxG
    change Fin.append (F (c x).val) (G (c x).val) = Fin.append (f x) (e x)
    rw [hxF, hxG]
  · let Q := lastCoordinates q d
    have hQ : Q ∘ K = G := by
      funext x j
      exact Fin.append_right _ _ _
    have hDK := ((hK.contDiffAt (hW.mem_nhds hpW)).differentiableAt (by simp)).hasFDerivAt
    have hD := Q.hasFDerivAt.comp _ hDK
    rw [hQ] at hD
    rw [hD.fderiv] at hInj
    change Function.Injective (Q ∘ fderiv ℝ K (c p).val) at hInj
    exact hInj.of_comp

end Atlas

/-- A coordinate-norm tolerance gives a Euclidean-norm tolerance because
both norms induce the same finite product topology. -/
private theorem coordinate_tolerance (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : Euclidean q, ‖z‖ < δ →
      ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin q))‖ < ε := by
  let T : Euclidean q → EuclideanSpace ℝ (Fin q) := WithLp.toLp 2
  have hT : Continuous T := PiLp.continuous_toLp 2 _
  have hopen : IsOpen (T ⁻¹' Metric.ball 0 ε) := Metric.isOpen_ball.preimage hT
  have hzero : (0 : Euclidean q) ∈ T ⁻¹' Metric.ball 0 ε := by
    change T 0 ∈ Metric.ball 0 ε
    change (0 : EuclideanSpace ℝ (Fin q)) ∈ Metric.ball 0 ε
    exact Metric.mem_ball_self hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have hz' : T z ∈ Metric.ball 0 ε :=
    hsub (show z ∈ Metric.ball 0 δ by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  simpa only [T, Metric.mem_ball, dist_zero_right] using hz'

private theorem approximate_graph {n q d : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    {A : Set (ModelChart n a M)} (hA : IsContDiffAtlas ⊤ A) (hq : 2 * n + 1 ≤ q)
    {f : M → Euclidean q} {e : M → Euclidean d}
    (hgraph : IsContDiffImmersionIntoValue ⊤ A (fun p => Fin.append (f p) (e p)))
    (hi : Function.Injective e) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → Euclidean q, IsContDiffImmersionIntoValue ⊤ A g ∧ Function.Injective g ∧
      (∃ H : M ≃ₜ Set.range g, ∀ x, (H x).val = g x) ∧
      ∀ x, ‖(WithLp.toLp 2 (g x - f x) : EuclideanSpace ℝ (Fin q))‖ < ε := by
  have hgi : Function.Injective (fun p => Fin.append (f p) (e p)) := by
    intro x y h
    apply hi
    funext j
    simpa only [Fin.append_right] using congrFun h (j.natAdd q)
  obtain ⟨δ, hδ, htol⟩ := coordinate_tolerance q hε
  obtain ⟨g, hg, hi', herr⟩ := approximate_prefix hA hq d _ hgraph hgi δ hδ
  let H := (hg.1.isClosedEmbedding hi').isEmbedding.toHomeomorph
  refine ⟨g, hg, hi', ⟨H, fun x => rfl⟩, fun x => htol _ ?_⟩
  have hfirst : firstCoordinates (Nat.le_add_right q d) (Fin.append (f x) (e x)) = f x := by
    funext j
    exact Fin.append_left _ _ _
  simpa only [hfirst] using herr x

theorem compact_embedding_approximation : compact_embedding_approximationType.{u} := by
  intro n q a M _ _ S hq f hf ε hε
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  have hA := S.smoothStructure.property.1
  have hreg (p : M) : ManifoldContDiffToEuclideanAt ⊤ S.smoothStructure.val f p :=
    ⟨(hf p).1, fun c hc hp => (hf p).2 c hc _ rfl hp (mem_univ _)⟩
  have himm {D : ℕ} (g : M → Euclidean D) :=
    WhitneyProjectionDirections.euclidean_immersion_iff_manifold (e := g) hA
      (show (1 : ℕ∞) ≤ ⊤ from le_top)
  obtain ⟨e, he, _⟩ := WhitneyProperEmbedding.exists_proper_embedding S
  have he' := (himm e).mpr ⟨he.2, he.1.1⟩
  obtain ⟨g, hg, hi, hh, herr⟩ := approximate_graph hA hq (append_immersion hreg he') he.1.2.1 hε
  obtain ⟨hs, hm⟩ := (himm g).mp hg
  exact ⟨g, ⟨⟨hm, hi, hh⟩, hs⟩, herr⟩

theorem mixed_compact_embedding_approximation : mixed_compact_embedding_approximationType.{u} := by
  intro n q M _ _ S hq f hf ε hε
  let := S.hausdorff
  let := S.secondCountable
  obtain ⟨e, he, hi, _, _⟩ := WhitneyProperEmbedding.exists_mixed_proper_embedding S
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun p => (hf p).1
  have hgraph : IsMixedContDiffImmersionIntoValue ⊤ S.smoothStructure.val
      (fun p => Fin.append (f p) (e p)) := by
    refine ⟨(Fin.continuous_append q (2 * n + 1)).comp (hfc.prodMk he.1), fun c hc => ?_⟩
    apply append_immersion _ (he.2 c hc)
    intro p
    refine ⟨(hf p).1, ?_⟩
    rintro _ rfl hp
    exact (hf p).2 c hc _ rfl hp (mem_univ _)
  obtain ⟨Q, hQ, hQdiff, _⟩ := SmoothAtlases.exists_modelChange n
  have hB := (SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace hQ (hQdiff ⊤) _).mp
    S.smoothStructure.property.1
  have hconvert {D : ℕ} (g : M → Euclidean D) :=
    WhitneyProjectionDirections.mixed_immersion_iff_halfSpace
      (A := S.smoothStructure.val) (f := g) hQ (hQdiff ⊤) (show (1 : ℕ∞) ≤ ⊤ from le_top)
  obtain ⟨g, hg, hgi, hh, herr⟩ := approximate_graph hB (f := f) (e := e) hq
    ((hconvert _).mp hgraph) hi hε
  exact ⟨g, (hconvert g).mpr hg, hgi, hh, herr⟩

end Geo06.WhitneyCompactApproximation
