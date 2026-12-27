import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C05_01
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import MathGenome.Internal.FourierSobolev.P102.Trace.ExactTrace
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SmoothJets
import MathGenome.Internal.FourierSobolev.P102.Sobolev.LipschitzGeometry
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C05_06

import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Collars
noncomputable section
open Set TopologicalSpace MeasureTheory Metric P102.U4 P102.Trace
open P102.U4.GraphPieces P102.Sobolev.Geometry
open Specs.FourierAN06.Scales
open scoped ENNReal ContDiff
namespace JointAnalysis.AN11
open SmoothJets

theorem smoothAtlasExists_conditional : Expected.smoothAtlasExists := by
  classical
  intro n _ Ω hΩ
  let G := P102.Fractional.geometryCoordinates n ⁻¹' (Ω : Set (Space (n+1)))
  have K : IsCompact (frontier G) :=
    hΩ.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose C hc hs using fun y : frontier G => hΩ.2.2 y y.property
  let U (y : frontier G) := chartImage (C y).frame (C y).graphFunction (C y).center
    ((C y).radius / 2) ((C y).height / 2)
  have lip (y : frontier G) := (C y).graph_lipschitz.mono
    (ball_subset_ball (half_lt_self (C y).radius_pos).le)
  have ho (y : frontier G) : IsOpen (U y) := chartImage_open _ (lip y)
  have hb (y : frontier G) : Bornology.IsBounded (U y) := chartImage_bounded _ (lip y)
  have cov : frontier G ⊆ ⋃ y, U y := by
    intro x hx
    let y : frontier G := ⟨x,hx⟩
    refine mem_iUnion.mpr ⟨y, ?_⟩
    have h := chart_center_mem (C y).frame (C y).graphFunction (C y).center
      (half_pos (C y).radius_pos) (half_pos (C y).height_pos)
    rw [hc y] at h
    exact h
  obtain ⟨s, h⟩ := K.elim_finite_subcover U ho cov
  let f : Fin s.card → frontier G := fun i => (s.equivFin.symm i).val
  have cover : frontier G ⊆ ⋃ i, U (f i) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (h hx)
    exact mem_iUnion.mpr ⟨s.equivFin ⟨y,hy⟩, by simpa [f] using hxy⟩
  obtain ⟨V, χ, _, hv, hχ, hsum, hsub⟩ := finite_smooth_partition K
    (fun i => U (f i)) (fun i => ho _) (fun i => hb _) cover
  refine ⟨⟨⟨s.card, fun i => C (f i), fun i => (C (f i)).radius / 2,
    fun i => (C (f i)).height / 2, ?_, cover, χ, fun i => (hχ i).1,
    fun i => (hχ i).2.1, fun i => (hχ i).2.2,
    fun x hx => hsum x (hv hx), hsub⟩, zero_lt_one, fun _ i => hs (f i)⟩⟩
  intro i
  exact ⟨half_pos (C (f i)).radius_pos, half_lt_self (C (f i)).radius_pos,
    half_pos (C (f i)).height_pos, half_lt_self (C (f i)).height_pos⟩

namespace SmoothJets
open Boundary

variable {n m : ℕ} {Ω : Opens (Space (n+1))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ν : Space (n+1) → Space (n+1)} {r : ℝ}

@[simp] theorem horizontal_flat (x : Space n) : horizontal (flatPoint x) = x := by
  ext i
  simp [horizontal, flatPoint]

@[simp] theorem last_flat (x : Space n) : flatPoint x (Fin.last n) = 0 := by
  simp [flatPoint]

theorem chart_cover (hc : Collar.IsCollar Ω ν r)
    (y : Space (n+1)) (hy : y ∈ frontier (Ω : Set (Space (n+1)))) :
    ∃ e, Chart Ω ν r e ∧ y ∈ e.target := by
  obtain ⟨B,b,e,hB,_,hyb,hb,_,_,he,hef,hf,hg⟩ := (hc.2.1 y hy).2
  have h0 (x) (hx : x ∈ B) : flatPoint x ∈ e.source := by
    rw [he]
    simpa only [mem_ofPred_eq, horizontal_flat, last_flat] using
      And.intro hx (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hc.1, hc.1⟩)
  have base (x) (hx : x ∈ B) : e (flatPoint x) = b x := by
    rw [hef _ (h0 x hx)]
    simp [Collar.segment]
  refine ⟨e, ⟨hf,hg,B,hB,he,?_,?_⟩, ?_⟩
  · intro x hx
    rw [base x hx]
    exact hb (mem_image_of_mem _ hx)
  · intro z hz
    have hx : horizontal z ∈ B := ((show z ∈ {w | horizontal w ∈ B ∧
      w (Fin.last n) ∈ Ioo (-r) r} by rwa [← he])).1
    rw [base _ hx, hef _ hz]
  · obtain ⟨x,hx,rfl⟩ := hyb
    exact base x hx ▸ e.map_source (h0 x hx)

theorem chart_transport (transport : Expected.collarTransport)
    (hn : 1 ≤ n) (hΩ : IsBoundedSmoothOpen (n := n) Ω) (hc : Collar.IsCollar Ω ν r)
    {e} (he : Chart Ω ν r e) :
    Collar.Pullback (halfSpace n) Ω e e.source ∧
    Collar.Pullback Ω (halfSpace n) e.symm e.target := by
  obtain ⟨hf,hg,B,_,hs,hb,hz⟩ := he
  have hside (z : Space (n+1)) (h : z ∈ e.source) : e z ∈ Ω ↔ z ∈ halfSpace n := by
    rw [hz z h]
    rw [hs] at h
    exact (hc.2.2.2 _ ⟨hb _ h.1, h.2⟩).1
  obtain ⟨a,b,_⟩ := transport hn Ω hΩ e hf hg hside
  exact ⟨a,b⟩


open Expected

local notation "W" => Sobolev ℂ Ω m p
local notation "F" => Sobolev ℂ (halfSpace n) m p
local notation "Slots" => Fin m → JetSlot n p

def patchNorm (R : InhomogeneousResolution n) (g : Fin m → JetSlot n p) : ℝ :=
  ∑ j, jetSlotNorm R j (g j)

theorem patchNorm_nonneg (R : InhomogeneousResolution n) (g : Fin m → JetSlot n p) :
    0 ≤ patchNorm R g :=
  Finset.sum_nonneg fun j _ => Simultaneous.slot_nonneg R j (g j)

/- Assembly using the half-space right inverse. P encodes partitioned
data, D pulls back with the same partition and E pushes forward through
outer cutoffs. The reconstruction hypothesis tests arbitrary flat inputs
with those jets, without requiring any choice of flat extension. -/
set_option maxHeartbeats 1400000 in
theorem assemble (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : p ≠ ⊤)
    (R : InhomogeneousResolution n) (A : SmoothAtlas Ω)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    {ι : Type} [Fintype ι]
    (J : W →ₗ[ℂ] Data Ω m p)
    (P : ι → Data Ω m p →ₗ[ℂ] Slots)
    (D : ι → W →L[ℂ] F) (E : ι → F →L[ℂ] W)
    (realizes : ∀ u, Realizes ν r hp u (J u))
    (localize : ∀ u i j, P i (J u) j = jetSlotTrace hp T hT j (D i u))
    (reconstruct : ∀ (g : Data Ω m p) (v : ι → F),
      (∀ i j, jetSlotTrace hp T hT j (v i) = P i g j) → J (∑ i, E i (v i)) = g)
    (membership : ∀ g : Data Ω m p, (∀ i j, P i g j ∈ jetSlotSet R p j) ↔
      ∀ j, factorNorm R A j (g j) < ⊤)
    (K : ℝ) (hk : 0 ≤ K)
    (compare : ∀ g : Data Ω m p, (∀ j, factorNorm R A j (g j) < ⊤) →
      productNorm R A g ≤ K * ∑ i, patchNorm R (P i g) ∧
      (∑ i, patchNorm R (P i g)) ≤ K * productNorm R A g) :
    ∃ B : Submodule ℂ (Data Ω m p),
      (∀ g, g ∈ B ↔ ∀ j, factorNorm R A j (g j) < ⊤) ∧
    ∃ J' : W →ₗ[ℂ] B,
      (∀ u, Realizes ν r hp u (J' u).val) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u, productNorm R A (J' u).val ≤ C * ‖u‖) ∧
    ∃ L : B → W,
      (∀ g, J' (L g) = g ∧ ‖L g‖ ≤ C * productNorm R A g.val) ∧
      (1 < p → IsLinearMap ℂ L) := by
  obtain ⟨Q,hQ,S,hS,c,hc,bound,lift,hlift,linear⟩ :=
    simultaneousJets hn hm R p hp T hT
  let B := ⨅ i, Q.comap (P i)
  have mem (g : Data Ω m p) : g ∈ B ↔ ∀ i, P i g ∈ Q :=
    Submodule.mem_iInf _
  have hB (g : Data Ω m p) : g ∈ B ↔ ∀ j, factorNorm R A j (g j) < ⊤ := by
    rw [mem, ← membership]
    exact forall_congr' fun i => hQ _
  have hj (u : W) (i : ι) : P i (J u) = (S (D i u)).val :=
    funext fun j => (localize u i j).trans (hS _ j).symm
  have hJ (u : W) : J u ∈ B :=
    (mem _).mpr fun i => (hj u i).symm ▸ (S (D i u)).property
  let pr (i : ι) : B →ₗ[ℂ] Q :=
    ((P i).comp B.subtype).codRestrict Q (fun g => (mem _).mp g.property i)
  let L (g : B) := ∑ i, E i (lift (pr i g))
  let a := K * (c * ∑ i, ‖D i‖)
  let b := ((∑ i, ‖E i‖) * c) * K
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨B,hB,J.codRestrict B hJ,realizes,a+b,add_nonneg ha hb,?_,L,?_,?_⟩
  · intro u
    refine ((compare _ ((hB _).mp (hJ u))).1).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (norm_nonneg u)))
    unfold a
    rw [mul_assoc K, mul_assoc c, Finset.sum_mul, Finset.mul_sum _ _ c]
    apply mul_le_mul_of_nonneg_left _ hk
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hj]
    exact (bound _).trans (mul_le_mul_of_nonneg_left ((D i).le_opNorm u) hc)
  · intro g
    constructor
    · apply Subtype.ext
      apply reconstruct g.val (fun i => lift (pr i g))
      intro i j
      rw [← hS, (hlift _).1]
      rfl
    · have hg : 0 ≤ productNorm R A g.val :=
        Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      refine (norm_sum_le _ _).trans (le_trans ?_
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) hg))
      unfold b
      rw [mul_assoc _ K]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (compare _ ((hB _).mp g.property)).2 (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : ‖E i‖ ≤ ∑ k, ‖E k‖ :=
        Finset.single_le_sum (f := fun k => ‖E k‖) (fun k _ => (E k).opNorm_nonneg) hi
      rw [mul_assoc]
      exact ((E i).le_opNorm _).trans
        (mul_le_mul hi' (hlift (pr i g)).2 (norm_nonneg _) (by positivity))
  · intro h
    constructor
    · intro x y
      simp only [L, map_add, (linear h).map_add, Finset.sum_add_distrib]
    · intro z x
      simp only [L, map_smul, (linear h).map_smul, Finset.smul_sum]

open P102.Fractional (geometryCoordinates)
open Specs.AN06.Fourier

local notation "Surface" => SurfaceLp (Ω : Set (Space (n+1))) p

theorem localPiece_maps (hn : 1 ≤ n) (hΩ : IsBoundedSmoothOpen (n := n) Ω)
    (hp : p ≠ ⊤) (A : SmoothAtlas Ω) :
    ∃ M : Fin A.val.count → Surface →L[ℂ] FlatLp n p,
      ∀ i g, ⇑(M i g) =ᵐ[volume] localPiece A i g := by
  have hl : P102.Fractional.IsBoundedLipschitzOpen (n := n) Ω := by
    refine ⟨hΩ.1,hΩ.2.1,fun x hx => ?_⟩
    obtain ⟨C,hc,_⟩ := hΩ.2.2 x hx
    exact ⟨C,hc⟩
  have hs : (0 : ℝ) < 1/2 := by norm_num
  have ht : (1 : ℝ)/2 < 1 := by norm_num
  refine ⟨fun i => Exact.ChartInput.continuousLinear (Ω := Ω) hn
    (geometryCoordinates n) hl A.val hs ht hp i, fun i g => ?_⟩
  exact (Exact.ChartInput.lp_ae (Ω := Ω) hn (geometryCoordinates n) hl A.val
    hs ht hp i g).trans (BoundaryFractional.localizedPullback_congr A.val i
      (Exact.boundaryPullback_ae (Ω := Ω) (geometryCoordinates n) g))

theorem positive_factor (R : InhomogeneousResolution n) (A : SmoothAtlas Ω)
    (M : Fin A.val.count → Surface →L[ℂ] FlatLp n p)
    (hM : ∀ i g, ⇑(M i g) =ᵐ[volume] localPiece A i g)
    (j : Fin m) (hs : 0 < jetSmoothnessValue p j) (g : Surface) :
    factorNorm R A j g = ∑ i, flatBesovNorm R (jetSmoothnessValue p j) (M i g) := by
  rw [factorNorm, dite_eq_left hs]
  unfold Boundary.surfaceBesovNorm
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : MemLp (localPiece A i g) p volume := (Lp.memLp _).ae_eq (hM i g)
  have eq : h.toLp _ = M i g := Lp.ext (h.coeFn_toLp.trans (hM i g).symm)
  split
  · exact congrArg (flatBesovNorm R (jetSmoothnessValue p j)) eq
  · rename_i hneg
    exact (hneg h).elim

def encode (j : Fin m) : FlatLp n p →ₗ[ℂ] JetSlot n p :=
  if jetSmoothnessValue p j = 0 then
    LinearMap.prod 0
      (Lp.compMeasurePreservingₗᵢ ℂ (jetCoordinates n).symm
        ((jetCoordinates_volume n).symm (jetCoordinates n))).toLinearMap
  else LinearMap.prod Tempered.regularLp.toLinearMap 0

def patchData (M : Surface →L[ℂ] FlatLp n p) : Data Ω m p →ₗ[ℂ] Slots :=
  LinearMap.pi fun j => (encode j).comp (M.toLinearMap.comp (LinearMap.proj j))

theorem patch_membership (R : InhomogeneousResolution n) (A : SmoothAtlas Ω)
    (M : Fin A.val.count → Surface →L[ℂ] FlatLp n p)
    (hM : ∀ i g, ⇑(M i g) =ᵐ[volume] localPiece A i g)
    (hp : p ≠ ⊤) (g : Data Ω m p) :
    (∀ i j, patchData (M i) g j ∈ jetSlotSet R p j) ↔
      ∀ j, factorNorm R A j (g j) < ⊤ := by
  rw [forall_comm]
  refine forall_congr' fun j => ?_
  rcases jetSmoothness_cases hp j with ⟨_,_,hz⟩ | hs
  · change jetSmoothnessValue p j = 0 at hz
    rw [factorNorm, dite_eq_right (not_lt.mpr hz.le)]
    refine iff_of_true (fun i => ?_) enorm_lt_top
    change encode j (M i (g j)) ∈ _
    rw [encode, ite_eq_left hz, jetSlotSet, ite_eq_left hz]
    rfl
  · change 0 < jetSmoothnessValue p j at hs
    rw [positive_factor R A M hM j hs]
    have he (i) : patchData (M i) g j ∈ jetSlotSet R p j ↔
        flatBesovNorm R (jetSmoothnessValue p j) (M i (g j)) < ⊤ := by
      change encode j (M i (g j)) ∈ _ ↔ _
      rw [encode, ite_eq_right hs.ne', jetSlotSet, ite_eq_right hs.ne']
      exact ⟨fun h => h.1, fun h => ⟨h,rfl⟩⟩
    simp_rw [he]
    constructor
    · exact fun h => ENNReal.sum_lt_top.mpr fun i _ => h i
    · intro h i
      exact lt_of_le_of_lt (Finset.single_le_sum (f := fun k =>
        flatBesovNorm R (jetSmoothnessValue p j) (M k (g j)))
        (fun _ _ => bot_le) (Finset.mem_univ i)) h

open scoped NNReal
open BoundaryPatchExtension in
theorem reverse_piece (hn : 1 ≤ n) (hp : p ≠ ⊤)
    {G : Set (Ambient n)} (A : BoundaryFractional.Atlas G) (i : Fin A.count) :
    ∃ c : ℝ≥0, ∀ g : Ambient n → ℂ,
      eLpNorm (fun x => A.cutoff i x • g x) p (BoundaryFractional.surfaceMeasure G) ≤
      (c : ℝ≥0∞) * eLpNorm (BoundaryFractional.localizedPullback A i g) p volume := by
  classical
  let C := A.chart i
  obtain ⟨c,_,hc⟩ := GraphFractionalTransport.local_graph_comparison n hn (1/2)
    (by norm_num) (by norm_num) p Fact.out (lt_top_iff_ne_top.mpr hp) C.constant
  refine ⟨c, fun g => ?_⟩
  let q := fun x => A.cutoff i x • g x
  have hs : tsupport (A.cutoff i) ⊆ chartImage C.frame C.graphFunction C.center
      C.radius C.height := fun _ hx => chartImage_mono C.frame C.graphFunction C.center
        (A.smaller i).2.1.le (A.smaller i).2.2.2.le (A.support_subset i hx)
  have hz := supported_zero_off_patch C hs (q := q)
    (Filter.Eventually.of_forall fun x hx => by
      simp only [q, image_eq_zero_of_notMem_tsupport hx, zero_smul])
  change eLpNorm q p (BoundaryPatchExtension.surfaceMeasure G) ≤ _
  rw [← eLpNorm_restrict_eq_of_zero (patch_measurableSet C) p hz, ← graphMeasure_eq C]
  have he : pullback C q = BoundaryFractional.localizedPullback A i g := by
    funext x
    simp only [pullback, Set.indicator_apply, Function.comp_apply, C, q,
      GraphFractionalTransport.graphMap, BoundaryFractional.localizedPullback,
      BoundaryFractional.graphMap]
  rw [← he, pullback, eLpNorm_indicator_eq_eLpNorm_restrict
    isOpen_ball.measurableSet.nullMeasurableSet]
  exact (hc C.center C.radius C.radius_pos C.graphFunction C.graph_lipschitz C.frame
    ℂ q).2.2.2.1

theorem reverse_lp (hn : 1 ≤ n) (hp : p ≠ ⊤) (A : SmoothAtlas Ω)
    (M : Fin A.val.count → Surface →L[ℂ] FlatLp n p)
    (hM : ∀ i g, ⇑(M i g) =ᵐ[volume] localPiece A i g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g : Surface, ‖g‖ ≤ K * ∑ i, ‖M i g‖ := by
  choose c hc using reverse_piece hn hp A.val
  refine ⟨∑ i, (c i : ℝ), by positivity, fun g => ?_⟩
  let e := geometryCoordinates n
  let b := Exact.boundaryPullback (Ω := Ω) (𝕜 := ℂ) e p g
  let μ := BoundaryFractional.surfaceMeasure (e ⁻¹' (Ω : Set (Space (n+1))))
  let f := fun i x => A.val.cutoff i x • b x
  have he : (∑ i, f i) =ᵐ[μ] ⇑b := by
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    simpa only [f, Finset.sum_apply] using BoundaryFractional.partition_reconstruction A.val
      (⇑b) hx
  have hl (i) : BoundaryFractional.localizedPullback A.val i (⇑b) =ᵐ[volume] ⇑(M i g) :=
    (BoundaryFractional.localizedPullback_congr A.val i
      (Exact.boundaryPullback_ae (Ω := Ω) e g)).trans (hM i g).symm
  have h : eLpNorm (⇑b) p μ ≤ ∑ i, (c i : ℝ≥0∞) * ‖M i g‖ₑ := by
    rw [← eLpNorm_congr_ae he]
    refine (eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Lp.enorm_def, ← eLpNorm_congr_ae (hl i)]
    exact hc i b
  have hf (i) (_ : i ∈ Finset.univ) :
      (c i : ℝ≥0∞) * ‖M i g‖ₑ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top
  have ht := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr
    (fun i hi => lt_top_iff_ne_top.mpr (hf i hi))).ne h
  rw [ENNReal.toReal_sum hf] at ht
  change (eLpNorm (⇑b) p μ).toReal ≤ _ at ht
  have hnrm : ‖b‖ = ‖g‖ := (Exact.boundaryPullback (Ω := Ω) e p).norm_map g
  rw [← hnrm, Lp.norm_def, Finset.mul_sum]
  refine ht.trans (Finset.sum_le_sum fun i hi => ?_)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun k => (c k : ℝ)) (fun _ _ => by positivity) hi)
    (norm_nonneg _)

theorem patch_comparison (hn : 1 ≤ n) (hp : p ≠ ⊤) (R : InhomogeneousResolution n)
    (A : SmoothAtlas Ω) (M : Fin A.val.count → Surface →L[ℂ] FlatLp n p)
    (hM : ∀ i g, ⇑(M i g) =ᵐ[volume] localPiece A i g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g : Data Ω m p, (∀ j, factorNorm R A j (g j) < ⊤) →
      productNorm R A g ≤ K * ∑ i, patchNorm R (patchData (M i) g) ∧
      (∑ i, patchNorm R (patchData (M i) g)) ≤ K * productNorm R A g := by
  obtain ⟨C,_,hC⟩ := reverse_lp hn hp A M hM
  let K := max 1 (max C (∑ i, ‖M i‖))
  have hk : 1 ≤ K := le_max_left _ _
  refine ⟨K, zero_le_one.trans hk, fun g hg => ?_⟩
  let N (j : Fin m) := (factorNorm R A j (g j)).toReal
  let S (j : Fin m) := ∑ i, jetSlotNorm R j (patchData (M i) g j)
  have pair (j : Fin m) : N j ≤ K * S j ∧ S j ≤ K * N j := by
    rcases jetSmoothness_cases hp j with ⟨_,_,hz⟩ | hs
    · change jetSmoothnessValue p j = 0 at hz
      have hN : N j = ‖g j‖ := by
        unfold N
        rw [factorNorm, dite_eq_right (not_lt.mpr hz.le), toReal_enorm]
      have hS : S j = ∑ i, ‖M i (g j)‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change jetSlotNorm R j (encode j (M i (g j))) = _
        rw [jetSlotNorm, ite_eq_left hz, encode, ite_eq_left hz]
        exact (Lp.compMeasurePreservingₗᵢ ℂ (jetCoordinates n).symm
          ((jetCoordinates_volume n).symm (jetCoordinates n))).norm_map _
      rw [hN, hS]
      constructor
      · exact (hC _).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (show (∑ i, ‖M i‖) ≤ K from (le_max_right _ _).trans (le_max_right _ _))
          (norm_nonneg _))
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => (M i).le_opNorm _
    · change 0 < jetSmoothnessValue p j at hs
      have hf := hg j
      rw [positive_factor R A M hM j hs] at hf
      have he : N j = S j := by
        unfold N S
        rw [positive_factor R A M hM j hs, ENNReal.toReal_sum
          (fun i hi => (ENNReal.sum_lt_top.mp hf i hi).ne)]
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ = jetSlotNorm R j (encode j (M i (g j)))
        rw [jetSlotNorm, ite_eq_right hs.ne', encode, ite_eq_right hs.ne']
        rfl
      rw [← he]
      exact ⟨le_mul_of_one_le_left ENNReal.toReal_nonneg hk,
        le_mul_of_one_le_left ENNReal.toReal_nonneg hk⟩
  unfold patchNorm productNorm
  rw [Finset.sum_comm (s := Finset.univ (α := Fin A.val.count)),
    Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ => (pair j).1, Finset.sum_le_sum fun j _ => (pair j).2⟩

/-- Encoding loses no information, including for the L¹ slot. -/
theorem encode_trace_iff (hp : p ≠ ⊤)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    (j : Fin m) (v : F) (f : FlatLp n p) :
    jetSlotTrace hp T hT j v = encode j f ↔
    jetBoundBoundaryLp (flatJetValue hp T hT j v) = f := by
  by_cases hz : jetSmoothnessValue p j = 0
  · rw [jetSlotTrace, ite_eq_left hz, encode, ite_eq_left hz]
    let back : FlatLp n p →ₗᵢ[ℂ] BoundaryLp n ℂ p :=
      Lp.compMeasurePreservingₗᵢ ℂ (jetCoordinates n).symm
        ((jetCoordinates_volume n).symm (jetCoordinates n))
    have inv (w : BoundaryLp n ℂ p) : w = back (jetBoundBoundaryLp w) := by
      apply Lp.ext
      refine (jetReindex_ae w).trans ?_
      simp_rw [← jetCoordinates_symm]
      exact (Lp.coeFn_compMeasurePreserving (jetBoundBoundaryLp w)
        ((jetCoordinates_volume n).symm (jetCoordinates n))).symm
    change ((0, flatJetValue hp T hT j v) : JetSlot n p) = (0, back f) ↔ _
    rw [Prod.mk.injEq, eq_self, true_and]
    exact ⟨fun h => back.injective ((inv _).symm.trans h), fun h => h ▸ inv _⟩
  · rw [jetSlotTrace, ite_eq_right hz, encode, ite_eq_right hz]
    change ((Tempered.regularLp (jetBoundBoundaryLp (flatJetValue hp T hT j v)), 0) :
      JetSlot n p) = (Tempered.regularLp f, 0) ↔ _
    rw [Prod.mk.injEq, eq_self, and_true]
    exact AN06.Fourier.Tempered.regularLp_injective.eq_iff

/-- Closed range of the partition map gives simultaneous descent of local
Lp limits. It suffices to construct consistent surface data on a dense set. -/
theorem descend (hn : 1 ≤ n) (hp : p ≠ ⊤) (A : SmoothAtlas Ω)
    (M : Fin A.val.count → Surface →L[ℂ] FlatLp n p)
    (hM : ∀ i g, ⇑(M i g) =ᵐ[volume] localPiece A i g)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Fin A.val.count → X →L[ℂ] FlatLp n p)
    {s : Set X} (hs : Dense s) (agree : ∀ x ∈ s, ∃ g, ∀ i, M i g = D i x) :
    ∃ J : X →L[ℂ] Surface, (∀ x i, M i (J x) = D i x) ∧
      ∀ x g, (∀ i, M i g = D i x) → J x = g := by
  let P := ContinuousLinearMap.pi M
  let Q := ContinuousLinearMap.pi D
  obtain ⟨K,hK,h⟩ := reverse_lp hn hp A M hM
  let L : ℝ≥0 := ⟨K * (Fintype.card (Fin A.val.count) : ℝ), by positivity⟩
  have ha : AntilipschitzWith L P := by
    apply P.antilipschitz_of_bound
    intro g
    refine (h g).trans ?_
    change _ ≤ K * (Fintype.card (Fin A.val.count) : ℝ) * ‖P g‖
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => norm_le_pi_norm (P g) i) hK
  have incl : s ⊆ Q ⁻¹' Set.range P := by
    intro x hx
    obtain ⟨g,hg⟩ := agree x hx
    exact ⟨g, funext hg⟩
  have all (x : X) : ∃ g, P g = Q x :=
    closure_minimal incl ((ha.isClosed_range P.uniformContinuous).preimage Q.continuous) (hs x)
  choose J hJ using all
  have cont : Continuous J := by
    apply (ha.isUniformEmbedding P.uniformContinuous).isEmbedding.isInducing.continuous_iff.mpr
    rw [show P ∘ J = Q from funext hJ]
    exact Q.continuous
  refine ⟨{ toFun := J, map_add' := ?_, map_smul' := ?_, cont := cont },fun x i => congrFun (hJ x) i,
    fun x g hg => ha.injective ((hJ x).trans (funext hg).symm)⟩
  · intro x y
    apply ha.injective
    rw [map_add, hJ, hJ, hJ, map_add]
  · intro c x
    apply ha.injective
    simp only [map_smul, hJ, RingHom.id_apply]


def flatOutput (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (j : Fin m) :
    F →L[ℂ] FlatLp n p :=
  (jetReindex n p).comp (T.comp (normalDerivativeCLM j))

open Filter
open scoped Topology

/-- Null exceptional sets for surface representatives pull back to null
sets on the active part of any collar patch. -/
theorem chart_ae {e} (he : Chart Ω ν r e)
    {χ : Space (n+1) → ℝ} (hk : HasCompactSupport χ) (hs : tsupport χ ⊆ e.source)
    {P : Space (n+1) → Prop} (h : ∀ᵐ y ∂surfaceMeasure (Ω : Set (Space (n+1))), P y) :
    ∀ᵐ x ∂volume, χ (flatPoint x) ≠ 0 → P (e (flatPoint x)) := by
  let K := e '' tsupport χ
  have hK : IsCompact K := hk.image_of_continuousOn (e.continuousOn.mono hs)
  have ht : K ⊆ e.target := image_subset_iff.mpr fun _ hx => e.map_source (hs hx)
  let π : Space (n+1) →L[ℝ] Space n :=
    { toFun := horizontal
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := by
        unfold horizontal
        fun_prop }
  have hl : LocallyLipschitzOn K (π ∘ e.symm) := by
    intro x hx
    have hd : ContDiffAt ℝ 1 (π ∘ e.symm) x := π.contDiff.contDiffAt.comp x
      ((he.2.1.contDiffAt (e.open_target.mem_nhds (ht hx))).of_le (by simp))
    obtain ⟨L,V,hV,hL⟩ := hd.exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hl
  let N := {y | ¬ P y} ∩ frontier (Ω : Set (Space (n+1)))
  have hn : (μHE[n] : Measure (Space (n+1))) N = 0 := by
    simpa only [surfaceMeasure, Measure.restrict_apply' isClosed_frontier.measurableSet]
      using ae_iff.mp h
  have hz := normalized_lipschitz_image_le (hL.mono (inter_subset_left (t := N))) n
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    measure_mono_null inter_subset_right hn, mul_zero] at hz
  apply ae_iff.mpr
  apply measure_mono_null _ (le_antisymm hz bot_le)
  intro x hx
  simp only [mem_ofPred_eq, not_imp] at hx
  have hxk := subset_tsupport χ (show flatPoint x ∈ Function.support χ from hx.1)
  have hxs := hs hxk
  refine ⟨e (flatPoint x), ⟨mem_image_of_mem _ hxk, hx.2, ?_⟩, ?_⟩
  · obtain ⟨B,_,hB,hb,_⟩ := he.2.2
    rw [hB] at hxs
    exact hb x (by simpa only [horizontal_flat] using hxs.1)
  · rw [Function.comp_apply, e.left_inv hxs]
    exact horizontal_flat x

theorem chart_limit {e} (he : Chart Ω ν r e)
    {χ : Space (n+1) → ℝ} (hk : HasCompactSupport χ) (hs : tsupport χ ⊆ e.source)
    {g : ℕ → Surface} {f : ℕ → FlatLp n p} {a : Surface} {b : FlatLp n p}
    (hg : Tendsto g atTop (𝓝 a)) (hf : Tendsto f atTop (𝓝 b))
    (eq : ∀ k, ∀ᵐ x ∂volume, f k x = χ (flatPoint x) • g k (e (flatPoint x))) :
    ∀ᵐ x ∂volume, b x = χ (flatPoint x) • a (e (flatPoint x)) := by
  obtain ⟨σ,hσ,hg'⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  obtain ⟨τ,hτ,hf'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hf.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [chart_ae he hk hs hg', hf', ae_all_iff.mpr eq] with x hx hy hz
  apply tendsto_nhds_unique hy
  change Tendsto (fun k => f (σ (τ k)) x) atTop _
  simp_rw [hz]
  by_cases h : χ (flatPoint x) = 0
  · simp [h]
  · exact tendsto_const_nhds.smul ((hx h).comp hτ.tendsto_atTop)

/-- Stationary normal localization commutes with passage to limits. -/
theorem realizes_of_dense (transport : Expected.collarTransport)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : p ≠ ⊤)
    (hΩ : IsBoundedSmoothOpen (n := n) Ω) (hc : Collar.IsCollar Ω ν r)
    (J : Fin m → W →L[ℂ] Surface) {s : Set W} (hs : Dense s)
    (h : ∀ u ∈ s, Realizes ν r hp u (fun j => J j u)) :
    ∀ u, Realizes ν r hp u (fun j => J j u) := by
  intro u e he χ hχ hk hsub hstat
  obtain ⟨D,hD⟩ := (chart_transport transport hn hΩ hc he).1
    χ hχ hk hsub ℂ m hm p hp
  refine ⟨D u, hD u, ?_⟩
  intro T hT j
  obtain ⟨w,hw,lim⟩ := mem_closure_iff_seq_limit.mp (hs u)
  refine chart_limit he hk hsub (((J j).continuous.tendsto u).comp lim)
    ((((flatOutput T j).comp D).continuous.tendsto u).comp lim) ?_
  intro k
  obtain ⟨v,hv,ht⟩ := h (w k) (hw k) e he χ hχ hk hsub hstat
  have eq : D (w k) = v := by
    apply sobolevUnderlying_injective
    apply Lp.ext
    filter_upwards [hD (w k), hv] with z hz hz'
    exact hz.trans hz'.symm
  change ∀ᵐ x ∂volume, flatOutput T j (D (w k)) x =
    χ (flatPoint x) • J j (w k) (e (flatPoint x))
  rw [eq]
  exact ht T hT j

/-- Reduction to a simultaneous smooth trace formula on a dense set
and reconstruction of the partition by the outer cutoff operators. -/
theorem of_local_identities (transport : Expected.collarTransport)
    (hΩ : IsBoundedSmoothOpen (n := n) Ω) (hc : Collar.IsCollar Ω ν r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : p ≠ ⊤)
    (R : InhomogeneousResolution n) (A : SmoothAtlas Ω)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    (M : Fin A.val.count → Surface →L[ℂ] FlatLp n p)
    (hM : ∀ i g, ⇑(M i g) =ᵐ[volume] localPiece A i g)
    (D : Fin A.val.count → W →L[ℂ] F) (E : Fin A.val.count → F →L[ℂ] W)
    {s : Set W} (hs : Dense s)
    (smooth : ∀ u ∈ s, ∃ g : Data Ω m p, Realizes ν r hp u g ∧
      ∀ i j, M i (g j) = flatOutput T j (D i u))
    (glue : ∀ J : Fin m → W →L[ℂ] Surface,
      (∀ j u i, M i (J j u) = flatOutput T j (D i u)) →
      (∀ j u g, (∀ i, M i g = flatOutput T j (D i u)) → J j u = g) →
      ∀ (g : Data Ω m p) (v : Fin A.val.count → F),
      (∀ i j, flatOutput T j (v i) = M i (g j)) →
      (fun j => J j (∑ k, E k (v k))) = g) :
    ∃ B : Submodule ℂ (Data Ω m p),
      (∀ g, g ∈ B ↔ ∀ j, factorNorm R A j (g j) < ⊤) ∧
    ∃ J : W →ₗ[ℂ] B,
      (∀ u, Realizes ν r hp u (J u).val) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u, productNorm R A (J u).val ≤ C * ‖u‖) ∧
    ∃ L : B → W,
      (∀ g, J (L g) = g ∧ ‖L g‖ ≤ C * productNorm R A g.val) ∧
      (1 < p → IsLinearMap ℂ L) := by
  choose G hG unique using fun j : Fin m => descend hn hp A M hM
    (fun i => (flatOutput T j).comp (D i)) hs (fun u hu => by
      obtain ⟨g,_,hg⟩ := smooth u hu
      exact ⟨g j,fun i => hg i j⟩)
  let J : W →ₗ[ℂ] Data Ω m p := LinearMap.pi fun j => (G j).toLinearMap
  obtain ⟨K,hK,comp⟩ := patch_comparison (m := m) hn hp R A M hM
  have hJ : ∀ u, Realizes ν r hp u (J u) := by
    apply realizes_of_dense transport hn hm hp hΩ hc G hs
    intro u hu
    obtain ⟨g,hr,hg⟩ := smooth u hu
    have eq : (fun j => G j u) = g := funext fun j => unique j u (g j) (fun i => hg i j)
    rwa [eq]
  refine assemble hn hm hp R A T hT J (fun i => patchData (M i)) D E
    hJ ?_ ?_
    (patch_membership R A M hM hp) K hK comp
  · intro u i j
    exact ((encode_trace_iff hp T hT j (D i u) (M i (J u j))).mpr
      (hG j u i).symm).symm
  · intro g v hv
    exact glue G hG unique g v (fun i j =>
      (encode_trace_iff hp T hT j (v i) (M i (g j))).mp (hv i j))


def inward (ν : Space (n+1) → Space (n+1)) (f : Space (n+1) → ℂ)
    (j : Fin m) (y : Space (n+1)) :=
  iteratedDeriv j.val (fun t : ℝ => f (y + t • ν y)) 0

theorem horizontal_line (x : Space n) (t : ℝ) :
    horizontal (point n (jetCoordinates n x) t) = x := by
  have h : horizontal (point n (jetCoordinates n x) t) =
      horizontal (point n (jetCoordinates n x) 0) := by
    ext i
    simp [horizontal,point,ACL.line,ExpandedFA.Sobolev.Lines.coordinateLine]
  exact h.trans ((jetCoordinates_symm _).symm.trans ((jetCoordinates n).symm_apply_apply x))

theorem last_line (x : Space n) (t : ℝ) :
    point n (jetCoordinates n x) t (Fin.last n) = t := by
  simp [point,ACL.line,ExpandedFA.Sobolev.Lines.coordinateLine]

theorem cutoff_smooth {e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1))}
    (he : ContDiffOn ℝ ∞ e e.source)
    {χ : Space (n+1) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ e.source)
    {f : Space (n+1) → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => χ z • f (e z)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hf.contDiffAt.comp z
      (he.contDiffAt (e.open_source.mem_nhds (hs h))))
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

theorem stationary_trace (hp : p ≠ ⊤)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    {e} (he : Chart Ω ν r e)
    {χ : Space (n+1) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ e.source)
    (stat : ∃ δ : ℝ, 0 < δ ∧ ∀ z : Space (n+1), |z (Fin.last n)| < δ →
      χ z = χ (flatPoint (horizontal z)))
    {f : Space (n+1) → ℂ} (hf : ContDiff ℝ ∞ f) (v : F)
    (hv : ∀ᵐ z ∂volume.restrict (halfSpace n), sobolevUnderlying v z = χ z • f (e z))
    (j : Fin m) :
    ∀ᵐ x ∂volume, flatOutput T j v x =
      χ (flatPoint x) • inward ν f j (e (flatPoint x)) := by
  have smooth := cutoff_smooth he.1 hχ hs hf
  have hd := jetClassicalDerivative smooth hv (normalIndex n j)
  rw [← normalDerivative_underlying] at hd
  have hb := flatTrace_restriction n ℂ p hp T hT (normalDerivative j v) _
    (partialWord_contDiff smooth _).continuous.continuousOn hd
  have hrep : ⇑(flatOutput T j v) =ᵐ[volume] (T (normalDerivative j v)) ∘ jetCoordinates n :=
    Lp.coeFn_compMeasurePreserving _ (jetCoordinates_volume n)
  obtain ⟨δ,hδ,hstat⟩ := stat
  obtain ⟨B,_,hB,_,heq⟩ := he.2.2
  filter_upwards [hrep, (jetCoordinates_volume n).quasiMeasurePreserving.ae hb] with x hx hx'
  rw [hx, Function.comp_apply, hx']
  refine (jetNormalLine smooth j (jetCoordinates n x) 0).trans ?_
  let y := e (flatPoint x)
  have eq : (fun t => χ (point n (jetCoordinates n x) t) •
      f (e (point n (jetCoordinates n x) t))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => χ (flatPoint x) • f (y + t • ν y)) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
    have hχt := hstat (point n (jetCoordinates n x) t) (by
      rw [last_line, abs_lt]
      exact ht)
    rw [hχt, horizontal_line]
    by_cases h : χ (flatPoint x) = 0
    · simp [h]
    · have hmem := hs (subset_tsupport χ (show point n (jetCoordinates n x) t ∈
          Function.support χ by
            change χ _ ≠ 0
            rwa [hχt, horizontal_line]))
      rw [heq _ hmem, horizontal_line, last_line]
      rfl
  rw [eq.iteratedDeriv_eq]
  exact iteratedDeriv_fun_const_smul
    (hf.contDiffAt.of_le (by simp) |>.comp (0 : ℝ)
      (show ContDiffAt ℝ (j.val : ℕ) (fun t : ℝ => y + t • ν y) 0 by fun_prop)) _

theorem cutoff_congr {d : ℕ} {U V : Opens (Space d)}
    {e : OpenPartialHomeomorph (Space d) (Space d)}
    (he : ContDiffOn ℝ ∞ e.symm e.target)
    (side : ∀ z ∈ e.source, z ∈ U → e z ∈ V)
    {χ : Space d → ℝ} (hs : tsupport χ ⊆ e.source)
    {f g : Space d → ℂ} (h : f =ᵐ[volume.restrict V] g) :
    ∀ᵐ z ∂volume.restrict U, χ z • f (e z) = χ z • g (e z) := by
  let N := {y | ¬ f y = g y} ∩ (V : Set (Space d))
  have hn : volume N = 0 := by
    simpa only [Measure.restrict_apply' V.isOpen.measurableSet] using ae_iff.mp h
  have hz := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((he.differentiableOn (by simp)).mono (inter_subset_left (t := N)))
    (measure_mono_null inter_subset_right hn)
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hz),
    ae_restrict_mem U.isOpen.measurableSet] with z hz hu
  by_cases hχ : χ z = 0
  · simp [hχ]
  have hsrc := hs (subset_tsupport χ (show z ∈ Function.support χ from hχ))
  have eq : f (e z) = g (e z) := by
    by_contra hne
    exact hz ⟨e z, ⟨e.map_source hsrc, hne, side z hsrc hu⟩, e.left_inv hsrc⟩
  rw [eq]

theorem chart_side (hc : Collar.IsCollar Ω ν r) {e} (he : Chart Ω ν r e)
    (z) (h : z ∈ e.source) : e z ∈ Ω ↔ z ∈ halfSpace n := by
  obtain ⟨_,_,B,_,hs,hb,hz⟩ := he
  rw [hz z h]
  rw [hs] at h
  exact (hc.2.2.2 _ ⟨hb _ h.1, h.2⟩).1

theorem realizes_smooth (transport : Expected.collarTransport)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : p ≠ ⊤)
    (hΩ : IsBoundedSmoothOpen (n := n) Ω) (hc : Collar.IsCollar Ω ν r)
    {u : W} {f : Space (n+1) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hu : sobolevUnderlying u =ᵐ[volume.restrict Ω] f)
    {g : Data Ω m p} (hg : ∀ j, ⇑(g j) =ᵐ[surfaceMeasure (Ω : Set (Space (n+1)))]
      inward ν f j) : Realizes ν r hp u g := by
  intro e he χ hχ hk hsub stat
  obtain ⟨D,hD⟩ := (chart_transport transport hn hΩ hc he).1
    χ hχ hk hsub ℂ m hm p hp
  refine ⟨D u,hD u,fun T hT j => ?_⟩
  have hv := cutoff_congr (U := halfSpace n) (V := Ω) (e := e) he.2.1
    (fun z hz => (chart_side hc he z hz).mpr) hsub hu
  have tr := stationary_trace hp T hT he hχ hsub stat hf (D u)
    (by filter_upwards [hD u,hv] with z h₁ h₂; exact h₁.trans h₂) j
  filter_upwards [tr,chart_ae he hk hsub (hg j)] with x hx hy
  refine hx.trans ?_
  by_cases h : χ (flatPoint x) = 0
  · simp [h]
  · rw [hy h]

theorem normal_extension (hc : Collar.IsCollar Ω ν r)
    {e} (he : Chart Ω ν r e) :
    ∃ N : Space (n+1) → Space (n+1),
      ∀ y ∈ frontier (Ω : Set (Space (n+1))), y ∈ e.target →
      ContDiffAt ℝ ∞ N y ∧ N y = ν y := by
  let a := r/2
  let w := EuclideanSpace.single (Fin.last n) a
  have ha : 0 < a := half_pos hc.1
  have hw : horizontal w = 0 := by
    ext i
    simp [horizontal,w]
  refine ⟨fun y => a⁻¹ • (e (e.symm y + w) - y), fun y hy ht => ?_⟩
  let z := e.symm y
  have hz : z ∈ e.source := e.map_target ht
  have hez : e z = y := e.right_inv ht
  obtain ⟨hf,hg,B,_,hs,hb,hseg⟩ := he
  have hbase : horizontal z ∈ B ∧ z (Fin.last n) ∈ Ioo (-r) r := by
    exact (show z ∈ {u | horizontal u ∈ B ∧ u (Fin.last n) ∈ Ioo (-r) r} by rwa [← hs])
  have eq : (e (flatPoint (horizontal z)), z (Fin.last n)) = (y,(0:ℝ)) := by
    apply hc.2.2.1 ⟨hb _ hbase.1,hbase.2⟩ ⟨hy, neg_lt_zero.mpr hc.1,hc.1⟩
    rw [← hseg z hz, hez]
    simp [Collar.segment]
  have hhor : horizontal (z+w) = horizontal z := by
    rw [show horizontal (z+w) = horizontal z + horizontal w from rfl, hw, add_zero]
  have hlast : (z+w) (Fin.last n) = a := by
    simp [w,(Prod.mk.inj eq).2]
  have hshift : z+w ∈ e.source := by
    rw [hs,mem_ofPred_eq,hhor,hlast]
    exact ⟨hbase.1,(neg_lt_zero.mpr hc.1).trans ha,half_lt_self hc.1⟩
  constructor
  · have hg' := hg.contDiffAt (e.open_target.mem_nhds ht)
    exact (contDiffAt_const (c := a⁻¹)).smul (((hf.contDiffAt (e.open_source.mem_nhds hshift)).comp y
      (hg'.add contDiffAt_const)).sub contDiffAt_id)
  · change a⁻¹ • (e (z+w) - y) = _
    rw [hseg _ hshift,hhor,hlast,(Prod.mk.inj eq).1]
    simp [Collar.segment,inv_smul_smul₀ ha.ne']

theorem inward_continuous (hc : Collar.IsCollar Ω ν r)
    {f : Space (n+1) → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin m) :
    ContinuousOn (inward ν f j) (frontier (Ω : Set (Space (n+1)))) := by
  have hν : ContinuousOn ν (frontier (Ω : Set (Space (n+1)))) := by
    intro y hy
    obtain ⟨e,he,ht⟩ := chart_cover hc y hy
    obtain ⟨N,hN⟩ := normal_extension hc he
    apply (hN y hy ht).1.continuousAt.continuousWithinAt.congr_of_eventuallyEq _ (hN y hy ht).2.symm
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds ht)] with x hx hx'
    exact (hN x hx hx').2.symm
  let H (k : ℕ) (q : (Space (n+1) × Space (n+1)) × ℝ) :=
    iteratedDeriv k (fun t : ℝ => f (q.1.1 + t • q.1.2)) q.2
  have hH (k) : ContDiff ℝ ∞ (H k) := by
    induction k with
    | zero =>
      simp only [H,iteratedDeriv_zero]
      exact hf.comp (by fun_prop)
    | succ k ih =>
      let G (q : (Space (n+1) × Space (n+1)) × ℝ) (t : ℝ) := H k (q.1,t)
      have hd : ContDiff ℝ ∞ (Function.uncurry G) := ih.comp (by fun_prop)
      simp only [H,iteratedDeriv_succ,deriv]
      exact hd.fderiv_apply contDiff_snd (contDiff_const (c := (1:ℝ))) (by simp)
  exact (hH j.val).continuous.comp_continuousOn
    ((continuousOn_id.prodMk hν).prodMk continuousOn_const)

theorem inward_mem (hΩ : IsBoundedSmoothOpen (n := n) Ω)
    (hc : Collar.IsCollar Ω ν r) {f : Space (n+1) → ℂ} (hf : ContDiff ℝ ∞ f)
    (j : Fin m) (p : ℝ≥0∞) :
    MemLp (inward ν f j) p (surfaceMeasure (Ω : Set (Space (n+1)))) := by
  let e := geometryCoordinates n
  have hl : P102.Fractional.IsBoundedLipschitzOpen (n := n) Ω := by
    refine ⟨hΩ.1,hΩ.2.1,fun x hx => ?_⟩
    obtain ⟨C,hc',_⟩ := hΩ.2.2 x hx
    exact ⟨C,hc'⟩
  have hfin : IsFiniteMeasure (surfaceMeasure (Ω : Set (Space (n+1)))) := by
    constructor
    have he := Exact.boundary_measurePreserving (Ω := Ω) e
    change Ordinary.boundaryMeasure Ω univ < ⊤
    rw [← he.map_eq, Measure.map_apply he.measurable MeasurableSet.univ, preimage_univ]
    exact BoundaryFractional.surfaceMeasure_finite hl
  have hbd : Bornology.IsBounded (Ω : Set (Space (n+1))) := by
    have h := e.lipschitzWith.isBounded_image hl.2.1
    rwa [Set.image_preimage_eq _ e.surjective] at h
  have K := hbd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have h := inward_continuous hc hf j
  obtain ⟨C,hC⟩ := K.exists_bound_of_continuousOn h
  exact MemLp.of_bound (h.aestronglyMeasurable isClosed_frontier.measurableSet) C
    ((ae_restrict_mem isClosed_frontier.measurableSet).mono hC)

def pack (q : Space n × ℝ) := point n (jetCoordinates n q.1) q.2

@[simp] lemma pack_h (q : Space n × ℝ) : horizontal (pack q) = q.1 := horizontal_line _ _
@[simp] lemma pack_t (q : Space n × ℝ) : pack q (Fin.last n) = q.2 := last_line _ _

lemma coordinates_ext {x y : Space (n+1)} (h : horizontal x = horizontal y)
    (t : x (Fin.last n) = y (Fin.last n)) : x = y := by
  ext i
  exact Fin.lastCases t (fun j => congrArg (fun z : Space n => z j) h) i

@[simp] lemma pack_inverse (x : Space (n+1)) :
    pack (horizontal x, x (Fin.last n)) = x := coordinates_ext (pack_h _) (pack_t _)

lemma pack_smooth : ContDiff ℝ ∞ (@pack n) := by
  let L : (Space n × ℝ) →ₗ[ℝ] Space (n+1) :=
    { toFun := pack
      map_add' := by
        intro x y
        apply coordinates_ext
        · rw [show horizontal (pack x + pack y) = horizontal (pack x) + horizontal (pack y)
            from rfl, pack_h, pack_h, pack_h]
          rfl
        · simp
      map_smul' := by
        intro c x
        apply coordinates_ext
        · rw [RingHom.id_apply, show horizontal (c • pack x) = c • horizontal (pack x)
            from rfl, pack_h, pack_h]
          rfl
        · simp }
  exact L.toContinuousLinearMap.contDiff

lemma flat_smooth : ContDiff ℝ ∞ (@flatPoint n) := by
  have eq : @flatPoint n = fun x => pack (x,0) := by
    funext x
    apply coordinates_ext <;> simp
  rw [eq]
  exact pack_smooth.comp (contDiff_id.prodMk contDiff_const)

lemma horizontal_smooth : ContDiff ℝ ∞ (@horizontal n) := jetHorizontal_smooth
lemma time_smooth : ContDiff ℝ ∞ (fun z : Space (n+1) => z (Fin.last n)) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n)).contDiff

open Collar

def coordinates (Ω : Opens (Space (n+1))) (ν : Space (n+1) → Space (n+1)) (r : ℝ) :=
  Function.invFunOn (segment ν) (tube Ω r)

theorem smooth_coordinates (hc : IsCollar Ω ν r) {q} (hq : q ∈ tube Ω r) :
    segment ν q ∈ interior (segment ν '' tube Ω r) ∧
    ContDiffAt ℝ ∞ (coordinates Ω ν r) (segment ν q) := by
  obtain ⟨e,he,ht⟩ := chart_cover hc q.1 hq.1
  obtain ⟨hf,hg,B,_,hs,hb,hseg⟩ := he
  let x := horizontal (e.symm q.1)
  have hm := e.map_target ht
  have hx : x ∈ B := by rw [hs] at hm; exact hm.1
  have hbase : e (flatPoint x) = q.1 := by
    have hside := hseg _ hm
    rw [e.right_inv ht] at hside
    have eq := hc.2.2.1 (x₁ := (e (flatPoint x),e.symm q.1 (Fin.last n)))
      (x₂ := (q.1,0)) ⟨hb x hx, by rw [hs] at hm; exact hm.2⟩
      ⟨hq.1,neg_lt_zero.mpr hc.1,hc.1⟩ (by rw [← hside]; simp [Collar.segment])
    exact (Prod.mk.inj eq).1
  have hsrc : pack (x,q.2) ∈ e.source := by
    rw [hs,mem_ofPred_eq,pack_h,pack_t]
    exact ⟨hx,hq.2⟩
  have htarget : segment ν q ∈ e.target := by
    have eq := hseg _ hsrc
    simp only [pack_h,pack_t,hbase,Prod.mk.eta] at eq
    exact eq ▸ e.map_source hsrc
  let localInv := fun y => (e (flatPoint (horizontal (e.symm y))), e.symm y (Fin.last n))
  have hF (y) (hy : y ∈ e.target) : localInv y ∈ tube Ω r ∧ segment ν (localInv y) = y := by
    have h := e.map_target hy
    have eq := (hseg _ h).symm.trans (e.right_inv hy)
    rw [hs] at h
    exact ⟨⟨hb _ h.1,h.2⟩,eq⟩
  refine ⟨mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (e.open_target.mem_nhds htarget)
      (fun y hy => ⟨localInv y,hF y hy⟩)), ?_⟩
  have hG := hg.contDiffAt (e.open_target.mem_nhds htarget)
  have h0 : flatPoint (horizontal (e.symm (segment ν q))) ∈ e.source := by
    have h := e.map_target htarget
    rw [hs] at h ⊢
    rw [mem_ofPred_eq,horizontal_flat,last_flat]
    exact ⟨h.1,neg_lt_zero.mpr hc.1,hc.1⟩
  have hfp := flat_smooth.contDiffAt.comp (Collar.segment ν q) (horizontal_smooth.contDiffAt.comp (Collar.segment ν q) hG)
  have hd : ContDiffAt ℝ ∞ localInv (Collar.segment ν q) :=
    ((hf.contDiffAt (e.open_source.mem_nhds h0)).comp (Collar.segment ν q) hfp).prodMk
      (time_smooth.contDiffAt.comp (Collar.segment ν q) hG)
  apply hd.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds htarget] with y hy
  exact hc.2.2.1 (Function.invFunOn_mem ⟨localInv y,hF y hy⟩) (hF y hy).1
    ((Function.invFunOn_eq ⟨localInv y,hF y hy⟩).trans (hF y hy).2.symm)

theorem normal_smooth (hc : IsCollar Ω ν r) :
    ContDiffOn ℝ ∞ ν (frontier (Ω : Set (Space (n+1)))) := by
  intro y hy
  obtain ⟨e,he,ht⟩ := chart_cover hc y hy
  obtain ⟨N,hN⟩ := normal_extension hc he
  apply (hN y hy ht).1.contDiffWithinAt.congr_of_eventuallyEq _ (hN y hy ht).2.symm
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds ht)] with x hx hx'
  exact (hN x hx hx').2.symm

def slab (B : Set (Space n)) (r : ℝ) :=
  {z : Space (n+1) | horizontal z ∈ B ∧ z (Fin.last n) ∈ Ioo (-r) r}

/-- Reparametrize the normal collar over any smooth base parametrization
whose inverse is the restriction of a smooth ambient map. -/
theorem reparametrize (hc : IsCollar Ω ν r)
    {B : Set (Space n)} (hB : IsOpen B) {V : Set (Space (n+1))} (hV : IsOpen V)
    (b : Space n → Space (n+1)) (hb : ContDiffOn ℝ ∞ b B)
    (im : b '' B = frontier (Ω : Set (Space (n+1))) ∩ V)
    (P : Space (n+1) → Space n) (hP : ContDiff ℝ ∞ P) (inv : Function.LeftInverse P b) :
    ∃ e, Chart Ω ν r e ∧ e.source = slab B r ∧
      (∀ x ∈ B, e (flatPoint x) = b x) ∧
      ∀ y ∈ frontier (Ω : Set (Space (n+1))), y ∈ e.target ↔ y ∈ V := by
  let c := coordinates Ω ν r
  let T := Collar.segment ν '' tube Ω r
  let U := interior T ∩ {y | (c y).1 ∈ V}
  let q (z : Space (n+1)) := (b (horizontal z), z (Fin.last n))
  let f := Collar.segment ν ∘ q
  let g := fun y => pack (P (c y).1, (c y).2)
  have hi (x) (hx : x ∈ B) : b x ∈ frontier (Ω : Set (Space (n+1))) ∩ V :=
    im ▸ mem_image_of_mem b hx
  have hq (z) (hz : z ∈ slab B r) : q z ∈ tube Ω r :=
    ⟨(hi _ hz.1).1,hz.2⟩
  have cf (z) (hz : z ∈ slab B r) : c (f z) = q z :=
    hc.2.2.1.leftInvOn_invFunOn (hq _ hz)
  have ht (y) (hy : y ∈ T) : c y ∈ tube Ω r ∧ Collar.segment ν (c y) = y :=
    Function.invFunOn_pos hy
  have hd (y) (hy : y ∈ T) : ContDiffAt ℝ ∞ c y := by
    obtain ⟨a,ha,rfl⟩ := hy
    exact (smooth_coordinates hc ha).2
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (isOpen_interior.mem_nhds hy.1)
      ((hd y (interior_subset hy.1)).continuousAt.fst (hV.mem_nhds hy.2))
  have hmap (z) (hz : z ∈ slab B r) : f z ∈ U := by
    refine ⟨(smooth_coordinates hc (hq z hz)).1, ?_⟩
    change (c (f z)).1 ∈ V
    rw [cf _ hz]
    exact (hi _ hz.1).2
  have hback (y) (hy : y ∈ U) : g y ∈ slab B r ∧ f (g y) = y := by
    obtain ⟨hm,eq⟩ := ht y (interior_subset hy.1)
    have h : (c y).1 ∈ b '' B := im.symm ▸ And.intro hm.1 hy.2
    obtain ⟨x,hx,hx'⟩ := h
    unfold g f q slab
    simp only [mem_ofPred_eq, Function.comp_apply, pack_h, pack_t, ← hx', inv x]
    exact ⟨⟨hx,hm.2⟩, by rw [hx']; exact eq⟩
  have hs : IsOpen (slab B r) :=
    (hB.preimage horizontal_smooth.continuous).inter (isOpen_Ioo.preimage time_smooth.continuous)
  have hf : ContDiffOn ℝ ∞ f (slab B r) := by
    have h := hb.comp horizontal_smooth.contDiffOn (fun _ hz => hz.1 : MapsTo horizontal (slab B r) B)
    exact h.add (time_smooth.contDiffOn.smul ((normal_smooth hc).comp h
      (fun _ hz => (hi _ hz.1).1)))
  have hg : ContDiffOn ℝ ∞ g U := by
    have h : ContDiffOn ℝ ∞ c U :=
      fun y hy => (hd y (interior_subset hy.1)).contDiffWithinAt
    exact pack_smooth.comp_contDiffOn ((hP.comp_contDiffOn h.fst).prodMk h.snd)
  let e : OpenPartialHomeomorph (Space (n+1)) (Space (n+1)) :=
    { toFun := f, invFun := g, source := slab B r, target := U
      map_source' := fun z hz => hmap z hz
      map_target' := fun y hy => (hback y hy).1
      left_inv' := by
        intro z hz
        unfold g
        rw [cf z hz]
        simp [q,inv _]
      right_inv' := fun y hy => (hback y hy).2
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := hg.continuousOn
      open_source := hs, open_target := ho }
  have base (x) (_ : x ∈ B) : e (flatPoint x) = b x := by
    change f _ = _
    simp [f,q,Collar.segment]
  refine ⟨e, ⟨hf,hg,B,hB,rfl,fun x hx => base x hx ▸ (hi x hx).1,?_⟩,rfl,base,?_⟩
  · intro z hz
    rw [base _ hz.1]
    rfl
  · intro y hy
    have h0 : (y,(0:ℝ)) ∈ tube Ω r := ⟨hy,neg_lt_zero.mpr hc.1,hc.1⟩
    have eq : Collar.segment ν (y,0) = y := by simp [Collar.segment]
    have hyc : c y = (y,0) := (congrArg c eq).symm.trans (hc.2.2.1.leftInvOn_invFunOn h0)
    have hyT : y ∈ interior T := eq ▸ (smooth_coordinates hc h0).1
    change (y ∈ interior T ∧ (c y).1 ∈ V) ↔ _
    rw [hyc,and_iff_right hyT]

lemma frame_smooth (e : Ambient n ≃ᵃⁱ[ℝ] Ambient n) : ContDiff ℝ ∞ e :=
  (AffineEquiv.toContinuousAffineEquiv e.toAffineEquiv).toContinuousAffineMap.contDiff

variable {G : Set (Ambient n)}

def base (C : BoundaryChart G) := ball C.center C.radius
def patch (C : BoundaryChart G) :=
  chartImage C.frame C.graphFunction C.center C.radius C.height
def parametrization (C : BoundaryChart G) :=
  geometryCoordinates n ∘ BoundaryFractional.graphMap C

lemma graph_smooth (C : BoundaryChart G) (h : ContDiffOn ℝ ∞ C.graphFunction (base C)) :
    ContDiffOn ℝ ∞ (BoundaryFractional.graphMap C) (base C) :=
  (frame_smooth C.frame).comp_contDiffOn
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Space n) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_id.prodMk h))

theorem atlas_chart (hc : IsCollar Ω ν r) (A : SmoothAtlas Ω) (i : Fin A.val.count) :
    let C := A.val.chart i
    ∃ e, Chart Ω ν r e ∧ e.source = slab (base C) r ∧
      (∀ x ∈ base C, e (flatPoint x) = parametrization C x) ∧
      ∀ y ∈ frontier (Ω : Set (Space (n+1))), y ∈ e.target ↔
        (geometryCoordinates n).symm y ∈ patch C := by
  let C := A.val.chart i
  let d := geometryCoordinates n
  let V := d.symm ⁻¹' patch C
  have ho : IsOpen V := (chartImage_open C.frame C.graph_lipschitz).preimage d.symm.continuous
  have him : parametrization C '' base C = frontier (Ω : Set (Space (n+1))) ∩ V := by
    have eq : BoundaryFractional.graphMap C '' base C =
        frontier (d ⁻¹' (Ω : Set (Space (n+1)))) ∩ patch C := by
      rw [patch,C.boundary]
      exact image_comp _ _ _
    change (d ∘ BoundaryFractional.graphMap C) '' base C = _
    have fr : d ⁻¹' frontier (Ω : Set (Space (n+1))) = frontier (d ⁻¹' (Ω : Set (Space (n+1)))) := d.toHomeomorph.preimage_frontier _
    rw [image_comp, eq, ← fr]
    ext y
    constructor
    · rintro ⟨x,⟨hx,hp⟩,rfl⟩
      exact ⟨hx, show d.symm (d x) ∈ patch C by rwa [d.symm_apply_apply]⟩
    · intro hy
      exact ⟨d.symm y, ⟨show d (d.symm y) ∈ frontier (Ω : Set (Space (n+1))) by rw [d.apply_symm_apply]; exact hy.1, hy.2⟩,d.apply_symm_apply y⟩
  let P := fun y => (C.frame.symm (d.symm y)).ofLp.1
  have hp : ContDiff ℝ ∞ P := contDiff_fst.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Space n) ℝ).contDiff.comp
      ((frame_smooth C.frame.symm).comp d.symm.contDiff))
  have hi : Function.LeftInverse P (parametrization C) := by
    intro x
    change (C.frame.symm (d.symm (d (C.frame (graph C.graphFunction x))))).ofLp.1 = x
    rw [d.symm_apply_apply,C.frame.symm_apply_apply]
    rfl
  exact reparametrize hc isOpen_ball ho (parametrization C)
    (d.contDiff.comp_contDiffOn (graph_smooth C (A.property.2 le_rfl i))) him P hp hi

def Stationary (S : Set (Space (n+1))) (χ : Space (n+1) → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ S ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Space (n+1), |z (Fin.last n)| < δ →
      χ z = χ (flatPoint (horizontal z))

lemma stationary_extension (hr : 0 < r) {B : Set (Space n)}
    {a : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (hs : tsupport a ⊆ B) :
    ∃ χ, Stationary (slab B r) χ ∧ ∀ x, χ (flatPoint x) = a x := by
  let β : ContDiffBump (0 : ℝ) := ⟨r/4,r/2,by linarith,by linarith⟩
  let χ := fun z : Space (n+1) => a (horizontal z) * β (z (Fin.last n))
  let K := pack '' (tsupport a ×ˢ tsupport β)
  have hK : IsCompact K := (hk.prod β.hasCompactSupport).image pack_smooth.continuous
  have ht : tsupport χ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro z hz
    change a (horizontal z) * β (z (Fin.last n)) ≠ 0 at hz
    exact ⟨(horizontal z,z (Fin.last n)), ⟨subset_tsupport a (left_ne_zero_of_mul hz),
      subset_tsupport β (right_ne_zero_of_mul hz)⟩,pack_inverse z⟩
  have hb (t : ℝ) (h : |t| < β.rIn) : β t = 1 :=
    β.one_of_mem_closedBall (by simpa [Real.dist_eq] using h.le)
  have hbase (x : Space n) : χ (flatPoint x) = a x := by
    simp [χ,hb 0 (by simpa using β.rIn_pos)]
  refine ⟨χ,⟨(ha.comp horizontal_smooth).mul (β.contDiff.comp time_smooth),
    hK.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans ?_,β.rIn,β.rIn_pos,?_⟩,hbase⟩
  · rintro _ ⟨⟨x,t⟩,⟨hx,ht'⟩,rfl⟩
    rw [slab,mem_ofPred_eq,pack_h,pack_t]
    change t ∈ tsupport β at ht'
    rw [β.tsupport_eq,mem_closedBall,Real.dist_eq,sub_zero] at ht'
    exact ⟨hs hx,abs_lt.mp (ht'.trans_lt (half_lt_self hr))⟩
  · intro z hz
    rw [hbase]
    simp [χ,hb _ hz]

def weight (A : SmoothAtlas Ω) (i : Fin A.val.count) :=
  A.val.cutoff i ∘ BoundaryFractional.graphMap (A.val.chart i)

theorem weight_stationary (hr : 0 < r) (A : SmoothAtlas Ω) (i : Fin A.val.count) :
    ∃ χ, Stationary (slab (base (A.val.chart i)) r) χ ∧
      ∀ x, χ (flatPoint x) = weight A i x := by
  let C := A.val.chart i
  have hs : tsupport (weight A i) ⊆ closedBall C.center (A.val.radius i) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    apply ball_subset_closedBall
    by_contra h
    exact hx (BoundaryChartLocalization.cutoff_eq_zero_off_smaller C _
      (A.val.support_subset i) h)
  have hb := hs.trans (closedBall_subset_ball (A.val.smaller i).2.1)
  refine stationary_extension hr ?_
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs) hb
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport (weight A i)
  · exact ((A.val.smooth i).comp_contDiffOn
      (graph_smooth C (A.property.2 le_rfl i))).contDiffAt (isOpen_ball.mem_nhds (hb hx))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

lemma outer_stationary (hr : 0 < r) (A : SmoothAtlas Ω) (i : Fin A.val.count) :
    ∃ χ, Stationary (slab (base (A.val.chart i)) r) χ ∧
      ∀ x, weight A i x ≠ 0 → χ (flatPoint x) = 1 := by
  let C := A.val.chart i
  obtain ⟨a,ha,hb⟩ := exists_between (A.val.smaller i).2.1
  let β : ContDiffBump C.center := ⟨A.val.radius i,a,(A.val.smaller i).1,ha⟩
  obtain ⟨χ,hχ,h⟩ := stationary_extension (B := base C) hr β.contDiff β.hasCompactSupport
    (by rw [β.tsupport_eq]; exact closedBall_subset_ball hb)
  refine ⟨χ,hχ,fun x hx => ?_⟩
  rw [h]
  apply β.one_of_mem_closedBall
  apply ball_subset_closedBall
  by_contra he
  exact hx (BoundaryChartLocalization.cutoff_eq_zero_off_smaller C _ (A.val.support_subset i) he)

lemma push_cutoff {e} (he : Chart Ω ν r e) {χ} (hχ : Stationary e.source χ) :
    ∃ a : Space (n+1) → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      tsupport a ⊆ e.target ∧ ∀ z ∈ e.source, a (e z) = χ z := by
  classical
  let a := e.target.indicator (χ ∘ e.symm)
  have ht : tsupport a ⊆ e '' tsupport χ := by
    apply closure_minimal _ (hχ.2.1.image_of_continuousOn
      (e.continuousOn.mono hχ.2.2.1)).isClosed
    intro y hy
    change e.target.indicator (χ ∘ e.symm) y ≠ 0 at hy
    by_cases h : y ∈ e.target
    · rw [indicator_of_mem h, Function.comp_apply] at hy
      exact ⟨e.symm y, subset_tsupport χ hy, e.right_inv h⟩
    · exact (hy (indicator_of_notMem h _)).elim
  have hs := ht.trans (show e '' tsupport χ ⊆ e.target from
    image_subset_iff.mpr fun _ hx => e.map_source (hχ.2.2.1 hx))
  refine ⟨a,?_,(hχ.2.1.image_of_continuousOn
    (e.continuousOn.mono hχ.2.2.1)).of_isClosed_subset (isClosed_tsupport _) ht,hs,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h : y ∈ e.target
    · apply (hχ.1.contDiffAt.comp y (he.2.1.contDiffAt
        (e.open_target.mem_nhds h))).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds h] with x hx
      exact indicator_of_mem hx _
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds
        (show y ∉ tsupport a from mt (@hs y) h)] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
  · intro z hz
    simp [a,e.map_source hz,e.left_inv hz]

lemma boundary_inverse (hc : IsCollar Ω ν r) {e} (he : Chart Ω ν r e)
    {y} (hy : y ∈ frontier (Ω : Set (Space (n+1)))) (ht : y ∈ e.target) :
    flatPoint (horizontal (e.symm y)) = e.symm y := by
  have h := e.map_target ht
  obtain ⟨_,_,B,_,hs,hb,hseg⟩ := he
  have h' := hseg _ h
  rw [e.right_inv ht] at h'
  rw [hs] at h
  have eq := hc.2.2.1 (x₁ := (e (flatPoint (horizontal (e.symm y))),e.symm y (Fin.last n)))
    (x₂ := (y,0)) ⟨hb _ h.1,h.2⟩ ⟨hy,neg_lt_zero.mpr hc.1,hc.1⟩
    (by rw [← h']; simp [Collar.segment])
  exact coordinates_ext (horizontal_flat _) ((last_flat _).trans (Prod.mk.inj eq).2.symm)

lemma inverse_ae (hc : IsCollar Ω ν r) {e} (he : Chart Ω ν r e)
    {a : Space (n+1) → ℝ} (hk : HasCompactSupport a) (hs : tsupport a ⊆ e.target)
    {P : Space n → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ y ∂surfaceMeasure (Ω : Set (Space (n+1))), a y ≠ 0 → P (horizontal (e.symm y)) := by
  let K := e.symm '' tsupport a
  have hK : IsCompact K := hk.image_of_continuousOn (e.symm.continuousOn.mono hs)
  have hsub : K ⊆ e.source := image_subset_iff.mpr fun _ hx => e.map_target (hs hx)
  have hl : LocallyLipschitzOn K e := by
    intro x hx
    have hd : ContDiffAt ℝ 1 e x :=
      (he.1.contDiffAt (e.open_source.mem_nhds (hsub hx))).of_le (by simp)
    obtain ⟨L,V,hV,hL⟩ := hd.exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hl
  let N := {x | ¬ P x}
  let I : Space n →ₗ[ℝ] Space (n+1) :=
    { toFun := flatPoint
      map_add' := by
        intro x y
        apply coordinates_ext
        · exact (horizontal_flat _).trans (congrArg₂ (· + ·) (horizontal_flat x) (horizontal_flat y)).symm
        · simp
      map_smul' := by
        intro c x
        apply coordinates_ext
        · exact (horizontal_flat _).trans (congrArg (c • ·) (horizontal_flat x)).symm
        · simp }
  have hz : (μHE[n] : Measure (Space (n+1))) (flatPoint '' N) = 0 := by
    have hw := normalized_lipschitz_image_le
      (I.toContinuousLinearMap.lipschitzWith.lipschitzOnWith (s := N)) n
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, show volume N = 0 from ae_iff.mp h,
      mul_zero] at hw
    exact le_antisymm hw bot_le
  have hw := normalized_lipschitz_image_le (hL.mono (inter_subset_left (t := flatPoint '' N))) n
  rw [measure_mono_null inter_subset_right hz, mul_zero] at hw
  apply ae_iff.mpr
  rw [surfaceMeasure,Measure.restrict_apply' isClosed_frontier.measurableSet]
  apply measure_mono_null _ (le_antisymm hw bot_le)
  rintro y ⟨hbad,hy⟩
  obtain ⟨ha,hp⟩ := not_imp.mp hbad
  have ht := subset_tsupport a (show y ∈ Function.support a from ha)
  exact ⟨e.symm y, ⟨mem_image_of_mem _ ht,
    ⟨_,hp,boundary_inverse hc he hy (hs ht)⟩⟩,e.right_inv (hs ht)⟩

def lineJet (f : Space (n+1) → ℂ) (j : Fin m) (x : Space n) :=
  iteratedDeriv j.val (fun t => f (pack (x,t))) 0

lemma flatOutput_smooth (hp : p ≠ ⊤)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    {f : Space (n+1) → ℂ} (hf : ContDiff ℝ ∞ f) {v : F}
    (hv : sobolevUnderlying v =ᵐ[volume.restrict (halfSpace n)] f) (j : Fin m) :
    ⇑(flatOutput T j v) =ᵐ[volume] lineJet f j := by
  have hd := jetClassicalDerivative hf hv (normalIndex n j)
  rw [← normalDerivative_underlying] at hd
  have hb := flatTrace_restriction n ℂ p hp T hT (normalDerivative j v) _
    (partialWord_contDiff hf _).continuous.continuousOn hd
  have hrep : ⇑(flatOutput T j v) =ᵐ[volume] (T (normalDerivative j v)) ∘ jetCoordinates n :=
    Lp.coeFn_compMeasurePreserving _ (jetCoordinates_volume n)
  filter_upwards [hrep, (jetCoordinates_volume n).quasiMeasurePreserving.ae hb] with x hx hx'
  exact hx.trans (hx'.trans (jetNormalLine hf j _ _))

lemma push_inward (hc : IsCollar Ω ν r) {e} (he : Chart Ω ν r e)
    {χ} (hχ : Stationary e.source χ)
    {a : Space (n+1) → ℝ} (hs : tsupport a ⊆ e.target)
    (ha : ∀ z ∈ e.source, a (e z) = χ z)
    {f : Space (n+1) → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin m)
    {y} (hy : y ∈ frontier (Ω : Set (Space (n+1)))) :
    inward ν (fun w => a w • f (e.symm w)) j y =
      a y • lineJet f j (horizontal (e.symm y)) := by
  let x := horizontal (e.symm y)
  have heq : (fun t : ℝ => a (y + t • ν y) • f (e.symm (y + t • ν y))) =ᶠ[𝓝 0]
      (fun t => a y • f (pack (x,t))) := by
    by_cases ht : y ∈ e.target
    · have h0 : flatPoint x = e.symm y := boundary_inverse hc he hy ht
      have hsrc : flatPoint x ∈ e.source := h0.symm ▸ e.map_target ht
      have hb : e (flatPoint x) = y := by rw [h0,e.right_inv ht]
      obtain ⟨_,_,B,_,hB,_,seg⟩ := he
      have hx : x ∈ B := by
        have h := hsrc
        rw [hB,mem_ofPred_eq,horizontal_flat] at h
        exact h.1
      obtain ⟨δ,hδ,stat⟩ := hχ.2.2.2
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hc.1) hc.1,
        Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht' htδ
      have hz : pack (x,t) ∈ e.source := by
        rw [hB,mem_ofPred_eq,pack_h,pack_t]
        exact ⟨hx,ht'⟩
      have hl : e (pack (x,t)) = y + t • ν y := by
        rw [seg _ hz,pack_h,pack_t,hb]
        rfl
      have hstat := stat (pack (x,t)) (by rw [pack_t,abs_lt]; exact htδ)
      rw [pack_h] at hstat
      rw [← hl,ha _ hz,e.left_inv hz,hstat,← ha _ hsrc,hb]
    · have h : y ∉ tsupport a := mt (@hs y) ht
      have ht' : Tendsto (fun t : ℝ => y + t • ν y) (𝓝 0) (𝓝 y) := by
        simpa using (show Continuous (fun t : ℝ => y + t • ν y) by fun_prop).tendsto 0
      filter_upwards [ht'.eventually ((isClosed_tsupport a).isOpen_compl.mem_nhds h)] with t h'
      simp [image_eq_zero_of_notMem_tsupport h,image_eq_zero_of_notMem_tsupport h']
  unfold inward
  rw [heq.iteratedDeriv_eq]
  have h : ContDiff ℝ ∞ (fun t => f (pack (x,t))) :=
    hf.comp (pack_smooth.comp (contDiff_const.prodMk contDiff_id))
  exact iteratedDeriv_fun_const_smul (h.of_le (by simp)).contDiffAt _

lemma push_limit (hc : IsCollar Ω ν r) {e} (he : Chart Ω ν r e)
    {a : Space (n+1) → ℝ} (hk : HasCompactSupport a) (hs : tsupport a ⊆ e.target)
    {g : ℕ → Surface} {f : ℕ → FlatLp n p} {b : Surface} {u : FlatLp n p}
    (hg : Tendsto g atTop (𝓝 b)) (hf : Tendsto f atTop (𝓝 u))
    (eq : ∀ k, ∀ᵐ y ∂surfaceMeasure (Ω : Set (Space (n+1))),
      g k y = a y • f k (horizontal (e.symm y))) :
    ∀ᵐ y ∂surfaceMeasure (Ω : Set (Space (n+1))),
      b y = a y • u (horizontal (e.symm y)) := by
  obtain ⟨σ,hσ,hf'⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  obtain ⟨τ,hτ,hg'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hg.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [inverse_ae hc he hk hs hf', hg', ae_all_iff.mpr eq] with y hx hy hz
  apply tendsto_nhds_unique hy
  change Tendsto (fun k => g (σ (τ k)) y) atTop _
  simp_rw [hz]
  by_cases h : a y = 0
  · simp [h]
  · exact tendsto_const_nhds.smul ((hx h).comp hτ.tendsto_atTop)

local notation "σΩ" => surfaceMeasure (Ω : Set (Space (n+1)))

lemma patch_pull (transport : Expected.collarTransport)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : p ≠ ⊤)
    (hΩ : IsBoundedSmoothOpen (n := n) Ω) (hc : IsCollar Ω ν r)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    (A : SmoothAtlas Ω) (i : Fin A.val.count)
    (M : Surface →L[ℂ] FlatLp n p) (hM : ∀ g, ⇑(M g) =ᵐ[volume] localPiece A i g) :
    ∃ D : W →L[ℂ] F, ∀ (j : Fin m) (u : W) (f : Space (n+1) → ℂ) (g : Surface),
      ContDiff ℝ ∞ f → sobolevUnderlying u =ᵐ[volume.restrict Ω] f →
      ⇑g =ᵐ[σΩ] inward ν f j → M g = flatOutput T j (D u) := by
  obtain ⟨e,he,hs,hb,_⟩ := atlas_chart hc A i
  obtain ⟨χ,hχ,hbase⟩ := weight_stationary hc.1 A i
  rw [← hs] at hχ
  obtain ⟨D,hD⟩ := (chart_transport transport hn hΩ hc he).1 χ
    hχ.1 hχ.2.1 hχ.2.2.1 ℂ m hm p hp
  refine ⟨D,fun j u f g hf hu hg => ?_⟩
  have hv := cutoff_congr (U := halfSpace n) (V := Ω) (e := e) he.2.1
    (fun z hz => (chart_side hc he z hz).mpr) hχ.2.2.1 hu
  have htr := stationary_trace hp T hT he hχ.1 hχ.2.2.1 hχ.2.2.2 hf (D u)
    (by filter_upwards [hD u,hv] with z h₁ h₂; exact h₁.trans h₂) j
  apply Lp.ext
  filter_upwards [hM g,htr,chart_ae he hχ.2.1 hχ.2.2.1 hg] with x hx ht hy
  refine hx.trans (Eq.trans ?_ ht.symm)
  have eq : χ (flatPoint x) • g (e (flatPoint x)) =
      χ (flatPoint x) • inward ν f j (e (flatPoint x)) := by
    by_cases h : χ (flatPoint x) = 0
    · simp [h]
    · rw [hy h]
  refine Eq.trans ?_ eq
  unfold localPiece BoundaryFractional.localizedPullback
  split
  · rename_i h
    rw [hbase,hb x h]
    rfl
  · rename_i h
    have hz : χ (flatPoint x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have h' := hχ.2.2.1 hmem
      rw [hs,slab,mem_ofPred_eq,horizontal_flat] at h'
      exact h h'.1
    rw [hz,zero_smul]

def ClassicalJet (ν : Space (n+1) → Space (n+1)) (j : Fin m) (J : W →L[ℂ] Surface) :=
  ∀ (u : W) (f : Space (n+1) → ℂ), ContDiff ℝ ∞ f →
    sobolevUnderlying u =ᵐ[volume.restrict Ω] f → ⇑(J u) =ᵐ[σΩ] inward ν f j

theorem push_formula (hc : IsCollar Ω ν r) (hm : 1 ≤ m) (hp : p ≠ ⊤)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    {e} (he : Chart Ω ν r e) {χ} (hχ : Stationary e.source χ)
    {a : Space (n+1) → ℝ} (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (hs : tsupport a ⊆ e.target) (haχ : ∀ z ∈ e.source, a (e z) = χ z)
    (E : F →L[ℂ] W) (hE : ∀ v, ∀ᵐ y ∂volume.restrict Ω,
      sobolevUnderlying (E v) y = a y • sobolevUnderlying v (e.symm y))
    (j : Fin m) (J : W →L[ℂ] Surface) (hJ : ClassicalJet ν j J) (v : F) :
    ∀ᵐ y ∂σΩ, J (E v) y = a y • flatOutput T j v (horizontal (e.symm y)) := by
  obtain ⟨φ,w,hw,lim⟩ := JetEstimate.test_density hm hp v
  refine push_limit hc he hk hs (((J.comp E).continuous.tendsto v).comp lim)
    (((flatOutput T j).continuous.tendsto v).comp lim) (fun k => ?_)
  have hw' : sobolevUnderlying (w k) =ᵐ[volume.restrict (halfSpace n)] ⇑(φ k) := by
    simpa [zeroSobolevIndex,multiPartial,partialWord,sobolevUnderlying] using
      hw k (zeroSobolevIndex (n+1) m)
  have hside (y) (hy : y ∈ e.target) (hyΩ : y ∈ Ω) : e.symm y ∈ halfSpace n :=
    (chart_side hc he _ (e.map_target hy)).mp (by rwa [e.right_inv hy])
  have hcon := cutoff_congr (U := Ω) (V := halfSpace n) (e := e.symm) he.1 hside hs hw'
  have hg := hJ (E (w k)) _ (cutoff_smooth (e := e.symm) he.2.1 ha hs (φ k).contDiff)
    (by filter_upwards [hE (w k),hcon] with z h₁ h₂; exact h₁.trans h₂)
  have hline := flatOutput_smooth hp T hT (φ k).contDiff hw' j
  filter_upwards [hg,inverse_ae hc he hk hs hline,ae_restrict_mem isClosed_frontier.measurableSet]
    with y hy hl hyb
  refine hy.trans ((push_inward hc he hχ hs haχ (φ k).contDiff j hyb).trans ?_)
  change _ = a y • flatOutput T j (w k) (horizontal (e.symm y))
  by_cases h : a y = 0
  · simp [h]
  · rw [hl h]

theorem patch_push (transport : Expected.collarTransport)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : p ≠ ⊤)
    (hΩ : IsBoundedSmoothOpen (n := n) Ω) (hc : IsCollar Ω ν r)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    (A : SmoothAtlas Ω) (i : Fin A.val.count)
    (M : Surface →L[ℂ] FlatLp n p) (hM : ∀ g, ⇑(M g) =ᵐ[volume] localPiece A i g) :
    ∃ E : F →L[ℂ] W, ∀ (j : Fin m) (J : W →L[ℂ] Surface), ClassicalJet ν j J →
      ∀ (g : Surface) (v : F), flatOutput T j v = M g →
        ∀ᵐ y ∂σΩ, J (E v) y = A.val.cutoff i ((geometryCoordinates n).symm y) • g y := by
  obtain ⟨e,he,hsrc,hb,ht⟩ := atlas_chart hc A i
  obtain ⟨χ,hχ,hbase⟩ := outer_stationary hc.1 A i
  rw [← hsrc] at hχ
  obtain ⟨a,ha,hk,hs,haχ⟩ := push_cutoff he hχ
  obtain ⟨E,hE⟩ := (chart_transport transport hn hΩ hc he).2 a ha hk hs ℂ m hm p hp
  refine ⟨E,fun j J hJ g v hv => ?_⟩
  have h := push_formula hc hm hp T hT he hχ ha hk hs haχ E hE j J hJ v
  rw [hv] at h
  filter_upwards [h,inverse_ae hc he hk hs (hM g),ae_restrict_mem isClosed_frontier.measurableSet]
    with y hy hm' hyb
  refine hy.trans ?_
  by_cases hyt : y ∈ e.target
  · let x := horizontal (e.symm y)
    have hx : x ∈ base (A.val.chart i) := by
      have h' := e.map_target hyt
      rw [hsrc] at h'
      exact h'.1
    have hflat : flatPoint x = e.symm y := boundary_inverse hc he hyb hyt
    have hyx : parametrization (A.val.chart i) x = y := by
      rw [← hb x hx,hflat,e.right_inv hyt]
    have hgraph : BoundaryFractional.graphMap (A.val.chart i) x =
        (geometryCoordinates n).symm y := by
      rw [← hyx]
      exact ((geometryCoordinates n).symm_apply_apply _).symm
    have heq : localPiece A i g x = A.val.cutoff i ((geometryCoordinates n).symm y) • g y := by
      unfold localPiece BoundaryFractional.localizedPullback
      unfold base at hx
      simp only [ite_eq_left hx,hgraph,(geometryCoordinates n).apply_symm_apply]
    have h1 (hw : A.val.cutoff i ((geometryCoordinates n).symm y) ≠ 0) : a y = 1 := by
      have h0 : weight A i x ≠ 0 := by
        unfold weight
        rwa [Function.comp_apply,hgraph]
      exact (congrArg a (e.right_inv hyt)).symm.trans
        ((haχ _ (e.map_target hyt)).trans (hflat ▸ hbase x h0))
    by_cases haz : a y = 0
    · have hw : A.val.cutoff i ((geometryCoordinates n).symm y) = 0 := by
        by_contra hne
        exact zero_ne_one (haz.symm.trans (h1 hne))
      simp [hw,haz]
    · rw [(hm' haz).trans heq]
      by_cases hw : A.val.cutoff i ((geometryCoordinates n).symm y) = 0
      · simp [hw]
      · rw [h1 hw,one_smul]
  · have haz := image_eq_zero_of_notMem_tsupport (mt (@hs y) hyt)
    have hw : A.val.cutoff i ((geometryCoordinates n).symm y) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm'
      apply hyt
      exact (ht y hyb).mpr (chartImage_mono _ _ _ (A.val.smaller i).2.1.le
        (A.val.smaller i).2.2.2.le (A.val.support_subset i hm'))
    simp [haz,hw]

omit [Fact (1 ≤ p)] in
lemma partition_sum (A : SmoothAtlas Ω) (g : Surface)
    (v : Fin A.val.count → Surface)
    (h : ∀ i, ∀ᵐ y ∂σΩ, v i y = A.val.cutoff i ((geometryCoordinates n).symm y) • g y) :
    ∑ i, v i = g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ v, ae_all_iff.mpr h,
    ae_restrict_mem isClosed_frontier.measurableSet] with y hy hv hyb
  have hmem : (geometryCoordinates n).symm y ∈ frontier
      (geometryCoordinates n ⁻¹' (Ω : Set (Space (n+1)))) := by
    have he : geometryCoordinates n ⁻¹' frontier (Ω : Set (Space (n+1))) =
        frontier (geometryCoordinates n ⁻¹' (Ω : Set (Space (n+1)))) :=
      (geometryCoordinates n).toHomeomorph.preimage_frontier _
    rw [← he,mem_preimage,(geometryCoordinates n).apply_symm_apply]
    exact hyb
  rw [hy,Finset.sum_apply]
  simp_rw [hv]
  rw [← Finset.sum_smul,A.val.sum_eq_one _ hmem,one_smul]

end SmoothJets
open SmoothJets Expected Boundary

set_option maxHeartbeats 1500000 in
theorem smoothJets_conditional (transport : Expected.collarTransport) : Expected.smoothJets := by
  intro n m hn hm Ω hΩ ν r hc R A p inst hp
  obtain ⟨T,hT⟩ := flatTrace_exists n ℂ p hp
  obtain ⟨M,hM⟩ := localPiece_maps hn hΩ hp A
  choose D hD using fun i => patch_pull transport hn hm hp hΩ hc T hT A i (M i) (hM i)
  choose E hE using fun i => patch_push transport hn hm hp hΩ hc T hT A i (M i) (hM i)
  let s := {u : Sobolev ℂ Ω m p | ∃ f : Space (n+1) → ℂ, ContDiff ℝ ∞ f ∧
    sobolevUnderlying u =ᵐ[volume.restrict Ω] f}
  have hd : Dense s := by
    have hl : P102.Fractional.IsBoundedLipschitzOpen (n := n) Ω := by
      refine ⟨hΩ.1,hΩ.2.1,fun x hx => ?_⟩
      obtain ⟨C,hc',_⟩ := hΩ.2.2 x hx
      exact ⟨C,hc'⟩
    intro u
    obtain ⟨φ,w,hw,lim⟩ := ambientDensity ℂ Ω hl m hm p hp u
    exact mem_closure_iff_seq_limit.mpr ⟨w,fun k => ⟨φ k,(φ k).contDiff,hw k⟩,lim⟩
  refine of_local_identities transport hΩ hc hn hm hp R A T hT M hM D E hd ?_ ?_
  · rintro u ⟨f,hf,hu⟩
    let g : SmoothJets.Data Ω m p := fun j => (inward_mem hΩ hc hf j p).toLp _
    have hg (j : Fin m) : ⇑(g j) =ᵐ[surfaceMeasure (Ω : Set (Space (n+1)))] inward ν f j :=
      (inward_mem hΩ hc hf j p).coeFn_toLp
    exact ⟨g, realizes_smooth transport hn hm hp hΩ hc hf hu hg,
      fun i j => hD i j u f _ hf hu (hg j)⟩
  · intro J _hJ unique g v hv
    funext j
    have hj : ClassicalJet ν j (J j) := by
      intro u f hf hu
      have he := inward_mem hΩ hc hf j p
      rw [unique j u (he.toLp _) (fun i => hD i j u f _ hf hu he.coeFn_toLp)]
      exact he.coeFn_toLp
    rw [map_sum]
    exact partition_sum A (g j) (fun i => J j (E i (v i)))
      (fun i => hE i j (J j) hj (g j) (v i) (hv i j))

end JointAnalysis.AN11

theorem _root_.«JointAnalysis».«AN11».«smoothAtlasExists» : _root_.«JointAnalysis».«AN11».«Expected».«smoothAtlasExists» :=
  @_root_.«JointAnalysis».«AN11».«smoothAtlasExists_conditional»
theorem _root_.«JointAnalysis».«AN11».«smoothJets» : _root_.«JointAnalysis».«AN11».«Expected».«smoothJets» :=
  @_root_.«JointAnalysis».«AN11».«smoothJets_conditional» (@_root_.«JointAnalysis».«AN11».«collarTransport»)
