import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatTrace
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesovGagliardo
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BoundarySpaces
import MathGenome.Internal.FourierSobolev.P102.Trace.ExactTrace

noncomputable section
open MeasureTheory P102.U4 P102.Trace
open scoped ENNReal
open Specs.FourierAN06.Scales (InhomogeneousResolution)
open P102.Fractional (geometryCoordinates)
namespace JointAnalysis.AN11.FirstTrace
open JointAnalysis.AN11.Boundary (AdmissibleAtlas surfaceBesovNorm flatBesovNorm localPiece)

theorem ordinary : OrdinaryAssertions := by
  obtain ⟨a,b,c,d,e,-⟩ := Ordinary.ordinary_trace
  exact ⟨a,b,c,d,e,flatTrace_exists,flatTrace_restriction,flatTrace_kernel,flatTrace_endpoint⟩

private theorem transfer {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (T : X → Y) (N M : Y → ℝ≥0∞)
    (P : Y → Prop) (F : Subtype P → ℝ)
    (finite : ∀ g, M g < ⊤ → P g)
    (formula : ∀ g, ENNReal.ofReal (F g) = M g.val)
    {A B : ℝ≥0∞} (ha : A < ⊤) (hb : B < ⊤)
    (cmp : ∀ g, N g ≤ A * M g ∧ M g ≤ B * N g)
    {C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (bound : ∀ u, ∃ h : P (T u), F ⟨T u,h⟩ ≤ C * ‖u‖)
    (L : Subtype P → X)
    (add : ∀ g h k, k.val = g.val + h.val → L k = L g + L h)
    (smul : ∀ (c : ℂ) g h, h.val = c • g.val → L h = c • L g)
    (lift : ∀ g, ‖L g‖ ≤ D * F g)
    (inv : ∀ g, T (L g) = g.val) : SplitRange T N := by
  let j : {g // N g < ⊤} → Subtype P := fun g =>
    ⟨g.val, finite _ ((cmp g.val).2.trans_lt (ENNReal.mul_lt_top hb g.property))⟩
  refine ⟨⟨A * ENNReal.ofReal C, ENNReal.mul_lt_top ha ENNReal.ofReal_lt_top, ?_⟩,
    ENNReal.ofReal D * B, fun g => L (j g), ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb,
    fun g h k => add (j g) (j h) (j k), fun c g h => smul c (j g) (j h), ?_,
    fun g => inv (j g)⟩
  · intro u
    obtain ⟨h,hu⟩ := bound u
    have he := ENNReal.ofReal_le_ofReal hu
    rw [formula, ENNReal.ofReal_mul hc, ofReal_norm] at he
    rw [mul_assoc]
    exact (cmp _).1.trans (mul_le_mul_right he _)
  · intro g
    have he := ENNReal.ofReal_le_ofReal (lift (j g))
    rw [ofReal_norm, ENNReal.ofReal_mul hd, formula] at he
    rw [mul_assoc]
    exact he.trans (mul_le_mul_right (cmp g.val).2 _)

open ExpandedFA.PartIV.FractionalSobolev
open ExpandedFA.PartIV.SharpTraceBound (boundaryPullback)

set_option maxHeartbeats 800000 in
theorem flat : FlatRange := by
  intro m hm p _ hp1 hp r T hT
  have : Fact (p ≠ ⊤) := ⟨hp⟩
  let s := 1 - 1 / p.toReal
  obtain ⟨hs,hs1⟩ := Exact.trace_order_range hp1 hp
  obtain ⟨A,B,-,ha,-,hb,hcmp⟩ :=
    (BesovGagliardo.equivalence hm r s p (lt_top_iff_ne_top.mpr hp) hs hs1).1
  obtain ⟨C,hC,h⟩ := exact_flat_trace m hm p hp1 hp
  obtain ⟨hu,L,hL,hi⟩ := (h ℂ).2 T hT
  let M := fun g : Lp ℂ p (volume : Measure (Fin m → ℝ)) =>
    ‖g‖ₑ + differenceEnergy s p g ^ (1 / p.toReal)
  refine transfer _ _ M (fun g => differenceEnergy s p g < ⊤) (fractionalNorm s p)
    ?_ ?_ ha hb ?_ hC hC hu L ?_ ?_ hL hi
  · intro g hg
    have ht : differenceEnergy s p g ^ (1 / p.toReal) < ⊤ :=
      lt_of_le_of_lt le_add_self hg
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp
    exact lt_top_iff_ne_top.mpr (mt (ENNReal.rpow_eq_top_iff_of_pos
      (one_div_pos.mpr hp0)).mpr ht.ne)
  · intro g
    unfold fractionalNorm M
    rw [ENNReal.toReal_rpow, ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg,
      ofReal_norm, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg
        (one_div_nonneg.mpr ENNReal.toReal_nonneg) g.property.ne)]
  · intro g
    let v := Lp.compMeasurePreserving WithLp.ofLp (PiLp.volume_preserving_ofLp (Fin m)) g
    have hv : (v : Space m → ℂ) =ᵐ[P102.Fractional.domainMeasure Set.univ]
        fun x => g x.ofLp := by
      rw [P102.Fractional.domainMeasure, Measure.restrict_univ]
      exact Lp.coeFn_compMeasurePreserving g (PiLp.volume_preserving_ofLp (Fin m))
    have he : ‖v‖ₑ + P102.Fractional.seminorm Set.univ s p v = M g := by
      have hn : ‖v‖ = ‖g‖ := (Lp.compMeasurePreservingₗᵢ ℂ WithLp.ofLp
        (PiLp.volume_preserving_ofLp (Fin m))).norm_map g
      unfold M P102.Fractional.seminorm
      rw [← ofReal_norm, hn, ofReal_norm, P102.Fractional.energy_congr hv,
        ← BesovGagliardo.coordinateEnergy s p hs hs1 (lt_top_iff_ne_top.mpr hp)]
    have hc := hcmp v
    rw [he] at hc
    exact hc
  · intro g h k e
    exact (congrArg L (show k = g + h from Subtype.ext e)).trans (L.map_add g h)
  · intro c g h e
    exact (congrArg L (show h = c • g from Subtype.ext e)).trans (L.map_smul c g)

open MeasuredFractional
open BoundaryFractional (chartNorm localizedPullback)

private theorem localComparison {m : ℕ} (hm : 1 ≤ m)
    (Ω : TopologicalSpace.Opens (Space (m+1)))
    (hΩ : P102.Fractional.IsBoundedLipschitzOpen (Ω : Set (Space (m+1))))
    {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (r : InhomogeneousResolution m) (A : AdmissibleAtlas (Ω : Set (Space (m+1))) s) :
    ∃ a b : ℝ≥0∞, a < ⊤ ∧ b < ⊤ ∧ ∀ g : Ordinary.BoundaryLp ℂ Ω p,
      surfaceBesovNorm r A g ≤ a * metricNorm m (Ordinary.boundaryMeasure Ω) s p g ∧
      metricNorm m (Ordinary.boundaryMeasure Ω) s p g ≤ b * surfaceBesovNorm r A g := by
  classical
  let e := geometryCoordinates m
  obtain ⟨a,b,-,ha,-,hb,hcmp⟩ :=
    (BesovGagliardo.equivalence hm r s p (lt_top_iff_ne_top.mpr hp) hs hs1).1
  obtain ⟨c,d,-,-,hcd⟩ := Exact.physical_norm_comparison (Ω := Ω) (𝕜 := ℂ)
    hm e hΩ A.val hs hs1 hp
  refine ⟨a*c,d*b,ENNReal.mul_lt_top ha (by simp),ENNReal.mul_lt_top (by simp) hb,?_⟩
  intro g
  let f := (Exact.boundaryPullback e p g : P102.U4.GraphPieces.Ambient m → ℂ)
  have eq := (BoundaryFractional.chart_representative_independence A.val
    (Exact.boundaryPullback_ae e g)).1
  have piece (i : Fin A.val.count) :
      let v := localizedPullback A.val i f
      let W := eLpNorm v p volume + P102.Fractional.seminorm Set.univ s p v
      let N := if h : MemLp (localPiece A i g) p volume then
          flatBesovNorm r s (h.toLp (localPiece A i g)) else ⊤
      N ≤ a * W ∧ W ≤ b * N := by
    have hi : localizedPullback A.val i f =ᵐ[volume] localPiece A i g := eq i
    have hv := (Exact.chart_input_memLp (Ω := Ω) hm e hΩ A.val hs hs1 hp i g).ae_eq hi
    dsimp only
    rw [dite_eq_left hv]
    have he := hv.coeFn_toLp.trans hi.symm
    have hc := hcmp (hv.toLp (localPiece A i g))
    have he' : (hv.toLp (localPiece A i g) : Space m → ℂ) =ᵐ[P102.Fractional.domainMeasure Set.univ]
        localizedPullback A.val i f := by
      simpa only [P102.Fractional.domainMeasure, Measure.restrict_univ] using he
    rw [Lp.enorm_def, eLpNorm_congr_ae he, P102.Fractional.seminorm_congr he'] at hc
    exact hc
  constructor
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_right (hcd g).1 a)
    unfold chartNorm surfaceBesovNorm
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (piece i).1
  · rw [mul_assoc]
    refine (hcd g).2.trans (mul_le_mul_right ?_ _)
    unfold chartNorm surfaceBesovNorm
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (piece i).2

theorem surface : SurfaceRange := by
  intro m hm Ω hΩ p _ hp1 hp s
  obtain ⟨hs,hs1⟩ := Exact.trace_order_range hp1 hp
  let e := geometryCoordinates m
  constructor
  · obtain ⟨A⟩ := BoundaryFractional.atlas_exists m _ hΩ
    exact ⟨⟨A,hs,fun h => (hs1.not_ge h).elim⟩⟩
  intro r A T hT
  obtain ⟨a,b,ha,hb,hcmp⟩ := localComparison hm Ω hΩ hs hs1 (p := p) hp r A
  obtain ⟨C,hC,hu⟩ := Exact.exact_trace.2.1 m hm e Ω hΩ ℂ p hp1 hp
  obtain ⟨D,L,hD,hadd,hsmul,hL,hi⟩ := Exact.exact_trace.2.2.1 m hm e Ω hΩ ℂ p hp1 hp
  exact transfer T _ (fun g => metricNorm m (Ordinary.boundaryMeasure Ω) s p g)
    (fun g => metricSeminorm m (Ordinary.boundaryMeasure Ω) s p g < ⊤)
    Exact.dataNorm (fun _ h => lt_of_le_of_lt le_add_self h) Exact.dataNorm_formula
    ha hb hcmp hC hD (hu T hT) L hadd hsmul hL (hi T hT)

end JointAnalysis.AN11.FirstTrace
