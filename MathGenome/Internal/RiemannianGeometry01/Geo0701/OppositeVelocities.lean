import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OppositeVelocities
import MathGenome.Internal.RiemannianGeometry01.Geo0701.BranchLength
import MathGenome.Internal.RiemannianGeometry01.Geo0701.InjectivityRadius
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Geo0701.OppositeVelocities

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.ExponentialData P202.ExponentialJacobiData P202.Geometry
open Filter Set
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem injective_on_ball (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (r : ℝ) (hr : InjectivityRadius.DiffeoBall g F p r) :
    Set.InjOn (fiberExponential F p) {v | tangentNorm g p v < r} := by
  obtain ⟨E, c, _, _, _, _, _, htarget, hinv⟩ := hr
  intro v hv w hw h
  let x : ModelSpace n .euclidean := ⟨E v, mem_univ _⟩
  let y : ModelSpace n .euclidean := ⟨E w, mem_univ _⟩
  have hx : tangentNorm g p (E.symm x.val) < r := by simpa [x] using hv
  have hy : tangentNorm g p (E.symm y.val) < r := by simpa [y] using hw
  have hex : fiberExponential F p v = c.symm x := by simpa [x] using (hinv x hx).2
  have hey : fiberExponential F p w = c.symm y := by simpa [y] using (hinv y hy).2
  have hxt : x ∈ c.target := by rw [htarget]; exact hx
  have hyt : y ∈ c.target := by rw [htarget]; exact hy
  have hcoords : x = y := c.symm.injOn hxt hyt (hex.symm.trans (h.trans hey))
  exact E.injective (congrArg Subtype.val hcoords)

private theorem branch_at_endpoint
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)) (hC : IsLeviCivita g C) (hF : IsMaximalFamily S C F)
    (p : M) (w : TangentSpace S p) (hw₀ : w ≠ 0)
    (hw : (⟨p, w⟩ : Phase S) ∈ exponentialDomain F)
    (hbij : Function.Bijective (fiberDifferential S F p w))
    {q : M} (hq : fiberExponential F p w = q) :
    let T := cast (congrArg (TangentSpace S) hq)
      ((tangentNorm g p w)⁻¹ • fiberDifferential S F p w w)
    ∃ b : M → TangentSpace S p,
      b q = w ∧ (∀ᶠ y in 𝓝 q, fiberExponential F p (b y) = y) ∧
      ContinuousAt (fun y => selectedCoordinates S p (b y)) q ∧
      let L := fun y => tangentNorm g p (b y)
      SmoothManifolds.ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val L q ∧
      tangentNorm g q T = 1 ∧
      ∀ Z, scalarDerivative S L q Z = pairing g q T Z := by
  subst q
  obtain ⟨U, b, hU, hqU, hb, hlocal, _, hL, _, hT, hder⟩ :=
    BranchLength.branch_length S g C F hC hF p w hw₀ hw hbij
  refine ⟨b, hb, ?_, (hlocal _ hqU).2.2.1, hL _ hqU, hT, hder⟩
  filter_upwards [hU.mem_nhds hqU] with y hy
  exact (hlocal y hy).2.1

private theorem eventually_lt_of_negative_derivative {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  have hs := hf.hasDerivWithinAt.limsup_slope_le' (s := Ioi 0) (show (0 : ℝ) ∉ Ioi 0 by simp) hd
  filter_upwards [hs, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht hpos
  rw [slope_def_field, sub_zero] at ht
  rcases div_neg_iff.mp ht with h | h
  · exact (hpos.not_gt h.2).elim
  · exact sub_neg.mp h.1

private theorem pairing_neg_sum_lt_zero (g : RiemannianMetric S) (q : M)
    (U V : TangentSpace S q) (hU : tangentNorm g q U = 1)
    (hV : tangentNorm g q V = 1) (hne : U + V ≠ 0) :
    pairing g q U (-(U + V)) < 0 ∧ pairing g q V (-(U + V)) < 0 := by
  have hpos : 0 < pairing g q (U + V) (U + V) := g.positive q _ hne
  have hsym : pairing g q V U = pairing g q U V := g.symmetric q V U
  have hUU := SmoothMetrics.tangentNorm_sq g q U
  have hVV := SmoothMetrics.tangentNorm_sq g q V
  rw [hU, one_pow] at hUU
  rw [hV, one_pow] at hVV
  have hneg (X : TangentSpace S q) :
      pairing g q X (-(U + V)) = -pairing g q X (U + V) :=
    map_neg (pairing g q X) (U + V)
  rw [hneg U, hneg V]
  simp only [map_add, LinearMap.add_apply] at hpos ⊢
  constructor <;> linarith

theorem opposite_velocities : Specs.Geo0701.OppositeVelocities.oppositeVelocitiesType.{u} := by
  intro n M inst S g C F hC hF p q r hr hball w₁ w₂ hne hnorm₁ hnorm₂ hw₁ hw₂ hbij₁ hbij₂ h₁ h₂
  dsimp only
  let T₁ := cast (congrArg (TangentSpace S) h₁)
    ((tangentNorm g p w₁)⁻¹ • fiberDifferential S F p w₁ w₁)
  let T₂ := cast (congrArg (TangentSpace S) h₂)
    ((tangentNorm g p w₂)⁻¹ • fiberDifferential S F p w₂ w₂)
  change T₁ + T₂ = 0
  by_contra hsum
  have hnz (w : TangentSpace S p) (h : tangentNorm g p w = r) : w ≠ 0 :=
    (SmoothMetrics.tangentNorm_eq_zero_iff g p w).not.mp (h.trans_ne hr.ne')
  obtain ⟨b₁, hb₁, hinv₁, hcont₁, hsm₁, hunit₁, hder₁⟩ :=
    branch_at_endpoint g C F hC hF p w₁ (hnz w₁ hnorm₁) hw₁ hbij₁ h₁
  obtain ⟨b₂, hb₂, hinv₂, hcont₂, hsm₂, hunit₂, hder₂⟩ :=
    branch_at_endpoint g C F hC hF p w₂ (hnz w₂ hnorm₂) hw₂ hbij₂ h₂
  -- Use the first regular exponential branch to realize the descent direction.
  let Z := -(T₁ + T₂)
  obtain ⟨hneg₁, hneg₂⟩ := pairing_neg_sum_lt_zero g q T₁ T₂ hunit₁ hunit₂ hsum
  obtain ⟨z, hz⟩ := hbij₁.surjective ((castTangent S h₁).symm Z)
  let c : ℝ → M := fun t => fiberExponential F p (w₁ + t • z)
  have he : fiberExponential F p w₁ = c 0 := by simp only [c, zero_smul, add_zero]
  have hc₀ : c 0 = q := he.symm.trans h₁
  have hc := ExponentialJacobi.fiber_ray_velocity C F hF p w₁ z hw₁
  change P202.CurveConnectionData.HasVelocityWithinAt S c univ 0
    (castTangent S he (fiberDifferential S F p w₁ z)) at hc
  have hcont : ContinuousAt c 0 := (continuousWithinAt_univ c 0).mp hc.1
  have htend : Tendsto c (𝓝 (0 : ℝ)) (𝓝 q) := hc₀ ▸ hcont.tendsto
  have hZ : castTangent S h₁ (fiberDifferential S F p w₁ z) = Z := by
    rw [hz, LinearEquiv.apply_symm_apply]
  have ray_derivative (L : M → ℝ)
      (hL : SmoothManifolds.ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val L q) :
      HasDerivAt (L ∘ c) (scalarDerivative S L q Z) 0 := by
    have hsm := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hc₀.symm ▸ hL)
    have hd := hasDerivWithinAt_univ.mp (CurveCovariantDerivative.scalar_chain hc L hsm)
    rw [CutPolarDomain.scalarDerivative_cast] at hd
    rwa [← hZ, CutPolarDomain.scalarDerivative_cast]
  have hdec₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), tangentNorm g p (b₁ (c t)) < r := by
    have hd := ray_derivative (fun y => tangentNorm g p (b₁ y)) hsm₁
    rw [hder₁ Z] at hd
    simpa only [Function.comp_def, hc₀, hb₁, hnorm₁] using
      eventually_lt_of_negative_derivative hd hneg₁
  have hdec₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), tangentNorm g p (b₂ (c t)) < r := by
    have hd := ray_derivative (fun y => tangentNorm g p (b₂ y)) hsm₂
    rw [hder₂ Z] at hd
    simpa only [Function.comp_def, hc₀, hb₂, hnorm₂] using
      eventually_lt_of_negative_derivative hd hneg₂
  let E := selectedCoordinates S p
  have hstay₁ := hcont₁.comp_of_eq hcont hc₀
  have hstay₂ := hcont₂.comp_of_eq hcont hc₀
  have hdistinct : ∀ᶠ t in 𝓝 (0 : ℝ), E (b₁ (c t)) ≠ E (b₂ (c t)) := by
    apply (ContinuousAt.ne_iff_eventually_ne hstay₁ hstay₂).mp
    simpa only [Function.comp_def, hc₀, hb₁, hb₂] using E.injective.ne hne
  -- Continuity keeps the branches distinct while their lengths drop below r.
  have hcollision : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hdec₁, hdec₂, (htend.eventually hinv₁).filter_mono nhdsWithin_le_nhds,
      (htend.eventually hinv₂).filter_mono nhdsWithin_le_nhds,
      hdistinct.filter_mono nhdsWithin_le_nhds] with t ha hb hea heb hne'
    exact hne' (congrArg E (injective_on_ball g F p r hball ha hb (hea.trans heb.symm)))
  exact hcollision.exists.choose_spec

end Geo0701.OppositeVelocities
