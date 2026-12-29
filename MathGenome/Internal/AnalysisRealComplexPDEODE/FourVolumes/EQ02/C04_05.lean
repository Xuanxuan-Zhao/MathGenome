import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_05
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open D13Unified Matrix Set
open scoped Matrix.Norms.Operator
namespace FourVolumes.EQ02.C04_05

variable {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : TimeInterval}
  {A : ℝ → Matrix (Fin n) (Fin n) 𝕂} {b x z : ℝ → Fin n → 𝕂} {s t : ℝ}

private lemma adjContinuous (hA : ContinuousOn A I.carrier) :
    ContinuousOn (fun r => -(A r)ᴴ) I.carrier := hA.star.neg

private lemma pairDeriv {v w : Fin n → 𝕂}
    (hz : HasDerivWithinAt z v I.carrier t) (hx : HasDerivWithinAt x w I.carrier t) :
    HasDerivWithinAt (fun r => star (z r) ⬝ᵥ x r)
      (star v ⬝ᵥ x t + star (z t) ⬝ᵥ w) I.carrier t := by
  simp only [dotProduct, Pi.star_apply, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ =>
    (hasDerivWithinAt_pi.mp hz i).star.mul (hasDerivWithinAt_pi.mp hx i)

theorem sourceDerivative : Specs.FourVolumes.EQ02.C04_05.sourceDerivative := by
  intro 𝕂 _ n I A b x z hx hz t ht
  have h := pairDeriv (I := I) (hz.2 t ht) (hx.2 t ht)
  simpa only [Pi.zero_apply, add_zero, neg_mulVec, star_neg, star_mulVec,
    conjTranspose_conjTranspose, neg_dotProduct, dotProduct_add, dotProduct_mulVec,
    neg_add_cancel_left] using h

private lemma pairIntegral (hb : ContinuousOn b I.carrier) (hx : LinearSolution I A b x)
    (hz : HomogeneousSolution I (fun r => -(A r)ᴴ) z)
    (hs : s ∈ I.carrier) (ht : t ∈ I.carrier) :
    (∫ r in s..t, star (z r) ⬝ᵥ b r) = star (z t) ⬝ᵥ x t - star (z s) ⬝ᵥ x s := by
  have sub := I.ordConnected.uIcc_subset hs ht
  have hd := sourceDerivative I A b x z hx hz
  have hc : ContinuousOn (fun r => star (z r) ⬝ᵥ b r) I.carrier := by
    unfold dotProduct
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hz.1.continuousOn.star).mul
        ((continuous_apply i).comp_continuousOn hb)
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (f := fun r => star (z r) ⬝ᵥ x r)
    (fun r hr => (hd r (sub hr)).continuousWithinAt.mono sub) ?_
    ((hc.mono sub).intervalIntegrable)
  intro r hr
  exact ((hd r (sub (mem_Icc_of_Ioo hr))).hasDerivAt
    (Filter.mem_of_superset (Icc_mem_nhds hr.1 hr.2) sub)).hasDerivWithinAt

theorem observation : Specs.FourVolumes.EQ02.C04_05.observation := by
  intro 𝕂 _ n I A b h t ht ℓ
  obtain ⟨w, hw, _⟩ := C04_01.initialValue I (fun r => -(A r)ᴴ) 0 t ℓ
    ⟨h.1, adjContinuous (I := I) h.2.1, continuousOn_const⟩ ht
  refine ⟨⟨w, hw⟩, ?_⟩
  intro z hz s ξ x hx
  rw [pairIntegral h.2.2 hx.1 hz.1 hx.2.1 ht, hz.2.2, hx.2.2, add_sub_cancel]

private lemma conserved (hz : HomogeneousSolution I (fun r => -(A r)ᴴ) z)
    (hx : HomogeneousSolution I A x) (hs : s ∈ I.carrier) (ht : t ∈ I.carrier) :
    star (z t) ⬝ᵥ x t = star (z s) ⬝ᵥ x s := by
  apply sub_eq_zero.mp
  rw [← pairIntegral continuousOn_const hx hz hs ht]
  simp

theorem conservation : Specs.FourVolumes.EQ02.C04_05.conservation := by
  intro 𝕂 _ n I A hI hA z
  constructor
  · exact fun hz _ hx _ hs _ ht => conserved hz hx hs ht
  intro h
  obtain ⟨s, hs⟩ := I.nonempty
  obtain ⟨w, hw, _⟩ := C04_01.initialValue I (fun r => -(A r)ᴴ) 0 s (z s)
    ⟨hI, adjContinuous (I := I) hA, continuousOn_const⟩ hs
  have he : EqOn z w I.carrier := by
    intro t ht
    funext i
    obtain ⟨x, hx, _⟩ := C04_01.initialValue I A 0 t (Pi.single i 1)
      ⟨hI, hA, continuousOn_const⟩ ht
    have eq := conserved hw.1 hx.1 hs ht
    rw [hw.2.2, ← h x hx.1 s hs t ht, hx.2.2] at eq
    apply star_injective
    simpa only [dotProduct_single, mul_one, Pi.star_apply] using eq.symm
  refine ⟨hw.1.1.congr he, fun t ht => ?_⟩
  rw [he ht]
  exact (hw.1.2 t ht).congr_of_mem he ht

-- Uniqueness against the C¹ evolution solution gives regularity even
-- when the equation is stated only in terms of within-derivatives.
private lemma solution_iff (hA : ContinuousOn A I.carrier) :
    HomogeneousSolution I A x ↔
      ∀ r ∈ I.carrier, HasDerivWithinAt x (A r *ᵥ x r) I.carrier r := by
  constructor
  · intro h
    simpa using h.2
  intro h
  obtain ⟨s, hs⟩ := I.nonempty
  obtain ⟨_, _, _, hc, hu, _⟩ :=
    Ch07.VariationConstants.variation_of_constants 𝕂 n I A 0 s (x s) hs hA continuousOn_const
  have hd : ∀ r ∈ I.carrier, HasDerivWithinAt x (A r *ᵥ x r + (0 : Fin n → 𝕂))
      I.carrier r := by simpa using h
  exact ⟨hc.congr (hu x (fun r hr => (h r hr).continuousWithinAt) rfl hd), hd⟩

theorem equationConservation : Specs.FourVolumes.EQ02.C04_05.equationConservation := by
  intro 𝕂 _ n I A hI hA z
  rw [← solution_iff (I := I) (x := z) (adjContinuous (I := I) hA),
    conservation I A hI hA z]
  exact ⟨fun h x hx => h x ((solution_iff (I := I) hA).mpr hx),
    fun h x hx => h x ((solution_iff (I := I) hA).mp hx)⟩

theorem adjointFrame : Specs.FourVolumes.EQ02.C04_05.adjointFrame := by
  intro 𝕂 _ n I A hI hA X hX
  obtain ⟨u, hu⟩ := I.nonempty
  have inv (r) (hr : r ∈ I.carrier) :=
    ((C04_02.criterion I A hI hA X r hr).mp hX).2
  apply (C04_02.criterion I _ hI (adjContinuous (I := I) hA) _ u hu).mpr
  refine ⟨fun j => (conservation I A hI hA _).mpr ?_,
    (isUnit_conjTranspose _).mpr (isUnit_nonsing_inv_iff.mpr (inv u hu))⟩
  intro x hx s hs t ht
  have tr := (C04_02.transport I A hI hA s hs).2.2.2 t ht
  have coord : (X t)⁻¹ *ᵥ x t = (X s)⁻¹ *ᵥ x s := by
    rw [tr.1 x hx, tr.2.1 X hX, mulVec_mulVec, ← Matrix.mul_assoc,
      nonsing_inv_mul _ ((X t).isUnit_iff_isUnit_det.mp (inv t ht)), Matrix.one_mul]
  simp only [Pi.star_def, conjTranspose_apply, star_star]
  exact congrFun coord j

theorem unitaryTransport : Specs.FourVolumes.EQ02.C04_05.unitaryTransport := by
  intro 𝕂 _ n I A hI hA skew s hs t ht
  obtain ⟨hf, hself, _⟩ := C04_02.transport I A hI hA s hs
  let U := fun r => evolution I A r s
  have sol : ∀ j, HomogeneousSolution I A (fun r i => U r i j) :=
    ((C04_02.criterion I A hI hA U s hs).mp hf).1
  have adj (j) : HomogeneousSolution I (fun r => -(A r)ᴴ) (fun r i => U r i j) := by
    refine ⟨(sol j).1, fun r hr => ?_⟩
    simp only [skew r hr, neg_neg]
    exact (sol j).2 r hr
  apply mem_unitaryGroup_iff'.mpr
  ext i j
  have he : ((U t)ᴴ * U t) i j = ((U s)ᴴ * U s) i j :=
    conserved (adj i) (sol j) hs ht
  change ((U t)ᴴ * U t) i j = _
  rw [he, show U s = 1 from hself, conjTranspose_one, Matrix.one_mul]

end FourVolumes.EQ02.C04_05
