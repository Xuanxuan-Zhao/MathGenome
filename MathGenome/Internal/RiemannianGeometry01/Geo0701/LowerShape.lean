import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LowerShape
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GeodesicIVP
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter
open scoped BigOperators Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData P202.JacobiMatrixData

namespace Geo0701.LowerShape

open ModelFunctions ModelIdentities

set_option backward.isDefEq.respectTransparency false

universe u

private theorem jacobi_energy_nonnegative {n r : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)}
    {R : CurvatureTensor S} {I : D13Unified.OpenTimeInterval} {q : ℝ → Phase S}
    (D : JacobiSystem S C R I q r) {k t : ℝ} (ht : t ∈ comparisonInterval k)
    (hdom : Icc 0 t ⊆ I.carrier)
    (hcurv : ∀ u ∈ Icc 0 t, ∀ y : Euclidean r,
      (∑ i, D.curvature u y i * y i) ≤ k * (∑ i, y i * y i))
    (z : Euclidean r) :
    comparisonCotangent k t * (∑ i, D.A t z i * D.A t z i) ≤
      ∑ i, D.B t z i * D.A t z i := by
  have htpos : 0 < t := (mem_comparisonInterval k t).mp ht |>.1
  let y (u : ℝ) (i : Fin r) := D.A u z i
  let v (u : ℝ) (i : Fin r) := D.B u z i
  let c := comparisonCotangent k
  let E (u : ℝ) := ∑ i, (v u i * y u i - c u * (y u i * y u i))
  have hy (u : ℝ) (hu : u ∈ Icc 0 t) (i : Fin r) :
      HasDerivAt (fun a => y a i) (v u i) u := by
    have h := (D.derivatives u (hdom hu)).1.clm_apply (hasDerivAt_const u z)
    let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i
    simpa [y, v, proj, Function.comp_def] using proj.hasFDerivAt.comp_hasDerivAt u h
  have hv (u : ℝ) (hu : u ∈ Icc 0 t) (i : Fin r) :
      HasDerivAt (fun a => v a i) (-(D.curvature u (D.A u z) i)) u := by
    have h := (D.derivatives u (hdom hu)).2.clm_apply (hasDerivAt_const u z)
    let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i
    simpa [v, proj, Function.comp_def] using proj.hasFDerivAt.comp_hasDerivAt u h
  have hE (u : ℝ) (hu : u ∈ Ioc 0 t) : HasDerivAt E
      (∑ i, ((v u i - c u * y u i)^2 +
        (k * (y u i * y u i) - D.curvature u (D.A u z) i * y u i))) u := by
    have hu' : u ∈ Icc 0 t := ⟨hu.1.le, hu.2⟩
    have huI : u ∈ comparisonInterval k := by
      exact (mem_comparisonInterval k u).2
        ⟨hu.1, (ENNReal.ofReal_le_ofReal hu.2).trans_lt ((mem_comparisonInterval k t).1 ht).2⟩
    have hc : HasDerivAt c (-(c u)^2 - k) u := hasDerivAt_comparisonCotangent huI
    apply HasDerivAt.fun_sum
    intro i _
    have hi := ((hv u hu' i).mul (hy u hu' i)).sub
      (hc.mul ((hy u hu' i).mul (hy u hu' i)))
    convert hi using 1
    simp only [Pi.mul_apply]
    ring
  have hzero (i : Fin r) : y 0 i = 0 := by simp [y, D.initial_A]
  have hEzero : E 0 = 0 := by simp [E, hzero]
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, htpos.le⟩
  -- In the cotangent term, rewrite one factor of y/s as (y/u)/(s/u).
  -- This ratio has a finite limit, and the other factor y tends to zero.
  have hright : ContinuousWithinAt E (Ioi 0) 0 := by
    rw [ContinuousWithinAt, hEzero]
    have hsum := tendsto_finsetSum (f := fun (i : Fin r) (u : ℝ) =>
      v u i * y u i - (companion k u * ((y u i / u) / (s k u / u))) * y u i)
      Finset.univ (a := fun _ => (0 : ℝ)) (fun i _ => by
        have hy0 := (hy 0 h0 i).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rw [hzero i] at hy0
        have hv0 := (hv 0 h0 i).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        have hydiv : Tendsto (fun u : ℝ => y u i / u) (𝓝[>] 0) (𝓝 (v 0 i)) := by
          simpa [hzero i, smul_eq_mul, div_eq_inv_mul] using (hy 0 h0 i).tendsto_slope_zero_right
        have hcomp : ContinuousAt (companion k) 0 := by
          have heq : deriv (s k) = companion k :=
            funext fun u => (hasDerivAt_s k u).deriv
          rw [← heq]
          exact (hasDerivAt_deriv_s k 0).continuousAt
        have hquot := hydiv.div (s_div_tendsto k) one_ne_zero
        have hprod := (hcomp.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul hquot
        simpa only [Pi.div_apply, mul_zero, sub_zero] using (hv0.mul hy0).sub (hprod.mul hy0))
    simp only [Finset.sum_const_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with u hu
    apply Finset.sum_congr rfl
    intro i _
    rw [div_div_div_cancel_right₀ (ne_of_gt hu)]
    simp only [c, comparisonCotangent]
    ring
  have hcont : ContinuousOn E (Icc 0 t) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · exact hright.insert.mono (fun a ha => by
        rcases eq_or_lt_of_le ha.1 with he | hp
        · exact Or.inl he.symm
        · exact Or.inr hp)
    · exact (hE u ⟨hu0, hu.2⟩).continuousAt.continuousWithinAt
  have hmono : MonotoneOn E (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont
    · intro u hu
      rw [interior_Icc] at hu
      exact (hE u ⟨hu.1, hu.2.le⟩).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hE u ⟨hu.1, hu.2.le⟩).deriv, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      exact add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
        (sub_nonneg.mpr (hcurv u ⟨hu.1.le, hu.2.le⟩ (D.A u z)))
  have h := hmono h0 (show t ∈ Icc 0 t from ⟨htpos.le, le_rfl⟩) htpos.le
  rw [hEzero] at h
  exact sub_nonneg.mp (by simpa only [E, Finset.sum_sub_distrib, ← Finset.mul_sum] using h)

theorem shape_lower_bound : Geo0701Specs.LowerShape.shape_lower_boundType.{u} := by
  intro n M _ S g C R F hC _ hF _ p v D hframe k t ht hdom hbij hsec w
  let q := F.curve ⟨p, v.val⟩
  have htpos : 0 < t := (mem_comparisonInterval k t).mp ht |>.1
  have hunit (u : ℝ) (hu : u ∈ Icc 0 t) : pairing g (q u).1 (q u).2 (q u).2 = 1 := by
    let f (a : ℝ) := pairing g (q a).1 (q a).2 (q a).2
    have hf (a : ℝ) (ha : a ∈ Icc 0 t) : HasDerivAt f 0 a := by
      have hg := (hF ⟨p, v.val⟩).2.2.1 a (hdom ha)
      simpa only [map_zero, LinearMap.zero_apply, add_zero] using
        P202.Geometry.GeodesicIVP.pairing_self_derivative g C hC.2 hg.1 hg.2
    have he := constant_of_has_deriv_right_zero
      (fun a ha => (hf a ha).continuousAt.continuousWithinAt)
      (fun a ha => (hf a ⟨ha.1, ha.2.le⟩).hasDerivWithinAt) u hu
    have hv : Real.sqrt (pairing g p v.val v.val) = 1 := v.property
    have hp : pairing g p v.val v.val = 1 := by
      have hnn : 0 ≤ pairing g p v.val v.val := by
        by_cases hz : v.val = 0
        · simp [hz]
        · exact (g.positive p v.val hz).le
      simpa [hv] using (Real.sq_sqrt hnn).symm
    change f u = 1
    rw [he]
    let sqSpeed (w : Phase S) := pairing g w.1 w.2 w.2
    change sqSpeed (q 0) = 1
    rw [show q 0 = ⟨p, v.val⟩ from (hF ⟨p, v.val⟩).2.1]
    exact hp
  -- For a nonzero normal vector the sectional denominator is its squared length.
  have hcurv (u : ℝ) (hu : u ∈ Icc 0 t) (y : Euclidean (n - 1)) :
      (∑ i, D.curvature u y i * y i) ≤ k * (∑ i, y i * y i) := by
    by_cases hy : y = 0
    · subst y
      simp
    let X := D.frame u y
    let T := (q u).2
    have hX : X ≠ 0 := by
      intro he
      apply hy
      apply D.frame_injective u (hdom hu)
      simpa [X] using he
    have hnorm : pairing g (q u).1 T T = 1 := hunit u hu
    have horth : pairing g (q u).1 X T = 0 :=
      (hframe.2 u (hdom hu) X).mp ⟨y, rfl⟩
    have hind : LinearIndependent ℝ ![X, T] := by
      apply (linearIndependent_fin2 (K := ℝ) (f := ![X, T])).2
      change T ≠ 0 ∧ ∀ a : ℝ, a • T ≠ X
      constructor
      · intro hz
        simp [hz] at hnorm
      · intro a he
        have ha := congrArg (fun W => pairing g (q u).1 W T) he
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hnorm, mul_one, horth] at ha
        exact hX (by simpa [ha] using he.symm)
    have hK := hsec u hu X horth hind
    have hpos : 0 < pairing g (q u).1 X X := g.positive _ _ hX
    unfold sectionalCurvature at hK
    rw [hnorm, mul_one, horth, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hK
    have hbound := (div_le_iff₀ hpos).mp hK
    unfold curvatureForm at hbound
    change pairing g (q u).1 (R.val (q u).1 (D.frame u y) T T) (D.frame u y) ≤
      k * pairing g (q u).1 (D.frame u y) (D.frame u y) at hbound
    rw [← D.curvature_eq u (hdom hu) y, hframe.1 u (hdom hu), hframe.1 u (hdom hu)] at hbound
    exact hbound
  have hbt := hbij t ⟨htpos, le_rfl⟩
  obtain ⟨z, rfl⟩ := hbt.surjective w
  have hshape : Geo0701Specs.RadialData.shapeOperator D t (D.A t z) = D.B t z := by
    have hU := ContinuousLinearMap.isUnit_iff_bijective.mpr hbt
    change ((D.B t * Ring.inverse (D.A t)) * D.A t) z = _
    rw [mul_assoc, Ring.inverse_mul_cancel _ hU, mul_one]
  rw [hshape]
  exact jacobi_energy_nonnegative D ht hdom hcurv z

end Geo0701.LowerShape
