import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLocalJoins
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSmallBalls
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KPathSpace

/-! Completeness and path connectedness of the based uniform path space in C04.05. -/

open Set Filter unitInterval
open scoped Topology

namespace Geo05.KPathSpace

universe u

variable {X : Type u} [MetricSpace X]

private theorem dist_parameter (s t : I) :
    dist s t = |(s : ℝ) - (t : ℝ)| := by
  rw [Subtype.dist_eq, Real.dist_eq]

private theorem uIcc_subset_parameter_ball {s r t : I} {ε : ℝ}
    (hs : dist s t < ε) (hr : dist r t < ε) : uIcc s r ⊆ Metric.ball t ε := by
  let A : Set I := Subtype.val ⁻¹' Ioo ((t : ℝ) - ε) ((t : ℝ) + ε)
  have hA (z : I) : z ∈ A ↔ dist z t < ε := by
    change ((t : ℝ) - ε < z.val ∧ z.val < (t : ℝ) + ε) ↔ dist z t < ε
    rw [dist_parameter, abs_lt]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  have hOrd : OrdConnected A :=
    ordConnected_Ioo.preimage_mono (fun _ _ hab => hab)
  exact fun _ hz => (hA _).1 (hOrd.uIcc_subset ((hA s).2 hs) ((hA r).2 hr) hz)

/-- Near each parameter, the late paths lie in one CAT(0) ball, on the entire
interval between any two sufficiently close parameters. -/
private theorem eventually_local_distance (hballs : HasConvexCATZeroBalls X)
    {c : ℕ → C(I, X)} {v : ℕ → ℝ} {f : C(I, X)}
    (hc : ∀ n, IsLocalGeodesicWithSpeed (c n) (v n))
    (hf : Tendsto c atTop (𝓝 f)) (t : I) :
    ∃ ε > 0, ∀ᶠ n in atTop, ∀ s r : I, dist s t < ε → dist r t < ε →
      dist (c n s) (c n r) = v n * dist s r := by
  obtain ⟨R, hR, hRcat⟩ := hballs (f t)
  have hhalf : 0 < R / 2 := by positivity
  have hquarter : 0 < R / 4 := by positivity
  have hcat := (hRcat (R / 2) hhalf (by linarith)).1
  obtain ⟨ε, hε, hlocal⟩ :=
    Metric.continuousAt_iff.mp f.continuous.continuousAt (R / 4) hquarter
  refine ⟨ε, hε, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hf (R / 4) hquarter] with n hn
  intro s r hs hr
  have hmaps : MapsTo (c n) (uIcc s r) (Metric.ball (f t) (R / 2)) := by
    intro z hz
    have hzε : dist z t < ε := uIcc_subset_parameter_ball hs hr hz
    have hclose : dist (c n z) (f z) < R / 4 :=
      (ContinuousMap.dist_apply_le_dist z).trans_lt hn
    have hzlocal := hlocal hzε
    exact lt_of_le_of_lt (dist_triangle (c n z) (f z) (f t)) (by linarith)
  rw [dist_parameter s r]
  exact KLocalJoins.distOnSubinterval s r _ (hc n) hcat hmaps

private theorem dist_tendsto_of_uniform {c : ℕ → C(I, X)} {f : C(I, X)}
    (hf : Tendsto c atTop (𝓝 f)) (s r : I) :
    Tendsto (fun n => dist (c n s) (c n r)) atTop (𝓝 (dist (f s) (f r))) :=
  ((continuous_eval_const s).continuousAt.tendsto.comp hf).dist
    ((continuous_eval_const r).continuousAt.tendsto.comp hf)

private theorem isLocalGeodesic_of_tendsto (hballs : HasConvexCATZeroBalls X)
    {c : ℕ → C(I, X)} {v : ℕ → ℝ} {f : C(I, X)}
    (hc : ∀ n, IsLocalGeodesicWithSpeed (c n) (v n))
    (hf : Tendsto c atTop (𝓝 f)) : IsLocalGeodesic f := by
  obtain ⟨ε, hε, hnear⟩ := eventually_local_distance hballs hc hf 0
  let a : I := ⟨min (ε / 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have ha : 0 < (a : ℝ) := lt_min (by positivity) zero_lt_one
  have hda : dist a 0 = (a : ℝ) := by
    simp [dist_parameter, abs_of_pos ha]
  have hapos : 0 < dist a 0 := hda ▸ ha
  have haε : dist a 0 < ε := by
    rw [hda]
    exact (min_le_left _ _).trans_lt (by linarith)
  let w := dist (f a) (f 0) / dist a 0
  have hv : Tendsto v atTop (𝓝 w) := by
    refine ((dist_tendsto_of_uniform hf a 0).div_const (dist a 0)).congr' ?_
    filter_upwards [hnear] with n hn
    rw [hn a 0 haε (by simpa), mul_div_cancel_right₀ _ hapos.ne']
  refine ⟨w, div_nonneg dist_nonneg dist_nonneg, fun t => ?_⟩
  obtain ⟨δ, hδ, hδnear⟩ := eventually_local_distance hballs hc hf t
  refine ⟨δ, hδ, fun s r hs hr => ?_⟩
  have hevent : (fun n => dist (c n s) (c n r)) =ᶠ[atTop] (fun n => v n * dist s r) :=
    hδnear.mono fun n hn => hn s r hs hr
  rw [← dist_parameter]
  exact tendsto_nhds_unique ((dist_tendsto_of_uniform hf s r).congr' hevent)
    (hv.mul_const (dist s r))

/-- The based space is complete for its uniform metric. -/
theorem completeSpace [CompleteSpace X] (hX : LengthSpace X) (hcat : LocallyCATZero X)
    (o : X) : CompleteSpace (LocalGeodesic o) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro γ hγ
  have hc : CauchySeq (fun n => (γ n).val) :=
    hγ.map uniformContinuous_subtype_val
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc
  have hbase : f 0 = o := by
    have hzero := (continuous_eval_const (0 : I)).continuousAt.tendsto.comp hf
    exact tendsto_nhds_unique hzero
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (γ n).property.1.symm))
  choose v hv using fun n => (γ n).property.2
  have hlocal : IsLocalGeodesic f :=
    isLocalGeodesic_of_tendsto (hasConvexCATZeroBalls_of_locallyCATZero hX hcat) hv hf
  exact ⟨⟨f, hbase, hlocal⟩, tendsto_subtype_rng.mpr hf⟩

private theorem dist_mul_parameter (a s t : I) :
    dist (a * s) (a * t) = (a : ℝ) * dist s t := by
  simp only [dist_parameter, Set.Icc.coe_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (unitInterval.nonneg a)]

private theorem continuous_mul_parameter : Continuous (fun p : I × I => p.1 * p.2) :=
  (continuous_subtype_val.fst'.mul continuous_subtype_val.snd').subtype_mk _

private def initialSubpath {o : X} (c : LocalGeodesic o) (a : I) : LocalGeodesic o := by
  let f : C(I, X) := ⟨fun t => c.val (a * t),
    c.val.continuous.comp (continuous_mul_parameter.comp (continuous_const.prodMk continuous_id))⟩
  refine ⟨f, ?_, ?_⟩
  · change c.val (a * 0) = o
    rw [mul_zero]
    exact c.property.1
  obtain ⟨v, hv, hlocal⟩ := c.property.2
  refine ⟨v * (a : ℝ), mul_nonneg hv (unitInterval.nonneg a), fun t => ?_⟩
  obtain ⟨ε, hε, heq⟩ := hlocal (a * t)
  have hdist (s : I) (hs : dist s t < ε) : dist (a * s) (a * t) < ε := by
    rw [dist_mul_parameter]
    exact (mul_le_of_le_one_left dist_nonneg (unitInterval.le_one a)).trans_lt hs
  refine ⟨ε, hε, fun s r hs hr => ?_⟩
  change dist (c.val (a * s)) (c.val (a * r)) = _
  rw [heq _ _ (hdist s hs) (hdist r hr), ← dist_parameter, dist_mul_parameter,
    dist_parameter s r, mul_assoc]

private def pathFromConstant {o : X} (c : LocalGeodesic o) :
    Path (LocalGeodesic.constant o) c where
  toFun := initialSubpath c
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact c.val.continuous.comp continuous_mul_parameter
  source' := by
    apply Subtype.ext
    ext t
    change c.val (0 * t) = o
    rw [zero_mul]
    exact c.property.1
  target' := by
    apply Subtype.ext
    ext t
    change c.val (1 * t) = c.val t
    rw [one_mul]

/-- Every based local geodesic can be joined to the constant path by its rescaled
initial subpaths. -/
theorem pathConnectedSpace (o : X) : PathConnectedSpace (LocalGeodesic o) where
  nonempty := ⟨LocalGeodesic.constant o⟩
  joined c d :=
    Joined.trans (⟨(pathFromConstant c).symm⟩ : Joined c (LocalGeodesic.constant o))
      ⟨pathFromConstant d⟩

end Geo05.KPathSpace
