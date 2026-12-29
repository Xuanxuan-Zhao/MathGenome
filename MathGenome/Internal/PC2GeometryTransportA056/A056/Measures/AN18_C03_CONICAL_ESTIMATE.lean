import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_CONICAL_ESTIMATE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_DENSITY_BOUNDS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_FIVE_BALLS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ProjectedCylinder
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
namespace A056
variable {n m : ℕ}

private lemma packing {ι : Type} (p : ι → E m) (r : ι → ℝ)
    (u : Set ι) (hc : u.Countable)
    (hd : u.PairwiseDisjoint fun i => ball (p i) (r i))
    (hr : ∀ i, 0 < r i) (a : E m) {R : ℝ} (hR : 0 < R)
    (hb : ∀ i, dist (p i) a + r i ≤ R) :
    (∑' i : u, ENNReal.ofReal (r i) ^ m) ≤ ENNReal.ofReal R ^ m := by
  have vol (x : E m) {t : ℝ} (ht : 0 < t) :
      euclideanVolume m (ball x t) = ω m * ENNReal.ofReal t ^ m := by
    rw [← lebesgueVolume_apply, lebesgueVolume_ball x ht]
  have sub : (⋃ i ∈ u, ball (p i) (r i)) ⊆ ball a R := by
    refine iUnion₂_subset fun i _ z hz => mem_ball.mpr ?_
    linarith [dist_triangle z (p i) a, mem_ball.mp hz, hb i]
  have h := measure_mono (μ := euclideanVolume m) sub
  rw [measure_biUnion hc hd (fun _ _ => measurableSet_ball), vol a hR] at h
  simp only [vol _ (hr _), ENNReal.tsum_mul_left] at h
  exact (ENNReal.mul_le_mul_iff_right (ω_pos m).ne' (ω_lt_top m).ne).mp h

private lemma coords (V : G n (n-m)) (hmn : m < n) :
    ∃ p : E n → E m, (∀ x y, dist (p x) (p y) = ‖perpProj V (x-y)‖) ∧
      ∀ x y, dist (p x) (p y) ≤ dist x y := by
  let U := (planeSubspace V)ᗮ
  have hd : Module.finrank ℝ U = m := by
    have h := (planeSubspace V).finrank_add_finrank_orthogonal
    rw [show Module.finrank ℝ (planeSubspace V) = n-m from V.property.2,
      finrank_euclideanSpace_fin] at h
    change n-m + Module.finrank ℝ U = n at h
    omega
  let e := ((stdOrthonormalBasis ℝ U).reindex (finCongr hd)).repr
  refine ⟨fun x => e (U.orthogonalProjectionOnto x), ?_, ?_⟩
  · intro x y
    rw [e.isometry.dist_eq, dist_eq_norm, ← map_sub, plane_perp_projection]
    rfl
  · intro x y
    rw [e.isometry.dist_eq, dist_eq_norm, ← map_sub, dist_eq_norm]
    exact U.norm_orthogonalProjectionOnto_apply_le _

private lemma completed {A : Set (E n)}
    (ha : MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A)
    (hf : H m A < ⊤) : NullMeasurableSet A (H m) := by
  have : IsFiniteMeasure ((H m).restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨B, hs, hb, hz, -⟩ := RadonRestriction.representative ha inferInstance
  refine ⟨B,hb,?_⟩
  have h : ∀ᵐ x ∂H m, x ∉ B \ A := by
    exact ae_iff.mpr (measure_mono_null (fun _ hx => not_not.mp hx) hz)
  filter_upwards [h] with x hx
  exact propext ⟨fun h => hs h, fun h => by by_contra hn; exact hx ⟨h,hn⟩⟩

theorem conicalEstimate {n m : ℕ} {A : Set (E n)} (V : G n (n - m)) {s R ε : ℝ}
    (hm : 0 < m) (hmn : m < n)
    (ha : MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A)
    (hp : PurelyUnrectifiable m A) (hf : H m A < ⊤)
    (hs : 0 < s) (hs' : s < 1) (hR : 0 < R) (he : 0 ≤ ε)
    (hc : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r < R →
      H m (A ∩ ball x r ∩ X x V s) ≤ ENNReal.ofReal (ε * (r * s)^m))
    (a : E n) : H m (A ∩ ball a (R/6)) ≤ ENNReal.ofReal (2 * 25^m * ε * R^m) := by
  obtain ⟨p,peq,ple⟩ := coords V hmn
  obtain ⟨N,hN,hn⟩ := projectedCylinder V hm hmn (completed ha hf) hp hf hs hs' hR he hc a
  let B := A ∩ ball a (R/6)
  let T := B \ N
  choose h hpos hle hmass using fun x : T => hn x x.property
  let r := fun x : T => s * h x / 20
  let q := fun x : T => p x
  have hr (x : T) : 0 < r x := by unfold r; exact div_pos (mul_pos hs (hpos x)) (by norm_num)
  have hb (x : T) : dist (q x) (p a) + r x ≤ R/2 := by
    unfold q r
    linarith [ple x a, mem_ball.mp x.property.1.2, hle x, mul_lt_mul_of_pos_right hs' (hpos x)]
  obtain ⟨u, -, hu, hd, cov⟩ := fiveBalls univ q r (R/2) (fun x _ => hr x)
    (fun x _ => by linarith [hb x, dist_nonneg (x := q x) (y := p a)])
  have pack := packing q r u hu hd hr (p a) (by positivity) hb
  let C := fun i : u => B ∩ {z | ‖perpProj V (z - i.val.val)‖ < s*h i.val/4}
  have sub : B ⊆ N ∪ ⋃ i, C i := by
    intro z hz
    by_cases zn : z ∈ N
    · exact Or.inl zn
    let x : T := ⟨z,hz,zn⟩
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (cov (mem_iUnion₂.mpr
      ⟨x,mem_univ _,mem_ball_self (hr x)⟩))
    right
    refine mem_iUnion.mpr ⟨⟨i,hi⟩,hz,?_⟩
    change dist (p z) (p i) < 5 * (s*h i/20) at hi'
    rw [peq] at hi'
    change ‖perpProj V (z-i.val)‖ < s*h i/4
    linarith
  have := hu.to_subtype
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [hN, zero_add]
  let k := 2 * ε * 50^m
  have hk : 0 ≤ k := by unfold k; positivity
  have eq (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal k * ENNReal.ofReal t ^ m = ENNReal.ofReal (2 * ε * (50*t)^m) := by
    rw [← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul hk, mul_pow, ← mul_assoc]
  calc
    _ ≤ ∑' i : u, H m (C i) := measure_iUnion_le C
    _ ≤ ∑' i : u, ENNReal.ofReal k * ENNReal.ofReal (r i) ^ m := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [eq _ (hr i), show 50*r i = 5*h i*s/2 by unfold r; ring]
      exact hmass i
    _ ≤ ENNReal.ofReal k * ENNReal.ofReal (R/2) ^ m := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right pack _
    _ = _ := by
      rw [eq _ (by positivity), show 50*(R/2) = 25*R by ring, mul_pow]
      congr 1
      ring

theorem conicalEstimate_null (m : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {n : ℕ} {A : Set (E n)} (V : G n (n - m)) {s R ε : ℝ},
    0 < m → m < n → MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A →
    PurelyUnrectifiable m A → H m A < ⊤ → 0 < s → s < 1 → 0 < R → 0 ≤ ε →
    (∀ x ∈ A, ∀ r : ℝ, 0 < r → r < R →
      H m (A ∩ ball x r ∩ X x V s) ≤ ENNReal.ofReal (ε * (r * s)^m)) →
    ε < δ → H m A = 0 := by
  have hpos : 0 < ((2 : ℝ≥0∞)^m)⁻¹ := ENNReal.inv_pos.mpr (by finiteness)
  obtain ⟨b,hb,hlt⟩ := exists_between hpos
  have bf : b < ∞ := hlt.trans_le le_top
  have hfin := ENNReal.mul_ne_top bf.ne (ω_lt_top m).ne
  have hp' := ENNReal.toReal_pos (mul_ne_zero hb.ne' (ω_pos m).ne') hfin
  refine ⟨(b * ω m).toReal / (2 * 25^m * 6^m), by positivity, ?_⟩
  intro n A V s R ε hm hmn ha hp hf hs hs' hR he hc hsmall
  have hcoef : ENNReal.ofReal (ε * (2 * 25^m * 6^m)) ≤ b * ω m := by
    have h := ENNReal.ofReal_le_ofReal ((lt_div_iff₀ (by positivity)).mp hsmall).le
    rwa [ENNReal.ofReal_toReal hfin] at h
  have bound (x : E n) : setUpperDensity m A x ≤ b := by
    refine limsup_le_of_le (h := ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < R/6 by positivity))] with r hr hr'
    have hr0 : 0 < r := hr
    have hrR : 6*r < R := by change r < R/6 at hr'; linarith
    have hloc := conicalEstimate V hm hmn ha hp hf hs hs' (show 0 < 6*r by positivity) he
      (fun y hy t ht ht' => hc y hy t ht (ht'.trans hrR)) x
    rw [show 6*r/6 = r by ring,
      show 2 * 25^m * ε * (6*r)^m = ε * (2 * 25^m * 6^m) * r^m by rw [mul_pow]; ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr0.le] at hloc
    apply (ENNReal.div_le_iff
      (mul_ne_zero (ω_pos m).ne' (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr0).ne'))
      (ENNReal.mul_ne_top (ω_lt_top m).ne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mpr
    rw [← mul_assoc]
    exact hloc.trans (mul_le_mul_left hcoef _)
  have : IsFiniteMeasure ((H m).restrict A) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hz : ∀ᵐ _x ∂(H m).restrict A, False := by
    filter_upwards [density_bounds hm hmn.le ha inferInstance] with x hx
    exact hlt.not_ge (hx.1.trans (bound x))
  simpa [ae_iff, Measure.restrict_apply_univ] using hz

end A056
