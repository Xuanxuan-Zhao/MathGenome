import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.SpectralTails
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.UnboundedSpectral
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Tactic.Linarith

noncomputable section
open Filter Topology ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open UnboundedNormalSpectralTheorem FourVolumeAnalysis.AN09
open Set
namespace IndexGeometry.AN10.SpectralTails
universe u v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : ProjectionValuedMeasure ℝ H} (L : BoundedRealization E)

private abbrev win (n : ℕ) := {r : ℝ | ‖Complex.ofReal r‖ ≤ (n : ℝ)}
private theorem mw (n : ℕ) : MeasurableSet (win n) :=
  measurableSet_le Complex.measurable_ofReal.norm measurable_const

private abbrev T (n : ℕ) := L.integral (truncation Complex.ofReal n)

open BorelNormSpectrum

private theorem projBound {B : Set ℝ} (h : MeasurableSet B) : ‖E B‖ ≤ 1 := by
  rw [← integral_indicator_one E B h]
  apply E.spectralIntegral_norm_le _ (bounded_indicator B h (bounded_const 1)) _ zero_le_one
  intro s
  by_cases hs : s ∈ B <;> simp [hs]

private theorem idem {B : Set ℝ} (h : MeasurableSet B) : E B * E B = E B := by
  rw [E.inter B B h h, inter_self]

private theorem localize {B : Set ℝ} (h : MeasurableSet B) {n : ℕ} (hb : B ⊆ win n)
    (m : ℕ) (hm : n ≤ m) :
    T L m * E B = E.spectralIntegral (B.indicator Complex.ofReal) ∧
    E B * T L m = E.spectralIntegral (B.indicator Complex.ofReal) := by
  have ht := boundedMeasurable_truncation Complex.measurable_ofReal m
  have he : B.indicator (truncation Complex.ofReal m) = B.indicator Complex.ofReal := by
    apply indicator_congr
    intro r hr
    exact indicator_of_mem (show r ∈ win m from
      le_trans (hb hr : ‖Complex.ofReal r‖ ≤ (n : ℝ)) ((Nat.cast_le (α := ℝ)).mpr hm)) _
  unfold T
  rw [((realizationLaws E).2 L).2.1 _ ht, ← he, integral_indicator E B h ht]
  refine ⟨rfl, ?_⟩
  have hi := bounded_indicator B h (bounded_const (1 : ℂ))
  rw [← integral_indicator_one E B h, ← E.spectralIntegral_mul _ _ hi ht,
      ← E.spectralIntegral_mul _ _ ht hi, mul_comm]

private abbrev D := measurableIntegral L Complex.ofReal

private theorem onWindow {B : Set ℝ} (h : MeasurableSet B) {n : ℕ} (hb : B ⊆ win n)
    (x : H) : ∃ y : (D L).domain, (y : H) = E B x ∧ D L y = (T L n * E B) x := by
  apply (LinearPMap.mem_graph_iff (D L) (x := (E B x, (T L n * E B) x))).mp
  apply (mem_limitOperator_graph_iff _ _ _).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  exact congrArg (fun U : H →L[ℂ] H => U x)
    ((localize L h hb n le_rfl).1.trans (localize L h hb m hm).1.symm)

private theorem fromWindow {B : Set ℝ} (h : MeasurableSet B) {n : ℕ} (hb : B ⊆ win n)
    (x : (D L).domain) : E B (D L x) = (T L n * E B) x := by
  refine tendsto_nhds_unique (((E B).continuous.tendsto _).comp
    (measurableIntegral_tendsto L Complex.ofReal x)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact congrArg (fun U : H →L[ℂ] H => U x)
    ((localize L h hb n le_rfl).1.trans (localize L h hb m hm).2.symm)

private theorem finiteWindow (hc : Triple.Spec.CompactResolvent (D L))
    (B : Set ℝ) (h : MeasurableSet B) (hb : Bornology.IsBounded B) :
    FiniteDimensional ℂ (E B).toLinearMap.range := by
  obtain ⟨c, hc'⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨n, hn⟩ := exists_nat_gt c
  have hs : B ⊆ win n := fun r hr => by
    change ‖Complex.ofReal r‖ ≤ (n : ℝ)
    rw [Complex.norm_real]
    exact (hc' r hr).trans hn.le
  obtain ⟨K,hK,_,hk⟩ := hc
  have hp : IsCompactOperator (E B) := by
    have eq : ⇑(E B) = K ∘ ⇑(T L n * E B - Complex.I • E B) := by
      funext x
      obtain ⟨y,hy,hd⟩ := onWindow L h hs x
      simpa only [Function.comp_apply, sub_apply,
        smul_apply, hy, hd] using (hk y).symm
    rw [eq]
    exact hK.comp_clm _
  let V := (E B).toLinearMap.range
  have fix (x : H) (hx : x ∈ V) : E B x = x := by
    obtain ⟨z,rfl⟩ := hx
    exact congrArg (fun U : H →L[ℂ] H => U z) (idem h)
  have closed : IsClosed (V : Set H) := by
    have eq : (V : Set H) = {x | E B x = x} :=
      Set.ext fun x => ⟨fix x, fun hx => ⟨x,hx⟩⟩
    rw [eq]
    exact isClosed_eq (E B).continuous continuous_id
  apply FiniteDimensional.of_isCompactOperator_id
  have eq : (id : V → V) = Set.codRestrict (⇑(E B) ∘ ⇑V.subtypeL) V
      (fun x => ⟨x, rfl⟩) := funext fun x => Subtype.ext (fix x x.property).symm
  rw [eq]
  exact (hp.comp_clm V.subtypeL).codRestrict _ closed

private theorem shifted {B : Set ℝ} (h : MeasurableSet B) {n : ℕ} (hb : B ⊆ win n)
    {c b : ℝ} (hn : 0 ≤ b) (hs : ∀ r ∈ B, |r - c| ≤ b) :
    ‖T L n * E B - (c : ℂ) • E B‖ ≤ b := by
  have ht := boundedMeasurable_truncation Complex.measurable_ofReal n
  have hd := bounded_sub ht (bounded_const (c : ℂ))
  have he := integral_indicator E B h hd
  rw [integral_sub E ht (bounded_const (c : ℂ)), integral_const, sub_mul,
    smul_mul_assoc, one_mul] at he
  unfold T
  rw [((realizationLaws E).2 L).2.1 _ ht, ← he]
  apply E.spectralIntegral_norm_le _ (bounded_indicator B h hd) _ hn
  intro r
  by_cases hr : r ∈ B
  · rw [indicator_of_mem hr, Pi.sub_apply, truncation, indicator_of_mem (hb hr),
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hs r hr
  · simpa [hr] using hn

private theorem compressed {B G : Set ℝ} (h : MeasurableSet B) (g : MeasurableSet G)
    {n : ℕ} (hb : B ⊆ win n) (hg : G ⊆ win n)
    {a C : H →L[ℂ] H} (hc : Triple.Spec.BoundedCommutator (D L) a C) :
    (T L n * E B) * (E B * a * E G) - (E B * a * E G) * (T L n * E G) =
      E B * C * E G := by
  have eq : E G * (T L n * E G) = T L n * E G := by
    have hh := localize L g hg n le_rfl
    rw [← mul_assoc, hh.2.trans hh.1.symm, mul_assoc, idem g]
  rw [mul_assoc (E B * a) (E G), eq, ← mul_assoc (T L n * E B),
      ← mul_assoc (T L n * E B), mul_assoc (T L n) (E B), idem h]
  ext x
  obtain ⟨y, hy, hd⟩ := onWindow L g hg x
  obtain ⟨hz, hz'⟩ := hc y
  have hy' := congrArg (E B) hz'
  rw [map_sub, fromWindow L h hb, hd] at hy'
  change (T L n * E B) (a y) - E B (a ((T L n * E G) x)) = E B (C y) at hy'
  rw [hy] at hy'
  exact hy'

/-- Center the two bounded restrictions at opposite endpoints. The two
error terms each cost at most (n - R) times the block norm. -/
private theorem blockBound {B G : Set ℝ} (h : MeasurableSet B) (g : MeasurableSet G)
    {n : ℕ} (hb : B ⊆ win n) (hg : G ⊆ win n)
    {a C : H →L[ℂ] H} (hc : Triple.Spec.BoundedCommutator (D L) a C)
    {R c d : ℝ} (hr : 0 < R) (hn : R ≤ (n : ℝ)) (sep : |c - d| = 2 * n)
    (hs : ∀ r ∈ B, |r - c| ≤ n - R) (ht : ∀ r ∈ G, |r - d| ≤ n - R) :
    ‖E B * a * E G‖ ≤ ‖C‖ / (2 * R) := by
  let X := E B * a * E G
  let U := T L n * E B
  let V := T L n * E G
  have hx : E B * X = X := by unfold X; rw [← mul_assoc, ← mul_assoc, idem h]
  have hy : X * E G = X := by unfold X; rw [mul_assoc, idem g]
  have he : U * X - X * V = E B * C * E G := compressed L h g hb hg hc
  have eq : ((c : ℂ) - (d : ℂ)) • X = E B * C * E G -
      (U - (c : ℂ) • E B) * X + X * (V - (d : ℂ) • E G) := by
    rw [← he, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hx, hy, sub_smul]
    abel
  have h1 : ‖E B * C * E G‖ ≤ ‖C‖ := by
    calc
      _ ≤ ‖E B * C‖ * ‖E G‖ := norm_mul_le _ _
      _ ≤ (1 * ‖C‖) * 1 := mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (projBound h) (norm_nonneg _)))
        (projBound g) (norm_nonneg _) (by positivity)
      _ = _ := by simp
  have h2 := (norm_mul_le (U - (c : ℂ) • E B) X).trans
    (mul_le_mul_of_nonneg_right (shifted L h hb (sub_nonneg.mpr hn) hs) (norm_nonneg X))
  have h3 := (norm_mul_le X (V - (d : ℂ) • E G)).trans
    (mul_le_mul_of_nonneg_left (shifted L g hg (sub_nonneg.mpr hn) ht) (norm_nonneg X))
  have hu : 2 * (n : ℝ) * ‖X‖ ≤ ‖C‖ + (n - R) * ‖X‖ + ‖X‖ * (n - R) := by
    rw [← sep, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← norm_smul, eq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
  change ‖X‖ ≤ _
  apply (le_div_iff₀ (by positivity : 0 < 2 * R)).mpr
  linarith only [hu]

/-- Strong convergence on each fixed vector suffices since the left
cutoffs are contractions. -/
private theorem passLimit (X : H →L[ℂ] H) {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ᶠ n in atTop, ‖E (win n) * X * E (win n)‖ ≤ b) : ‖X‖ ≤ b := by
  obtain ⟨⟨L'⟩,_⟩ := realizationLaws E
  have ht (x : H) : Tendsto (fun n => E (win n) x) atTop (𝓝 x) :=
    (UnboundedSpectral.cutoffs L' Complex.ofReal Complex.measurable_ofReal).1 x
  apply X.opNorm_le_bound hb
  intro x
  have lim := (tendsto_const_nhds (x := b * ‖x‖)).add
    ((tendsto_const_nhds (x := X x)).sub ((X.continuous.tendsto x).comp (ht x))).norm
  rw [sub_self, norm_zero, add_zero] at lim
  refine le_of_tendsto_of_tendsto (ht (X x)).norm lim ?_
  filter_upwards [he] with n hn
  let P := E (win n)
  have eq : P (X x) = (P * X * P) x + P (X x - X (P x)) := by
    change P (X x) = P (X (P x)) + P (X x - X (P x))
    rw [map_sub, add_comm, sub_add_cancel]
  change ‖P (X x)‖ ≤ b * ‖x‖ + ‖X x - X (P x)‖
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add
    (((P * X * P).le_opNorm x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) ?_)
  exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (projBound (mw n)) (norm_nonneg _)).trans (one_mul _).le)

private theorem both {a C : H →L[ℂ] H} (hc : Triple.Spec.BoundedCommutator (D L) a C)
    (R : ℝ) (hr : 0 < R) :
    ‖E (Ici R) * a * E (Iic (-R))‖ ≤ ‖C‖ / (2 * R) ∧
    ‖E (Iic (-R)) * a * E (Ici R)‖ ≤ ‖C‖ / (2 * R) := by
  have aux : ∀ᶠ n : ℕ in atTop,
      ‖E (win n) * (E (Ici R) * a * E (Iic (-R))) * E (win n)‖ ≤ ‖C‖ / (2 * R) ∧
      ‖E (win n) * (E (Iic (-R)) * a * E (Ici R)) * E (win n)‖ ≤ ‖C‖ / (2 * R) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
    have hp : ∀ r ∈ win n ∩ Ici R, |r - (n : ℝ)| ≤ n - R := by
      rintro r ⟨hx,hy⟩
      change ‖Complex.ofReal r‖ ≤ (n : ℝ) at hx
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at hx
      change R ≤ r at hy
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hm : ∀ r ∈ win n ∩ Iic (-R), |r - -(n : ℝ)| ≤ n - R := by
      rintro r ⟨hx,hy⟩
      change ‖Complex.ofReal r‖ ≤ (n : ℝ) at hx
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at hx
      change r ≤ -R at hy
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have sep : |(n : ℝ) - -(n : ℝ)| = 2 * n := by
      rw [sub_neg_eq_add, abs_of_nonneg (by positivity), two_mul]
    have mp := (mw n).inter (measurableSet_Ici (a := R))
    have mm := (mw n).inter (measurableSet_Iic (a := -R))
    have rearr (B G : Set ℝ) (h : MeasurableSet B) (g : MeasurableSet G) :
        E (win n) * (E B * a * E G) * E (win n) =
          E (win n ∩ B) * a * E (win n ∩ G) := by
      rw [← mul_assoc, ← mul_assoc, E.inter _ _ (mw n) h, mul_assoc _ (E G),
        E.inter _ _ g (mw n), inter_comm G]
    rw [rearr _ _ measurableSet_Ici measurableSet_Iic, rearr _ _ measurableSet_Iic measurableSet_Ici]
    exact ⟨blockBound L mp mm inter_subset_left inter_subset_left hc hr hn sep hp hm,
      blockBound L mm mp inter_subset_left inter_subset_left hc hr hn
        ((abs_sub_comm _ _).trans sep) hm hp⟩
  exact ⟨passLimit _ (by positivity) (aux.mono fun _ h => h.1),
    passLimit _ (by positivity) (aux.mono fun _ h => h.2)⟩

theorem estimates : Spec.estimates.{u,v} := by
  intro A _ _ _ _ H _ _ _ π op h E he
  obtain ⟨⟨L⟩,hl⟩ := realizationLaws E
  have eq : D L = op := ((hl L).2.2 Complex.ofReal Complex.measurable_ofReal).trans he
  clear he
  subst op
  exact ⟨finiteWindow L h.2.2.1, fun _ _ hc => both L hc⟩

end IndexGeometry.AN10.SpectralTails
