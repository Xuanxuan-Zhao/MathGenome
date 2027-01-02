import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.LiYauInteriorRegularity
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter Topology MeasureTheory
noncomputable section
namespace IndexGeometry.GEO12.LiYau.Interior

variable {X : Type} {D : Set ℝ} {u v : ℝ → X → ℝ}

def level (v : ℝ → X → ℝ) (n : ℕ) : Set ℝ := {t | ∀ x, |v t x| ≤ n}
def good (v : ℝ → X → ℝ) := ⋃ n, interior (level v n)

/-- A relative Baire argument on the complement of the good times. -/
theorem cover (hD : IsOpen D) (hb : ∀ t ∈ D, ∃ n, t ∈ level v n)
    (hc : ∀ n, IsClosed ((Subtype.val : D → ℝ) ⁻¹' level v n))
    (propagate : ∀ (n : ℕ) (a b : ℝ), Icc a b ⊆ D → a < b → a ∈ level v n →
      Ioo a b ⊆ good v → b ∈ level v n) :
    D ⊆ good v := by
  have bm {n m : ℕ} (hn : n ≤ m) : level v n ⊆ level v m :=
    fun _ h x => (h x).trans (Nat.cast_le.mpr hn)
  let G := good v
  have hG : IsOpen G := isOpen_iUnion fun _ => isOpen_interior
  let K := D ∩ Gᶜ
  have hK : IsLocallyClosed K := ⟨_,_,hD,hG.isClosed_compl,rfl⟩
  let : LocallyCompactSpace K := hK.locallyCompactSpace
  intro z hz
  by_contra hbad
  let : Nonempty K := ⟨⟨z,hz,hbad⟩⟩
  let S := fun n => (Subtype.val : K → ℝ) ⁻¹' level v n
  have hS (n : ℕ) : IsClosed (S n) :=
    (hc n).preimage (show Continuous (fun t : K => (⟨t.val,t.property.1⟩ : D)) from
      continuous_subtype_val.subtype_mk _)
  have he : ⋃ n, S n = univ := eq_univ_of_forall fun t => mem_iUnion.mpr (hb t.val t.property.1)
  obtain ⟨n,t,ht⟩ := nonempty_interior_of_iUnion_of_closed hS he
  have hh : level v n ∈ 𝓝[K] t.val :=
    preimage_coe_mem_nhds_subtype.mp (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hh
  obtain ⟨l,b,ht',hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hU (hD.mem_nhds t.property.1))
  obtain ⟨a,hla,hat⟩ := exists_between ht'.1
  obtain ⟨m,hm⟩ := hb a (hI ⟨hla,hat.trans ht'.2⟩).2
  apply t.property.2
  refine mem_iUnion.mpr ⟨max n m,mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Ioo_mem_nhds hat ht'.2) ?_)⟩
  intro r hr
  let T := insert a (Icc a r ∩ Gᶜ)
  have htC : IsCompact T := (isCompact_Icc.inter_right hG.isClosed_compl).insert _
  obtain ⟨w,hw,hw'⟩ := htC.exists_isGreatest ⟨a,mem_insert _ _⟩
  have hwI : w ∈ Icc a r := by
    rcases hw with h|h
    · exact h.symm ▸ left_mem_Icc.mpr hr.1.le
    exact h.1
  have hwr : Icc w r ⊆ Ioo l b :=
    fun _ h => ⟨(hla.trans_le hwI.1).trans_le h.1,h.2.trans_lt hr.2⟩
  have hwB : w ∈ level v (max n m) := by
    rcases hw with h|h
    · exact h.symm ▸ bm (le_max_right _ _) hm
    have hU' := hI (hwr (left_mem_Icc.mpr hwI.2))
    exact bm (le_max_left _ _) (hsub ⟨hU'.1,hU'.2,h.2⟩)
  rcases hwI.2.eq_or_lt with eq|lt
  · exact eq ▸ hwB
  apply propagate _ w r (fun _ h => (hI (hwr h)).2) lt hwB
  intro q hq
  by_contra hq'
  exact hq.1.not_ge (hw' (mem_insert_of_mem _ ⟨⟨hwI.1.trans hq.1.le,hq.2.le⟩,hq'⟩))

/-- Compare to a frozen slice and then compare two translates. The second
comparison is only needed up to the time when the leading translate reaches b. -/
theorem propagate_deriv {a b N : ℝ} (hab : a < b)
    (hd : ∀ x, HasDerivAt (fun t => u t x) (v b x) b)
    (frozen : ∀ h : ℝ, 0 < h → h < b-a → ∀ x, |u (a+h) x - u a x| ≤ N*h)
    (shift : ∀ h : ℝ, 0 < h → h < b-a →
      (∀ x, |u (a+h) x - u a x| ≤ N*h) → ∀ x, |u b x - u (b-h) x| ≤ N*h) :
    ∀ x, |v b x| ≤ N := by
  intro x
  apply le_of_tendsto (hd x).tendsto_slope_zero_left.abs
  filter_upwards [Ioo_mem_nhdsLT (show a-b < 0 by linarith)] with r hr
  obtain ⟨hr₁,hr₂⟩ := hr
  have h₁ : 0 < -r := neg_pos.mpr hr₂
  have h₂ : -r < b-a := by linarith
  have h := shift (-r) h₁ h₂ (frozen _ h₁ h₂) x
  rw [sub_neg_eq_add, abs_sub_comm] at h
  rw [smul_eq_mul, abs_mul, abs_inv, abs_of_neg hr₂, inv_mul_le_iff₀ h₁, mul_comm]
  exact h

section Measure
variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

omit [CompactSpace X] in
/-- Separate continuity and a uniform bound suffice, even at the ends of a gap. -/
lemma integral_cont {B : ℝ} (hc : ∀ t ∈ D, Continuous (u t))
    (ht : ∀ x, ContinuousOn (fun t => u t x) D)
    (hb : ∀ t ∈ D, ∀ x, |u t x| ≤ B) :
    ContinuousOn (fun t => ∫ x, u t x ∂μ) D := by
  apply continuousOn_of_dominated (bound := fun _ => B)
  · exact fun t h => (hc t h).aestronglyMeasurable
  · exact fun t h => ae_of_all _ fun x => by simpa using hb t h x
  · exact integrable_const _
  · exact ae_of_all _ ht

/-- Differentiate only on a neighborhood with a common derivative bound. -/
lemma integral_deriv {t : ℝ} (hg : t ∈ good v) (hD : D ∈ 𝓝 t)
    (hc : ∀ r ∈ D, Continuous (u r)) (hv : Continuous (v t))
    (hd : ∀ r ∈ D, ∀ x, HasDerivAt (fun s => u s x) (v r x) r) :
    HasDerivAt (fun s => ∫ x, u s x ∂μ) (∫ x, v t x ∂μ) t := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hg
  have hs := inter_mem hD (mem_interior_iff_mem_nhds.mp hn)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := u) (F' := v) (bound := fun _ => (n : ℝ)) hs
    (eventually_of_mem hD fun r hr => (hc r hr).aestronglyMeasurable)
    ((hc t (mem_of_mem_nhds hD)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hv.aestronglyMeasurable
    (ae_of_all _ fun x r hr => by simpa using (show r ∈ level v n from hr.2) x)
    (integrable_const _) (ae_of_all _ fun x r hr => hd r hr.1 x)).2

open Real (smoothTransition)

def penalty (z : ℝ) := ∫ s in (0:ℝ)..z, smoothTransition s

lemma penalty_deriv (z : ℝ) : HasDerivAt penalty (smoothTransition z) z :=
  intervalIntegral.integral_hasDerivAt_right (smoothTransition.continuous.intervalIntegrable _ _)
    smoothTransition.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    smoothTransition.continuousAt

lemma penalty_zero {z : ℝ} (hz : z ≤ 0) : penalty z = 0 := by
  unfold penalty
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hz]
  have he : ∫ s in Ioc z 0, smoothTransition s = ∫ _s in Ioc z 0, (0:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc fun _ hs => smoothTransition.zero_of_nonpos hs.2
  rw [he]
  simp

lemma penalty_pos {z : ℝ} (hz : 0 < z) : 0 < penalty z :=
  intervalIntegral.integral_pos hz smoothTransition.continuous.continuousOn
    (fun s _ => smoothTransition.nonneg s)
    ⟨z,right_mem_Icc.mpr hz.le,smoothTransition.pos_of_pos hz⟩

lemma penalty_nonneg (z : ℝ) : 0 ≤ penalty z := by
  rcases le_or_gt z 0 with h|h
  · exact (penalty_zero h).ge
  · exact (penalty_pos h).le

variable [μ.IsOpenPosMeasure]

/-- The dissipation condition involves a single spatial slice. Uniform
control of the time derivative is required only locally in the open interval. -/
theorem compare {a b B : ℝ} (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, Continuous (u t))
    (ht : ∀ x, ContinuousOn (fun t => u t x) (Icc a b))
    (hb : ∀ t ∈ Icc a b, ∀ x, |u t x| ≤ B)
    (hv : ∀ t ∈ Ioo a b, Continuous (v t))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x) (v t x) t)
    (hg : Ioo a b ⊆ good v)
    (hs : ∀ t ∈ Ioo a b, (∫ x, smoothTransition (u t x) * v t x ∂μ) ≤ 0)
    (ha : ∀ x, u a x ≤ 0) : ∀ x, u b x ≤ 0 := by
  let f := fun t x => penalty (u t x)
  let w := fun t x => smoothTransition (u t x) * v t x
  let E := fun t => ∫ x, f t x ∂μ
  have hp : Continuous penalty := continuous_iff_continuousAt.mpr fun z =>
    (penalty_deriv z).continuousAt
  have hf : ∀ t ∈ Icc a b, Continuous (f t) := fun t h => hp.comp (hc t h)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hp.continuousOn
  have hE : ContinuousOn E (Icc a b) := integral_cont (B := C) hf
    (fun x => hp.comp_continuousOn (ht x))
    fun t h x => by simpa [f] using hC (u t x) (abs_le.mp (hb t h x))
  have hE' (t) (h : t ∈ Ioo a b) : HasDerivAt E (∫ x, w t x ∂μ) t := by
    apply integral_deriv (u := f) (v := w) _ (isOpen_Ioo.mem_nhds h)
    · exact fun r hr => hf r (Ioo_subset_Icc_self hr)
    · exact (smoothTransition.continuous.comp (hc _ (Ioo_subset_Icc_self h))).mul (hv t h)
    · exact fun r hr x => (penalty_deriv _).comp r (hd r hr x)
    · obtain ⟨n,hn⟩ := mem_iUnion.mp (hg h)
      apply mem_iUnion.mpr
      refine ⟨n,interior_mono (s := level v n) ?_ hn⟩
      intro r hr x
      dsimp [w]
      rw [abs_mul,abs_of_nonneg (smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans (hr x)
  have hm : AntitoneOn E (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hE
    · rw [interior_Icc]
      exact fun t h => (hE' t h).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t h
      rw [(hE' t h).deriv]
      exact hs t h
  have hz : E a = 0 := by
    have he : f a = fun _ => 0 := funext fun x => penalty_zero (ha x)
    simp [E,he]
  intro x
  by_contra! hx
  have hfb := hf b (right_mem_Icc.mpr hab)
  have hpos : 0 < E b := integral_pos_of_integrable_nonneg_nonzero hfb
    (hfb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y => penalty_nonneg _) (x := x) (penalty_pos hx).ne'
  exact hpos.not_ge ((hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab).trans_eq hz)

/-- Spatial integration by parts against a monotone function of a difference. -/
def Dissipates (μ : Measure X) (D : Set ℝ) (u v : ℝ → X → ℝ) :=
  ∀ t ∈ D, ∀ s ∈ D, ∀ c : ℝ,
    (∫ x, smoothTransition (u t x - u s x - c) * (v t x - v s x) ∂μ) ≤ 0

lemma compare_pair {a b B : ℝ} {p q c : ℝ → ℝ} {w : ℝ → X → ℝ}
    (hab : a ≤ b) (hc : ∀ t ∈ D, Continuous (u t))
    (hv : ∀ t ∈ D, Continuous (v t))
    (ht : ∀ x, ContinuousOn (fun t => u t x) D)
    (hb : ∀ t ∈ D, ∀ x, |u t x| ≤ B)
    (hs : Dissipates μ D u v)
    (hp : ContinuousOn p (Icc a b)) (hpD : MapsTo p (Icc a b) D)
    (hq : ContinuousOn q (Icc a b)) (hqD : MapsTo q (Icc a b) D)
    (hcc : Continuous c)
    (hw : ∀ t ∈ Ioo a b, Continuous (w t))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u (p r) x - u (q r) x - c r) (w t x) t)
    (hg : Ioo a b ⊆ good w)
    (hle : ∀ t ∈ Ioo a b, ∀ x, w t x ≤ v (p t) x - v (q t) x)
    (ha : ∀ x, u (p a) x - u (q a) x ≤ c a) :
    ∀ x, u (p b) x - u (q b) x ≤ c b := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcc.continuousOn
  let z := fun t x => u (p t) x - u (q t) x - c t
  have hz (t) (h : t ∈ Icc a b) : Continuous (z t) :=
    ((hc _ (hpD h)).sub (hc _ (hqD h))).sub continuous_const
  intro x
  apply sub_nonpos.mp
  refine compare (μ := μ) (B := B+B+C) (u := z) hab hz
    (fun y => (((ht y).comp hp hpD).sub ((ht y).comp hq hqD)).sub hcc.continuousOn)
    ?_ hw hd hg ?_ (fun y => sub_nonpos.mpr (ha y)) x
  · intro t h y
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hb _ (hpD h) y) (hb _ (hqD h) y))) (by simpa using hC t h))
  · intro t h
    have hi := Ioo_subset_Icc_self h
    have hf := smoothTransition.continuous.comp (hz t hi)
    apply le_trans _ (hs _ (hpD hi) _ (hqD hi) (c t))
    exact integral_mono
      ((hf.mul (hw _ h)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hf.mul ((hv _ (hpD hi)).sub (hv _ (hqD hi)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (fun y => mul_le_mul_of_nonneg_left (hle _ h y) (smoothTransition.nonneg _))

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma good_sub {w : ℝ → X → ℝ} {p q : ℝ → ℝ} {t : ℝ} (hp : ContinuousAt p t) (hq : ContinuousAt q t)
    (hpt : p t ∈ good v) (hqt : q t ∈ good w) :
    t ∈ good (fun r x => v (p r) x - w (q r) x) := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hpt
  obtain ⟨m,hm⟩ := mem_iUnion.mp hqt
  refine mem_iUnion.mpr ⟨n+m,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hp (mem_interior_iff_mem_nhds.mp hn),hq (mem_interior_iff_mem_nhds.mp hm)]
    with r hr hs
  intro x
  rw [Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (hr x) (hs x))

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
lemma good_const (c : ℝ) (t : ℝ) : t ∈ good (fun _ (_ : X) => c) := by
  obtain ⟨n,hn⟩ := exists_nat_gt |c|
  exact mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr (Eventually.of_forall fun _ _ => hn.le)⟩

set_option maxHeartbeats 1200000 in
theorem propagate {a b B : ℝ} {n : ℕ}
    (hc : ∀ t ∈ D, Continuous (u t)) (hv : ∀ t ∈ D, Continuous (v t))
    (hd : ∀ t ∈ D, ∀ x, HasDerivAt (fun r => u r x) (v t x) t)
    (hb : ∀ t ∈ D, ∀ x, |u t x| ≤ B) (hs : Dissipates μ D u v)
    (hD : Icc a b ⊆ D) (hab : a < b) (ha : a ∈ level v n)
    (hg : Ioo a b ⊆ good v) : b ∈ level v n := by
  have ht (x : X) : ContinuousOn (fun t => u t x) D :=
    fun t h => (hd t h x).continuousAt.continuousWithinAt
  have haD := hD (left_mem_Icc.mpr hab.le)
  apply propagate_deriv hab (hd b (hD (right_mem_Icc.mpr hab.le)))
  · intro h hh hh' x
    have hi : Icc a (a+h) ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith)
    have hj : Ioo a (a+h) ⊆ Ioo a b := Ioo_subset_Ioo le_rfl (by linarith)
    have hp : MapsTo id (Icc a (a+h)) D := hi.trans hD
    have hq : MapsTo (fun _ => a) (Icc a (a+h)) D := fun _ _ => haD
    let c := fun r : ℝ => (n:ℝ)*(r-a)
    have dc (t) : HasDerivAt c (n:ℝ) t := by
      simpa [c] using (((hasDerivAt_id' t).sub_const a).const_mul (n:ℝ))
    have hca : c a = 0 := by simp [c]
    have hcb : c (a+h) = (n:ℝ)*h := by simp [c]
    have hi' : a ≤ a+h := by linarith
    have h₁ := compare_pair hi' hc hv ht hb hs continuousOn_id hp continuousOn_const hq
      (c := c) (w := fun t y => v t y - n) (by unfold c; fun_prop)
      (fun t h => (hv t (hD (Ioo_subset_Icc_self (hj h)))).sub continuous_const)
      (fun t h y => ((hd t (hD (Ioo_subset_Icc_self (hj h))) y).sub_const (u a y)).sub (dc t))
      (fun t h => good_sub (v := v) (w := fun _ _ => (n:ℝ)) (p := id) (q := id) (t := t) continuousAt_id continuousAt_id
        (hg (hj h)) (good_const (n:ℝ) t))
      (fun t _ y => sub_le_sub_left (abs_le.mp (ha y)).2 _)
      (fun y => by simp [hca]) x
    have h₂ := compare_pair hi' hc hv ht hb hs continuousOn_const hq continuousOn_id hp
      (c := c) (w := fun t y => -v t y - n) (by unfold c; fun_prop)
      (fun t h => (hv t (hD (Ioo_subset_Icc_self (hj h)))).neg.sub continuous_const)
      (fun t h y => ((hd t (hD (Ioo_subset_Icc_self (hj h))) y).const_sub (u a y)).sub (dc t))
      (by
        intro t ht'
        have g := good_sub (v := fun _ _ => (0:ℝ)) (w := v) (p := id) (q := id) (t := t) continuousAt_id continuousAt_id
          (good_const (X := X) (0:ℝ) t) (hg (hj ht'))
        have g' := good_sub (v := fun r x => 0 - v r x) (w := fun _ _ => (n:ℝ)) (p := id) (q := id) (t := t) continuousAt_id continuousAt_id g
          (good_const (n:ℝ) t)
        simpa using g')
      (fun t _ y => by simp only [id]; linarith [(abs_le.mp (ha y)).1])
      (fun y => by simp [hca]) x
    simp only [id,hcb] at h₁ h₂
    exact abs_le.mpr ⟨by linarith,h₁⟩
  · intro h hh hh' h₀ x
    let p := fun t : ℝ => t+h
    have cp : Continuous p := by unfold p; fun_prop
    have hi : Icc a (b-h) ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith)
    have hj : Ioo a (b-h) ⊆ Ioo a b := Ioo_subset_Ioo le_rfl (by linarith)
    have hp : MapsTo p (Icc a (b-h)) D := by
      intro t ht'
      obtain ⟨h₁,h₂⟩ := ht'
      exact hD ⟨by dsimp [p]; linarith,by dsimp [p]; linarith⟩
    have hp' : MapsTo p (Ioo a (b-h)) (Ioo a b) := by
      intro t ht'
      obtain ⟨h₁,h₂⟩ := ht'
      exact ⟨by dsimp [p]; linarith,by dsimp [p]; linarith⟩
    have hq : MapsTo id (Icc a (b-h)) D := hi.trans hD
    have dp (t) (h' : t ∈ Ioo a (b-h)) (y : X) :
        HasDerivAt (fun r => u (p r) y) (v (p t) y) t := by
      simpa [Function.comp_def,p] using (hd _ (hp (Ioo_subset_Icc_self h')) y).comp t
        ((hasDerivAt_id' t).add_const h)
    have hi' : a ≤ b-h := by linarith
    have h₁ := compare_pair hi' hc hv ht hb hs cp.continuousOn hp continuousOn_id hq
      (c := fun _ => (n:ℝ)*h) (w := fun t y => v (p t) y - v t y) continuous_const
      (fun t h => (hv _ (hp (Ioo_subset_Icc_self h))).sub (hv _ (hq (Ioo_subset_Icc_self h))))
      (fun t h y => ((dp t h y).sub (hd _ (hq (Ioo_subset_Icc_self h)) y)).sub_const _)
      (fun t h => good_sub (v := v) (w := v) (p := p) (q := id) (t := t) cp.continuousAt continuousAt_id (hg (hp' h)) (hg (hj h)))
      (fun _ _ _ => le_rfl) (fun y => (abs_le.mp (h₀ y)).2) x
    have h₂ := compare_pair hi' hc hv ht hb hs continuousOn_id hq cp.continuousOn hp
      (c := fun _ => (n:ℝ)*h) (w := fun t y => v t y - v (p t) y) continuous_const
      (fun t h => (hv _ (hq (Ioo_subset_Icc_self h))).sub (hv _ (hp (Ioo_subset_Icc_self h))))
      (fun t h y => ((hd _ (hq (Ioo_subset_Icc_self h)) y).sub (dp t h y)).sub_const _)
      (fun t h => good_sub (v := v) (w := v) (p := id) (q := p) (t := t) continuousAt_id cp.continuousAt (hg (hj h)) (hg (hp' h)))
      (fun _ _ _ => le_rfl) (fun y => by dsimp [p]; linarith [(abs_le.mp (h₀ y)).1]) x
    simp only [p,id,sub_add_cancel] at h₁ h₂
    exact abs_le.mpr ⟨by linarith,h₁⟩

def test (v : ℝ → X → ℝ) (s σ C : ℝ) (x : X) :=
  smoothTransition (σ * v s x - C)

/-- Move the Laplacian onto a fixed smooth test function. Only continuity
of the resulting spatial function is used here. -/
def Duality (μ : Measure X) (D : Set ℝ) (u v : ℝ → X → ℝ) :=
  ∀ s ∈ D, ∀ σ C : ℝ, ∃ f : X → ℝ, Continuous f ∧ ∀ r ∈ D,
    (∫ x, test v s σ C x * v r x ∂μ) = ∫ x, f x * u r x ∂μ

set_option maxHeartbeats 600000 in
theorem closed_level {B : ℝ} (hc : ∀ t ∈ D, Continuous (u t))
    (hv : ∀ t ∈ D, Continuous (v t)) (ht : ∀ x, ContinuousOn (fun t => u t x) D)
    (hb : ∀ t ∈ D, ∀ x, |u t x| ≤ B) (hd : Duality μ D u v) (n : ℕ) :
    IsClosed ((Subtype.val : D → ℝ) ⁻¹' level v n) := by
  let F := fun (s : D) σ (r : D) => ∫ x, test v s σ n x * (σ * v r x - n) ∂μ
  have htst (s : D) (σ : ℝ) : Continuous (test v s σ n) :=
    smoothTransition.continuous.comp ((continuous_const.mul (hv _ s.property)).sub continuous_const)
  have he : (Subtype.val : D → ℝ) ⁻¹' level v n =
      ⋂ s : D, ⋂ σ : ℝ, ⋂ (_ : |σ| ≤ 1), {r | F s σ r ≤ 0} := by
    ext r
    simp only [mem_preimage,mem_iInter,mem_ofPred_eq]
    constructor
    · intro hr s σ hσ
      apply integral_nonpos
      intro x
      apply mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _)
      apply sub_nonpos.mpr
      exact (le_abs_self _).trans (by rw [abs_mul]; exact
        (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (hr x))
    · intro h x
      have aux (σ : ℝ) (hσ : |σ| ≤ 1) : σ * v r x ≤ n := by
        by_contra! hx
        have hcont := (htst r σ).mul (((continuous_const (y := σ)).mul (hv _ r.property)).sub
          (continuous_const (y := (n:ℝ))))
        apply (h r σ hσ).not_gt
        refine integral_pos_of_integrable_nonneg_nonzero hcont
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_ (x := x) ?_
        · intro y
          change 0 ≤ smoothTransition (σ * v r y - n) * (σ * v r y - n)
          rcases le_or_gt (σ * v r y - n) 0 with h'|h'
          · rw [smoothTransition.zero_of_nonpos h',zero_mul]
          exact mul_nonneg (smoothTransition.nonneg _) h'.le
        · exact (mul_pos (smoothTransition.pos_of_pos (sub_pos.mpr hx)) (sub_pos.mpr hx)).ne'
      have h₁ := aux 1 (by simp)
      have h₂ := aux (-1) (by simp)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [he]
  refine isClosed_iInter fun s => isClosed_iInter fun σ => isClosed_iInter fun _ =>
    isClosed_le ?_ continuous_const
  obtain ⟨f,hf,hf'⟩ := hd _ s.property σ n
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hcont : ContinuousOn (fun r => ∫ x, f x * u r x ∂μ) D := by
    refine integral_cont (u := fun r x => f x * u r x) (B := max C 0 * B)
      (fun r hr => hf.mul (hc _ hr)) (fun x => continuousOn_const.mul (ht x)) ?_
    intro r hr x
    rw [abs_mul]
    exact mul_le_mul (by simpa using (hC x (mem_univ _)).trans (le_max_left C 0))
      (hb _ hr x) (abs_nonneg _) (le_max_right _ _)
  have eq : F s σ = fun r : D => σ * (∫ x, f x * u r x ∂μ) -
      ∫ x, test v s σ n x * n ∂μ := by
    funext r
    rw [← hf' _ r.property, ← integral_const_mul, ← integral_sub]
    · apply integral_congr_ae
      exact ae_of_all _ fun x => by ring
    · exact (continuous_const.mul ((htst s σ).mul (hv _ r.property))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((htst s σ).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [eq]
  exact (continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp hcont)).sub continuous_const

theorem derivative_locally_bounded {B : ℝ} (hD : IsOpen D)
    (hc : ∀ t ∈ D, Continuous (u t)) (hv : ∀ t ∈ D, Continuous (v t))
    (hd : ∀ t ∈ D, ∀ x, HasDerivAt (fun r => u r x) (v t x) t)
    (hb : ∀ t ∈ D, ∀ x, |u t x| ≤ B) (hs : Dissipates μ D u v)
    (hdual : Duality μ D u v) : D ⊆ good v := by
  refine cover hD ?_ (closed_level hc hv
    (fun x t h => (hd t h x).continuousAt.continuousWithinAt) hb hdual)
    (fun _ _ _ => propagate hc hv hd hb hs)
  intro t h
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hv _ h).continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact ⟨n,fun x => by simpa using (hC x (mem_univ _)).trans hn.le⟩

end Measure

theorem joint_continuous [TopologicalSpace X] {t : ℝ} {x : X}
    (hD : D ∈ 𝓝 t) (hc : Continuous (u t))
    (hd : ∀ r ∈ D, ∀ y, HasDerivAt (fun s => u s y) (v r y) r)
    (hg : t ∈ good v) : ContinuousAt (Function.uncurry u) (t,x) := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hg
  obtain ⟨a,b,ht,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hD (mem_interior_iff_mem_nhds.mp hn))
  have he : Tendsto (fun p : ℝ × X => (n:ℝ) * ‖p.1 - t‖) (𝓝 (t,x)) (𝓝 0) := by
    simpa using (show Continuous (fun p : ℝ × X => (n:ℝ) * ‖p.1 - t‖) by fun_prop).tendsto (t,x)
  have hz : Tendsto (fun p : ℝ × X => u p.1 p.2 - u t p.2) (𝓝 (t,x)) (𝓝 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [continuousAt_fst (isOpen_Ioo.mem_nhds ht)] with p hp
    exact (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => u r p.2) (f' := fun r => v r p.2)
      (fun r h => (hd _ (hi h).1 p.2).hasDerivWithinAt)
      (fun r h => by simpa using (hi h).2 p.2) ht hp
  simpa [Function.uncurry,ContinuousAt] using!
    hz.add ((hc.comp (continuous_snd (X := ℝ))).tendsto (t,x))

open Geometry
variable {M : Manifold} {g : RiemannianMetric M}

open TensorCalculus Transport.Native
open scoped _root_.Manifold ContDiff

lemma gradient_regular {f : M → ℝ} (hf : ScalarOn M univ f) :
    VectorFieldOn M univ (gradient g f) := by
  let α : OneForm M := fun x => (mfderiv M.model 𝓘(ℝ, ℝ) f x).toLinearMap
  apply raised_smooth g (α := α) isOpen_univ
  intro V hV hs X hX
  exact directional_smooth hV (hf.mono hs) hX

lemma laplacian_regular {f : M → ℝ} (hf : ScalarOn M univ f) :
    ScalarOn M univ (laplacian g f) := by
  have h := gradient_regular (g := g) hf
  let A : BilinearField M := fun x =>
    (g.g x).comp (leviLinear g (diff_of_smooth isOpen_univ (mem_univ x) h))
  apply contraction_smooth g A isOpen_univ
  intro V hv hs Y Z hy hz
  exact g.smooth V hv _ _ (nabla_smooth g hv hy (h.mono hs)) hz

def window (u : ℝ → M → ℝ) (n : ℕ) :=
  Ioi (0:ℝ) ∩ interior {r : ℝ | ∀ y : M, u r y ≤ (n : ℝ)}

local instance meas (M : Manifold) : MeasurableSpace M := borel M
local instance opens (M : Manifold) : OpensMeasurableSpace M := ⟨le_rfl⟩

theorem bounded_window {u : ℝ → M → ℝ} (hM : Closed M)
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    (n : ℕ) (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hs : Dissipates μ (window u n) u (fun t => laplacian g (u t)))
    (hdual : Duality μ (window u n) u (fun t => laplacian g (u t))) :
    window u n ⊆ good (fun t => laplacian g (u t)) ∧
    ∀ t ∈ window u n, ∀ x, ContinuousAt (Function.uncurry u) (t,x) := by
  let : CompactSpace M := hM.1
  have ho : IsOpen (window u n) := isOpen_Ioi.inter isOpen_interior
  have hc (t) (h : t ∈ window u n) : Continuous (u t) :=
    continuousOn_univ.mp (hu _ h.1).1.continuousOn
  have hg := derivative_locally_bounded (B := (n:ℝ)) ho hc
    (fun t h => continuousOn_univ.mp (laplacian_regular (g := g) (hu t h.1).1).continuousOn) (fun t h => (hu t h.1).2)
    (fun t h x => by
      rw [abs_of_pos (hp t h.1 x)]
      exact (interior_subset h.2) x) hs hdual
  exact ⟨hg,fun t h _ => joint_continuous (ho.mem_nhds h) (hc t h)
    (fun r hr => (hu r hr.1).2) (hg h)⟩


def Green (g : RiemannianMetric M) (μ : Measure M) :=
  ∀ f h : M → ℝ, ScalarOn M univ f → ScalarOn M univ h →
    (∫ x, h x * laplacian g f x ∂μ) =
    -(∫ x, g.g x (gradient g f x) (gradient g h x) ∂μ)

open Real (smoothTransition)
lemma test_regular {f : M → ℝ} (hf : ScalarOn M univ f) :
    ScalarOn M univ (smoothTransition ∘ f) := by
  intro x hx
  exact ((smoothTransition.contDiffAt (n := ⊤)).contMDiffAt.comp x
    (hf.contMDiffAt (isOpen_univ.mem_nhds hx))).contMDiffWithinAt

lemma dual_of_green {u : ℝ → M → ℝ} {μ : Measure M}
    (h : Green g μ) (hu : ∀ t ∈ D, ScalarOn M univ (u t)) :
    Duality μ D u (fun t => laplacian g (u t)) := by
  intro s hs σ C
  let k := test (fun t => laplacian g (u t)) s σ C
  have hk : ScalarOn M univ k := test_regular (f := fun x => σ * laplacian g (u s) x - C)
    ((contMDiffOn_const.mul (laplacian_regular (g := g) (hu s hs))).sub contMDiffOn_const)
  refine ⟨laplacian g k, continuousOn_univ.mp (laplacian_regular hk).continuousOn, ?_⟩
  intro r hr
  calc
    _ = -(∫ x, g.g x (gradient g (u r) x) (gradient g k x) ∂μ) := h _ _ (hu r hr) hk
    _ = -(∫ x, g.g x (gradient g k x) (gradient g (u r) x) ∂μ) := by
      congr 1
      exact integral_congr_ae (ae_of_all _ fun x => g.symm _ _ _)
    _ = _ := by
      rw [← h _ _ hk (hu r hr)]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

lemma pairing_gradient (f : M → ℝ) (x : M) (v : Tangent M x) :
    g.g x v (gradient g f x) = d f x v :=
  metricDual M g x (mfderiv M.model 𝓘(ℝ, ℝ) f x).toLinearMap v

lemma transition_sign {f h : M → ℝ} (hf : ScalarOn M univ f) (hh : ScalarOn M univ h)
    (c : ℝ) (x : M) :
    0 ≤ g.g x (gradient g f x - gradient g h x)
      (gradient g (smoothTransition ∘ fun y => f y - h y - c) x) := by
  let F := fun y => f y - h y - c
  let V := gradient g f x - gradient g h x
  have df := diff_scalar_on isOpen_univ (mem_univ x) hf
  have dh := diff_scalar_on isOpen_univ (mem_univ x) hh
  have hk : ScalarOn M univ (fun y => f y - h y) := hf.sub hh
  have dF : DiffScalar x F := diff_scalar_on isOpen_univ (mem_univ x)
    (hk.sub contMDiffOn_const)
  have hV : d F x V = g.g x V V := by
    unfold F
    rw [d_sub (diff_scalar_on isOpen_univ (mem_univ x) hk)
      (show DiffScalar x (fun _ => c) from mdifferentiableAt_const), d_sub df dh]
    have hz : d (fun _ => c) x V = 0 := by simp [d]; rfl
    rw [hz,sub_zero]
    conv_rhs => arg 2; unfold V
    rw [map_sub, pairing_gradient, pairing_gradient]
  have hpos : 0 ≤ g.g x V V := by
    by_cases hz : V = 0
    · simp [hz]
    exact (g.positive x V hz).le
  have hs := (smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (F x)
  rw [pairing_gradient]
  change 0 ≤ d (smoothTransition ∘ F) x V
  unfold d
  rw [mfderiv_comp x hs.mdifferentiableAt dF, mfderiv_eq_fderiv, hs.hasDerivAt.hasFDerivAt.fderiv]
  change 0 ≤ d F x V * deriv smoothTransition (F x)
  rw [hV]
  exact mul_nonneg hpos (smoothTransition.monotone.deriv_nonneg)


lemma dissipation_of_green [CompactSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {u : ℝ → M → ℝ} (h : Green g μ) (hu : ∀ t ∈ D, ScalarOn M univ (u t)) :
    Dissipates μ D u (fun t => laplacian g (u t)) := by
  intro t ht s hs c
  let k := smoothTransition ∘ fun x => u t x - u s x - c
  have hk : ScalarOn M univ k := test_regular (((hu t ht).sub (hu s hs)).sub contMDiffOn_const)
  let A := fun r x => g.g x (gradient g (u r) x) (gradient g k x)
  have hi (r) (hr : r ∈ D) : Integrable (A r) μ :=
    (continuousOn_univ.mp (g.smooth _ isOpen_univ _ _
      (gradient_regular (hu r hr)) (gradient_regular hk)).continuousOn).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hj (r) (hr : r ∈ D) : Integrable (fun x => k x * laplacian g (u r) x) μ :=
    ((continuousOn_univ.mp hk.continuousOn).mul
      (continuousOn_univ.mp (laplacian_regular (g := g) (hu r hr)).continuousOn)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hle : (∫ x, A s x ∂μ) ≤ ∫ x, A t x ∂μ := by
    apply integral_mono (hi s hs) (hi t ht)
    intro x
    have e := transition_sign (g := g) (hu t ht) (hu s hs) c x
    rw [map_sub,LinearMap.sub_apply] at e
    exact sub_nonneg.mp e
  change (∫ x, k x * (laplacian g (u t) x - laplacian g (u s) x) ∂μ) ≤ 0
  simp_rw [mul_sub]
  rw [integral_sub (hj t ht) (hj s hs),h _ _ (hu t ht) hk,h _ _ (hu s hs) hk]
  exact sub_nonpos.mpr (neg_le_neg hle)

open scoped CompactlySupported
open SmoothManifolds P202.ConnectionData P202.GreenData P202.Geometry.DivergenceGreen

set_option maxHeartbeats 1000000 in
theorem green_of_representation (hM : Closed M) {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : ∀ f : C_c(M, ℝ), (∫ x, f x ∂μ) = P202.VolumeData.integral (Transport.metric g) f) :
    Green g μ := by
  let : CompactSpace M := hM.1
  intro f h hf hh
  have hg := gradient_regular (g := g) hf
  let X : P202.ConnectionData.Field M.presentation :=
    ⟨Transport.field (gradient g f), fun x =>
      (Transport.smooth_genome isOpen_univ _).mp hg x (mem_univ x)⟩
  let H : TangentData.GlobalSmooth M.presentation :=
    ⟨h,(mem_globalSmoothAlgebra_iff M.presentation _).mpr fun x =>
      (Support.AtlasComparison.scalars M univ isOpen_univ _).mp hh x (mem_univ x)⟩
  have hb := (Support.Integration.boundary_eq M).trans hM.2
  obtain ⟨F,hF,hzero⟩ := divergence_boundaryless (Transport.metric g) (Transport.connection g)
    (Transport.isLeviCivita g) hb (mulSection H X) isClosed_closure.isCompact
  have hd := Support.Integration.divergenceComparison M g (Transport.metric g)
    (Transport.pairing_eq g) (Transport.connection g) X (gradient g f)
    (fun x v => Transport.pointDerivative_eq g isOpen_univ hg (mem_univ x) v)
  have he (x : M) : F x = g.g x (gradient g f x) (gradient g h x) + h x * laplacian g f x := by
    rw [hF,divergence_product_apply,hd,pairing_gradient]
    exact congrArg (· + h x * laplacian g f x)
      (Support.Integration.derivative M h hh x (gradient g f x))
  have hi : Integrable (fun x => g.g x (gradient g f x) (gradient g h x)) μ :=
    (continuousOn_univ.mp (g.smooth _ isOpen_univ _ _ hg
      (gradient_regular hh)).continuousOn).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => h x * laplacian g f x) μ :=
    ((continuousOn_univ.mp hh.continuousOn).mul
      (continuousOn_univ.mp (laplacian_regular (g := g) hf).continuousOn)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hz := (hμ F).trans hzero
  simp_rw [he] at hz
  rw [integral_add hi hj] at hz
  exact eq_neg_of_add_eq_zero_right hz

open P202.Geometry.RiemannianVolume
open private chartEmbedding chartWeight measure_chart_local chartEmbedding_measurableEmbedding
  chartWeight_continuous from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

set_option maxHeartbeats 1000000 in
theorem exists_green (g : RiemannianMetric M) (hM : Closed M) :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
      (∀ f : C_c(M, ℝ), (∫ x, f x ∂μ) = P202.VolumeData.integral (Transport.metric g) f) ∧
      Green g μ := by
  let : BorelSpace M := ⟨rfl⟩
  let : CompactSpace M := hM.1
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.mp hM.2
  let G := Transport.metric g
  obtain ⟨μ,hr,hfin,he,_⟩ := measure_chart_exists G
  let : IsFiniteMeasure μ := ⟨hfin univ isCompact_univ⟩
  refine ⟨μ,inferInstance,⟨?_⟩,he,green_of_representation hM he⟩
  rintro U hU ⟨x,hx⟩ hz
  let c := Atlas.chart M x
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have hm := M.compatible (chart_mem_atlas _ x)
  let V := (Subtype.val : c.source → M) ⁻¹' U
  have hv : MeasurableSet V := (hU.preimage continuous_subtype_val).measurableSet
  have hz' : μ.comap (Subtype.val : c.source → M) V = 0 :=
    nonpos_iff_eq_zero.mp (le_trans
      (Measure.comap_apply_le _ _ hv.nullMeasurableSet) (measure_mono_null (image_preimage_subset _ _) hz).le)
  rw [measure_chart_local G μ he K c hm] at hz'
  have hpos (p : c.source) : 0 < chartWeight G K c hm p := by
    obtain ⟨eq,lt⟩ := density_coordinates G K c hm p
    exact lt.trans_eq eq.symm
  have hzero : volume.comap (chartEmbedding c) V = 0 :=
    withDensity_absolutelyContinuous'
      (chartWeight_continuous G K c hm).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun p => (ENNReal.ofReal_pos.mpr (hpos p)).ne') hz'
  have emb := chartEmbedding_measurableEmbedding c
  rw [Measure.comap_apply _ emb.injective emb.measurableSet_image' _ hv] at hzero
  let e := extChartAt M.model x
  have hnh : chartEmbedding c '' V ∈ 𝓝 (e x) := by
    have hi : range M.model ∈ 𝓝 (e x) :=
      mem_interior_iff_mem_nhds.mp (show M.model.IsInteriorPoint x from
        BoundarylessManifold.isInteriorPoint)
    rw [← nhdsWithin_eq_nhds.mpr hi]
    unfold e
    rw [← map_extChartAt_nhds]
    apply eventually_map.mpr
    filter_upwards [hU.mem_nhds hx, c.open_source.mem_nhds (show x ∈ c.source from
      mem_chart_source _ _)] with y hy hs
    exact ⟨⟨y,hs⟩,hy,(Support.AtlasComparison.extValue M x y).symm⟩
  exact (Measure.measure_pos_of_mem_nhds volume hnh).ne' hzero


/-- The upper bound on u implies a local two-sided bound on Δu,
and joint continuity, without any endpoint data. -/
theorem local_estimate {u : ℝ → M → ℝ} (hM : Closed M)
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    (t : ℝ) (ht : 0 < t) (hb : ∃ n : ℕ, t ∈ interior {r : ℝ | ∀ y : M, u r y ≤ (n : ℝ)}) :
    (∃ m : ℕ, ∀ᶠ r in 𝓝 t, ∀ y, |laplacian g (u r) y| ≤ m) ∧
      ∀ x : M, ContinuousAt (Function.uncurry u) (t,x) := by
  obtain ⟨n,hn⟩ := hb
  obtain ⟨μ,hfin,hpos,_,hG⟩ := exists_green g hM
  let : CompactSpace M := hM.1
  have hr : ∀ r ∈ window u n, ScalarOn M univ (u r) := fun r h => (hu r h.1).1
  obtain ⟨hgood,hcont⟩ := bounded_window hM hu hp n μ
    (dissipation_of_green hG hr) (dual_of_green hG hr)
  obtain ⟨m,hm⟩ := mem_iUnion.mp (hgood (show t ∈ window u n from ⟨ht,hn⟩))
  exact ⟨⟨m,mem_interior_iff_mem_nhds.mp hm⟩,hcont t ⟨ht,hn⟩⟩


def pair (μ : Measure M) (f h : M → ℝ) := ∫ x, f x * h x ∂μ

lemma pair_comm (μ : Measure M) (f h : M → ℝ) : pair μ f h = pair μ h f :=
  integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

variable {μ : Measure M}

lemma Green.symm (hG : Green g μ) {f h : M → ℝ} (hf : ScalarOn M univ f)
    (hh : ScalarOn M univ h) :
    pair μ (laplacian g f) h = pair μ f (laplacian g h) := by
  rw [pair_comm]
  unfold pair
  rw [hG _ _ hf hh,hG _ _ hh hf]
  exact congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => g.symm _ _ _))

lemma power_regular {f : M → ℝ} (hf : ScalarOn M univ f) (n : ℕ) :
    ScalarOn M univ ((laplacian g)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact laplacian_regular ih

lemma power_pair (hG : Green g μ) {f h : M → ℝ} (hf : ScalarOn M univ f)
    (hh : ScalarOn M univ h) (m n : ℕ) :
    pair μ ((laplacian g)^[m] f) ((laplacian g)^[n] h) =
      pair μ f ((laplacian g)^[m+n] h) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',hG.symm (power_regular hf m) (power_regular hh n),
      ← Function.iterate_succ_apply' (laplacian g) n h,ih,Nat.succ_add,Nat.add_succ]

lemma good_mul {X : Type} {v w : ℝ → X → ℝ} {t : ℝ}
    (h : t ∈ good v) (k : t ∈ good w) :
    t ∈ good (fun s x => v s x * w s x) := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  obtain ⟨m,hm⟩ := mem_iUnion.mp k
  refine mem_iUnion.mpr ⟨n*m,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hn,mem_interior_iff_mem_nhds.mp hm] with s hs ht
  intro x
  rw [Nat.cast_mul,abs_mul]
  exact mul_le_mul (hs x) (ht x) (abs_nonneg _) (Nat.cast_nonneg _)

lemma good_fixed [CompactSpace M] {f : M → ℝ} (hf : ScalarOn M univ f) (t : ℝ) :
    t ∈ good (fun _ => f) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr (Eventually.of_forall ?_)⟩
  exact fun _ x => by simpa using (hC x (mem_univ _)).trans hn.le

variable [IsFiniteMeasure μ] {u : ℝ → M → ℝ}

/-- Weak heat equation for arbitrary smooth spatial tests. -/
lemma weak_derivative (hM : Closed M) (hG : Green g μ)
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {N : ℕ} {t : ℝ} (ht : t ∈ window u N)
    {f : M → ℝ} (hf : ScalarOn M univ f) :
    HasDerivAt (fun r => pair μ (u r) f) (pair μ (u t) (laplacian g f)) t := by
  let : CompactSpace M := hM.1
  obtain ⟨m,hm⟩ := (local_estimate hM hu hp t ht.1 ⟨N,ht.2⟩).1
  have hg : t ∈ good (fun r => laplacian g (u r)) :=
    mem_iUnion.mpr ⟨m,mem_interior_iff_mem_nhds.mpr hm⟩
  rw [← hG.symm (hu _ ht.1).1 hf]
  have cf := continuousOn_univ.mp hf.continuousOn
  exact integral_deriv (u := fun r x => u r x * f x)
    (good_mul hg (good_fixed hf t)) (Ioi_mem_nhds ht.1)
    (fun r hr => (continuousOn_univ.mp (hu r hr).1.continuousOn).mul cf)
    ((continuousOn_univ.mp (laplacian_regular (g := g) (hu _ ht.1).1).continuousOn).mul cf)
    (fun r hr x => ((hu r hr).2 x).mul_const _)


lemma good_comp {p : ℝ → ℝ} {v : ℝ → X → ℝ} {t : ℝ}
    (hp : ContinuousAt p t) (ht : p t ∈ good v) :
    t ∈ good (fun r => v (p r)) := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp ht
  exact mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr (hp (mem_interior_iff_mem_nhds.mp hn))⟩

lemma good_diff {v w : ℝ → X → ℝ} {t : ℝ} (hv : t ∈ good v) (hw : t ∈ good w) :
    t ∈ good (fun r x => v r x - w r x) :=
  good_sub (v := v) (w := w) (t := t) (p := id) (q := id) continuousAt_id continuousAt_id hv hw

lemma window_bounds (hM : Closed M)
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {N : ℕ} {t : ℝ} (ht : t ∈ window u N) :
    t ∈ good u ∧ t ∈ good (fun r => laplacian g (u r)) := by
  obtain ⟨m,hm⟩ := (local_estimate hM hu hp t ht.1 ⟨N,ht.2⟩).1
  refine ⟨mem_iUnion.mpr ⟨N,mem_interior_iff_mem_nhds.mpr ?_⟩,
    mem_iUnion.mpr ⟨m,mem_interior_iff_mem_nhds.mpr hm⟩⟩
  filter_upwards [Ioi_mem_nhds ht.1,mem_interior_iff_mem_nhds.mp ht.2] with r hr hs
  intro x
  rw [abs_of_pos (hp _ hr x)]
  exact hs x

set_option maxHeartbeats 800000 in
lemma reflected_derivative (hM : Closed M) (hG : Green g μ)
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {N : ℕ} {t c : ℝ} (ht : t ∈ window u N) (hs : c-t ∈ window u N) :
    HasDerivAt (fun r => pair μ (u r) (u (c-r))) 0 t := by
  let : CompactSpace M := hM.1
  let p := fun r => c-r
  let v := fun r => laplacian g (u r)
  let w := fun r x => v r x * u (p r) x - u r x * v (p r) x
  have cp : ContinuousAt p t := continuousAt_const.sub continuousAt_id
  have b := window_bounds hM hu hp ht
  have d := window_bounds hM hu hp hs
  have hg : t ∈ good w := good_diff (good_mul b.2 (good_comp cp d.1))
    (good_mul b.1 (good_comp cp d.2))
  have hc {r} (hr : 0 < r) := continuousOn_univ.mp (hu r hr).1.continuousOn
  have hv {r} (hr : 0 < r) := continuousOn_univ.mp
    (laplacian_regular (g := g) (hu r hr).1).continuousOn
  have hzero : (∫ x, w t x ∂μ) = 0 := by
    unfold w
    rw [integral_sub,sub_eq_zero]
    · exact hG.symm (hu _ ht.1).1 (hu _ hs.1).1
    · exact ((hv ht.1).mul (hc hs.1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((hc ht.1).mul (hv hs.1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← hzero]
  refine integral_deriv (u := fun r x => u r x * u (p r) x) hg
    (inter_mem (Ioi_mem_nhds ht.1) (cp (Ioi_mem_nhds hs.1)))
    (fun r hr => (hc hr.1).mul (hc hr.2))
    (((hv ht.1).mul (hc hs.1)).sub ((hc ht.1).mul (hv hs.1))) ?_
  intro r hr x
  have hd : HasDerivAt p (-1) r := (hasDerivAt_id' r).const_sub c
  have hd' := ((hu _ hr.1).2 x).mul (((hu (p r) hr.2).2 x).comp r hd)
  simpa [Function.comp_def,w,v,sub_eq_add_neg] using! hd'


lemma pair_reflection (hM : Closed M) (hG : Green g μ)
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {N : ℕ} {a b : ℝ} (hw : Ioo a b ⊆ window u N)
    {s t r q : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hr : r ∈ Ioo a b) (hq : q ∈ Ioo a b) (he : s+t = r+q) :
    pair μ (u s) (u t) = pair μ (u r) (u q) := by
  let c := s+t
  let J := Ioo (max a (c-b)) (min b (c-a))
  have hJ (x : ℝ) : x ∈ J ↔ x ∈ Ioo a b ∧ c-x ∈ Ioo a b := by
    simp only [J,mem_Ioo,max_lt_iff,lt_min_iff]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      exact ⟨⟨h₁,h₃⟩,by constructor <;> linarith⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      exact ⟨⟨h₁,by linarith⟩,h₂,by linarith⟩
  have d (x : ℝ) (h : x ∈ J) := reflected_derivative hM hG hu hp
    (hw ((hJ x).mp h).1) (hw ((hJ x).mp h).2)
  have e₁ : c-s = t := by unfold c; ring
  have e₂ : c-r = q := by unfold c; linarith
  have H := isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun x => pair μ (u x) (u (c-x)))
    isPreconnected_Ioo (fun x h => (d x h).differentiableAt.differentiableWithinAt)
    (fun {x} h => (d x h).deriv)
    ((hJ s).mpr ⟨hs,e₁.symm ▸ ht⟩) ((hJ r).mpr ⟨hr,e₂.symm ▸ hq⟩)
  simpa only [e₁,e₂] using H

lemma power_reflection (hM : Closed M) (hG : Green g μ)
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {N : ℕ} {a b : ℝ} (hw : Ioo a b ⊆ window u N)
    (m : ℕ) {s t r q : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hr : r ∈ Ioo a b) (hq : q ∈ Ioo a b) (he : s+t = r+q) :
    pair μ (u s) ((laplacian g)^[m] (u t)) =
      pair μ (u r) ((laplacian g)^[m] (u q)) := by
  induction m generalizing s r with
  | zero => exact pair_reflection hM hG hu hp hw hs ht hr hq he
  | succ m ih =>
    let p := fun x : ℝ => x + (r-s)
    have ep : p s = r := by unfold p; ring
    have dp : HasDerivAt p 1 s := (hasDerivAt_id' s).add_const _
    have h₁ := weak_derivative hM hG hu hp (hw hs)
      (power_regular (g := g) (hu _ (hw ht).1).1 m)
    have h₂ := (weak_derivative hM hG hu hp (hw (show p s ∈ Ioo a b by rwa [ep]))
      (power_regular (g := g) (hu _ (hw hq).1).1 m)).comp s dp
    have eq : (fun x => pair μ (u x) ((laplacian g)^[m] (u t))) =ᶠ[𝓝 s]
        (fun x => pair μ (u (p x)) ((laplacian g)^[m] (u q))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs, dp.continuousAt (isOpen_Ioo.mem_nhds
        (show p s ∈ Ioo a b by rwa [ep]))] with x hx hy
      exact ih hx hy (by unfold p; linarith)
    have H := h₁.unique (h₂.congr_of_eventuallyEq eq)
    rw [mul_one,ep] at H
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact H


lemma square_pair [CompactSpace M] {f h : M → ℝ} (hf : ScalarOn M univ f)
    (hh : ScalarOn M univ h) :
    (∫ x, (f x - h x)^2 ∂μ) = pair μ f f - 2 * pair μ f h + pair μ h h := by
  have cf := continuousOn_univ.mp hf.continuousOn
  have ch := continuousOn_univ.mp hh.continuousOn
  have int {k : M → ℝ} (hk : Continuous k) : Integrable k μ :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold pair
  have c := (continuous_const (y := (2:ℝ))).mul (cf.mul ch)
  erw [← integral_const_mul,← integral_sub (int (cf.mul cf)) (int c),
      ← integral_add (int ((cf.mul cf).sub c)) (int (ch.mul ch))]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [Pi.mul_apply,Pi.sub_apply]; ring)

/-- Every spatial Laplacian power varies continuously in mean square.
The norm at r is obtained by testing at time 2r-t against a fixed smooth
slice at t, avoiding differentiation of any time-dependent spatial jet. -/
theorem power_continuity (hM : Closed M) (hG : Green g μ)
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {N : ℕ} {t : ℝ} (ht : t ∈ window u N) (m : ℕ) :
    Tendsto (fun r => ∫ x, ((laplacian g)^[m] (u r) x - (laplacian g)^[m] (u t) x)^2 ∂μ)
      (𝓝 t) (𝓝 0) := by
  let : CompactSpace M := hM.1
  have ho : IsOpen (window u N) := isOpen_Ioi.inter isOpen_interior
  obtain ⟨a,b,ht',hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ht)
  let p := fun r : ℝ => 2*r-t
  have ep : p t = t := by unfold p; ring
  have cp : Tendsto p (𝓝 t) (𝓝 t) := by
    simpa [ep] using (show Continuous p by unfold p; fun_prop).tendsto t
  have htF := (hu t ht.1).1
  let F := fun r => pair μ (u r) ((laplacian g)^[m+m] (u t))
  have cf : Tendsto F (𝓝 t) (𝓝 (F t)) :=
    (weak_derivative hM hG hu hp ht (power_regular (g := g) htF (m+m))).continuousAt
  have hlim : Tendsto (fun r => F (p r) - 2 * F r + F t) (𝓝 t) (𝓝 0) := by
    have h := ((cf.comp cp).sub (cf.const_mul 2)).add_const (F t)
    rw [show F t - 2 * F t + F t = 0 by ring] at h
    exact h
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhds ht'.1 ht'.2,cp (isOpen_Ioo.mem_nhds ht')] with r hr hpr
  have hrF := (hu r (hw hr).1).1
  rw [square_pair (power_regular hrF m) (power_regular htF m),
    power_pair hG hrF hrF,power_pair hG hrF htF,power_pair hG htF htF,
    power_reflection hM hG hu hp hw (m+m) hr hr hpr ht' (by unfold p; ring)]


lemma weak_power (hM : Closed M) (hG : Green g μ)
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {N : ℕ} {t : ℝ} (ht : t ∈ window u N) (m : ℕ)
    {f : M → ℝ} (hf : ScalarOn M univ f) :
    HasDerivAt (fun r => pair μ ((laplacian g)^[m] (u r)) f)
      (pair μ ((laplacian g)^[m+1] (u t)) f) t := by
  have H := weak_derivative hM hG hu hp ht (power_regular (g := g) hf m)
  have eq (r : ℝ) (hr : 0 < r) (k : ℕ) :
      pair μ ((laplacian g)^[k] (u r)) f = pair μ (u r) ((laplacian g)^[k] f) := by
    simpa using power_pair hG (hu r hr).1 hf k 0
  rw [eq t ht.1,Function.iterate_succ_apply']
  exact H.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds ht.1) fun r hr => eq r hr m)

lemma mvt_local {f d : ℝ → ℝ} {a b r t : ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hr : r ∈ Ioo a b) (ht : t ∈ Ioo a b) (hne : r ≠ t) :
    ∃ x ∈ Ioo a b, d x = (f r - f t) / (r-t) := by
  have aux {s z} (hs : s ∈ Ioo a b) (hz : z ∈ Ioo a b) (hlt : s < z) :
      ∃ x ∈ Ioo a b, d x = (f z - f s) / (z-s) := by
    have hi : Icc s z ⊆ Ioo a b := fun _ h => ⟨hs.1.trans_le h.1,h.2.trans_lt hz.2⟩
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f d hlt
      (fun x h => (hd x (hi h)).continuousAt.continuousWithinAt)
      (fun x h => hd x (hi (Ioo_subset_Icc_self h)))
    exact ⟨x,hi (Ioo_subset_Icc_self hx),he⟩
  rcases hne.lt_or_gt with h|h
  · obtain ⟨x,hx,he⟩ := aux hr ht h
    exact ⟨x,hx,by rw [he,← neg_div_neg_eq,neg_sub,neg_sub]⟩
  exact aux ht hr h

lemma pair_sub [CompactSpace M] {f h k : M → ℝ} (hf : ScalarOn M univ f)
    (hh : ScalarOn M univ h) (hk : ScalarOn M univ k) :
    pair μ (fun x => f x - h x) k = pair μ f k - pair μ h k := by
  have hi {j : M → ℝ} (hj : ScalarOn M univ j) :
      Integrable (fun x => j x * k x) μ :=
    ((continuousOn_univ.mp hj.continuousOn).mul
      (continuousOn_univ.mp hk.continuousOn)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold pair
  simp_rw [sub_mul]
  exact integral_sub (hi hf) (hi hh)

lemma pair_le [CompactSpace M] {f h : M → ℝ} (hf : ScalarOn M univ f)
    (hh : ScalarOn M univ h) (he : pair μ f f = pair μ h f) :
    (∫ x, f x ^ 2 ∂μ) ≤ ∫ x, h x ^ 2 ∂μ := by
  have hp : 0 ≤ ∫ x, (h x - f x)^2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [square_pair hh hf,← he] at hp
  simp only [sq]
  change pair μ f f ≤ pair μ h h
  linarith


set_option maxHeartbeats 600000 in
/-- Scalar mean value theorem applied to a test chosen after the increment
is fixed. This avoids any Banach-space differentiability assumption. -/
lemma mean_square_derivative [CompactSpace M] {v w : ℝ → M → ℝ} {t : ℝ}
    (hD : D ∈ 𝓝 t)
    (hv : ∀ r ∈ D, ScalarOn M univ (v r)) (hw : ∀ r ∈ D, ScalarOn M univ (w r))
    (hd : ∀ r ∈ D, ∀ f : M → ℝ, ScalarOn M univ f →
      HasDerivAt (fun s => pair μ (v s) f) (pair μ (w r) f) r)
    (hc : Tendsto (fun r => ∫ x, (w r x - w t x)^2 ∂μ) (𝓝 t) (𝓝 0)) :
    Tendsto (fun r => ∫ x, ((r-t)⁻¹ * (v r x - v t x) - w t x)^2 ∂μ) (𝓝[≠] t) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,b,ht,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hD (hc (Iio_mem_nhds hε)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)]
    with r hr hr'
  let F := fun x => (r-t)⁻¹ * (v r x - v t x) - w t x
  have htr := (hi ht).1
  have hrr := (hi hr').1
  have hsub : ScalarOn M univ (fun x => v r x - v t x) := (hv r hrr).sub (hv t htr)
  have hmul : ScalarOn M univ (fun x => (r-t)⁻¹ * (v r x - v t x)) :=
    contMDiffOn_const.mul hsub
  have hF : ScalarOn M univ F := hmul.sub (hw _ htr)
  obtain ⟨s,hs,he⟩ := mvt_local (f := fun z => pair μ (v z) F)
    (d := fun z => pair μ (w z) F) (fun z hz => hd z (hi hz).1 F hF) hr' ht
    (show r ≠ t from hr)
  have hst : ScalarOn M univ (fun x => w s x - w t x) :=
    (hw s (hi hs).1).sub (hw t htr)
  have heq : pair μ F F = pair μ (fun x => w s x - w t x) F := by
    rw [pair_sub (hw _ (hi hs).1) (hw _ htr) hF,he,
      ← pair_sub (hv _ hrr) (hv _ htr) hF, div_eq_inv_mul]
    conv_lhs => arg 2; unfold F
    rw [pair_sub hmul (hw _ htr) hF]
    congr 1
    unfold pair
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_assoc _ _ _)
  change dist (∫ x, F x ^ 2 ∂μ) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact (pair_le hF hst heq).trans_lt (hi hs).2

theorem power_derivative (hM : Closed M) (hG : Green g μ)
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {N : ℕ} {t : ℝ} (ht : t ∈ window u N) (m : ℕ) :
    Tendsto (fun r => ∫ x, ((r-t)⁻¹ *
      ((laplacian g)^[m] (u r) x - (laplacian g)^[m] (u t) x) -
      (laplacian g)^[m+1] (u t) x)^2 ∂μ) (𝓝[≠] t) (𝓝 0) := by
  let : CompactSpace M := hM.1
  have ho : IsOpen (window u N) := isOpen_Ioi.inter isOpen_interior
  exact mean_square_derivative (v := fun r => (laplacian g)^[m] (u r))
    (w := fun r => (laplacian g)^[m+1] (u r)) (ho.mem_nhds ht)
    (fun r h => power_regular (hu r h.1).1 m)
    (fun r h => power_regular (hu r h.1).1 (m+1))
    (fun r h _ hf => weak_power hM hG hu hp h m hf)
    (power_continuity hM hG hu hp ht (m+1))


/-- All orders use the same finite, fully supported representing measure.
The measure is supplied by the Riemannian volume construction above. -/
theorem laplacian_powers (hM : Closed M)
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x) :
    ∃ ν : Measure M, IsFiniteMeasure ν ∧ ν.IsOpenPosMeasure ∧
      (∀ f : C_c(M, ℝ), (∫ x, f x ∂ν) = P202.VolumeData.integral (Transport.metric g) f) ∧
      ∀ N : ℕ, ∀ t ∈ window u N, ∀ m : ℕ,
      Tendsto (fun r => ∫ x, ((laplacian g)^[m] (u r) x -
        (laplacian g)^[m] (u t) x)^2 ∂ν) (𝓝 t) (𝓝 0) ∧
      Tendsto (fun r => ∫ x, ((r-t)⁻¹ *
        ((laplacian g)^[m] (u r) x - (laplacian g)^[m] (u t) x) -
        (laplacian g)^[m+1] (u t) x)^2 ∂ν) (𝓝[≠] t) (𝓝 0) := by
  obtain ⟨ν,hfin,hpos,he,hG⟩ := exists_green g hM
  exact ⟨ν,hfin,hpos,he,fun _ _ ht m =>
    ⟨power_continuity hM hG hu hp ht m,power_derivative hM hG hu hp ht m⟩⟩

namespace Spatial
abbrev Fun (M : Manifold) := ContMDiffMap M.model 𝓘(ℝ, ℝ) M ℝ ∞
abbrev Field (M : Manifold) := {X : TangentField M // VectorFieldOn M univ X}
set_option maxHeartbeats 600000
lemma reg (f : Fun M) : ScalarOn M univ f := f.contMDiff.contMDiffOn

def mk {f : M → ℝ} (h : ScalarOn M univ f) : Fun M :=
  ⟨f,contMDiffOn_univ.mp h⟩

def dir (X : Field M) : Fun M →ₗ[ℝ] Fun M where
  toFun f := mk (f := act X.val f) (directional_smooth isOpen_univ (reg f) X.property)
  map_add' f h := by
    apply ContMDiffMap.ext
    intro x
    exact d_add (diff_scalar_on isOpen_univ (mem_univ x) (reg f))
      (diff_scalar_on isOpen_univ (mem_univ x) (reg h)) _
  map_smul' c f := by
    apply ContMDiffMap.ext
    intro x
    have e := d_mul (show DiffScalar x (fun _ => c) from mdifferentiableAt_const)
      (diff_scalar_on isOpen_univ (mem_univ x) (reg f)) (X.val x)
    have hz : d (fun _ => c) x (X.val x) = 0 := by simp [d]; rfl
    rw [hz,mul_zero,add_zero] at e
    exact e

def comm (X Y : Field M) : Field M :=
  ⟨bracket X.val Y.val,bracket_smooth isOpen_univ X.property Y.property⟩

lemma dir_comm (X Y : Field M) (f : Fun M) :
    dir X (dir Y f) - dir Y (dir X f) = dir (comm X Y) f :=
  ContMDiffMap.ext fun x => act_commute isOpen_univ (mem_univ x) (reg f) X.property Y.property

def cov (g : RiemannianMetric M) (X Y : Field M) : Field M :=
  ⟨nabla g X.val Y.val,nabla_smooth g isOpen_univ X.property Y.property⟩

def second (g : RiemannianMetric M) (X Y : Field M) : Fun M →ₗ[ℝ] Fun M :=
  (dir X).comp (dir Y) - dir (cov g X Y)

lemma hessian (g : RiemannianMetric M) (X Y : Field M) (f : Fun M) (x : M) :
    second g X Y f x =
      g.g x (leviCivita g (gradient g f) x (X.val x)) (Y.val x) := by
  have e := compatible M g univ isOpen_univ X.val (gradient g f) Y.val X.property
    (gradient_regular (reg f)) Y.property x (mem_univ x)
  have eq (y : M) (v : Tangent M y) : g.g y (gradient g f y) v = d f y v :=
    (g.symm y _ _).trans (pairing_gradient _ _ _)
  simp_rw [eq] at e
  exact sub_eq_of_eq_add e

def patchField {U : Set M} (ho : IsOpen U) (ρ : Fun M) (hs : tsupport ρ ⊆ U)
    {X : TangentField M} (hX : VectorFieldOn M U X) : Field M :=
  ⟨(ρ : M → ℝ) • X,(ρ.contMDiff.contMDiffOn.smul_section_of_tsupport ho hs hX).contMDiffOn⟩

lemma cutoff [CompactSpace M] {U K : Set M} (ho : IsOpen U) (hk : IsClosed K) (h : K ⊆ U) :
    ∃ χ : Fun M, tsupport χ ⊆ U ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨V,hv,hkv,hvu⟩ := normal_exists_closure_subset hk ho h
  obtain ⟨χ,hχ,_,hs,h1⟩ :=
    exists_contMDiff_support_eq_eq_one_iff M.model (n := ⊤) hv hk hkv
  exact ⟨⟨χ,hχ⟩,show closure (Function.support χ) ⊆ U by rwa [hs],fun x hx => (h1 x).mp hx⟩


lemma local_decomposition [CompactSpace M] (g : RiemannianMetric M) (a : M) (ρ : Fun M)
    (hs : tsupport ρ ⊆ (extChartAt M.model a).source) :
    ∃ X Y : Fin M.dim → Field M, ∀ f : Fun M, ∀ x : M,
      ρ x * laplacian g f x = ∑ i, second g (X i) (Y i) f x := by
  have ho := isOpen_extChartAt_source (I := M.model) a
  obtain ⟨χ,hχ,h1⟩ := cutoff ho (isClosed_tsupport _) hs
  let X := fun i => patchField ho ρ hs (extend_smooth a (basis a i))
  let Y := fun i => patchField ho χ hχ (raised_smooth g ho (coframe_smooth (x := a) i))
  refine ⟨X,Y,?_⟩
  intro f x
  let L := leviLinear g (diff_of_smooth isOpen_univ (mem_univ x)
    (gradient_regular (g := g) (reg f)))
  have eq (i) : second g (X i) (Y i) f x =
      ρ x * (χ x * g.g x (L (coordField a i x)) (raised g (coframe a i) x)) := by
    rw [hessian]
    change g.g x (L (ρ x • coordField a i x)) (χ x • raised g (coframe a i) x) = _
    rw [map_smul L,map_smul (g.g x),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  simp_rw [eq]
  by_cases hx : x ∈ tsupport ρ
  · have hg := gradient_regular (g := g) (reg f)
    let A : BilinearField M := fun y =>
      (g.g y).comp (leviLinear g (diff_of_smooth isOpen_univ (mem_univ y) hg))
    change ρ x * contraction g A x = _
    rw [contraction_chart g A (hs hx),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h1 x hx,one_mul,← metricDual M g x (coframe a i x),
      show sharp g x (coframe a i x) = raised g (coframe a i) x by rfl,raise_pair]
    rfl
  · simp [image_eq_zero_of_notMem_tsupport hx]

def lap (g : RiemannianMetric M) (f : Fun M) : Fun M :=
  mk (laplacian_regular (g := g) (reg f))

theorem decomposition [CompactSpace M] (g : RiemannianMetric M) :
    ∃ (ι : Type) (_ : Fintype ι) (X Y : ι → Field M),
      ∀ f, lap g f = ∑ i, second g (X i) (Y i) f := by
  classical
  let U := fun a : M => (extChartAt M.model a).source
  have ho : ∀ a, IsOpen (U a) := fun a => isOpen_extChartAt_source a
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun a : s => U a.val) (fun a => ho a.val) (by
      intro x hx
      obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion.mpr ⟨⟨a,ha⟩,hx⟩)
  choose X Y h using fun a : s => local_decomposition g a.val (ρ a) (hρ a)
  refine ⟨s × Fin M.dim,inferInstance,fun p => X p.1 p.2,fun p => Y p.1 p.2,?_⟩
  intro f
  apply ContMDiffMap.ext
  intro x
  let ev : Fun M →+* ℝ := ContMDiffMap.evalRingHom x
  change laplacian g f x = ev _
  rw [map_sum,Fintype.sum_prod_type]
  change _ = ∑ a : s, ∑ i, second g (X a i) (Y a i) f x
  simp_rw [← h]
  rw [← Finset.sum_mul,ρ.sum_finsupport' x (mem_univ x) (Finset.subset_univ _),one_mul]


def Rep (g : RiemannianMetric M) (μ : Measure M) :=
  ∀ f : C_c(M, ℝ), (∫ x, f x ∂μ) = P202.VolumeData.integral (Transport.metric g) f

def divF (g : RiemannianMetric M) (X : Field M) : Fun M := by
  let A : BilinearField M := fun y =>
    (g.g y).comp (leviLinear g (diff_of_smooth isOpen_univ (mem_univ y) X.property))
  refine mk (f := divergence g X.val) (contraction_smooth g A isOpen_univ ?_)
  intro V hv hs Y Z hy hz
  exact g.smooth V hv _ _ (nabla_smooth g hv hy (X.property.mono hs)) hz

variable [CompactSpace M]

lemma int (μ : Measure M) [IsFiniteMeasure μ] (f : Fun M) :
    Integrable (fun x => f x) μ :=
  f.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma ip (X : Field M) (hM : Closed M) (hμ : Rep g μ) (f k : Fun M) :
    pair μ (dir X f) k = -pair μ f (dir X k) - pair μ f (k * divF g X) := by
  let A : P202.ConnectionData.Field M.presentation :=
    ⟨Transport.field X.val, fun x =>
      (Transport.smooth_genome isOpen_univ _).mp X.property x (mem_univ x)⟩
  let H : TangentData.GlobalSmooth M.presentation :=
    ⟨⇑(f*k),(mem_globalSmoothAlgebra_iff M.presentation _).mpr fun x =>
      (Support.AtlasComparison.scalars M univ isOpen_univ _).mp (reg (f*k)) x (mem_univ x)⟩
  have hb := (Support.Integration.boundary_eq M).trans hM.2
  obtain ⟨F,hF,hzero⟩ := divergence_boundaryless (Transport.metric g) (Transport.connection g)
    (Transport.isLeviCivita g) hb (mulSection H A) isClosed_closure.isCompact
  have hd := Support.Integration.divergenceComparison M g (Transport.metric g)
    (Transport.pairing_eq g) (Transport.connection g) A X.val
    (fun x v => Transport.pointDerivative_eq g isOpen_univ X.property (mem_univ x) v)
  have he (x : M) : F x = dir X f x * k x + f x * dir X k x + f x * (k * divF g X) x := by
    rw [hF,divergence_product_apply,hd]
    have hx := Support.Integration.derivative M _ (reg (f*k)) x (X.val x)
    refine (congrArg (· + f x * k x * divergence g X.val x) hx).trans ?_
    change d (fun y => f y * k y) x (X.val x) + _ = _
    rw [d_mul (diff_scalar_on isOpen_univ (mem_univ x) (reg f))
      (diff_scalar_on isOpen_univ (mem_univ x) (reg k))]
    change f x * dir X k x + k x * dir X f x + f x * k x * divF g X x =
      _ + f x * (k x * divF g X x)
    ring
  have hz := (hμ F).trans hzero
  simp_rw [he] at hz
  erw [integral_add (int μ (dir X f * k + f * dir X k)) (int μ (f * (k * divF g X))),
    integral_add (int μ (dir X f * k)) (int μ (f * dir X k))] at hz
  change pair μ (dir X f) k + pair μ f (dir X k) + pair μ f (k * divF g X) = 0 at hz
  linarith

def Q (μ : Measure M) (f : Fun M) := pair μ f f

lemma qpos (μ : Measure M) (f : Fun M) : 0 ≤ Q μ f :=
  integral_nonneg fun _ => mul_self_nonneg _

lemma pair_bound (f h : Fun M) : (pair μ f h)^2 ≤ Q μ f * Q μ h := by
  have hq (c : ℝ) : Q μ f * (c*c) + (-2 * pair μ f h) * c + Q μ h ≥ 0 := by
    have e := square_pair (μ := μ) (reg (c • f)) (reg h)
    have hz : 0 ≤ ∫ x, ((c • f : Fun M) x - h x)^2 ∂μ := integral_nonneg fun x => sq_nonneg _
    rw [e] at hz
    have sm (a b : Fun M) : pair μ (c • a : Fun M) b = c * pair μ a b := by
      unfold pair
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ => mul_assoc _ _ _)
    rw [sm, pair_comm μ f (c • f : Fun M),sm,sm] at hz
    unfold Q
    linarith
  have e := discrim_le_zero hq
  unfold discrim at e
  linarith

lemma metric_bound (g : RiemannianMetric M) (x : M) (v w : Tangent M x) :
    (g.g x v w)^2 ≤ g.g x v v * g.g x w w := by
  have hq (c : ℝ) : g.g x v v * (c*c) + (2*g.g x v w)*c + g.g x w w ≥ 0 := by
    have hz : 0 ≤ g.g x (c • v + w) (c • v + w) := by
      by_cases e : c • v + w = 0
      · simp [e]
      exact (g.positive _ _ e).le
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      g.symm x w v] at hz
    linarith
  have e := discrim_le_zero hq
  unfold discrim at e
  linarith


def energy (g : RiemannianMetric M) (μ : Measure M) (f : Fun M) :=
  ∫ x, g.g x (gradient g f x) (gradient g f x) ∂μ

lemma inner_nonneg (g : RiemannianMetric M) (x : M) (v : Tangent M x) : 0 ≤ g.g x v v := by
  by_cases e : v = 0
  · simp [e]
  exact (g.positive _ _ e).le

lemma epos (g : RiemannianMetric M) (μ : Measure M) (f : Fun M) : 0 ≤ energy g μ f :=
  integral_nonneg fun _ => inner_nonneg _ _ _

def size (g : RiemannianMetric M) (μ : Measure M) (f : Fun M) :=
  1 + Q μ f + energy g μ f

lemma size_one (g : RiemannianMetric M) (μ : Measure M) (f : Fun M) : 1 ≤ size g μ f :=
  (le_add_of_nonneg_right (qpos μ f)).trans (le_add_of_nonneg_right (epos g μ f))

lemma size_Q (g : RiemannianMetric M) (μ : Measure M) (f : Fun M) : Q μ f ≤ size g μ f :=
  (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (epos g μ f))

lemma bound_dir (g : RiemannianMetric M) (μ : Measure M) [IsFiniteMeasure μ] (X : Field M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fun M, Q μ (dir X f) ≤ C * energy g μ f := by
  have ht := g.smooth univ isOpen_univ _ _ X.property X.property
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ht.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro f
  have hf := gradient_regular (g := g) (reg f)
  have h := g.smooth univ isOpen_univ _ _ hf hf
  unfold energy
  rw [← integral_const_mul]
  refine integral_mono (int μ (dir X f * dir X f))
    ((int μ (mk h)).const_mul _) ?_
  intro x
  change d f x (X.val x) * d f x (X.val x) ≤ max C 0 *
    g.g x (gradient g f x) (gradient g f x)
  rw [← pairing_gradient (g := g),← sq]
  exact (metric_bound _ _ _ _).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans ((hC x (mem_univ x)).trans (le_max_left _ _)))
    (inner_nonneg _ _ _))

lemma bound_mul (μ : Measure M) [IsFiniteMeasure μ] (k : Fun M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fun M, Q μ (f*k) ≤ C * Q μ f := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (reg (k*k)).continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro f
  unfold Q pair
  rw [← integral_const_mul]
  refine integral_mono (int μ ((f*k)*(f*k))) ((int μ (f*f)).const_mul _) ?_
  intro x
  have h : k x * k x ≤ max C 0 := (le_abs_self _).trans
    ((hC x (mem_univ x)).trans (le_max_left _ _))
  change f x * k x * (f x * k x) ≤ max C 0 * (f x * f x)
  convert mul_le_mul_of_nonneg_right h (mul_self_nonneg (f x)) using 1
  ring

abbrev Family (M : Manifold) := ℝ → Fun M
variable {l : Filter ℝ} {F H : Family M}

def Small (μ : Measure M) (l : Filter ℝ) (F : Family M) :=
  Tendsto (fun r => Q μ (F r)) l (𝓝 0)

def Weak (g : RiemannianMetric M) (μ : Measure M) (l : Filter ℝ) (F : Family M) :=
  ∀ H : Family M, Tendsto (fun r => pair μ (F r) (H r) / size g μ (H r)) l (𝓝 0)

lemma normalized {K : Family M} {C : ℝ} (hf : Small μ l F)
    (h : ∀ r, Q μ (K r) ≤ C * size g μ (H r)) :
    Tendsto (fun r => pair μ (F r) (K r) / size g μ (H r)) l (𝓝 0) := by
  unfold Small at hf
  apply squeeze_zero_norm' _ (show Tendsto (fun r => Real.sqrt (Q μ (F r) * C)) l (𝓝 0) by
    simpa using (hf.mul_const C).sqrt)
  refine Eventually.of_forall fun r => ?_
  have hs := size_one g μ (H r)
  have hp : 0 < size g μ (H r) := lt_of_lt_of_le zero_lt_one hs
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,sq_abs,div_le_iff₀ (sq_pos_of_pos hp)]
  calc
    _ ≤ Q μ (F r) * Q μ (K r) := pair_bound _ _
    _ ≤ Q μ (F r) * (C * size g μ (H r)) := mul_le_mul_of_nonneg_left (h r) (qpos _ _)
    _ ≤ _ := by
      have h₀ := mul_nonneg (qpos μ (F r)) ((qpos μ (K r)).trans (h r))
      nlinarith [mul_le_mul_of_nonneg_left hs h₀]

lemma Small.weak (hf : Small μ l F) (g : RiemannianMetric M) : Weak g μ l F :=
  fun H => normalized (C := 1) hf (fun r => by rw [one_mul]; exact size_Q _ _ _)

lemma Small.dir_weak (hf : Small μ l F) (hM : Closed M) (hμ : Rep g μ) (X : Field M) :
    Weak g μ l (fun r => dir X (F r)) := by
  intro H
  obtain ⟨C,hC,hX⟩ := bound_dir g μ X
  obtain ⟨B,hB,hk⟩ := bound_mul μ (divF g X)
  have t₁ := normalized (H := H) (K := fun r => dir X (H r)) (g := g) (C := C) hf
    (fun r => (hX _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (add_nonneg zero_le_one (qpos _ _))) hC))
  have t₂ := normalized (H := H) (K := fun r => H r * divF g X) (g := g) (C := B) hf
    (fun r => (hk _).trans (mul_le_mul_of_nonneg_left (size_Q _ _ _) hB))
  simp_rw [ip X hM hμ,sub_div,neg_div]
  simpa using t₁.neg.sub t₂

lemma energy_small (hf : Small μ l F) (hw : Weak g μ l (fun r => lap g (F r)))
    (hg : Green g μ) : Tendsto (fun r => energy g μ (F r)) l (𝓝 0) := by
  have eq (f : Fun M) : pair μ (lap g f) f = -energy g μ f :=
    (pair_comm _ _ _).trans (hg _ _ (reg f) (reg f))
  have he := hw F
  simp_rw [eq,neg_div] at he
  have ha : Tendsto (fun r => energy g μ (F r) / size g μ (F r)) l (𝓝 0) := by
    simpa using he.neg
  unfold Small at hf
  have hb := (ha.mul (hf.const_add 1)).div (ha.const_sub 1) (by norm_num)
  simp only [zero_mul,sub_zero,zero_div] at hb
  apply hb.congr'
  refine Eventually.of_forall fun r => ?_
  have hs : 0 < size g μ (F r) := zero_lt_one.trans_le (size_one _ _ _)
  have hq := qpos μ (F r)
  dsimp
  have hn : energy g μ (F r) / size g μ (F r) < 1 := (div_lt_iff₀ hs).mpr (by unfold size; linarith)
  rw [div_eq_iff (sub_pos.mpr hn).ne']
  field_simp
  unfold size
  ring


def levels (P : Family M → Prop) : ℕ → Family M → Prop
  | 0,F => P F
  | n+1,F => levels P n F ∧ ∀ X : Field M, levels P n (fun r => dir X (F r))

abbrev S (μ : Measure M) (l : Filter ℝ) := levels (Small μ l)
abbrev W (g : RiemannianMetric M) (μ : Measure M) (l : Filter ℝ) := levels (Weak g μ l)

variable {n : ℕ}

lemma weak_sub (hf : Weak g μ l F) (hh : Weak g μ l H) :
    Weak g μ l (fun r => F r - H r) := by
  intro K
  have h (r : ℝ) : pair μ (F r - H r : Fun M) (K r) =
      pair μ (F r) (K r) - pair μ (H r) (K r) :=
    pair_sub (reg _) (reg _) (reg _)
  simp_rw [h,sub_div]
  simpa using (hf K).sub (hh K)

lemma wsub (hf : W g μ l n F) (hh : W g μ l n H) :
    W g μ l n (fun r => F r - H r) := by
  induction n generalizing F H with
  | zero => exact weak_sub hf hh
  | succ n ih =>
    rw [W,levels] at hf hh ⊢
    refine ⟨ih hf.1 hh.1,fun X => ?_⟩
    simp only [map_sub]
    exact ih (hf.2 X) (hh.2 X)

lemma wzero (g : RiemannianMetric M) (μ : Measure M) [IsFiniteMeasure μ]
    (l : Filter ℝ) (n : ℕ) : W g μ l n (fun _ => 0) := by
  induction n with
  | zero =>
    change Weak g μ l (fun _ => 0)
    intro K
    simpa [pair] using (tendsto_const_nhds (x := (0:ℝ)) (f := l))
  | succ n ih =>
    rw [W,levels]
    exact ⟨ih,fun X => by simp only [map_zero]; exact ih⟩

lemma wadd (hf : W g μ l n F) (hh : W g μ l n H) :
    W g μ l n (fun r => F r + H r) := by
  simpa using wsub hf (wsub (wzero g μ l n) hh)

lemma wsum {ι : Type} (s : Finset ι) (A : ι → Family M)
    (ha : ∀ i, W g μ l n (A i)) : W g μ l n (fun r => ∑ i ∈ s, A i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wzero g μ l n
  | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact wadd (ha i) ih

lemma s_to_w (g : RiemannianMetric M) (hf : S μ l n F) : W g μ l n F := by
  induction n generalizing F with
  | zero => exact Small.weak hf g
  | succ n ih =>
    rw [S,levels] at hf
    rw [W,levels]
    exact ⟨ih hf.1,fun X => ih (hf.2 X)⟩

lemma weak_dir (hM : Closed M) (hμ : Rep g μ) (hf : S μ l n F) (X : Field M) :
    W g μ l n (fun r => dir X (F r)) := by
  induction n generalizing F X with
  | zero => exact Small.dir_weak hf hM hμ X
  | succ n ih =>
    rw [S,levels] at hf
    rw [W,levels]
    refine ⟨ih hf.1 X,fun Y => ?_⟩
    have eq (f : Fun M) : dir Y (dir X f) = dir (comm Y X) f + dir X (dir Y f) :=
      sub_eq_iff_eq_add.mp (dir_comm _ _ _)
    simp_rw [eq]
    exact wadd (ih hf.1 _) (ih (hf.2 Y) X)

lemma second_comm (g : RiemannianMetric M) (A B X : Field M) (f : Fun M) :
    second g A B (dir X f) - dir X (second g A B f) =
      dir A (dir (comm B X) f) + dir (comm A X) (dir B f) - dir (comm (cov g A B) X) f := by
  simp only [second,LinearMap.sub_apply,LinearMap.comp_apply,← dir_comm,map_sub]
  abel

lemma weak_comm (hM : Closed M) (hμ : Rep g μ) (hf : S μ l (n+1) F) (X : Field M) :
    W g μ l n (fun r => lap g (dir X (F r)) - dir X (lap g (F r))) := by
  rw [S,levels] at hf
  obtain ⟨ι,inst,A,B,he⟩ := decomposition g
  simp_rw [he,map_sum,← Finset.sum_sub_distrib,second_comm]
  refine wsum Finset.univ (fun i r =>
      dir (A i) (dir (comm (B i) X) (F r)) + dir (comm (A i) X) (dir (B i) (F r)) -
      dir (comm (cov g (A i) (B i)) X) (F r)) ?_
  intro i
  exact wsub (wadd (weak_dir hM hμ (hf.2 _) _) (weak_dir hM hμ (hf.2 _) _))
    (weak_dir hM hμ hf.1 _)


theorem gain (hM : Closed M) (hμ : Rep g μ) (hf : S μ l n F)
    (hd : W g μ l n (fun r => lap g (F r))) : S μ l (n+1) F := by
  induction n generalizing F with
  | zero =>
    rw [S,levels]
    refine ⟨hf,fun X => ?_⟩
    obtain ⟨C,_,hc⟩ := bound_dir g μ X
    have he := energy_small hf hd (green_of_representation hM hμ)
    change Small μ l (fun r => dir X (F r))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun r => C * energy g μ (F r)) l (𝓝 0) by simpa using he.const_mul C)
      (fun r => qpos _ _) (fun r => hc _)
  | succ n ih =>
    rw [S,levels]
    refine ⟨hf,fun X => ?_⟩
    have hw := weak_comm hM hμ hf X
    rw [S,levels] at hf
    rw [W,levels] at hd
    exact ih (hf.2 X) (by simpa using wadd hw (hd.2 X))

def Graph (g : RiemannianMetric M) (μ : Measure M) (l : Filter ℝ) (F : Family M) :=
  ∀ j : ℕ, Small μ l (fun r => (lap g)^[j] (F r))

theorem all_levels (hM : Closed M) (hμ : Rep g μ) (hf : Graph g μ l F) (k : ℕ) :
    S μ l k F := by
  induction k generalizing F with
  | zero => exact hf 0
  | succ k ih =>
    apply gain hM hμ (ih hf)
    apply s_to_w
    exact ih (fun j => hf (j+1))

def All (μ : Measure M) (l : Filter ℝ) (F : Family M) := ∀ n, S μ l n F

lemma All.dir (hf : All μ l F) (X : Field M) :
    All μ l (fun r => Spatial.dir X (F r)) := by
  intro n
  have h := hf (n+1)
  rw [S,levels] at h
  exact h.2 X

lemma lap_sub (g : RiemannianMetric M) (f h : Fun M) :
    lap g (f-h) = lap g f - lap g h := by
  obtain ⟨ι,inst,X,Y,he⟩ := decomposition g
  simp_rw [he,map_sub,Finset.sum_sub_distrib]

lemma lap_smul (g : RiemannianMetric M) (c : ℝ) (f : Fun M) :
    lap g (c • f) = c • lap g f := by
  obtain ⟨ι,inst,X,Y,he⟩ := decomposition g
  simp_rw [he,map_smul,Finset.smul_sum]

lemma s_add (hf : S μ l n F) (hh : S μ l n H) : S μ l n (fun r => F r + H r) := by
  induction n generalizing F H with
  | zero =>
    have h (r) : Q μ (F r + H r) ≤ 2 * Q μ (F r) + 2 * Q μ (H r) := by
      unfold Q pair
      rw [← integral_const_mul,← integral_const_mul]
      erw [← integral_add ((int μ (F r * F r)).const_mul (2:ℝ))
        ((int μ (H r * H r)).const_mul (2:ℝ))]
      apply integral_mono (int μ ((F r + H r) * (F r + H r)))
        (((int μ (F r * F r)).const_mul (2:ℝ)).add ((int μ (H r * H r)).const_mul (2:ℝ)))
      intro x
      change (F r x + H r x) * (F r x + H r x) ≤ 2 * (F r x * F r x) + 2 * (H r x * H r x)
      nlinarith [sq_nonneg (F r x - H r x)]
    change Small μ l F at hf
    change Small μ l H at hh
    unfold Small at hf hh
    change Small μ l _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hf.const_mul 2).add (hh.const_mul 2)) (fun r => qpos _ _) h
  | succ n ih =>
    rw [S,levels] at hf hh ⊢
    exact ⟨ih hf.1 hh.1,fun X => by simp only [map_add]; exact ih (hf.2 X) (hh.2 X)⟩

lemma prod_dir (X : Field M) (f h : Fun M) :
    dir X (f*h) = f*dir X h + h*dir X f :=
  ContMDiffMap.ext fun x => d_mul (diff_scalar_on isOpen_univ (mem_univ x) (reg f))
    (diff_scalar_on isOpen_univ (mem_univ x) (reg h)) _

lemma s_mul (hf : S μ l n F) (k : Fun M) : S μ l n (fun r => F r * k) := by
  induction n generalizing F k with
  | zero =>
    obtain ⟨C,_,h⟩ := bound_mul μ k
    change Small μ l F at hf
    unfold Small at hf
    change Small μ l _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun r => C * Q μ (F r)) l (𝓝 0) by simpa using hf.const_mul C)
      (fun _ => qpos _ _) (fun _ => h _)
  | succ n ih =>
    rw [S,levels] at hf ⊢
    refine ⟨ih hf.1 _,fun X => ?_⟩
    simp_rw [prod_dir,mul_comm k]
    exact s_add (ih hf.1 _) (ih (hf.2 X) _)

def write (a : M) (f : Fun M) : Model M → ℝ :=
  (extChartAt M.model a).target.indicator (f ∘ (extChartAt M.model a).symm)

lemma write_at {a x : M} (hx : x ∈ (extChartAt M.model a).source) (f : Fun M) :
    write a f (extChartAt M.model a x) = f x := by
  unfold write
  rw [indicator_of_mem ((extChartAt M.model a).map_source hx),Function.comp_apply,
    (extChartAt M.model a).left_inv hx]

lemma chart_deriv {a x : M} (hx : x ∈ (extChartAt M.model a).source)
    (f : Fun M) {w : Model M → ℝ} (he : ∀ y ∈ (extChartAt M.model a).source,
      w (extChartAt M.model a y) = f y)
    (hw : DifferentiableAt ℝ w (extChartAt M.model a x)) (i : Fin M.dim) :
    fderiv ℝ w (extChartAt M.model a x) (Pi.single i 1) = d f x (coordField a i x) := by
  have eq : (f : M → ℝ) =ᶠ[𝓝 x] w ∘ extChartAt M.model a :=
    eventually_of_mem ((isOpen_extChartAt_source _).mem_nhds hx) fun y hy => (he y hy).symm
  have hm : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model a) x :=
    contMDiffAt_extChartAt' (by simpa using hx)
  have e : components a x (coordField a i x) = components a a (basis a i) :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
  rw [coord_basis] at e
  unfold d
  rw [eq.mfderiv_eq,mfderiv_comp x hw.mdifferentiableAt (hm.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  change _ = fderiv ℝ w _ (components a x (coordField a i x))
  rw [e,Pi.basisFun_apply]

structure Patch (a : M) where
  K : Set M
  compact : IsCompact K
  source : K ⊆ (extChartAt M.model a).source
  inside : ∀ x ∈ K, extChartAt M.model a x ∈ interior (extChartAt M.model a).target
  X : Fin M.dim → Field M
  eq : ∀ i x, x ∈ K → (X i).val x = coordField a i x

variable {a : M}

lemma Patch.image_compact (P : Patch a) :
    IsCompact ((extChartAt M.model a) '' P.K) :=
  P.compact.image_of_continuousOn ((continuousOn_extChartAt a).mono P.source)

lemma Patch.support (P : Patch a) {f : Fun M} (hf : tsupport f ⊆ P.K) :
    tsupport (write a f) ⊆ extChartAt M.model a '' P.K := by
  apply closure_minimal _ P.image_compact.isClosed
  intro z hz
  have ht : z ∈ (extChartAt M.model a).target := support_indicator_subset hz
  refine ⟨(extChartAt M.model a).symm z,hf (subset_closure ?_), (extChartAt M.model a).right_inv ht⟩
  rw [Function.mem_support,write,indicator_of_mem ht] at hz
  exact hz

lemma Patch.regular (P : Patch a) {f : Fun M} (hf : tsupport f ⊆ P.K) :
    ContDiff ℝ ∞ (write a f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ extChartAt M.model a '' P.K
  · obtain ⟨x,hx,rfl⟩ := hz
    have ht := mem_interior_iff_mem_nhds.mp (P.inside x hx)
    have hw := f.contMDiff.contMDiffAt.comp _ ((contMDiffOn_extChartAt_symm a).contMDiffAt ht)
    apply (contMDiffAt_iff_contDiffAt.mp hw).congr_of_eventuallyEq
    exact eventually_of_mem ht fun _ hy => indicator_of_mem hy _
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (P.support hf h)))

lemma Patch.dir_support (P : Patch a) {f : Fun M} (hf : tsupport f ⊆ P.K)
    (X : Field M) : tsupport (dir X f) ⊆ P.K := by
  apply closure_minimal _ P.compact.isClosed
  intro x hx
  by_contra h
  have e := notMem_tsupport_iff_eventuallyEq.mp (mt (@hf x) h)
  apply hx
  change d f x (X.val x) = 0
  unfold d
  rw [e.mfderiv_eq]
  change mfderiv M.model 𝓘(ℝ, ℝ) (fun _ : M => (0:ℝ)) x (X.val x) = 0
  rw [mfderiv_const]
  rfl


lemma Patch.d_write (P : Patch a) {f : Fun M} (hf : tsupport f ⊆ P.K)
    (i : Fin M.dim) (z : Model M) :
    fderiv ℝ (write a f) z (Pi.single i 1) = write a (dir (P.X i) f) z := by
  by_cases hz : z ∈ extChartAt M.model a '' P.K
  · obtain ⟨x,hx,rfl⟩ := hz
    rw [write_at (P.source hx),chart_deriv (P.source hx) f (fun y h => write_at h _)
      ((P.regular hf).differentiable (by simp) _)]
    change _ = d f x ((P.X i).val x)
    rw [P.eq i x hx]
  have ez := notMem_tsupport_iff_eventuallyEq.mp (show z ∉ tsupport (write a f) from
    fun h => hz (P.support hf h))
  rw [ez.fderiv_eq,image_eq_zero_of_notMem_tsupport
    (show z ∉ tsupport (write a (dir (P.X i) f)) from
      fun h => hz (P.support (P.dir_support hf _) h))]
  simp

open scoped ENNReal
open Function

lemma Patch.step (P : Patch a) {f : Fun M} (hf : tsupport f ⊆ P.K)
    (i : Fin M.dim) (z : Model M) :
    ‖write a f z‖ₑ ≤ ∫⁻ y : ℝ, ‖write a (dir (P.X i) f) (update z i y)‖ₑ := by
  have hc : HasCompactSupport (write a f) :=
    P.image_compact.of_isClosed_subset (isClosed_tsupport _) (P.support hf)
  have hd : ContDiff ℝ 1 (write a f) := (P.regular hf).of_le (by simp)
  have hm : ContDiff ℝ 1 (write a f ∘ update z i) := hd.comp (by convert contDiff_update 1 z i)
  have he := HasCompactSupport.enorm_le_lintegral_Ici_deriv hm
    (hc.comp_isClosedEmbedding (isClosedEmbedding_update z i)) (z i)
  simp only [comp_apply,update_eq_self] at he
  apply he.trans
  apply lintegral_mono' Measure.restrict_le_self
  intro y
  dsimp only
  rw [fderiv_comp_deriv _ (hd.differentiable one_ne_zero).differentiableAt
      (hasDerivAt_update z i y).differentiableAt,deriv_update,P.d_write hf]

lemma Patch.iterate (P : Patch a) (hF : All μ l F) (hs : ∀ r, tsupport (F r) ⊆ P.K)
    (s : Finset (Fin M.dim)) :
    ∃ H : Family M, All μ l H ∧ (∀ r, tsupport (H r) ⊆ P.K) ∧
      ∀ r z, ‖write a (F r) z‖ₑ ≤
        lmarginal (fun _ : Fin M.dim => (volume : Measure ℝ)) s
          (fun y => ‖write a (H r) y‖ₑ) z := by
  induction s using Finset.induction_on generalizing F with
  | empty => exact ⟨F,hF,hs,fun r z => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨H,hh,hk,hb⟩ := ih (hF.dir (P.X i)) (fun r => P.dir_support (hs r) _)
    refine ⟨H,hh,hk,fun r z => ?_⟩
    rw [lmarginal_insert _ ((P.regular (hk r)).continuous.measurable.enorm) hi]
    exact (P.step (hs r) i z).trans (lintegral_mono fun _ => hb r _)

lemma Patch.point_bound (P : Patch a) (hF : All μ l F) (hs : ∀ r, tsupport (F r) ⊆ P.K) :
    ∃ H : Family M, All μ l H ∧ (∀ r, tsupport (H r) ⊆ P.K) ∧
      ∀ r x, |F r x| ≤ ∫ z, |write a (H r) z| := by
  obtain ⟨H,hh,hk,hb⟩ := P.iterate hF hs Finset.univ
  refine ⟨H,hh,hk,fun r x => ?_⟩
  by_cases hx : x ∈ P.K
  · have e := hb r (extChartAt M.model a x)
    rw [lmarginal_univ,write_at (P.source hx)] at e
    have hc : HasCompactSupport (write a (H r)) :=
      P.image_compact.of_isClosed_subset (isClosed_tsupport _) (P.support (hk r))
    have ht := (P.regular (hk r)).continuous.integrable_of_hasCompactSupport (μ := volume) hc
    rw [← volume_pi] at e
    have hn := ENNReal.toReal_mono ht.hasFiniteIntegral.ne e
    rw [← integral_norm_eq_lintegral_enorm ht.aestronglyMeasurable] at hn
    simpa using hn
  · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (F r) from fun h => hx (hs r h)),
      abs_zero]
    exact integral_nonneg fun _ => abs_nonneg _


open private chartIntegrand_embedding chartIntegrand_support from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

lemma extend_continuous {U K : Set M} (ho : IsOpen U) (hk : IsClosed K) (hs : K ⊆ U)
    (w : U → ℝ) (hw : Continuous w) :
    ∃ W : M → ℝ, Continuous W ∧ ∀ x : U, x.val ∈ K → W x.val = w x := by
  obtain ⟨χ,hχ,h1⟩ := cutoff ho hk hs
  classical
  let W := fun x : M => if h : x ∈ U then χ x * w ⟨x,h⟩ else 0
  have hc : ContinuousOn W U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply ((χ.contMDiff.continuous.comp continuous_subtype_val).mul hw).congr
    intro x
    simp [W,x.property]
  refine ⟨W,continuous_iff_continuousAt.mpr ?_,fun x hx => ?_⟩
  · intro x
    by_cases h : x ∈ U
    · exact hc.continuousAt (ho.mem_nhds h)
    apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
      (show x ∈ (tsupport χ)ᶜ from fun hx => h (hχ hx))] with y hy
    simp [W,image_eq_zero_of_notMem_tsupport hy]
  · simp [W,x.property,h1 _ hx]

lemma Patch.transfer (P : Patch a) (hμ : Rep g μ) :
    ∃ W : M → ℝ, Continuous W ∧ ∀ f : Fun M, tsupport f ⊆ P.K →
      (∫ z, |write a f z|) = ∫ x, W x * |f x| ∂μ := by
  let G := Transport.metric g
  let c := Atlas.chart M a
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have hm := M.compatible (chart_mem_atlas _ a)
  let w := chartWeight G K c hm
  have hw : Continuous w := chartWeight_continuous G K c hm
  have hp (p : c.source) : 0 < w p := by
    obtain ⟨eq,lt⟩ := density_coordinates G K c hm p
    exact lt.trans_eq eq.symm
  have hs : P.K ⊆ c.source := by simpa [extChartAt_source,c,Atlas.chart] using P.source
  obtain ⟨W,hW,hW'⟩ := extend_continuous c.open_source P.compact.isClosed hs
    (fun p => (w p)⁻¹) (hw.inv₀ fun p => (hp p).ne')
  refine ⟨W,hW,?_⟩
  intro f hf
  let v : C_c(M, ℝ) := ⟨⟨fun x => W x * |f x|,hW.mul f.contMDiff.continuous.abs⟩,
    HasCompactSupport.of_compactSpace _⟩
  have hv : tsupport v ⊆ c.source := by
    apply subset_trans _ hs
    apply closure_minimal _ P.compact.isClosed
    intro x hx
    by_contra h
    apply hx
    change W x * |f x| = 0
    simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from fun hz => h (hf hz))]
  change _ = ∫ x, v x ∂μ
  rw [hμ v, integral_chart_sqrt G v K c hm hv]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  by_cases hz : z ∈ range (chartEmbedding c)
  · obtain ⟨p,rfl⟩ := hz
    rw [chartIntegrand_embedding]
    have e : chartEmbedding c p = extChartAt M.model a p.val :=
      (Support.AtlasComparison.extValue M a p.val).symm
    have hps : p.val ∈ (extChartAt M.model a).source := by rw [extChartAt_source]; exact p.property
    dsimp only
    rw [e,write_at hps]
    change |f p.val| = W p.val * |f p.val| * w p
    by_cases hk : p.val ∈ P.K
    · rw [hW' p hk,mul_comm (w p)⁻¹, mul_assoc,inv_mul_cancel₀ (hp p).ne',mul_one]
    simp [image_eq_zero_of_notMem_tsupport (show p.val ∉ tsupport f from fun hz => hk (hf hz))]
  · have ht : z ∉ tsupport (write a f) := by
      intro h
      obtain ⟨x,hx,rfl⟩ := P.support hf h
      exact hz ⟨⟨x,hs hx⟩,(Support.AtlasComparison.extValue M a x).symm⟩
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport ht,abs_zero]
    exact (support_subset_iff'.mp (chartIntegrand_support G v K c hm) z hz).symm


lemma abs_pair (f : Fun M) {W : M → ℝ} (hw : Continuous W) :
    (∫ x, W x * |f x| ∂μ)^2 ≤ Q μ f * (∫ x, W x * W x ∂μ) := by
  have hi {k : M → ℝ} (hk : Continuous k) : Integrable k μ :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf := f.contMDiff.continuous
  have h (c : ℝ) : 0 ≤ Q μ f * (c*c) + (-2*(∫ x, W x * |f x| ∂μ))*c +
      (∫ x, W x * W x ∂μ) := by
    let A := fun x => c*c * (f x * f x)
    let B := fun x => (-2*c) * (W x * |f x|)
    have ha : Integrable A μ := hi (continuous_const.mul (hf.mul hf))
    have hb : Integrable B μ := hi (continuous_const.mul (hw.mul hf.abs))
    have hc : Integrable (fun x => W x * W x) μ := hi (hw.mul hw)
    have hz : 0 ≤ ∫ x, A x + B x + W x * W x ∂μ := by
      apply MeasureTheory.integral_nonneg
      intro x
      dsimp [A,B]
      nlinarith [sq_nonneg (c * |f x| - W x),congrArg (fun y => c*c*y) (sq_abs (f x))]
    erw [integral_add (ha.add hb) hc,integral_add ha hb] at hz
    unfold A B at hz
    rw [integral_const_mul,integral_const_mul] at hz
    unfold Q pair
    linarith
  have e := discrim_le_zero h
  unfold discrim at e
  linarith

lemma Patch.uniform (P : Patch a) (hμ : Rep g μ) (hF : All μ l F)
    (hs : ∀ r, tsupport (F r) ⊆ P.K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in l, ∀ x, |F r x| < ε := by
  obtain ⟨H,hh,hk,hb⟩ := P.point_bound hF hs
  obtain ⟨W,hW,he⟩ := P.transfer hμ
  have ht : Small μ l H := hh 0
  unfold Small at ht
  have hz : Tendsto (fun r => Q μ (H r) * (∫ x, W x * W x ∂μ)) l (𝓝 0) := by
    simpa using ht.mul_const (∫ x, W x * W x ∂μ)
  filter_upwards [hz (Iio_mem_nhds (sq_pos_of_pos hε))] with r hr
  intro x
  apply (hb r x).trans_lt
  rw [he _ (hk r)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((abs_pair _ hW).trans_lt hr)

lemma patch_exists (hM : Closed M) (a : M) :
    ∃ P : Patch a, ∃ ρ : Fun M, tsupport ρ ⊆ P.K ∧ ∀ᶠ x in 𝓝 a, ρ x = 1 := by
  let : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.mp hM.2
  let e := extChartAt M.model a
  have ht : e a ∈ interior e.target :=
    M.model.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  have hc : ContinuousAt e a := (continuousOn_extChartAt a).continuousAt
    (extChartAt_source_mem_nhds a)
  have hu : e.source ∩ e ⁻¹' interior e.target ∈ 𝓝 a :=
    inter_mem (extChartAt_source_mem_nhds a) (hc (isOpen_interior.mem_nhds ht))
  obtain ⟨K,hk,hkc,hku⟩ := exists_mem_nhds_isClosed_subset hu
  have hs : K ⊆ e.source := hku.trans inter_subset_left
  obtain ⟨χ,hχ,h1⟩ := cutoff (isOpen_extChartAt_source a) hkc hs
  let X := fun i => patchField (isOpen_extChartAt_source a) χ hχ (extend_smooth a (basis a i))
  have he (i) (x) (hx : x ∈ K) : (X i).val x = coordField a i x := by
    change χ x • coordField a i x = _
    rw [h1 _ hx,one_smul]
  obtain ⟨B,hb,hbc,hbk⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hk)
  obtain ⟨ρ,hρ,hρ'⟩ := cutoff isOpen_interior hbc hbk
  exact ⟨⟨K,hkc.isCompact,hs,fun x hx => (hku hx).2,X,he⟩,ρ,hρ.trans interior_subset,
    eventually_of_mem hb hρ'⟩

lemma All.local_uniform (hF : All μ l F) (hM : Closed M) (hμ : Rep g μ) (x : M)
    {ε : ℝ} (hε : 0 < ε) : ∃ V ∈ 𝓝 x, ∀ᶠ r in l, ∀ y ∈ V, |F r y| < ε := by
  obtain ⟨P,ρ,hρ,h1⟩ := patch_exists hM x
  have hm : All μ l (fun r => F r * ρ) := fun n => s_mul (hF n) ρ
  have hs (r : ℝ) : tsupport (F r * ρ) ⊆ P.K := by
    apply closure_minimal _ P.compact.isClosed
    intro y hy
    apply hρ
    apply subset_closure
    intro h
    exact hy (show F r y * ρ y = 0 by rw [h,mul_zero])
  refine ⟨{y | ρ y = 1},h1,?_⟩
  filter_upwards [P.uniform hμ hm hs hε] with r hr
  intro y hy
  have he : |F r y * ρ y| < ε := hr y
  rwa [show ρ y = 1 from hy,mul_one] at he


def Evolution (μ : Measure M) (D : Set ℝ) (J : ℕ → Family M) : Prop :=
  ∀ m t, t ∈ D →
    All μ (𝓝 t) (fun r => J m r - J m t) ∧
    All μ (𝓝[≠] t) (fun r => (r-t)⁻¹ • (J m r - J m t) - J (m+1) t)

variable {J : ℕ → Family M}

lemma Evolution.shift (h : Evolution μ D J) :
    Evolution μ D (fun m => J (m+1)) := fun m => h (m+1)

lemma Evolution.spatial (h : Evolution μ D J) (X : Field M) :
    Evolution μ D (fun m r => dir X (J m r)) := by
  intro m t ht
  exact ⟨by simpa only [map_sub] using ((h m t ht).1.dir X),
    by simpa only [map_sub,map_smul] using ((h m t ht).2.dir X)⟩

lemma Evolution.time (h : Evolution μ D J) (hM : Closed M) (hμ : Rep g μ)
    {t : ℝ} (ht : t ∈ D) (x : M) :
    HasDerivAt (fun r => J 0 r x) (J 1 t x) t := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V,hV,h'⟩ := (h 0 t ht).2.local_uniform hM hμ x hε
  filter_upwards [h'] with r hr
  rw [Real.dist_eq,slope_def_field,div_eq_inv_mul]
  exact hr x (mem_of_mem_nhds hV)

lemma Evolution.cont (h : Evolution μ D J) (hM : Closed M) (hμ : Rep g μ)
    {t : ℝ} (ht : t ∈ D) (x : M) :
    ContinuousAt (fun p : ℝ × M => J 0 p.1 p.2) (t,x) := by
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨V,hV,h'⟩ := (h 0 t ht).1.local_uniform hM hμ x (half_pos hε)
  have he := (Metric.continuousAt_iff' (b := x)).mp (J 0 t).contMDiff.continuous.continuousAt (ε/2) (half_pos hε)
  filter_upwards [continuousAt_fst.eventually h',continuousAt_snd hV,
    continuousAt_snd.eventually he] with p hr hv hp
  apply lt_of_le_of_lt (dist_triangle _ (J 0 t p.2) _)
  have e : dist (J 0 p.1 p.2) (J 0 t p.2) < ε/2 := by
    rw [Real.dist_eq]
    exact hr p.2 hv
  exact (add_lt_add e hp).trans_eq (add_halves ε)

lemma lap_pow_sub (g : RiemannianMetric M) (m : ℕ) (f h : Fun M) :
    (lap g)^[m] (f-h) = (lap g)^[m] f - (lap g)^[m] h := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iterate_succ_apply',ih,lap_sub]

lemma lap_pow_smul (g : RiemannianMetric M) (m : ℕ) (c : ℝ) (f : Fun M) :
    (lap g)^[m] (c • f) = c • (lap g)^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iterate_succ_apply',ih,lap_smul]

lemma lap_pow_apply (g : RiemannianMetric M) (m : ℕ) (f : Fun M) :
    ⇑((lap g)^[m] f) = (laplacian g)^[m] (f : M → ℝ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply',iterate_succ_apply',← ih]
    rfl

lemma evolution_of_powers (hM : Closed M) (hμ : Rep g μ) (f : Family M)
    (hc : ∀ t ∈ D, ∀ m, Small μ (𝓝 t) (fun r => (lap g)^[m] (f r) - (lap g)^[m] (f t)))
    (hd : ∀ t ∈ D, ∀ m : ℕ, Small μ (𝓝[≠] t) (fun r =>
      (r-t)⁻¹ • ((lap g)^[m] (f r) - (lap g)^[m] (f t)) - (lap g)^[m+1] (f t))) :
    Evolution μ D (fun m r => (lap g)^[m] (f r)) := by
  intro m t ht
  constructor
  · apply all_levels hM hμ
    intro j
    simp_rw [lap_pow_sub,← iterate_add_apply]
    exact hc t ht _
  · apply all_levels hM hμ
    intro j
    simp_rw [lap_pow_sub,lap_pow_smul,lap_pow_sub,← iterate_add_apply,← Nat.add_assoc]
    exact hd t ht _


lemma coordinate_total {m : ℕ} (A : (Fin m → ℝ) →L[ℝ] ℝ) (b : Fin m → ℝ)
    (ha : ∀ i, A (Pi.single i 1) = b i) :
    A = ∑ i, (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (b i) := by
  apply ContinuousLinearMap.ext
  intro y
  have e : ∑ i, y i • (Pi.single i 1 : Fin m → ℝ) = y := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  let ev := ContinuousLinearMap.apply ℝ ℝ y
  change A y = ev _
  rw [map_sum]
  conv_lhs => rw [← e,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,ha]
  rfl

def Patch.domain (P : Patch a) :=
  interior (extChartAt M.model a).target ∩
    (extChartAt M.model a).symm ⁻¹' interior P.K

lemma Patch.domain_open (P : Patch a) : IsOpen P.domain := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have ht := mem_interior_iff_mem_nhds.mp hz.1
  exact inter_mem (isOpen_interior.mem_nhds hz.1)
    (((continuousOn_extChartAt_symm a).continuousAt ht) (isOpen_interior.mem_nhds hz.2))

def chartFn (a : M) (F : Family M) (r : ℝ) (z : Model M) :=
  F r ((extChartAt M.model a).symm z)

def Patch.spaceD (P : Patch a) (F : Family M) (r : ℝ) (z : Model M) : Model M →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).smulRight
    (chartFn a (fun t => dir (P.X i) (F t)) r z)

lemma Patch.space_hasDeriv (P : Patch a) (F : Family M) (r : ℝ) {z : Model M}
    (hz : z ∈ P.domain) : HasFDerivAt (chartFn a F r) (P.spaceD F r z) z := by
  have ht := mem_interior_iff_mem_nhds.mp hz.1
  have hd : DifferentiableAt ℝ (chartFn a F r) z := by
    have h := (F r).contMDiff.contMDiffAt.comp z ((contMDiffOn_extChartAt_symm a).contMDiffAt ht)
    exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  suffices eq : fderiv ℝ (chartFn a F r) z = P.spaceD F r z by
    rw [← eq]
    exact hd.hasFDerivAt
  apply coordinate_total _ (fun i => chartFn a (fun t => dir (P.X i) (F t)) r z)
  intro i
  let e := extChartAt M.model a
  have hx := e.map_target (interior_subset hz.1)
  have he := e.right_inv (interior_subset hz.1)
  have h := chart_deriv hx (F r) (w := chartFn a F r)
    (fun y hy => congrArg (F r) (e.left_inv hy))
    (show DifferentiableAt ℝ (chartFn a F r) (e (e.symm z)) by rwa [he]) i
  change fderiv ℝ (chartFn a F r) (e (e.symm z)) _ = _ at h
  rw [he] at h
  change _ = d (F r) (e.symm z) ((P.X i).val (e.symm z))
  rw [P.eq _ _ (interior_subset hz.2)]
  exact h

def timeD (a : M) (F : Family M) (r : ℝ) (z : Model M) : ℝ →L[ℝ] ℝ :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (chartFn a F r z)

lemma Evolution.chart_cont (h : Evolution μ D J) (hM : Closed M) (hμ : Rep g μ)
    (P : Patch a) :
    ContinuousOn (uncurry (chartFn a (J 0))) (D ×ˢ P.domain) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  have hc := (continuousOn_extChartAt_symm a).continuousAt (mem_interior_iff_mem_nhds.mp hz.1)
  exact ((h.cont hM hμ ht ((extChartAt M.model a).symm z)).comp (x := (t,z))
    (f := fun p : ℝ × Model M => (p.1,(extChartAt M.model a).symm p.2))
    (continuousAt_fst.prodMk (hc.comp continuousAt_snd))).continuousWithinAt

lemma Evolution.chart_step (h : Evolution μ D J) (hM : Closed M) (hμ : Rep g μ)
    (P : Patch a) (ho : IsOpen D) (n : ℕ)
    (ih : ∀ J' : ℕ → Family M, Evolution μ D J' →
      ContDiffOn ℝ n (uncurry (chartFn a (J' 0))) (D ×ˢ P.domain)) :
    ContDiffOn ℝ ((n:ℕ∞ω)+1) (uncurry (chartFn a (J 0))) (D ×ˢ P.domain) := by
  let U := D ×ˢ P.domain
  have hU : IsOpen U := ho.prod P.domain_open
  have dt : ContDiffOn ℝ n (uncurry (timeD a (J 1))) U :=
    contDiffOn_const.smulRight (ih _ h.shift)
  have dx : ContDiffOn ℝ n (uncurry (P.spaceD (J 0))) U := by
    unfold Patch.spaceD uncurry
    apply ContDiffOn.sum
    intro i _
    exact contDiffOn_const.smulRight (ih _ (h.spatial (P.X i)))
  have hd (p : ℝ × Model M) (hp : p ∈ U) :
      HasFDerivAt (uncurry (chartFn a (J 0)))
        ((timeD a (J 1) p.1 p.2).coprod (P.spaceD (J 0) p.1 p.2)) p := by
    apply HasStrictFDerivAt.hasFDerivAt
    refine hasStrictFDerivAt_uncurry_coprod (u := p) (f := chartFn a (J 0)) (f₁ := timeD a (J 1)) (f₂ := P.spaceD (J 0)) ?_ ?_ ?_ ?_
    · filter_upwards [hU.mem_nhds hp] with q hq
      exact (h.time hM hμ hq.1 ((extChartAt M.model a).symm q.2)).hasFDerivAt
    · filter_upwards [hU.mem_nhds hp] with q hq
      exact P.space_hasDeriv _ _ hq.2
    · exact dt.continuousOn.continuousAt (hU.mem_nhds hp)
    · exact dx.continuousOn.continuousAt (hU.mem_nhds hp)
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact ((dt.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ (Model M)))).add
    (dx.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ (Model M))))).congr
      (fun p hp => (hd p hp).fderiv)

theorem Evolution.smooth (h : Evolution μ D J) (hM : Closed M) (hμ : Rep g μ)
    (ho : IsOpen D) {t : ℝ} (ht : t ∈ D) (x : M) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => J 0 p.1 p.2) (t,x) := by
  obtain ⟨P,ρ,hρ,h1⟩ := patch_exists hM x
  have hk : P.K ∈ 𝓝 x := by
    filter_upwards [h1] with y hy
    exact hρ (subset_closure (show y ∈ Function.support ρ from show ρ y ≠ 0 by rw [hy]; exact one_ne_zero))
  let e := extChartAt M.model x
  have hx : e x ∈ P.domain := by
    let : BoundarylessManifold M.model M :=
      ModelWithCorners.Boundaryless.iff_boundary_eq_empty.mp hM.2
    refine ⟨M.model.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint,?_⟩
    change e.symm (e x) ∈ interior P.K
    rw [e.left_inv (mem_extChartAt_source _)]
    exact mem_interior_iff_mem_nhds.mpr hk
  have hd : ContDiffOn ℝ ∞ (uncurry (chartFn x (J 0))) (D ×ˢ P.domain) := by
    rw [contDiffOn_infty]
    intro n
    induction n generalizing J with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact h.chart_cont hM hμ P
    | succ n ih =>
      rw [Nat.cast_succ]
      exact h.chart_step hM hμ P ho n (fun J' h' => ih h')
  have hdm := contMDiffAt_iff_contDiffAt.mpr
    (hd.contDiffAt ((ho.prod P.domain_open).mem_nhds (show (t,e x) ∈ D ×ˢ P.domain from ⟨ht,hx⟩)))
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e x :=
    contMDiffAt_extChartAt' (by simp [e])
  have hm : ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ × Model M) ∞
      (fun p : ℝ × M => (p.1,e p.2)) (t,x) :=
    contMDiffAt_fst.prodMk_space (he.comp (t,x) contMDiffAt_snd)
  apply (hdm.comp (t,x) hm).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd (extChartAt_source_mem_nhds (I := M.model) x)] with p hp
  exact congrArg (J 0 p.1) (e.left_inv hp).symm

def slices (hu : Heat.ScalarSolves g u) : Family M :=
  fun r => if hr : 0 < r then mk (hu r hr).1 else 0

lemma slices_eq (hu : Heat.ScalarSolves g u) {r : ℝ} (hr : 0 < r) :
    ⇑(slices hu r) = u r := by
  unfold slices
  rw [dite_eq_left hr]
  rfl

set_option maxHeartbeats 1200000 in
theorem heat_smooth (hM : Closed M) (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x) {N : ℕ} {t : ℝ} (ht : t ∈ window u N) (x : M) :
    ContMDiffAt ((𝓘(ℝ, ℝ)).prod M.model) 𝓘(ℝ, ℝ) ∞ (uncurry u) (t,x) := by
  obtain ⟨ν,hfin,hpos,hrep,hpowers⟩ := laplacian_powers hM hu hp
  have he : Evolution ν (window u N) (fun m r => (lap g)^[m] (slices hu r)) := by
    apply evolution_of_powers hM (μ := ν) (g := g) hrep
    · intro s hs m
      apply (hpowers N s hs m).1.congr'
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      change (∫ y, _ ∂ν) = ∫ y, (((lap g)^[m] (slices hu r)) y -
        ((lap g)^[m] (slices hu s)) y) * (((lap g)^[m] (slices hu r)) y -
        ((lap g)^[m] (slices hu s)) y) ∂ν
      simp only [lap_pow_apply,slices_eq hu hs.1,slices_eq hu hr,sq]
    · intro s hs m
      apply (hpowers N s hs m).2.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs.1)] with r hr
      unfold Q pair
      apply integral_congr_ae
      apply ae_of_all
      intro y
      let B := fun z => (r-s)⁻¹ * (((lap g)^[m] (slices hu r)) z -
        ((lap g)^[m] (slices hu s)) z) - ((lap g)^[m+1] (slices hu s)) z
      change _ = B y * B y
      simp only [B,lap_pow_apply,slices_eq hu hs.1,slices_eq hu hr,sq]
  apply (he.smooth hM (g := g) hrep (isOpen_Ioi.inter isOpen_interior) ht x).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst (Ioi_mem_nhds ht.1)] with p hp
  exact (congrFun (slices_eq hu hp) p.2).symm

end Spatial
end IndexGeometry.GEO12.LiYau.Interior

namespace IndexGeometry.GEO12.LiYau
open scoped ContDiff

theorem interiorRegularity (M : Manifold) (g : RiemannianMetric M) (hM : Closed M)
    (_hd : 1 ≤ M.dim) (_hc : ConnectedSpace M) (_hr : ∀ x v, 0 ≤ Geometry.ricci g x v v)
    (u : ℝ → M → ℝ) (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    (t : ℝ) (ht : 0 < t) (hb : ∃ n : ℕ, t ∈ interior {r : ℝ | ∀ y : M, u r y ≤ (n : ℝ)})
    (x : M) :
    ContMDiffAt ((modelWithCornersSelf ℝ ℝ).prod M.model) (modelWithCornersSelf ℝ ℝ)
      ∞ (Function.uncurry u) (t,x) := by
  obtain ⟨n,hn⟩ := hb
  let : CompactSpace M := hM.1
  exact Interior.Spatial.heat_smooth hM hu hp (N := n) (t := t) ⟨ht,hn⟩ x

end IndexGeometry.GEO12.LiYau
