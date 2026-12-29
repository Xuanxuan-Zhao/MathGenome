import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizingLineBoundary
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BVJumps
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace A056.LineBoundary
open Jumps

abbrev Line := ↥(univ : Set (E 1))
variable {s t W K : Set (E 1)} {μ : Measure Line}

lemma centered {X : E 1 → E 1} (hX : IsBVTest univ X)
    (hu : L1Loc univ (characteristic s)) (c : ℝ) :
    BV.action (characteristic s) X = ∫ x, (characteristic s x - c) * divergence X x := by
  have hc : L1Loc (univ : Set (E 1)) (fun _ => c) :=
    fun _ h _ => integrableOn_const h.measure_lt_top.ne
  simp_rw [sub_mul]
  rw [integral_sub (BV.intTest hu hX) (BV.intTest hc hX), integral_const_mul,
    Reduced.divInt hX, mul_zero, sub_zero]
  rfl

set_option maxHeartbeats 800000 in
lemma patch (hs : GloballyMinimizesPerimeter s)
    (ho : IsOpen W) (hw : IsCompact (closure W)) (hk : IsCompact K) (hkw : K ⊆ W)
    (c : ℝ) (hc : c = 0 ∨ c = 1)
    (he : ∀ᵐ x ∂volume, x ∈ W → x ∉ K → characteristic s x = c) :
    perimeter s W = 0 := by
  let t : Set (E 1) := (s \ W) ∪ (W ∩ { x : E 1 | c = 1 })
  have ht : NullMeasurableSet t volume :=
    (hs.2.1.diff ho.measurableSet.nullMeasurableSet).union
      (ho.measurableSet.inter (MeasurableSet.const _)).nullMeasurableSet
  have inside (x : E 1) (hx : x ∈ W) : characteristic t x = c := by
    rcases hc with h|h <;> simp [characteristic,t,hx,h]
  have outside (x : E 1) (hx : x ∉ W) : characteristic t x = characteristic s x := by
    by_cases h : x ∈ s <;> simp [characteristic,t,hx,h]
  have eq : ∀ᵐ x ∂volume, x ∉ K → characteristic t x = characteristic s x := by
    filter_upwards [he] with x h hK
    by_cases hx : x ∈ W
    · exact (inside x hx).trans (h hx hK).symm
    exact outside x hx
  have hl : L1Loc univ (characteristic t) := by
    intro A hA _
    have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
    exact (integrable_const (1 : ℝ)).indicator₀ (ht.mono_ac Measure.restrict_le_self.absolutelyContinuous)
  obtain ⟨U,hu,hku,huw⟩ := normal_exists_closure_subset hk.isClosed ho hkw
  obtain ⟨V,hv,huv,hvw⟩ := normal_exists_closure_subset isClosed_closure ho huw
  obtain ⟨f,hf,hr,hz,h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1)
    isClosed_closure hv.isClosed_compl (disjoint_compl_right.mono_left huv)
  have hb : IsBVLoc univ (characteristic t) := by
    refine ⟨hl,fun A ha hac has => lt_of_le_of_lt ?_ (hs.2.2.1.2 A ha hac has)⟩
    refine iSup_le fun X => iSup_le fun hX => iSup_le fun b => ?_
    let Y := fun x => f x • X x
    have hsub : tsupport Y ⊆ tsupport X := closure_mono (by
      intro x hx h
      exact hx (by simp [Y,show X x = 0 from h]))
    have hY : IsBVTest A Y :=
      ⟨hf.smul hX.1,hX.2.1.isCompact.of_isClosed_subset isClosed_closure hsub,hsub.trans hX.2.2⟩
    have by1 (x) : ‖Y x‖ ≤ 1 := by
      have h := hr (mem_range_self x)
      rw [show Y x = f x • X x from rfl,norm_smul,Real.norm_of_nonneg h.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans (b x)
    refine le_iSup_of_le Y (le_iSup_of_le hY (le_iSup_of_le by1 ?_))
    rw [BV.action_eq _ hX.2.2,BV.action_eq _ hY.2.2,
      centered ⟨hX.1,hX.2.1,subset_univ _⟩ hl c,
      centered ⟨hY.1,hY.2.1,subset_univ _⟩ hs.2.2.1.1 c]
    apply le_of_eq
    congr 1
    apply integral_congr_ae
    filter_upwards [eq] with x h
    by_cases hx : x ∈ W
    · rw [inside x hx,sub_self,zero_mul]
      by_cases hK : x ∈ K
      · have hy : Y =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hu.mem_nhds (hku hK)] with y hy
          simp [Y,(hz y).mp (subset_closure hy)]
        simp [divergence,hy.fderiv_eq]
      · rw [← h hK,inside x hx,sub_self,zero_mul]
    · have hy : Y =ᶠ[𝓝 x] X := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (mt (@hvw x) hx)] with y hy
        simp [Y,(h1 y).mp (fun h => hy (subset_closure h))]
      rw [outside x hx,divergence,divergence,hy.fderiv_eq]
  have changeSet : CompactChange W s t := by
    refine ⟨K,hk,hkw,?_⟩
    filter_upwards [eq] with x h hx
    specialize h hx
    by_cases a : x ∈ s <;> by_cases b : x ∈ t <;> simp [characteristic,a,b] at h ⊢
  apply nonpos_iff_eq_zero.mp
  refine (hs.2.2.2 W ho hw (subset_univ _) t ht hb changeSet).trans ?_
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun _ => ?_
  rw [BV.action_eq _ hX.2.2,centered ⟨hX.1,hX.2.1,subset_univ _⟩ hl c]
  have hz' (x) : (characteristic t x - c) * divergence X x = 0 := by
    by_cases hx : x ∈ W
    · simp [inside x hx]
    simp [BV.divZero (mt (@hX.2.2 x) hx)]
  simp [hz']

lemma compactInterval (a b : ℝ) : IsCompact (coord ⁻¹' Icc a b) := by
  rw [show coord ⁻¹' Icc a b = coord.symm '' Icc a b by
    ext x
    exact ⟨fun h => ⟨coord x,h,coord.symm_apply_apply x⟩,by
      rintro ⟨t,ht,rfl⟩; simpa using ht⟩]
  exact isCompact_Icc.image coord.symm.continuous

def point (a : ℝ) : Line := ⟨coord.symm a,mem_univ _⟩

def Step (μ : Measure Line) (g : ℝ → ℝ) : Prop :=
  ∀ a, ∃ l r : ℝ, 0 < r ∧ (l = 0 ∨ l = 1) ∧ (g a = 0 ∨ g a = 1) ∧
    (∀ y : ℝ, |y-a| < r → g y = if y < a then l else g a) ∧
    (point a ∈ μ.support ↔ l ≠ g a)

variable {g : ℝ → ℝ}

lemma separate (hs : GloballyMinimizesPerimeter s) (hm : IsPerimeterMeasure s μ)
    (hg : Step μ g) (he : ∀ᵐ x ∂volume, g (coord x) = characteristic s x)
    {a p b : ℝ} (ha : a < p) (hb : p ≤ b) (hp : point p ∈ μ.support) :
    g a ≠ g b := by
  intro e
  obtain ⟨l,r,hr,_,hc,hra,_⟩ := hg a
  obtain ⟨m,d,hd,_,_,hdb,_⟩ := hg b
  let W := coord ⁻¹' Ioo a (b+d)
  let K := coord ⁻¹' Icc (a+r/2) b
  have ho : IsOpen W := isOpen_Ioo.preimage coord.continuous
  have hw : IsCompact (closure W) := (compactInterval a (b+d)).of_isClosed_subset
    isClosed_closure (closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage coord.continuous))
  have hkw : K ⊆ W := by
    intro x hx
    obtain ⟨h,h'⟩ : a+r/2 ≤ coord x ∧ coord x ≤ b := hx
    exact ⟨by linarith,by linarith⟩
  have hz : perimeter s W = 0 := by
    apply patch hs ho hw (compactInterval _ _) hkw (g a) hc
    filter_upwards [he] with x hx hw' hk
    obtain ⟨h,h'⟩ : a < coord x ∧ coord x < b+d := hw'
    rw [← hx]
    by_cases H : coord x ≤ b
    · have hlt : coord x < a+r/2 := lt_of_not_ge fun ht => hk ⟨ht,H⟩
      rw [hra _ (abs_lt.mpr ⟨by linarith,by linarith⟩),ite_eq_right h.not_gt]
    · rw [hdb _ (abs_lt.mpr ⟨by linarith,by linarith⟩),ite_eq_right (not_lt.mpr (lt_of_not_ge H).le),e]
  have hmemb : (point p).val ∈ W := by
    change coord (coord.symm p) ∈ Ioo a (b+d)
    rw [coord.apply_symm_apply]
    exact ⟨ha,by linarith⟩
  obtain ⟨D,hD,rfl⟩ := hm
  have hpos := (Measure.mem_support_iff_forall _).mp hp _
    (continuous_subtype_val.continuousAt (ho.mem_nhds hmemb))
  rw [← (bvVariation_theorem isOpen_univ hD.1).2.1 D hD |>.2.2 W ho (subset_univ _)] at hpos
  exact hpos.ne' hz

lemma binary {a b c : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> simp_all

lemma classify (hs : GloballyMinimizesPerimeter s) (hm : IsPerimeterMeasure s μ)
    (hg : Step μ g) (he : ∀ᵐ x ∂volume, g (coord x) = characteristic s x)
    {p : ℝ} (hp : point p ∈ μ.support) :
    μ.support = {point p} ∧
    ∃ l, (l = 0 ∨ l = 1) ∧ (g p = 0 ∨ g p = 1) ∧ l ≠ g p ∧
      ∀ y, g y = if y < p then l else g p := by
  have sep := @separate s μ g hs hm hg he
  have bin (x) : g x = 0 ∨ g x = 1 := by
    obtain ⟨_,_,_,_,h,_⟩ := hg x
    exact h
  let a := p - 1
  have ha : a < p := by unfold a; linarith
  have h := sep ha le_rfl hp
  have left (y) (hy : y < p) : g y = g a :=
    binary (bin p) (bin y) (bin a) (sep hy le_rfl hp).symm h.symm
  have right (y) (hy : p ≤ y) : g y = g p :=
    binary (bin a) (bin y) (bin p) (sep ha hy hp) h
  refine ⟨?_,g a,bin a,bin p,h,fun y => ?_⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.mpr hp)
    intro z hz
    let q := coord z.val
    have eq : point q = z := Subtype.ext (coord.symm_apply_apply _)
    rw [← eq] at hz ⊢
    rcases lt_trichotomy q p with hq|hq|hq
    · have hq' : q-1 < q := by linarith
      exact (sep hq' le_rfl hz ((left _ (hq'.trans hq)).trans (left q hq).symm)).elim
    · rw [hq]; exact mem_singleton _
    · exact (sep hq le_rfl hz (right q hq.le).symm).elim
  · split
    · exact left _ ‹_›
    · exact right _ (le_of_not_gt ‹_›)

lemma center {p l : ℝ} (hne : l ≠ g p) (hg : ∀ y, g y = if y < p then l else g p)
    (he : ∀ᵐ x ∂volume, g (coord x) = characteristic s x)
    (hc : IsSetCone s) : p = 0 := by
  have h : ∀ᵐ x ∂(volume : Measure (E 1)), g (2 * coord x) = g (coord x) := by
    filter_upwards [he,(Measure.quasiMeasurePreserving_smul volume (show (2:ℝ) ≠ 0 by norm_num)).ae he,
      hc.2 2 (by norm_num)] with x hx hy hz
    rw [map_smul,smul_eq_mul] at hy
    exact hy.trans (hz.trans hx.symm)
  have H (a b : ℝ) (hab : a < b) : ∃ y ∈ Ioo a b, g (2*y) = g y := by
    have hp : 0 < volume (coord ⁻¹' Ioo a b) := by
      rw [coord.measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet]
      exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)
    by_contra! hn
    exact hp.ne' (measure_mono_null (fun x hx => hn _ hx) (ae_iff.mp h))
  rcases lt_trichotomy p 0 with hp|hp|hp
  · obtain ⟨y,⟨h₁,h₂⟩,hy⟩ := H p (p/2) (by linarith)
    rw [hg (2*y),hg y,ite_eq_left (by linarith : 2*y < p),ite_eq_right h₁.not_gt] at hy
    exact (hne hy).elim
  · exact hp
  · obtain ⟨y,⟨h₁,h₂⟩,hy⟩ := H (p/2) p (by linarith)
    rw [hg (2*y),hg y,ite_eq_right (by linarith : ¬ 2*y < p),ite_eq_left h₂] at hy
    exact (hne hy.symm).elim

lemma data (hs : GloballyMinimizesPerimeter s) (hn : perimeter s univ ≠ 0) :
    ∃ μ : Measure Line, IsPerimeterMeasure s μ ∧ μ ≠ 0 ∧
      μ = Measure.count.restrict μ.support ∧
      ∃ g, Step μ g ∧ ∀ᵐ x ∂volume, g (coord x) = characteristic s x := by
  have h := bvVariation_theorem isOpen_univ hs.2.2.1.1
  obtain ⟨D,hD⟩ := h.1.mp hs.2.2.1
  obtain ⟨_,⟨σ,ha,hb,hσ⟩,hm⟩ := h.2.1 D hD
  have hp : IsOutwardPolar s D.variation (-σ) := by
    refine ⟨ha.aemeasurable.neg,by simpa using hb,D,hD,rfl,fun W A hA => ?_⟩
    have : IsFiniteMeasure (D.variation.restrict W.val) := by
      rw [D.variation_restrict]
      exact D.property.1 W
    rw [hσ,withDensityᵥ_apply (BV.unitInt ha (ae_restrict_of_ae hb)) hA,
      Measure.restrict_restrict hA]
    simp [integral_neg]
  obtain ⟨hc,_,_,_,f,he,hf,_⟩ := bvJumps isOpen_univ
    ⟨subset_univ s,hs.2.1,hs.2.2.1⟩ hp
  refine ⟨D.variation,⟨D,hD,rfl⟩,?_,hc,fun a => f (coord.symm a),?_,?_⟩
  · intro hz
    apply hn
    rw [perimeter,hm _ isOpen_univ (subset_univ _),hz]
    rfl
  · intro a
    obtain ⟨l,r,hr,hl,hg,hball,hj,_⟩ := hf (point a)
    refine ⟨l,r,hr,hl,hg,fun y hy => hball (coord.symm y) ?_,hj⟩
    change dist (coord.symm y) (coord.symm a) < r
    rwa [coord.symm.isometry.dist_eq,Real.dist_eq]
  · rw [Measure.restrict_univ] at he
    simp only [coord.symm_apply_apply]
    exact he

end A056.LineBoundary

namespace A056
open LineBoundary Jumps

theorem minimizingLineBoundary : minimizingLineBoundarySpec := by
  intro s hs hn
  obtain ⟨μ,hm,hnz,hcount,g,hg,he⟩ := LineBoundary.data hs hn
  obtain ⟨z,hz⟩ := Set.nonempty_iff_ne_empty.mpr (mt Measure.support_eq_empty_iff.mp hnz)
  let p := coord z.val
  have hp : point p ∈ μ.support := by
    rwa [show point p = z from Subtype.ext (coord.symm_apply_apply _)]
  obtain ⟨hsupp,l,hl,hr,hne,hstep⟩ := classify hs hm hg he hp
  have hd : μ = Measure.dirac (point p) := by
    rw [hcount,hsupp,Measure.restrict_singleton,Measure.count_singleton,one_smul]
  refine ⟨point p,hd ▸ hm,?_,?_,?_⟩
  · rintro m ⟨D,hD,rfl⟩
    obtain ⟨D',hD',rfl⟩ := hm
    rw [Reduced.gradientUnique isOpen_univ hD hD']
    exact ⟨hd,hsupp⟩
  · have eq : ∀ᵐ x ∂volume, (x ∈ s ↔ (if coord x < p then l else g p) = 1) := by
      filter_upwards [he] with x hx
      rw [← hstep,hx]
      by_cases h : x ∈ s <;> simp [characteristic,h]
    rcases hl with rfl|rfl
    · right
      have h : g p = 1 := hr.resolve_left hne.symm
      filter_upwards [eq] with x hx
      change (x ∈ s) = (p ≤ coord x)
      exact propext (by simpa [h] using hx)
    · left
      have h : g p = 0 := hr.resolve_right hne.symm
      filter_upwards [eq] with x hx
      change (x ∈ s) = (coord x < p)
      exact propext (by simpa [h] using hx)
  · intro hc
    change coord.symm p = 0
    rw [LineBoundary.center hne hstep he hc,map_zero]

end A056
