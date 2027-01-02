import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakHeatRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakHeatMixed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakHeatEmbedding

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace IndexGeometry.GEO12.Support.WeakHeat
open Specs.IndexGeometry.GEO12.WeakHeat

variable {n : ℕ} {Q : Cylinder n} {u v w : Scalar n}

theorem dense_interior (Q : Cylinder n) : Q.region ⊆ closure (interior Q.region) := by
  unfold Cylinder.region
  rw [interior_prod_eq, Q.isOpen.interior_eq, closure_prod_eq]
  exact prod_mono subset_closure (Ioc_subset_closure_interior _ _)

structure Rep (Q : Cylinder n) (u : Scalar n) (U : Set (Point n)) (v : Scalar n) : Prop where
  op : IsOpen U
  cont : ContinuousOn v (U ∩ Q.region)
  ae : u =ᵐ[volume.restrict (U ∩ Q.region)] v

variable {U V : Set (Point n)}

/-- On the overlap, almost everywhere uniqueness extends by continuity to the
later face, since every point there is approached from the interior. -/
theorem Rep.agree (hv : Rep Q u U v) (hw : Rep Q u V w) :
    EqOn v w ((U ∩ V) ∩ Q.region) := by
  have a : (U ∩ V) ∩ Q.region ⊆ U ∩ Q.region := fun _ h => ⟨h.1.1,h.2⟩
  have b : (U ∩ V) ∩ Q.region ⊆ V ∩ Q.region := fun _ h => ⟨h.1.2,h.2⟩
  have e : u =ᵐ[volume.restrict ((U ∩ V) ∩ Q.region)] v :=
    ae_restrict_of_ae_restrict_of_subset a hv.ae
  refine Measure.eqOn_of_ae_eq (e.symm.trans (ae_restrict_of_ae_restrict_of_subset b hw.ae))
    (hv.cont.mono a) (hw.cont.mono b) ?_
  rw [interior_inter, (hv.op.inter hw.op).interior_eq]
  exact (inter_subset_inter_right (U ∩ V) (dense_interior Q)).trans
    (hv.op.inter hw.op).inter_closure

def chosen (Q : Cylinder n) (u : Scalar n) (z : Point n) : ℝ := by
  classical
  exact if h : ∃ r : ℝ, ∃ U v, z ∈ U ∧ Rep Q u U v ∧ v z = r then h.choose else 0

theorem Rep.chosen_eq (hv : Rep Q u U v) : EqOn (chosen Q u) v (U ∩ Q.region) := by
  classical
  intro z hz
  have h : ∃ r : ℝ, ∃ V w, z ∈ V ∧ Rep Q u V w ∧ w z = r :=
    ⟨_, U, v, hz.1, hv, rfl⟩
  unfold chosen
  rw [dite_eq_left h]
  obtain ⟨V,w,hzV,hw,he⟩ := h.choose_spec
  exact he.symm.trans (hw.agree hv ⟨⟨hzV,hz.1⟩,hz.2⟩)

def LocalOrder (Q : Cylinder n) (u : Scalar n) (k : ℕ) (z : Point n) : Prop :=
  ∃ U v, z ∈ U ∧ Rep Q u U v ∧ ContDiffOn ℝ k v (U ∩ Q.region)

/-- The neighborhoods and representatives may depend on the order. Agreement
gives smoothness of one function, and a countable cover gives the global a.e. equality. -/
theorem glue (h : ∀ k z, z ∈ Q.region → LocalOrder Q u k z) :
    ContDiffOn ℝ ∞ (chosen Q u) Q.region ∧ u =ᵐ[volume.restrict Q.region] chosen Q u := by
  constructor
  · refine contDiffOn_infty.mpr fun k z hz => ?_
    obtain ⟨U,v,hu,hv,hd⟩ := h k z hz
    have hm : U ∩ Q.region ∈ 𝓝[Q.region] z :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hv.op.mem_nhds hu)) self_mem_nhdsWithin
    exact ((hd z ⟨hu,hz⟩).mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq
      (Filter.eventually_of_mem hm fun _ hy => hv.chosen_eq hy) (hv.chosen_eq ⟨hu,hz⟩)
  · have hh : ∀ z : Q.region, ∃ U v, z.val ∈ U ∧ Rep Q u U v := by
      intro z
      obtain ⟨U,v,hu,hv,_⟩ := h 0 z z.property
      exact ⟨U,v,hu,hv⟩
    choose W g hw hg using hh
    obtain ⟨t,ht,hcov⟩ := (HereditarilyLindelofSpace.isLindelof Q.region).elim_countable_subcover
      W (fun z => (hg z).op) (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hw ⟨z,hz⟩⟩)
    have hs : Q.region ⊆ ⋃ z ∈ t, W z ∩ Q.region := by
      intro z hz
      obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hcov hz)
      exact mem_iUnion₂.mpr ⟨i,hi,hzi,hz⟩
    refine ae_restrict_of_ae_restrict_of_subset hs
      ((ae_restrict_biUnion_iff _ ht _).mpr fun i _ => ?_)
    have hm : MeasurableSet (W i ∩ Q.region) :=
      (hg i).op.measurableSet.inter (Q.isOpen.measurableSet.prod measurableSet_Ioc)
    filter_upwards [(hg i).ae, ae_restrict_mem hm] with z he hz
    exact he.trans ((hg i).chosen_eq hz).symm

theorem compact_neighborhood {z : Point n} (hz : z ∈ Q.region) :
    ∃ L, IsCompact L ∧ L ⊆ Q.region ∧ L ∈ 𝓝[Q.region] z := by
  obtain ⟨K,hK,hi,hs⟩ := exists_compact_subset (Q.isOpen.prod (isOpen_Ioi (a := Q.a)))
    (show z ∈ Q.space ×ˢ Ioi Q.a from ⟨hz.1,hz.2.1⟩)
  refine ⟨K ∩ Prod.snd ⁻¹' Iic Q.b, hK.inter_right (isClosed_Iic.preimage continuous_snd),
    fun y h => ⟨(hs h.1).1, (hs h.1).2, h.2⟩, ?_⟩
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi))
    (mem_of_superset self_mem_nhdsWithin fun _ h => h.2.2)

variable {L : Set (Point n)} {P : Operator n} {lam : ℝ}

theorem jet_bound (hL : IsCompact L) (hs : L ⊆ Q.region) (m : ℕ)
    (hv : ContDiffOn ℝ ∞ v Q.region) : ∃ R, 0 ≤ R ∧ BoundedJet Q L m v R := by
  have hd : UniqueDiffOn ℝ Q.region :=
    (Q.isOpen.uniqueDiffOn).prod (uniqueDiffOn_Ioc _ _)
  have hb (i : Fin (m+1)) := hL.exists_bound_of_continuousOn
    ((hv.continuousOn_iteratedFDerivWithin (m := i.val) (by simp) hd).mono hs)
  choose C hC using hb
  obtain ⟨R,hR⟩ := (finite_range C).bddAbove
  refine ⟨max 0 R,le_max_left _ _,fun j hj z hz => ?_⟩
  let i : Fin (m+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (hC i z hz).trans ((hR (mem_range_self i)).trans (le_max_right _ _))

theorem coefficient_bound (hL : IsCompact L) (hs : L ⊆ Q.region) (m : ℕ)
    (hp : Parabolic Q P lam) : ∃ R, CoeffBound Q L m P R := by
  have ha (i : Fin n × Fin n) := jet_bound hL hs m (hp.2.1 i.1 i.2)
  have hb (i : Fin n) := jet_bound hL hs m (hp.2.2.1 i)
  choose A _ hA using ha
  choose B _ hB using hb
  obtain ⟨a,h1⟩ := (finite_range A).bddAbove
  obtain ⟨b,h2⟩ := (finite_range B).bddAbove
  obtain ⟨c,_,hc⟩ := jet_bound hL hs m hp.2.2.2.1
  refine ⟨max (max a b) c, ?_, ?_, ?_⟩
  · exact fun i j k hk z hz => (hA (i,j) k hk z hz).trans
      ((h1 (mem_range_self (i,j))).trans ((le_max_left a b).trans (le_max_left _ _)))
  · exact fun i k hk z hz => (hB i k hk z hz).trans
      ((h2 (mem_range_self i)).trans ((le_max_right a b).trans (le_max_left _ _)))
  · exact fun k hk z hz => (hc k hk z hz).trans (le_max_right _ _)

/-- Single-neighborhood analytic step, with a finite differentiability order.
The estimate uses the ambient cylinder for one-sided derivatives. -/
def LocalEstimate : Prop :=
  ∀ (n : ℕ) (Q : Cylinder n) (L : Set (Point n)), IsCompact L → L ⊆ Q.region →
  ∀ k : ℕ, ∃ m : ℕ, ∀ lam R : ℝ, ∀ z ∈ Q.region, L ∈ 𝓝[Q.region] z →
  ∃ U : Set (Point n), IsOpen U ∧ z ∈ U ∧ ∃ C : ℝ, 0 < C ∧
  ∀ P, Parabolic Q P lam → CoeffBound Q L m P R →
  ∀ f u, Weak Q P f u → ∀ F : ℝ, 0 ≤ F → BoundedJet Q L m f F →
  ∃ v, Rep Q u U v ∧ ContDiffOn ℝ k v (U ∩ Q.region) ∧
    BoundedJet Q (U ∩ Q.region) k v (C * ((eLpNorm u 2 (volume.restrict L)).toReal + F))

theorem smooth_of_local (h : LocalEstimate) :
    Specs.IndexGeometry.GEO12.WeakHeat.smoothRepresentative := by
  intro n Q P lam hp f u hu
  refine ⟨chosen Q u, glue ?_⟩
  intro k z hz
  obtain ⟨L,hL,hs,hn⟩ := compact_neighborhood hz
  obtain ⟨m,hm⟩ := h n Q L hL hs k
  obtain ⟨R,hR⟩ := coefficient_bound hL hs m hp
  obtain ⟨F,hF,hf⟩ := jet_bound hL hs m hu.1
  obtain ⟨U,_,hzU,_,_,hc⟩ := hm lam R z hz hn
  obtain ⟨v,hv,hd,_⟩ := hc P hp hR f u hu F hF hf
  exact ⟨U,v,hzU,hv,hd⟩

/-- Take a finite cover before choosing the operator and solution. On each member
the given continuous representative agrees locally with the one used in the estimate. -/
theorem estimate_of_local (h : LocalEstimate) :
    Specs.IndexGeometry.GEO12.WeakHeat.derivativeEstimate := by
  intro n Q K L hK hL hks hls hn k
  obtain ⟨m,hm⟩ := h n Q L hL hls k
  refine ⟨m,fun lam R => ?_⟩
  have hh (z : K) := hm lam R z.val (hks z.property) (hn _ z.property)
  choose U ho hz C hpos hc using hh
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U ho
    (fun z hzk => mem_iUnion.mpr ⟨⟨z,hzk⟩,hz ⟨z,hzk⟩⟩)
  have hsum : 0 ≤ ∑ i ∈ t, C i := Finset.sum_nonneg fun i _ => (hpos i).le
  refine ⟨1 + ∑ i ∈ t, C i, add_pos_of_pos_of_nonneg one_pos hsum, ?_⟩
  intro P hp hR f u hu v hv he F hF hf j hj z hzk
  obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (ht hzk)
  obtain ⟨w,hw,_,hb⟩ := hc i P hp hR f u hu F hF hf
  have hv' : Rep Q u univ v := ⟨isOpen_univ, by simpa, by simpa⟩
  have heq : EqOn v w (U i ∩ Q.region) := by simpa using hv'.agree hw
  have hzq := hks hzk
  have ev : v =ᶠ[𝓝[Q.region] z] w :=
    Filter.eventually_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds ((ho i).mem_nhds hzi)) self_mem_nhdsWithin)
      fun _ hy => heq hy
  rw [ev.iteratedFDerivWithin_eq (heq ⟨hzi,hzq⟩) j]
  apply (hb j hj z ⟨hzi,hzq⟩).trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg ENNReal.toReal_nonneg hF)
  exact (Finset.single_le_sum (f := C) (fun i _ => (hpos i).le) hi).trans
    (le_add_of_nonneg_left zero_le_one)

/-- Choose the weak order for embedding first. The patch and constants then depend
only on geometry, ellipticity and the coefficient bounds, even at the later face. -/
theorem localEstimate : LocalEstimate := by
  intro n Q L hL hs k
  obtain ⟨d, embed⟩ := localEmbedding n k
  obtain ⟨m, mixed⟩ := mixedRegularity Q L hL hs d
  refine ⟨m, ?_⟩
  intro lam R z hz hn
  obtain ⟨r, C, hr, hC, hsub, hreg⟩ := mixed lam R z hz hn
  obtain ⟨U, D, ho, hzU, _, hD, he⟩ := embed Q z r hz hr (hsub.trans hs) C hC
  refine ⟨U, ho, hzU, D, hD, ?_⟩
  intro P hp hR f u hu F hF hf
  obtain ⟨v, hae, hd, hb⟩ := he u _ (add_nonneg ENNReal.toReal_nonneg hF)
    (hreg P hp hR f u hu F hF hf)
  exact ⟨v, ⟨ho, hd.continuousOn, hae.symm⟩, hd, hb⟩

theorem smoothRepresentative : Specs.IndexGeometry.GEO12.WeakHeat.smoothRepresentative :=
  smooth_of_local localEstimate

theorem derivativeEstimate : Specs.IndexGeometry.GEO12.WeakHeat.derivativeEstimate :=
  estimate_of_local localEstimate

end IndexGeometry.GEO12.Support.WeakHeat
