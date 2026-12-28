import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveChartIntegral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLineIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration

noncomputable section
namespace JointTopology.Bundles.ProjectiveChartIntegral
open SmoothManifolds TangentBundleData ExteriorData FormPullbackData
  OrientationData LocalIntegrationData LocalIntegrationResults GlobalConstructionResults
  Set MeasureTheory Filter
open Specs.Geo0702.Euler.ExteriorCalculus
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {M : Type} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
  (s : SignedCharts S) (K : FiberCoordinates S)
  (c d : ModelChart 2 .euclidean M) (hc : c ∈ S.smoothStructure.val)
  (hd : d ∈ S.smoothStructure.val)

/-- A form supported in c may be integrated in d when the overlap
has full measure in the ambient coordinates of c. -/
lemma transfer (ω : Field S 2) (hs : sectionSupport ω ⊆ c.source)
    (hfull : ∀ᵐ x ∂volume, x ∈ ambientDomain (c.symm.trans d).source) :
    coordinateIntegral s K c hc ω = coordinateIntegral s K d hd ω := by
  let e := c.symm.trans d
  let U := ambientDomain e.source
  let ψ := ambientTransition e
  let J := fderivWithin ℝ ψ U
  let g := signedCoordinateCoefficient s K d hd ω
  have hm : MeasurableSet U := ambientDomain_measurable e.open_source
  have hj : ∀ x ∈ U, HasFDerivWithinAt ψ (J x) U x :=
    fun x hx => (ambientTransition_differentiable e
      (S.smoothStructure.property.1.2 c hc d hd).1 x hx).hasFDerivWithinAt
  have sub := integral_image_eq_integral_abs_det_fderiv_smul volume hm hj
    (ambientTransition_injective e) g
  rw [ambientTransition_image e] at sub
  have hg : Function.support g ⊆ ambientDomain e.target := by
    have ht := support_in_overlap s K d c hd ω hs
    have he : e.symm = d.symm.trans c := by
      simp only [e, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm]
    rw [← he] at ht
    exact ht
  refine (integral_eq_setIntegral hfull _).trans (Eq.trans ?_ (Eq.trans sub.symm
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      by_contra hn
      exact hx (hg hn))))
  apply setIntegral_congr_fun hm
  rintro _ ⟨y,hy,rfl⟩
  let p : ↥(c.source ∩ d.source) := ⟨c.symm y, c.map_target hy.1, hy.2⟩
  have cy : c p.val = y := c.right_inv hy.1
  have py : ψ y.val = (d p.val).val := ambientTransition_at e y
  have det : (J y.val).det = transitionDeterminant K c d hc hd p := by
    rw [← cy]
    exact ambientTransition_det OrientationResults.transition_jacobian S K c d hc hd p
  change signedCoordinateCoefficient s K c hc ω y.val =
    |(J y.val).det| * signedCoordinateCoefficient s K d hd ω (ψ y.val)
  rw [py, det, ← cy, signedCoefficient_at s K c hc ω ⟨p.val,p.property.1⟩,
    signedCoefficient_at s K d hd ω ⟨p.val,p.property.2⟩,
    coefficient_transition_proof S K c d hc hd p ω]
  exact signed_coefficient_identity _ _ _ _ (s.compatible K c d hc hd p)


/-- Split with a subordinate partition and move the second summand into
chart zero. Subtraction requires integrability only for the total coefficient
and the compactly supported first piece. -/
lemma localize (r : OrientationData.Orientation S) (hr : RepresentsSignedCharts r.val s)
    (C : Fin 2 → ModelChart 2 .euclidean M) (hC : ∀ i, C i ∈ S.smoothStructure.val)
    (cover : ∀ p, ∃ i, p ∈ (C i).source)
    (full : ∀ᵐ x ∂volume, x ∈ ambientDomain ((C 1).symm.trans (C 0)).source)
    (ω : CompactTopForm S)
    (hi : Integrable (signedCoordinateCoefficient s K (C 0) (hC 0) ω.field)) :
    Specs.Geo06.OrientedIntegration.integralValue r ω =
      coordinateIntegral s K (C 0) (hC 0) ω.field := by
  obtain ⟨ρ,hρ,hs⟩ := exists_smooth_partition S (fun i => (C i).source)
    (fun i => (C i).open_source) cover
  have cont (i) : Continuous (ρ i) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact ((scalarContDiffAt_iff (⊤ : ℕ∞) S.smoothStructure.val (ρ i) p).mp (hρ.1 i p)).1
  let α := fun i => weightForm (ρ i) (cont i) ω
  have supp (i) : sectionSupport (α i).field ⊆ (C i).source :=
    fun _ h => hs i (weight_support ω.field (ρ i) h).1
  have sum : ω.field = (α 0).field + (α 1).field := by
    funext p
    have hp := hρ.2.2.2 p
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two] at hp
    change ω.field p = ρ 0 p • ω.field p + ρ 1 p • ω.field p
    rw [← add_smul,hp,one_smul]
  have spec := Geo06.OrientedIntegration.integral_spec r
  refine (spec.1 (α 0) (α 1) ω sum).trans ?_
  rw [spec.2.2 s hr K _ (hC 0) _ (supp 0), spec.2.2 s hr K _ (hC 1) _ (supp 1),
    transfer s K _ _ (hC 1) (hC 0) _ (supp 1) full]
  let L := signedCoordinateCoefficient s K (C 0) (hC 0)
  have he : L (α 1).field = L ω.field - L (α 0).field := by
    funext x
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm, sum]
    exact ((signedCoefficientLinear s K (C 0) (hC 0) x).map_add _ _).symm
  change (∫ x, L (α 0).field x) + (∫ x, L (α 1).field x) = ∫ x, L ω.field x
  rw [he]
  simp only [Pi.sub_apply]
  unfold L
  rw [integral_sub hi (LocalIntegrationResults.integrable S s K _ (hC 0) (α 0) (supp 0))]
  abel

open LineIntegral

lemma full_overlap (G : Atlas) :
    ∀ᵐ x ∂volume, x ∈ ambientDomain ((G.chart 1).symm.trans (G.chart 0)).source := by
  have hn : ∀ᵐ x : Fin 2 → ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with x hx
  let z := (G.coords.symm x) 0
  have e : G.coords (fun _ => z) = x := by
    refine Eq.trans (congrArg G.coords ?_) (G.coords.apply_symm_apply x)
    funext i
    exact congrArg (G.coords.symm x) (Subsingleton.elim 0 i)
  refine ⟨⟨G.coords (fun _ => z), mem_univ _⟩, ⟨?_,?_⟩, e⟩
  · rw [OpenPartialHomeomorph.symm_symm, G.target]; trivial
  · change point G 1 z ∈ (G.chart 0).source
    by_contra h
    have hz : z ∈ remainder G := h
    rw [rest, mem_singleton_iff] at hz
    apply hx
    rw [← e,hz]
    exact map_zero G.coords

lemma unsigned (h : ∀ p, s.sign c hc p = true) (ω : ExteriorData.Field S 2) :
    signedCoordinateCoefficient s K c hc ω = coordinateCoefficient K c hc ω := by
  funext x
  unfold signedCoordinateCoefficient coordinateCoefficient extendModel
  unfold modelSignedCoefficient modelCoefficient
  split_ifs <;> simp [h, OrientationData.signValue]

theorem result : resultType := by
  intro G t r coords pos hr ω T hω
  let := G.closed.1
  have eq (z : ℂ) : G.coords (fun _ => z) = Complex.measurableEquivPi z := by
    funext i
    fin_cases i
    · exact (coords (fun _ => z)).1
    · exact (coords (fun _ => z)).2
  let F := signedCoordinateCoefficient t T (G.chart 0) (G.smooth 0) ω.val.val
  have he : (∫ x, F x) = ∫ z : ℂ, density A z := by
    rw [← Complex.volume_preserving_equiv_pi.integral_comp' F]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change F (Complex.measurableEquivPi z) = density A z
    unfold F
    rw [unsigned t T _ _ (pos 0), ← eq z]
    exact hω z
  have hi : Integrable F := by
    by_contra hn
    rw [integral_undef hn, plane_integral] at he
    norm_num at he
  refine Eq.trans ?_ (show coordinateIntegral t T (G.chart 0) (G.smooth 0) ω.val.val =
    integralCP G A from he.trans (by simp [integralCP, rest]))
  unfold integrateValue
  apply localize t T r hr G.chart G.smooth G.covers (full_overlap G)
  exact hi

end JointTopology.Bundles.ProjectiveChartIntegral
