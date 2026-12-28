import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSecant
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Whitney
open SmoothManifolds SmoothManifolds.ModelData
  SmoothManifolds.FiniteRegularity SmoothManifolds.InteriorInverse
open Filter Topology ContDiff
noncomputable section
universe u
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n k M} {c d : ModelData.ModelChart n k M} {x : M}

private abbrev toE (n : ℕ) := (EuclideanSpace.equiv (Fin n) ℝ).symm

theorem coords_continuousAt (h : x ∈ c.source) : ContinuousAt (coords c) x :=
  (toE n).continuous.continuousAt.comp (continuous_subtype_val.continuousAt.comp
    (c.continuousAt h))

private def changeLinear (c d : ModelData.ModelChart n k M) (x : M) : E n →L[ℝ] E n :=
  (toE n).toContinuousLinearMap.comp
    ((chartDerivative c d id x).comp (toE n).symm.toContinuousLinearMap)

private theorem changeBij (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (hx : x ∈ c.source) (hy : x ∈ d.source) :
    Function.Bijective (changeLinear c d x) := by
  have inv {e f : ModelData.ModelChart n k M} (he : e ∈ S.smoothStructure.val)
      (hf : f ∈ S.smoothStructure.val) (h : x ∈ e.source) (h' : x ∈ f.source) :
      Function.LeftInverse (changeLinear f e x) (changeLinear e f x) := by
    have hh := derivative_cocycle ⊤ le_top _ S.smoothStructure.property.1 e f e he hf he x h h' h
    rw [chartDerivative_id e x h] at hh
    intro v
    exact congrArg (toE n) (DFunLike.congr_fun hh.symm ((toE n).symm v))
  exact ⟨(inv hc hd hx hy).injective, (inv hd hc hy hx).surjective⟩

open private allCompact from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPlanes
private theorem changeTangent (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (A : Stratum S) (a : A.carrier) (hx : a.val ∈ c.source) (hy : a.val ∈ d.source) :
    (tangentPlane c A a).map (changeLinear c d a.val).toLinearMap = tangentPlane d A a := by
  let e := Classical.choose (A.smooth.smoothStructure.property.1.1 a)
  have he : e ∈ A.smooth.smoothStructure.val ∧ a ∈ e.source :=
    Classical.choose_spec (A.smooth.smoothStructure.property.1.1 a)
  have hh : FiniteRegularityData.chartDerivative e d Subtype.val a =
      (chartDerivative c d id a.val).comp (chartDerivative e c Subtype.val a) :=
    chartDerivative_comp ⊤ le_top e c d Subtype.val id a he.2 continuous_subtype_val.continuousAt
      ((A.embedded.1 a).2 e he.1 c hc he.2 hx)
      (chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c hc d hd) hx hy)
  unfold tangentPlane
  dsimp only
  rw [hh]
  apply le_antisymm
  · rintro _ ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, rfl⟩

private theorem changeGerm (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (hx : x ∈ c.source) (hy : x ∈ d.source) :
    ∃ g : E n → E n, ContDiffAt ℝ ∞ g (coords c x) ∧
      (∀ᶠ y in 𝓝 x, g (coords c y) = coords d y) ∧
      ∀ᶠ y in 𝓝 x, fderiv ℝ g (coords c y) = changeLinear c d y := by
  obtain ⟨U,hU,hxU,F,hF,he⟩ :=
    chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c hc d hd) hx hy
  let L := toE n
  let g := L ∘ F ∘ L.symm
  have h : ContDiffAt ℝ ∞ F (c x).val := hF.contDiffAt (hU.mem_nhds hxU)
  refine ⟨g, L.contDiff.contDiffAt.comp _ (h.comp (f := ⇑L.symm) (coords c x) L.symm.contDiff.contDiffAt),
    he.mono (fun y hy' => congrArg L hy'), ?_⟩
  have ht : ContinuousAt (fun y => (c y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  filter_upwards [ht.preimage_mem_nhds (hU.mem_nhds hxU), c.open_source.mem_nhds hx,
    he.eventually_nhds] with y hu hcy hey
  have hf := ((hF.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have eq : chartDerivative c d id y = fderiv ℝ F (c y).val :=
    coordinateDerivative_eq c _ y hcy _ ⟨F,hf,hey⟩
  unfold changeLinear
  rw [eq]
  exact (L.hasFDerivAt.comp (coords c y) (hf.comp (f := ⇑L.symm) (coords c y) L.symm.hasFDerivAt)).fderiv


private theorem planeCongr {P Q : ℕ → Plane n} {T : Plane n}
    (hp : PlaneLimit P T) (he : ∀ᶠ i in atTop, P i = Q i) : PlaneLimit Q T := by
  unfold PlaneLimit at *
  exact hp.congr' (he.mono fun i hi => by simp only [hi])

private theorem pullTests (A B : Stratum S) (a : A.carrier)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (hx : a.val ∈ c.source) (hy : a.val ∈ d.source) :
    (ConditionA d A B a → ConditionA c A B a) ∧
    (ConditionB d A B a → ConditionB c A B a) := by
  obtain ⟨g,hg,he,hf⟩ := changeGerm hc hd hx hy
  let L := changeLinear c d a.val
  have hL : Function.Bijective L := changeBij hc hd hx hy
  have hl : fderiv ℝ g (coords c a.val) = L := hf.self_of_nhds
  have back {P Q : Plane n} (h : P.map L.toLinearMap ≤ Q.map L.toLinearMap) : P ≤ Q := by
    intro v hv
    obtain ⟨w,hw,ew⟩ := h (show L v ∈ P.map L.toLinearMap from ⟨v,hv,rfl⟩)
    exact hL.1 ew ▸ hw
  have trans (b : ℕ → B.carrier) (τ : Plane n) (hb : TangentLimit c B a.val b τ) :
      TangentLimit d B a.val b (τ.map L.toLinearMap) := by
    have ht := (hg.continuousAt_fderiv (by simp)).tendsto.comp
      ((coords_continuousAt hx).tendsto.comp hb.1)
    rw [hl] at ht
    refine ⟨hb.1, planeCongr (mapLimit hb.2 ht hL) ?_⟩
    filter_upwards [hb.1.eventually hf, hb.1.eventually (c.open_source.eventually_mem hx),
      hb.1.eventually (d.open_source.eventually_mem hy)] with i hi hci hdi
    change (tangentPlane c B (b i)).map (fderiv ℝ g (coords c (b i).val)).toLinearMap = _
    rw [hi]
    exact changeTangent hc hd B (b i) hci hdi
  constructor
  · intro ha b τ hb
    apply back
    rw [show L = changeLinear c d a.val from rfl, changeTangent hc hd A a hx hy]
    exact ha b _ (trans b τ hb)
  intro ha b τ hb p hp ℓ hℓ
  apply back
  apply ha b _ (trans b τ hb) p hp
  have hs := secantTransport hg ((coords_continuousAt hx).tendsto.comp hb.1)
    ((coords_continuousAt hx).tendsto.comp hp) hℓ (hl.symm ▸ hL)
  rw [hl] at hs
  apply planeCongr hs
  filter_upwards [hb.1.eventually he, hp.eventually he] with i hi hj
  simp only [Function.comp_apply, hi, hj, secant]

theorem coordinateIndependence : coordinateIndependenceType := by
  intro n k M _ S _ A B a c d hc hd hx hy
  have h := pullTests A B a hc hd hx hy
  have j := pullTests A B a hd hc hy hx
  exact ⟨⟨j.1,h.1⟩,⟨j.2,h.2⟩⟩

/-- Realize a tangent vector by lifting an affine line in stratum coordinates. -/
theorem tangentCurve (A : Stratum S) (a : A.carrier)
    (hc : c ∈ S.smoothStructure.val) (hx : a.val ∈ c.source)
    {v : E n} (hv : v ∈ tangentPlane c A a) :
    ∃ p : ℝ → A.carrier, p 0 = a ∧ ContinuousAt p 0 ∧
      HasDerivAt (fun t => coords c (p t).val) v 0 := by
  let e := Classical.choose (A.smooth.smoothStructure.property.1.1 a)
  have he : e ∈ A.smooth.smoothStructure.val ∧ a ∈ e.source :=
    Classical.choose_spec (A.smooth.smoothStructure.property.1.1 a)
  let D := ambientChart e
  have ha : a ∈ D.source := by
    refine ⟨he.2, ?_⟩
    change (e a).val ∈ interior (ModelData.modelSet A.dim A.kind)
    by_contra h
    have hb : a ∈ boundary A.smooth :=
      ⟨e,he.1,he.2,(mem_modelFace_iff_not_mem_interior (e a)).mpr h⟩
    rw [A.noBoundary] at hb
    exact hb
  obtain ⟨_, ⟨w,rfl⟩, rfl⟩ := hv
  let l := fun t : ℝ => D a + t • w
  have hl : HasDerivAt l w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (D a))
  have hz : l 0 = D a := by simp [l]
  have ht : l 0 ∈ D.target := hz.symm ▸ D.map_source ha
  let p := D.symm ∘ l
  have hp : p 0 = a := by simp only [p, Function.comp_apply, hz, D.left_inv ha]
  have hpc : ContinuousAt p 0 := (D.symm.continuousAt ht).comp hl.continuousAt
  refine ⟨p,hp,hpc,?_⟩
  obtain ⟨F,hF,hg⟩ := chartDerivative_exists ⊤ le_top e c Subtype.val a
    ((A.embedded.1 a).2 e he.1 c hc he.2 hx)
  have hf : HasFDerivAt F (chartDerivative e c Subtype.val a) (l 0) := hz.symm ▸ hF
  have hd := hf.comp_hasDerivAt (0 : ℝ) hl
  have hh := (toE n).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  apply hh.congr_of_eventuallyEq
  have hpa : Tendsto p (𝓝 0) (𝓝 a) := hp ▸ hpc.tendsto
  filter_upwards [hpa.eventually hg, hl.continuousAt.eventually
    (D.open_target.eventually_mem ht)] with t h1 h2
  change F (D (p t)) = (c (p t).val).val at h1
  rw [show D (p t) = l t from D.right_inv h2] at h1
  exact congrArg (toE n) h1.symm

/-- Pass to a convergent subsequence of projections before applying (b).
This works even for displacements which occasionally vanish. -/
private theorem scaledSecants {A B : Stratum S} {a : A.carrier}
    (h : ConditionB c A B a) {b : ℕ → B.carrier} {τ : Plane n}
    (hb : TangentLimit c B a.val b τ)
    {p : ℕ → A.carrier} (hp : Tendsto (fun i => (p i).val) atTop (𝓝 a.val))
    (r : ℕ → ℝ) {v : E n}
    (hv : Tendsto (fun i => r i • (coords c (b i).val - coords c (p i).val))
      atTop (𝓝 v)) : v ∈ τ := by
  let P := fun i => secant c (p i).val (b i).val
  obtain ⟨T,hT,s,hs,ht⟩ := (allCompact n).tendsto_subseq
    (x := fun i => (P i).starProjection) (fun _ => isStarProjection_starProjection)
  obtain ⟨Q,_,rfl⟩ := isStarProjection_iff_eq_starProjection.mp hT
  have hq : PlaneLimit (P ∘ s) Q := ht
  have htend := hs.tendsto_atTop
  apply h (b ∘ s) τ ⟨hb.1.comp htend, Tendsto.comp hb.2 htend⟩ (p ∘ s) (hp.comp htend) Q hq
  apply memOfLimit hq (hv.comp htend)
  exact Eventually.of_forall fun i => (P (s i)).smul_mem _
    (Submodule.subset_span (Set.mem_singleton _))

theorem secantTest : secantTestType := by
  intro n k M _ S _ A B a c hc hx h b τ hb v hv
  obtain ⟨p,hp,hpc,hd⟩ := tangentCurve A a hc hx hv
  obtain ⟨t,_,ht,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht' : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun i => (ht i).ne')
  let z := coords c a.val
  let u := fun i => coords c (b i).val
  have hu : Tendsto u atTop (𝓝 z) := (coords_continuousAt hx).tendsto.comp hb.1
  -- At time tᵢ choose an upper point of index ≥ i with scaled error below tᵢ.
  have pick (i : ℕ) : ∃ j : ℕ, i ≤ j ∧ ‖(t i)⁻¹ • (u j - z)‖ < t i := by
    have he : Tendsto (fun j => ‖(t i)⁻¹ • (u j - z)‖) atTop (𝓝 0) := by
      simpa using ((hu.sub (tendsto_const_nhds (x := z))).const_smul (t i)⁻¹).norm
    exact ((eventually_ge_atTop i).and (he.eventually (gt_mem_nhds (ht i)))).exists
  choose s hs hsmall using pick
  have hs' : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
  have he : Tendsto (fun i => (t i)⁻¹ • (u (s i) - z)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => (hsmall i).le) hlim
  have hw : Tendsto (fun i => (t i)⁻¹ • (coords c (p (t i)).val - z)) atTop (𝓝 v) := by
    simpa only [Function.comp_def, zero_add, hp, z] using hd.tendsto_slope_zero.comp ht'
  have hpa : Tendsto (fun i => (p (t i)).val) atTop (𝓝 a.val) := by
    have hh := continuous_subtype_val.continuousAt.tendsto.comp (hpc.tendsto.comp hlim)
    rw [hp] at hh
    exact hh
  apply scaledSecants h (b := b ∘ s) ⟨hb.1.comp hs', Tendsto.comp hb.2 hs'⟩
    (p := p ∘ t) hpa (fun i => -(t i)⁻¹)
  simpa only [Function.comp_apply, neg_smul, ← smul_neg, neg_sub, ← smul_sub, sub_sub_sub_cancel_right,
    sub_zero, u] using hw.sub he

end
end JointTopology.Whitney
