import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SliceSphere
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Frontier
import Mathlib.Analysis.Normed.Module.Connected

open Set Topology
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.SmoothActions Specs.GeoEleven.OrbitTypes Specs.GeoEleven.Frontier
open Specs.GeoEleven.SliceSphere

section Strata

variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]

private theorem mem_own_stratum (a : LeftOrbitSpaceValue G M) :
    a ∈ quotientOrbitStratumValue a :=
  mem_connectedComponentIn (show a ∈ orbitTypeLocusValue (quotientOrbitTypeValue a) from rfl)

private theorem type_of_mem_stratum {a b : LeftOrbitSpaceValue G M}
    (h : a ∈ quotientOrbitStratumValue b) :
    quotientOrbitTypeValue a = quotientOrbitTypeValue b :=
  connectedComponentIn_subset (orbitTypeLocusValue (quotientOrbitTypeValue b)) b h

private theorem stratum_eq_of_mem {a b : LeftOrbitSpaceValue G M}
    (h : a ∈ quotientOrbitStratumValue b) :
    quotientOrbitStratumValue a = quotientOrbitStratumValue b := by
  unfold quotientOrbitStratumValue
  rw [type_of_mem_stratum h]
  exact (connectedComponentIn_eq h).symm

private theorem preconnected_subset_stratum {a b : LeftOrbitSpaceValue G M}
    {C : Set (LeftOrbitSpaceValue G M)} (hC : IsPreconnected C) (ha : a ∈ C)
    (hb : a ∈ quotientOrbitStratumValue b)
    (htype : ∀ c ∈ C, quotientOrbitTypeValue c = quotientOrbitTypeValue b) :
    C ⊆ quotientOrbitStratumValue b := by
  rw [← stratum_eq_of_mem hb]
  exact hC.subset_connectedComponentIn ha (fun c hc => (htype c hc).trans (type_of_mem_stratum hb).symm)

end Strata

section Scaling

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℝ}

private def ballZero (hr : 0 < r) : OpenBall W r :=
  ⟨0, by simpa using hr⟩

private def scaleBall (w : OpenBall W r) (t : Icc (0 : ℝ) 1) : OpenBall W r :=
  ⟨t.val • w.val, by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt
      (by simpa only [Metric.mem_ball, dist_zero_right] using w.property)⟩

private theorem continuous_scaleBall (w : OpenBall W r) : Continuous (scaleBall w) :=
  (continuous_subtype_val.smul continuous_const).subtype_mk _

private theorem scaleBall_zero (hr : 0 < r) (w : OpenBall W r) :
    scaleBall w ⟨0, by simp⟩ = ballZero hr :=
  Subtype.ext (zero_smul ℝ w.val)

private theorem scaleBall_one (w : OpenBall W r) :
    scaleBall w ⟨1, by simp⟩ = w :=
  Subtype.ext (one_smul ℝ w.val)

private theorem image_positive_interval :
    (Subtype.val : Icc (0 : ℝ) 1 → ℝ) '' {t | 0 < t.val} = Ioc 0 1 := by
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, v.property.2⟩
  · intro ht
    exact ⟨⟨t, ht.1.le, ht.2⟩, ht.1, rfl⟩

private theorem zero_mem_closure_positive_interval :
    (⟨0, by simp⟩ : Icc (0 : ℝ) 1) ∈ closure {t : Icc (0 : ℝ) 1 | 0 < t.val} := by
  rw [closure_subtype, image_positive_interval, closure_Ioc zero_ne_one]
  exact ⟨le_rfl, zero_le_one⟩

private theorem stabilizer_scaleBall {H : Type*} [Group H]
    (τ : H →* (W ≃ₗ[ℝ] W)) (hτ : ∀ h w, ‖τ h w‖ = ‖w‖)
    (w : OpenBall W r) (t : Icc (0 : ℝ) 1) (ht : 0 < t.val) :
    letI : MulAction H (OpenBall W r) := restrictedAction τ (Metric.ball (0 : W) r)
      (by intro h v; simp [hτ])
    leftStabilizerValue (G := H) (scaleBall w t) = leftStabilizerValue (G := H) w := by
  ext h
  simp only [MulAction.mem_stabilizer_iff, Subtype.ext_iff]
  change τ h (t.val • w.val) = t.val • w.val ↔ τ h w.val = w.val
  rw [map_smul, smul_right_inj ht.ne']

end Scaling

section Local

variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
  {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The open slice neighborhood of a frontier point contains only fixed-axis points
of its own stratum. Contracting a transverse direction from the other stratum
puts every fixed-axis point in the closure of that stratum. -/
private theorem frontier_in_slice {r : ℝ} (hr : 0 < r)
    {a b : LeftOrbitSpaceValue G M}
    (f : OpenBall P r × OpenBall W r → LeftOrbitSpaceValue G M)
    (hf : Continuous f) (hU : IsOpen (range f)) (haU : a ∈ range f)
    (hzero : ∀ u, quotientOrbitTypeValue (f (u, ballZero hr)) = quotientOrbitTypeValue a)
    (hnonzero : ∀ u w, w.val ≠ 0 →
      orbitTypeSubconjugateValue (quotientOrbitTypeValue (f (u, w))) (quotientOrbitTypeValue a) ∧
      quotientOrbitTypeValue (f (u, w)) ≠ quotientOrbitTypeValue a)
    (hscale : ∀ u u' w (t : Icc (0 : ℝ) 1), 0 < t.val →
      quotientOrbitTypeValue (f (u, scaleBall w t)) = quotientOrbitTypeValue (f (u', w)))
    (ha : a ∈ closure (quotientOrbitStratumValue b))
    (hne : quotientOrbitStratumValue a ≠ quotientOrbitStratumValue b) :
    (quotientOrbitStratumValue a ∩ range f ⊆ closure (quotientOrbitStratumValue b)) ∧
      orbitTypeSubconjugateValue (quotientOrbitTypeValue b) (quotientOrbitTypeValue a) ∧
      quotientOrbitTypeValue b ≠ quotientOrbitTypeValue a := by
  let axis : OpenBall P r → LeftOrbitSpaceValue G M := fun u => f (u, ballZero hr)
  have axisContinuous : Continuous axis := hf.comp (continuous_id.prodMk continuous_const)
  let : PreconnectedSpace (OpenBall P r) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : P) r).isPreconnected
  have onAxis {u : OpenBall P r} {w : OpenBall W r}
      (h : quotientOrbitTypeValue (f (u, w)) = quotientOrbitTypeValue a) : w = ballZero hr :=
    Subtype.ext (by
      change w.val = 0
      by_contra hn
      exact (hnonzero u w hn).2 h)
  have haAxis : a ∈ range axis := by
    obtain ⟨⟨u, w⟩, h⟩ := haU
    have hw := onAxis (congrArg quotientOrbitTypeValue h)
    exact ⟨u, (congrArg (fun w => f (u, w)) hw.symm).trans h⟩
  have axisSubset : range axis ⊆ quotientOrbitStratumValue a :=
    preconnected_subset_stratum (isPreconnected_range axisContinuous) haAxis (mem_own_stratum a)
      (by rintro _ ⟨u, rfl⟩; exact hzero u)
  obtain ⟨_, hyU, hyT⟩ := (mem_closure_iff.mp ha) (range f) hU haU
  obtain ⟨⟨u₁, w₁⟩, rfl⟩ := hyU
  have hw₁ : w₁.val ≠ 0 := by
    intro hw
    have ew : w₁ = ballZero hr := Subtype.ext hw
    have hyS : f (u₁, w₁) ∈ quotientOrbitStratumValue a :=
      axisSubset ⟨u₁, congrArg (fun w => f (u₁, w)) ew.symm⟩
    exact hne ((stratum_eq_of_mem hyS).symm.trans (stratum_eq_of_mem hyT))
  have hcompare := hnonzero u₁ w₁ hw₁
  rw [type_of_mem_stratum hyT] at hcompare
  refine ⟨?_, hcompare⟩
  let g : OpenBall P r × Icc (0 : ℝ) 1 → LeftOrbitSpaceValue G M :=
    fun p => f (p.1, scaleBall w₁ p.2)
  have hg : Continuous g :=
    hf.comp (continuous_fst.prodMk ((continuous_scaleBall w₁).comp continuous_snd))
  let positive := {t : Icc (0 : ℝ) 1 | 0 < t.val}
  have hp : IsPreconnected positive := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_positive_interval]
    exact isPreconnected_Ioc
  have hgT : g '' (univ ×ˢ positive) ⊆ quotientOrbitStratumValue b := by
    refine preconnected_subset_stratum
      ((isPreconnected_univ.prod hp).image g hg.continuousOn) ?_ hyT ?_
    · exact ⟨(u₁, ⟨1, by simp⟩), ⟨mem_univ _, show (0 : ℝ) < 1 from zero_lt_one⟩, by
        change f (u₁, scaleBall w₁ _) = f (u₁, w₁)
        rw [scaleBall_one]⟩
    · rintro _ ⟨⟨u, t⟩, ht, rfl⟩
      exact (hscale u u₁ w₁ t ht.2).trans (type_of_mem_stratum hyT)
  rintro _ ⟨hzS, ⟨⟨u, w⟩, rfl⟩⟩
  rw [onAxis (type_of_mem_stratum hzS)]
  have hu : Continuous (fun t : Icc (0 : ℝ) 1 => g (u, t)) :=
    hg.comp (continuous_const.prodMk continuous_id)
  have hlimit := mem_closure_image hu.continuousAt zero_mem_closure_positive_interval
  have hsubset : (fun t => g (u, t)) '' positive ⊆ quotientOrbitStratumValue b := by
    rintro _ ⟨t, ht, rfl⟩
    exact hgT ⟨(u, t), ⟨mem_univ _, ht⟩, rfl⟩
  have hz := closure_mono hsubset hlimit
  change f (u, scaleBall w₁ ⟨0, by simp⟩) ∈ _ at hz
  simpa only [scaleBall_zero hr] using hz

end Local

section Proper

variable {E G F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
  [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, F) ∞ M]

set_option maxHeartbeats 1000000 in
private theorem exists_frontier_neighborhood
    (hact : SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F))
    (hp : ProperLeftActionValue G M) {a b : LeftOrbitSpaceValue G M}
    (ha : a ∈ closure (quotientOrbitStratumValue b))
    (hne : quotientOrbitStratumValue a ≠ quotientOrbitStratumValue b) :
    ∃ U : Set (LeftOrbitSpaceValue G M), IsOpen U ∧ a ∈ U ∧
      (quotientOrbitStratumValue a ∩ U ⊆ closure (quotientOrbitStratumValue b)) ∧
      orbitTypeSubconjugateValue (quotientOrbitTypeValue b) (quotientOrbitTypeValue a) ∧
      quotientOrbitTypeValue b ≠ quotientOrbitTypeValue a := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨A, cH, _, _, _, X, ng, ns, _, L, ρ, σ, form, _, _, _, hi, τ, hτ, _,
    split, _, R, δ, r, hr, hδR, hB, hD, K, cQ, o, s, _, _, _, _, e, he,
    heval, hx, hstab, hzero, hstrict, _, _⟩ := SliceSphere.exists_sliceSphere hact hp x
  let H := leftStabilizerValue (G := G) x
  letI : NormedAddCommGroup X := ng
  letI : InnerProductSpace ℝ X := ns
  let P := fixedSpace σ
  let W := Pᗮ
  letI : MulAction H (OpenBall W r) := restrictedAction τ (Metric.ball (0 : W) r)
    (by intro h w; simp [Metric.mem_ball, dist_zero_right, hτ])
  let qw := leftOrbitProjectionValue (G := H) (M := OpenBall W r)
  have hqw : IsQuotientMap qw := isQuotientMap_quotient_mk'
  let f : OpenBall P r × OpenBall W r → LeftOrbitSpaceValue G M :=
    fun p => e (p.1, qw p.2)
  have hf : Continuous f :=
    he.continuous.comp (continuous_fst.prodMk (hqw.continuous.comp continuous_snd))
  have hrange : range f = range e := by
    ext y
    constructor
    · rintro ⟨⟨u, w⟩, rfl⟩
      exact ⟨(u, qw w), rfl⟩
    · rintro ⟨⟨u, q⟩, rfl⟩
      obtain ⟨w, rfl⟩ := hqw.surjective q
      exact ⟨(u, w), rfl⟩
  have ht (u : OpenBall P r) (w : OpenBall W r) :
      quotientOrbitTypeValue (f (u, w)) =
        orbitTypeOfSubgroupValue ((leftStabilizerValue (G := H) w).map H.subtype) := by
    change quotientOrbitTypeValue (e (u, qw w)) = _
    rw [heval u w]
    change orbitTypeOfSubgroupValue (leftStabilizerValue _) = _
    rw [hstab u w]
  have hOpen : IsOpen (range f) := hrange.symm ▸ he.isOpen_range
  have hxRange : leftOrbitProjectionValue (G := G) x ∈ range f := hrange.symm ▸ hx
  refine ⟨range f, hOpen, hxRange, frontier_in_slice hr f hf hOpen hxRange ?_ ?_ ?_ ha hne⟩
  · intro u
    change quotientOrbitTypeValue (e (u, qw (ballZero hr))) = _
    rw [heval u (ballZero hr)]
    change orbitTypeOfSubgroupValue (leftStabilizerValue _) = orbitTypeOfSubgroupValue H
    rw [hzero u _ rfl]
  · intro u w hw
    rw [ht]
    exact ⟨(orbitTypeSubconjugate_iff _ H).2 (hstrict w hw).1,
      fun heq => (hstrict w hw).2 ((orbitTypeOfSubgroup_eq_iff _ H).1 heq)⟩
  · intro u u' w t htpos
    rw [ht u (scaleBall w t), ht u' w, stabilizer_scaleBall τ hτ w t htpos]

end Proper

/-- The frontier condition for the connected orbit-type strata of the quotient. -/
theorem quotientOrbitStratum_frontier : quotientOrbitStratum_frontierType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hact hp a b
  dsimp only
  rintro ⟨c, hc, hcT⟩
  by_cases hne : quotientOrbitStratumValue a = quotientOrbitStratumValue b
  · exact ⟨hne ▸ subset_closure, fun h => (h hne).elim⟩
  have hlocal {d : LeftOrbitSpaceValue G M}
      (hd : d ∈ quotientOrbitStratumValue a) (hdT : d ∈ closure (quotientOrbitStratumValue b)) :=
    exists_frontier_neighborhood hact hp hdT ((stratum_eq_of_mem hd).symm ▸ hne)
  let S := quotientOrbitStratumValue a
  let C : Set S := Subtype.val ⁻¹' closure (quotientOrbitStratumValue b)
  let : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  have hClosed : IsClosed C := isClosed_closure.preimage continuous_subtype_val
  have hOpen : IsOpen C := by
    refine isOpen_iff_mem_nhds.mpr fun d hd => ?_
    obtain ⟨U, hU, hdU, hUT, _, _⟩ := hlocal d.property hd
    refine Filter.mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds hdU) ?_
    intro z hz
    exact hUT ⟨(stratum_eq_of_mem d.property).symm ▸ z.property, hz⟩
  have hC : C = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨⟨c, hc⟩, hcT⟩
  refine ⟨fun d hd => ?_, fun _ => ?_⟩
  · exact show (⟨d, hd⟩ : S) ∈ C by rw [hC]; exact mem_univ _
  · obtain ⟨_, _, _, _, hle, hlt⟩ := hlocal hc hcT
    rw [type_of_mem_stratum hc] at hle hlt
    exact ⟨hle, hlt⟩

/-- The frontier condition for the full inverse images of the quotient strata. -/
theorem orbitStratum_frontier : orbitStratum_frontierType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hact hp x y
  let : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G M := hact
  let : ContinuousSMul G M := ContMDiffSMul.continuousSMul
    (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) ∞
  let q := leftOrbitProjectionValue (G := G) (M := M)
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  have hclosure : closure (q ⁻¹' quotientOrbitStratumValue (q y)) =
      q ⁻¹' closure (quotientOrbitStratumValue (q y)) :=
    (hq.isOpenMap.preimage_closure_eq_closure_preimage hq.continuous _).symm
  dsimp only
  rintro ⟨z, hzS, hzT⟩
  have hz : q z ∈ closure (quotientOrbitStratumValue (q y)) := by
    change z ∈ q ⁻¹' closure (quotientOrbitStratumValue (q y))
    rw [← hclosure]
    exact hzT
  obtain ⟨hle, hstrict⟩ := quotientOrbitStratum_frontier hact hp (q x) (q y) ⟨q z, hzS, hz⟩
  refine ⟨?_, fun hne => hstrict (fun heq => hne (congrArg (q ⁻¹' ·) heq))⟩
  intro w hw
  change w ∈ closure (q ⁻¹' quotientOrbitStratumValue (q y))
  rw [hclosure]
  exact hle hw

end GeoEleven
