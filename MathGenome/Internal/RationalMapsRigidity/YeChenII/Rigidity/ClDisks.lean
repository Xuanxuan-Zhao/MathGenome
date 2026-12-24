import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDisks
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRecorddefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClImplicit
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

namespace BasinCoordinates

variable {d : ℕ} {B : ParameterBall d} (C : BasinCoordinates B)

private abbrev phaseDisk (a : C.domain) (j : BasinPhase B) : Set S :=
  (C.phaseChart j).disk a.val (C.phaseRadius j.1)

private abbrev phaseValue (a : C.domain) (j : BasinPhase B) (x : S) : ℂ :=
  ((C.phaseChart j).chart (a.val, x)).2

private abbrev phasePoint (a : C.domain) (j : BasinPhase B) (u : ℂ) : S :=
  ((C.phaseChart j).chart.symm (a.val, u)).2

private theorem mem_phaseDisk {a : C.domain} {j : BasinPhase B} {x : S} :
    x ∈ C.phaseDisk a j ↔ (a.val, x) ∈ (C.phaseChart j).chart.source ∧
      C.phaseValue a j x ∈ ball 0 (C.phaseRadius j.1) :=
  BasinPhaseChart.mem_disk_iff _ (C.contains_closedBall a j)

private theorem phasePoint_pair {a : C.domain} {j : BasinPhase B} {u : ℂ}
    (hu : u ∈ ball 0 (C.phaseRadius j.1)) :
    (a.val, C.phasePoint a j u) = (C.phaseChart j).chart.symm (a.val, u) := by
  let L := C.phaseChart j
  have ht := C.contains_closedBall a j u (ball_subset_closedBall hu)
  have hs := L.chart.map_target ht
  exact Prod.ext ((L.parameter_fixed _ hs).symm.trans (congrArg Prod.fst (L.chart.right_inv ht))).symm rfl

private theorem phaseValue_phasePoint {a : C.domain} {j : BasinPhase B} {u : ℂ}
    (hu : u ∈ ball 0 (C.phaseRadius j.1)) :
    C.phaseValue a j (C.phasePoint a j u) = u := by
  change ((C.phaseChart j).chart (a.val, C.phasePoint a j u)).2 = u
  rw [C.phasePoint_pair hu, (C.phaseChart j).chart.right_inv
    (C.contains_closedBall a j u (ball_subset_closedBall hu))]

private theorem phasePoint_phaseValue {a : C.domain} {j : BasinPhase B} {x : S}
    (hx : x ∈ C.phaseDisk a j) : C.phasePoint a j (C.phaseValue a j x) = x := by
  have hs := (C.mem_phaseDisk.mp hx).1
  have he : (a.val, C.phaseValue a j x) = (C.phaseChart j).chart (a.val, x) :=
    Prod.ext ((C.phaseChart j).parameter_fixed _ hs).symm rfl
  change ((C.phaseChart j).chart.symm (a.val, C.phaseValue a j x)).2 = x
  rw [show (a.val, C.phaseValue a j x) = (C.phaseChart j).chart (a.val, x) from he,
    (C.phaseChart j).chart.left_inv hs]

private theorem phase_unique {a : C.domain} {j k : BasinPhase B} {x : S}
    (hj : x ∈ C.phaseDisk a j) (hk : x ∈ C.phaseDisk a k) : j = k := by
  by_contra hne
  exact (Set.disjoint_left.mp (C.closedDisk_disjoint a hne))
    (image_mono ball_subset_closedBall hj) (image_mono ball_subset_closedBall hk)

private theorem phase_mem_trapping {a : C.domain} {j : BasinPhase B} {x : S}
    (hx : x ∈ C.phaseDisk a j) : x ∈ C.trappingSet a :=
  mem_iUnion.mpr ⟨j, hx⟩

private theorem open_trapping (a : C.domain) : IsOpen (C.trappingSet a) :=
  isOpen_iUnion (fun j => BasinPhaseChart.isOpen_disk _ (C.contains_closedBall a j))

/-- Transport between two trapping sets by keeping the phase and its scalar coordinate. -/
private def transport (a b : C.domain) (x : S) : S := by
  classical
  exact if hx : ∃ j, x ∈ C.phaseDisk a j then
    C.phasePoint b hx.choose (C.phaseValue a hx.choose x) else x

private theorem transport_on {a b : C.domain} {j : BasinPhase B} {x : S}
    (hx : x ∈ C.phaseDisk a j) :
    C.transport a b x = C.phasePoint b j (C.phaseValue a j x) := by
  classical
  unfold transport
  rw [dite_eq_left (show ∃ j, x ∈ C.phaseDisk a j from ⟨j, hx⟩)]
  rw [C.phase_unique (Exists.choose_spec (show ∃ j, x ∈ C.phaseDisk a j from ⟨j, hx⟩)) hx]

private theorem transport_mem {a b : C.domain} {j : BasinPhase B} {x : S}
    (hx : x ∈ C.phaseDisk a j) : C.transport a b x ∈ C.phaseDisk b j := by
  rw [C.transport_on hx]
  exact ⟨_, (C.mem_phaseDisk.mp hx).2, rfl⟩

private theorem transport_coord {a b : C.domain} {j : BasinPhase B} {x : S}
    (hx : x ∈ C.phaseDisk a j) :
    C.phaseValue b j (C.transport a b x) = C.phaseValue a j x := by
  rw [C.transport_on hx, C.phaseValue_phasePoint (C.mem_phaseDisk.mp hx).2]

private theorem transport_maps {a b : C.domain} :
    MapsTo (C.transport a b) (C.trappingSet a) (C.trappingSet b) := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  exact C.phase_mem_trapping (C.transport_mem hj)

private theorem transport_left {a b : C.domain} :
    LeftInvOn (C.transport b a) (C.transport a b) (C.trappingSet a) := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  rw [C.transport_on (C.transport_mem (b := b) hj), C.transport_coord hj,
    C.phasePoint_phaseValue hj]

private theorem transport_bij {a b : C.domain} :
    BijOn (C.transport a b) (C.trappingSet a) (C.trappingSet b) :=
  ⟨C.transport_maps, (C.transport_left (a := a) (b := b)).injOn,
    fun _ hx => ⟨_, C.transport_maps hx, C.transport_left (a := b) (b := a) hx⟩⟩

private abbrev factor (a : C.domain) (j : BasinPhase B) : ℂ :=
  if j.2.val + 1 = B.period j.1 then
    basinMultiplier B ⟨a.val, C.subset_ball a.property⟩ j.1 else 1

private theorem phase_step {a : C.domain} {j : BasinPhase B} {x : S}
    (hx : x ∈ C.phaseDisk a j) :
    (C.rat a).val x ∈ C.phaseDisk a (nextBasinPhase B j) ∧
    C.phaseValue a (nextBasinPhase B j) ((C.rat a).val x) =
      C.factor a j * C.phaseValue a j x := by
  have ht := (C.transition a j x (image_mono ball_subset_closedBall hx)).self_of_nhds
  refine ⟨C.mem_phaseDisk.mpr ⟨ht.2.1, ?_⟩, ht.2.2⟩
  change C.phaseValue a (nextBasinPhase B j) ((C.rat a).val x) ∈ ball 0 (C.phaseRadius j.1)
  have heq : C.phaseValue a (nextBasinPhase B j) ((C.rat a).val x) =
      C.factor a j * C.phaseValue a j x := ht.2.2
  rw [heq, mem_ball, dist_zero_right, norm_mul]
  have hv : ‖C.phaseValue a j x‖ < C.phaseRadius j.1 := by
    simpa [mem_ball, dist_zero_right] using (C.mem_phaseDisk.mp hx).2
  apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) hv
  change ‖C.factor a j‖ ≤ 1
  unfold factor
  split_ifs
  · exact (C.multiplier_bounds a j.1).2.le
  · simp

private theorem transport_conj {a b : C.domain} (hfactor : ∀ j, C.factor b j = C.factor a j)
    {x : S} (hx : x ∈ C.trappingSet a) :
    C.transport a b ((C.rat a).val x) = (C.rat b).val (C.transport a b x) := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  have ha := C.phase_step hj
  have hb := C.phase_step (C.transport_mem (b := b) hj)
  rw [C.transport_on ha.1, ← C.phasePoint_phaseValue hb.1, ha.2, hb.2, hfactor,
    C.transport_coord hj]


open private D12Complex.coordinate_open D12Complex.coordinate_continuousAt
  D12Complex.coordinate_inverse_continuous
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private theorem chart_inverse_holomorphic {n : ℕ} {U : Set (ParameterSpace n)}
    (L : BasinPhaseChart U) (p : ParameterSpace n × ℂ) (hp : p ∈ L.chart.target) :
    ∃ (e : SphereCoordinate) (V : Set (ParameterSpace n × ℂ)),
      IsOpen V ∧ p ∈ V ∧
      (∀ q ∈ V, (L.chart.symm q).2 ∈ (sphereCoordinate e).source) ∧
      DifferentiableOn ℂ (fun q => sphereCoordinate e (L.chart.symm q).2) V := by
  let s := L.chart.symm p
  have hs : s ∈ L.chart.source := L.chart.map_target hp
  have hs' : L.chart s = p := L.chart.right_inv hp
  have hb : s.1 = p.1 := (L.parameter_fixed _ hs).symm.trans (congrArg Prod.fst hs')
  obtain ⟨e, W, he, hW, hsW, hWmaps, hF⟩ := L.holomorphic s hs
  let E := sphereCoordinate e
  let z₀ := E s.2
  let F : ParameterSpace n × ℂ → ℂ := fun q => (L.chart (q.1, E.symm q.2)).2
  have hpW : (p.1, z₀) ∈ W := hb ▸ hsW
  let W₀ := (fun z : ℂ => (p.1, z)) ⁻¹' W
  have hW₀ : IsOpen W₀ := hW.preimage (continuous_const.prodMk continuous_id)
  have hf₀ : DifferentiableOn ℂ (fun z => F (p.1, z)) W₀ :=
    hF.comp ((differentiable_const _).prodMk differentiable_id).differentiableOn (fun _ hz => hz)
  have hinj : InjOn (fun z => F (p.1, z)) W₀ := by
    intro z hz w hw hzw
    have hz' := hWmaps (p.1, z) hz
    have hw' := hWmaps (p.1, w) hw
    have hcharts : L.chart (p.1, E.symm z) = L.chart (p.1, E.symm w) :=
      Prod.ext ((L.parameter_fixed _ hz'.2).trans (L.parameter_fixed _ hw'.2).symm) hzw
    exact E.symm.injOn hz'.1 hw'.1 (congrArg Prod.snd (L.chart.injOn hz'.2 hw'.2 hcharts))
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hW₀.mem_nhds (show z₀ ∈ W₀ from hpW))
  have hne : deriv (fun z => F (p.1, z)) z₀ ≠ 0 :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      (ball z₀ r) _ ⟨⟨z₀, mem_ball_self hr⟩, isOpen_ball, (isConnected_ball hr).isPreconnected⟩
      ⟨isOpen_ball, fun z hz => hf₀.differentiableAt (hW₀.mem_nhds (hrW hz))⟩
      (hinj.mono hrW) z₀ (mem_ball_self hr)
  let Q : (ParameterSpace n × ℂ) × ℂ → ParameterSpace n × ℂ := fun q => (q.1.1, q.2)
  let P : (ParameterSpace n × ℂ) × ℂ → ℂ := fun q => F (Q q) - q.1.2
  have hQ : Differentiable ℂ Q := (differentiable_fst.comp differentiable_fst).prodMk differentiable_snd
  have hP : DifferentiableOn ℂ P (Q ⁻¹' W) :=
    (hF.comp hQ.differentiableOn (fun _ h => h)).sub
      (differentiable_snd.comp differentiable_fst).differentiableOn
  have hz : P (p, z₀) = 0 := by
    change (L.chart (p.1, E.symm (E s.2))).2 - p.2 = 0
    rw [E.left_inv he, ← hb, ← show s = (s.1, s.2) from rfl, hs', sub_self]
  have hder : deriv (fun z => P (p, z)) z₀ ≠ 0 := by
    simpa [P, Q, deriv_sub_const] using hne
  obtain ⟨V₀, W₁, g, hV₀, hW₁, hpV, hzW, _, _, hg, _, hzero⟩ :=
    holomorphicSimpleZero (hW.preimage hQ.continuous) hpW hP hz hder
  have hcont : ContinuousAt (fun q : ParameterSpace n × ℂ => (L.chart.symm q).2) p :=
    continuous_snd.continuousAt.comp (L.chart.continuousAt_symm hp)
  have hcoord : ContinuousAt (fun q : ParameterSpace n × ℂ => E (L.chart.symm q).2) p :=
    ContinuousAt.comp_of_eq (f := fun q : ParameterSpace n × ℂ => (L.chart.symm q).2)
      (D12Complex.coordinate_continuousAt e s.2 he) hcont rfl
  have hN : {q | q ∈ V₀ ∧ q ∈ L.chart.target ∧ (L.chart.symm q).2 ∈ E.source ∧
      E (L.chart.symm q).2 ∈ W₁} ∈ 𝓝 p := by
    filter_upwards [hV₀.mem_nhds hpV, L.chart.open_target.mem_nhds hp,
      hcont ((D12Complex.coordinate_open e).mem_nhds he), hcoord (hW₁.mem_nhds hzW)] with q h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨V, hsub, hV, hpV'⟩ := _root_.mem_nhds_iff.mp hN
  refine ⟨e, V, hV, hpV', fun q hq => (hsub hq).2.2.1, (hg.mono (fun q hq => (hsub hq).1)).congr ?_⟩
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := hsub hq
  apply (hzero q h1 _ h4).mp
  have hinv := L.chart.right_inv h2
  have hpar : (L.chart.symm q).1 = q.1 :=
    (L.parameter_fixed _ (L.chart.map_target h2)).symm.trans (congrArg Prod.fst hinv)
  change (L.chart (q.1, E.symm (E (L.chart.symm q).2))).2 - q.2 = 0
  rw [E.left_inv h3, ← hpar, ← show L.chart.symm q = ((L.chart.symm q).1, (L.chart.symm q).2) from rfl,
    hinv, sub_self]

private theorem transport_joint (a : C.domain) {T : Set ℂ} (hT : IsOpen T)
    {p : ℂ → ParameterSpace (2 * d + 1)}
    (hd : DifferentiableOn ℂ p T) (b : ℂ → C.domain)
    (hb : ∀ t ∈ T, (b t).val = p t) :
    ClDisksSpec.JointDiskHolomorphicOn T (C.trappingSet a) (fun t => C.transport a (b t)) := by
  intro t ht x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  let L := C.phaseChart j
  obtain ⟨c, W, hc, hW, hxW, hmaps, hF⟩ := L.holomorphic (a.val, x) (C.mem_phaseDisk.mp hj).1
  let E := sphereCoordinate c
  let v := E x
  let u : ℂ → ℂ := fun z => C.phaseValue a j (E.symm z)
  let U := (fun z : ℂ => (a.val, z)) ⁻¹' W
  have hU : IsOpen U := hW.preimage (continuous_const.prodMk continuous_id)
  have hvU : v ∈ U := hxW
  have hu : DifferentiableOn ℂ u U :=
    hF.comp ((differentiable_const _).prodMk differentiable_id).differentiableOn (fun _ h => h)
  have huv : u v = C.phaseValue a j x := by dsimp [u, v]; rw [E.left_inv hc]
  have htgt : (p t, u v) ∈ L.chart.target := by
    rw [← hb t ht, huv]
    exact C.contains_closedBall (b t) j _ (ball_subset_closedBall (C.mem_phaseDisk.mp hj).2)
  obtain ⟨e, V₀, hV₀, hpV₀, hsource, hG⟩ := chart_inverse_holomorphic L (p t, u v) htgt
  let A : ℂ × ℂ → _ := fun q => (p q.1, u q.2)
  have hA : DifferentiableOn ℂ A (T ×ˢ U) :=
    (hd.comp differentiable_fst.differentiableOn (fun _ h => h.1)).prodMk
      (hu.comp differentiable_snd.differentiableOn (fun _ h => h.2))
  have htU : (t, v) ∈ T ×ˢ U := ⟨ht, hvU⟩
  let Y := C.phaseDisk a j
  have hY : IsOpen Y := BasinPhaseChart.isOpen_disk _ (C.contains_closedBall a j)
  let V := ((T ×ˢ U) ∩ A ⁻¹' V₀) ∩ (fun q : ℂ × ℂ => E.symm q.2) ⁻¹' Y
  have hV : IsOpen V :=
    (hA.continuousOn.isOpen_inter_preimage (hT.prod hU) hV₀).inter
      ((D12Complex.coordinate_inverse_continuous c).comp continuous_snd |>.isOpen_preimage _ hY)
  have htV : (t, v) ∈ V := ⟨⟨htU, hpV₀⟩, by
    change E.symm (E x) ∈ Y
    rwa [E.left_inv hc]⟩
  have heq : ∀ q ∈ V, C.transport a (b q.1) (E.symm q.2) = (L.chart.symm (A q)).2 := by
    intro q hq
    rw [C.transport_on (show E.symm q.2 ∈ C.phaseDisk a j from hq.2)]
    change (L.chart.symm ((b q.1).val, u q.2)).2 = _
    rw [hb q.1 hq.1.1.1]
  refine ⟨c, e, V, hc, hV, htV, fun q hq => ⟨hq.1.1.1, (hmaps _ hq.1.1.2).1,
    C.phase_mem_trapping hq.2, by
      change C.transport a (b q.1) (E.symm q.2) ∈ (sphereCoordinate e).source
      rw [heq q hq]
      exact hsource _ hq.1.2⟩, ?_⟩
  exact (hG.comp (hA.mono (fun _ h => h.1.1)) (fun _ h => h.1.2)).congr
    (fun q hq => congrArg (sphereCoordinate e) (heq q hq))

private theorem transport_continuousAt {a b : C.domain} {x : S}
    (hx : x ∈ C.trappingSet a) : ContinuousAt (C.transport a b) x := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  let L := C.phaseChart j
  have hs := (C.mem_phaseDisk.mp hj).1
  have ht := C.contains_closedBall b j _ (ball_subset_closedBall (C.mem_phaseDisk.mp hj).2)
  have h1 : ContinuousAt (fun y : S => (a.val, y)) x :=
    continuous_const.continuousAt.prodMk continuousAt_id
  have h2 : ContinuousAt (C.phaseValue a j) x :=
    continuous_snd.continuousAt.comp ((L.chart.continuousAt hs).comp h1)
  have h3 : ContinuousAt (fun y : S => (b.val, C.phaseValue a j y)) x :=
    continuous_const.continuousAt.prodMk h2
  have h4' : ContinuousAt (fun y : S => L.chart.symm (b.val, C.phaseValue a j y)) x :=
    ContinuousAt.comp_of_eq (f := fun y : S => (b.val, C.phaseValue a j y))
      (L.chart.continuousAt_symm ht) h3 rfl
  have h4 : ContinuousAt (fun y : S => C.phasePoint b j (C.phaseValue a j y)) x :=
    continuous_snd.continuousAt.comp h4'
  apply h4.congr
  filter_upwards [(BasinPhaseChart.isOpen_disk L (C.contains_closedBall a j)).mem_nhds hj] with y hy
  exact (C.transport_on hy).symm

private theorem transport_holomorphic (a b : C.domain) :
    SphereHolomorphicOn (C.trappingSet a) (C.transport a b) := by
  refine ⟨C.open_trapping a, fun x hx => ?_⟩
  have h := C.transport_joint a (T := univ) isOpen_univ
    (p := fun _ => b.val) (differentiableOn_const _) (fun _ => b) (fun _ _ => rfl)
  obtain ⟨c, e, V, hc, hV, hxV, hmaps, hd⟩ := h 0 (mem_univ _) x hx
  have he : C.transport a b x ∈ (sphereCoordinate e).source := by
    simpa only [(sphereCoordinate c).left_inv hc] using (hmaps _ hxV).2.2.2
  apply (D12Complex.sphereHolomorphicAt_iff_charts _ x c e hc he).mpr
  refine ⟨C.transport_continuousAt hx, (D12Complex.holomorphicGermAt_iff_eventually _ _).mpr ?_⟩
  let K := (fun z : ℂ => ((0 : ℂ), z)) ⁻¹' V
  have hK : IsOpen K := hV.preimage (continuous_const.prodMk continuous_id)
  have hdiff : DifferentiableOn ℂ (fun z => sphereCoordinate e
      (C.transport a b ((sphereCoordinate c).symm z))) K :=
    hd.comp ((differentiable_const _).prodMk differentiable_id).differentiableOn (fun _ h => h)
  filter_upwards [hK.mem_nhds (show sphereCoordinate c x ∈ K from hxV)] with z hz
  exact hdiff.differentiableAt (hK.mem_nhds hz)

private theorem orbit_succ (b : C.domain) (i : Fin (2 * d - 2)) (m : ℕ) :
    C.criticalOrbit b i (m + 1) = (C.rat b).val (C.criticalOrbit b i m) :=
  Function.iterate_succ_apply' _ _ _

private theorem critical_images (b : C.domain) (l : ℕ) :
    (⋃ m ∈ Icc 1 l, (RatdefsSpec.ratIterate (C.rat b) m) ''
      DegreeDefsSpec.criticalSet univ (C.rat b).val) =
      ⋃ m ∈ Icc 1 l, range (fun i => C.criticalOrbit b i m) := by
  have hex := B.critical_exhaustive ⟨b.val, C.subset_ball b.property⟩
  ext x
  simp only [mem_iUnion, mem_image, mem_range]
  constructor
  · rintro ⟨m, hm, c, hc, rfl⟩
    obtain ⟨i, rfl⟩ := mem_range.mp (hex.symm ▸ hc)
    exact ⟨m, hm, i, rfl⟩
  · rintro ⟨m, hm, i, rfl⟩
    exact ⟨m, hm, _, hex ▸ mem_range_self i, rfl⟩

end BasinCoordinates

open BasinCoordinates

theorem basinDiskConjugacy : ClDisksSpec.basinDiskConjugacy_type := by
  classical
  intro d B R a D
  let C : BasinCoordinates B := R.toBasinCoordinates
  let T := ball (0 : ℂ) D.radius
  let b : ℂ → C.domain := fun t => if ht : t ∈ T then ⟨D.parameter t, D.mapsTo ht⟩ else a
  have hb : ∀ t (ht : t ∈ T), b t = ⟨D.parameter t, D.mapsTo ht⟩ := by
    intro t ht
    exact dite_eq_left ht
  have hb₀ : b 0 = a := by
    rw [hb 0 (mem_ball_self D.radius_pos)]
    exact Subtype.ext D.at_zero
  refine ⟨fun t => C.transport a (b t), C.transport_joint a isOpen_ball D.holomorphic b
    (fun t ht => congrArg Subtype.val (hb t ht)), ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    change C.transport a (b 0) x = x
    rw [hb₀, C.transport_on hj, C.phasePoint_phaseValue hj]
  intro t ht
  let s : C.domain := ⟨D.parameter t, D.mapsTo ht⟩
  have hbs : b t = s := hb t ht
  change (∀ (j : BasinPhase B) x, x ∈ C.phaseDisk a j →
       C.transport a (b t) x = C.phasePoint s j (C.phaseValue a j x)) ∧ _
  simp only [hbs]
  have hconj {x : S} (hx : x ∈ C.trappingSet a) :
      C.transport a s ((C.rat a).val x) = (C.rat s).val (C.transport a s x) := by
    apply C.transport_conj _ hx
    intro j
    unfold BasinCoordinates.factor
    split_ifs
    · exact ConstantBasinDataDisk.multiplier_eq D ht j.1
    · rfl
  have hmatch : ∀ x ∈ C.trappingSet a, ∀ m : ℕ, ∀ i,
      C.transport a s x = C.criticalOrbit s i m ↔ x = C.criticalOrbit a i m := by
    intro x hx m i
    have hxs := C.transport_maps (b := s) hx
    have hout (ha : C.criticalOrbit a i m ∉ C.trappingSet a)
        (hs : C.criticalOrbit s i m ∉ C.trappingSet s) :
        C.transport a s x = C.criticalOrbit s i m ↔ x = C.criticalOrbit a i m :=
      ⟨fun h => (hs (h ▸ hxs)).elim, fun h => (ha (h ▸ hx)).elim⟩
    by_cases hi : i ∈ B.attracted
    · let I : ↥B.attracted := ⟨i, hi⟩
      by_cases hm : m < R.entryTime I
      · exact hout (R.before_entry a I m hm) (R.before_entry s I m hm)
      · have hafter (k : ℕ) :
            C.criticalOrbit a i (R.entryTime I + k) ∈ C.trappingSet a ∧
            C.transport a s (C.criticalOrbit a i (R.entryTime I + k)) =
              C.criticalOrbit s i (R.entryTime I + k) := by
          induction k with
          | zero =>
            rw [Nat.add_zero]
            have ha := R.entry_mem a I
            have hs := R.entry_mem s I
            refine ⟨C.phase_mem_trapping ha, ?_⟩
            calc
              _ = C.phasePoint s _ (C.phaseValue a _ (C.criticalOrbit a i (R.entryTime I))) :=
                C.transport_on ha
              _ = C.phasePoint s _ (C.phaseValue s _ (C.criticalOrbit s i (R.entryTime I))) :=
                congrArg (C.phasePoint s _) (ConstantBasinDataDisk.record_eq D ht I).symm
              _ = _ := C.phasePoint_phaseValue hs
          | succ k ih =>
            rw [Nat.add_succ, C.orbit_succ, C.orbit_succ]
            exact ⟨C.mapsTo_trappingSet a ih.1, (hconj ih.1).trans
              (congrArg (C.rat s).val ih.2)⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hm)
        rw [← (hafter k).2]
        exact ⟨fun h => (C.transport_bij (a := a) (b := s)).injOn hx (hafter k).1 h,
          congrArg (C.transport a s)⟩
    · exact hout (R.unattracted_no_entry a i hi m) (R.unattracted_no_entry s i hi m)
  refine ⟨fun j x hx => C.transport_on hx, C.transport_bij, C.transport_holomorphic a s,
    ⟨C.transport s a, C.transport_holomorphic s a, C.transport_left, C.transport_left⟩,
    fun x hx => hconj hx, fun x hx m _ i => hmatch x hx m i, ?_⟩
  intro l _
  rw [C.critical_images a l, C.critical_images s l]
  ext y
  simp only [mem_image, mem_inter_iff, mem_iUnion, mem_range]
  constructor
  · rintro ⟨x, ⟨hx, m, hm, i, hi⟩, rfl⟩
    exact ⟨C.transport_maps hx, m, hm, i, ((hmatch x hx m i).mpr hi.symm).symm⟩
  · rintro ⟨hy, m, hm, i, hi⟩
    obtain ⟨x, hx, rfl⟩ := (C.transport_bij (a := a) (b := s)).surjOn hy
    exact ⟨x, ⟨hx, m, hm, i, ((hmatch x hx m i).mp hi.symm).symm⟩, rfl⟩

end YeChenII
