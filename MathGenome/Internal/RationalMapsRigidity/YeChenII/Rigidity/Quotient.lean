import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Quotient
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClLift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClStabilizer
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSign
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.Reflection
import Batteries.Tactic.OpenPrivate

open Set Function Filter Topology
open scoped Topology

noncomputable section

namespace YeChenII

open ClCurveSpec (Roots Curve Chart projection involution omega pullCoefficient)
open ClStabilizerSpec ClTranslationSpec
open D12Complex.Mobius

open private orbit_analytic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClStabilizer
open private analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem orbit_continuous {s : Roots} {F : ℂ → Curve s → Curve s}
    (hF : IsTranslationAction F) (o : Curve s) : Continuous (fun u : ℂ => F u o) :=
  (continuousOn_univ.mp (by simpa only [univ_prod_univ] using hF.2.2.1.1)).comp
    (continuous_id.prodMk continuous_const)

private theorem eq_of_same_pullback {s : Roots} {g h : ℂ → Curve s} {k : ℂ}
    (hg : Continuous g) (hh : Continuous h)
    (hg' : ∀ (c : Chart s) (a : ℂ), g a ∈ c.chart.source →
      HasDerivAt (fun z => c.chart (g z))
        (deriv (fun z => c.chart (g z)) a) a ∧
      pullCoefficient (fun z => c.chart (g z)) (omega c) a = k)
    (hh' : ∀ (c : Chart s) (a : ℂ), h a ∈ c.chart.source →
      HasDerivAt (fun z => c.chart (h z))
        (deriv (fun z => c.chart (h z)) a) a ∧
      pullCoefficient (fun z => c.chart (h z)) (omega c) a = k)
    (hzero : g 0 = h 0) : ∀ a, g a = h a := by
  let : T2Space (Curve s) := ClCover.hausdorff s
  let E := {a | g a = h a}
  have hclosed : IsClosed E := isClosed_eq hg hh
  have hopen : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    change g a = h a at ha
    obtain ⟨c, hc⟩ := ClTranslation.primitive_chart_covers s (g a)
    let V := Metric.ball a
    have hmem (x : Curve s) (hx : x ∈ c.chart.source) :
        x ∈ c.base.chart.source ∧ c.base.chart x ∈ c.coord.source := hx
    have hV : g ⁻¹' c.chart.source ∩ h ⁻¹' c.chart.source ∈ 𝓝 a :=
      ((c.chart.open_source.preimage hg).inter (c.chart.open_source.preimage hh)).mem_nhds
        ⟨hc, by change h a ∈ c.chart.source; rw [← ha]; exact hc⟩
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
    have hderiv (j : ℂ → Curve s)
        (hj : ∀ z ∈ V r, j z ∈ c.chart.source)
        (hj' : ∀ z ∈ V r,
          HasDerivAt (fun w => c.base.chart (j w))
            (deriv (fun w => c.base.chart (j w)) z) z ∧
          pullCoefficient (fun w => c.base.chart (j w)) (omega c.base) z = k) :
        ∀ z ∈ V r, HasDerivAt (fun w => c.coord (c.base.chart (j w))) k z := by
      intro z hz
      obtain ⟨hjderiv, hjpull⟩ := hj' z hz
      exact hjpull ▸ (c.primitive _ (hmem _ (hj z hz)).2).comp z hjderiv
    have dg := hderiv g (fun z hz => (hsub hz).1)
      (fun z hz => hg' c.base z (hmem _ (hsub hz).1).1)
    have dh := hderiv h (fun z hz => (hsub hz).2)
      (fun z hz => hh' c.base z (hmem _ (hsub hz).2).1)
    have hea : a ∈ V r := Metric.mem_ball_self hr
    have he := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball a r).isPreconnected
      (fun z hz => (dg z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (dh z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (dg z hz).deriv.trans (dh z hz).deriv.symm)
      hea (congrArg (fun x => c.coord (c.base.chart x)) ha)
    refine mem_of_superset (Metric.ball_mem_nhds a hr) ?_
    intro z hz
    exact c.chart.injOn (hsub hz).1 (hsub hz).2 (he hz)
  have he := (show IsClopen E from ⟨hclosed, hopen⟩).eq_univ ⟨0, hzero⟩
  intro a
  change a ∈ E
  rw [he]
  trivial

private theorem map_orbit_pullback {s : Roots} {F : ℂ → Curve s → Curve s}
    (hF : IsTranslationAction F) (o : Curve s) {A : Curve s → Curve s} {k : ℂ}
    (hA : ClCurveSpec.holomorphicOn univ A)
    (hPull : ∀ c e : Chart s,
      EqOn (pullCoefficient (e.chart ∘ A ∘ c.chart.symm) (omega e))
        (fun u => k * omega c u)
        (c.chart.target ∩ c.chart.symm ⁻¹' (A ⁻¹' e.chart.source)))
    (e : Chart s) (a : ℂ) (ha : A (F a o) ∈ e.chart.source) :
    HasDerivAt (fun u => e.chart (A (F u o)))
      (deriv (fun u => e.chart (A (F u o))) a) a ∧
    pullCoefficient (fun u => e.chart (A (F u o))) (omega e) a = k := by
  obtain ⟨c, hc⟩ := ClCurve.chart_covers s (F a o)
  let G := fun u => c.chart (F u o)
  let H := e.chart ∘ A ∘ c.chart.symm
  have hcInv : c.chart.symm (G a) = F a o := c.chart.left_inv hc
  have hGa : G a ∈ c.chart.target ∩ c.chart.symm ⁻¹' (A ⁻¹' e.chart.source) :=
    ⟨c.chart.map_source hc, by simpa only [mem_preimage, hcInv] using ha⟩
  have hH : AnalyticAt ℂ H (G a) :=
    hA.2.2 c e (G a) ⟨hGa.1, mem_univ _, hGa.2⟩
  have hG : AnalyticAt ℂ G a := orbit_analytic hF.2.2.1 o c a hc
  have hEq : H ∘ G =ᶠ[𝓝 a] fun u => e.chart (A (F u o)) := by
    filter_upwards [(orbit_continuous hF o).continuousAt (c.chart.open_source.mem_nhds hc)]
      with u hu
    simp only [H, G, Function.comp_apply, c.chart.left_inv hu]
  have hD := (hH.differentiableAt.hasDerivAt.comp a hG.differentiableAt.hasDerivAt).congr_of_eventuallyEq hEq.symm
  refine ⟨hD.deriv ▸ hD, ?_⟩
  change omega e (e.chart (A (F a o))) * _ = k
  have hval : H (G a) = e.chart (A (F a o)) := hEq.eq_of_nhds
  rw [hD.deriv, ← mul_assoc, ← hval]
  change pullCoefficient H (omega e) (G a) * deriv G a = k
  rw [hPull c e hGa, mul_assoc]
  change k * pullCoefficient G (omega c) a = k
  rw [hF.2.2.2.2 o c a hc, mul_one]

private theorem affine_orbit_pullback {s : Roots} {F : ℂ → Curve s → Curve s}
    (hF : IsTranslationAction F) (o : Curve s) (k b : ℂ)
    (e : Chart s) (a : ℂ) (ha : F (k * a + b) o ∈ e.chart.source) :
    HasDerivAt (fun u => e.chart (F (k * u + b) o))
      (deriv (fun u => e.chart (F (k * u + b) o)) a) a ∧
    pullCoefficient (fun u => e.chart (F (k * u + b) o)) (omega e) a = k := by
  have hlin : HasDerivAt (fun u : ℂ => k * u + b) k a := by
    simpa using (((hasDerivAt_id a).const_mul k).add_const b)
  have hD := (orbit_analytic hF.2.2.1 o e _ ha).differentiableAt.hasDerivAt.comp a hlin
  change HasDerivAt (fun u => e.chart (F (k * u + b) o))
    (deriv (fun z => e.chart (F z o)) (k * a + b) * k) a at hD
  refine ⟨hD.deriv ▸ hD, ?_⟩
  unfold pullCoefficient
  rw [hD.deriv, ← mul_assoc]
  change pullCoefficient (fun z => e.chart (F z o)) (omega e) (k * a + b) * k = k
  rw [hF.2.2.2.2 o e _ ha, one_mul]

private theorem orbit_projection_holomorphic {s : Roots}
    {F : ℂ → Curve s → Curve s} {o : Curve s}
    (hF : IsTranslationAction F) (U : Uniformization F o) :
    FlatSphereHolomorphicOn U.periods univ (projection s ∘ U.equiv) := by
  refine ⟨isOpen_univ, ?_⟩
  intro a _
  obtain ⟨c, hc⟩ := ClCurve.chart_covers s (F a o)
  let G := fun u => c.chart (F u o)
  have hg : AnalyticAt ℂ G a := orbit_analytic hF.2.2.1 o c a hc
  have hG := (ClCover.projection_holomorphic s c).2 (G a) (c.chart.map_source hc)
  have hEq : (projection s ∘ c.chart.symm) ∘ G =ᶠ[𝓝 a]
      ((projection s ∘ U.equiv) ∘ flatProjection U.periods) := by
    filter_upwards [(orbit_continuous hF o).continuousAt (c.chart.open_source.mem_nhds hc)]
      with u hu
    simp only [Function.comp_apply, G, c.chart.left_inv hu, U.equiv_projection]
  obtain ⟨hcont, e, he, hhol⟩ := hG
  exact ⟨(hcont.comp hg.continuousAt).congr hEq, e, hEq.eq_of_nhds ▸ he,
    (hhol.comp (analytic_germ.mpr hg)).congr
      (hEq.mono fun _ hz => congrArg (D12Complex.sphereCoordinate e) hz)⟩

private theorem lattice_real_multiplier (L : FullLattice) (B : Module.Basis (Fin 2) ℝ ℂ)
    (hB : Submodule.span ℤ (range B) = L.carrier) (k : ℝ)
    (hk : ∀ a ∈ L.carrier, (k : ℂ) * a ∈ L.carrier) :
    ∃ m : ℤ, (m : ℝ) = k := by
  let i : Fin 2 := 0
  have hi : B i ∈ L.carrier := hB ▸ Submodule.subset_span (mem_range_self i)
  have hki : k • B i ∈ Submodule.span ℤ (range B) := hB.symm ▸ hk (B i) hi
  obtain ⟨m, hm⟩ := (B.mem_span_iff_repr_mem ℤ _).mp hki i
  refine ⟨m, ?_⟩
  change (m : ℝ) = B.repr (k • B i) i at hm
  rw [map_smul] at hm
  simpa [Module.Basis.repr_self] using hm

theorem quartic_flexible_presentation : QuotientSpec.quartic_flexible_presentation_type := by
  intro s d hd f hq
  obtain ⟨T, hT, hπT, hcomm, _, _, _, _, hTω⟩ := ClLift.lift s d hd f hq
  obtain ⟨F, o, ho, hF, ⟨U⟩⟩ := ClStabilizer.exists_uniformization s
  let p := fun u => F u o
  let k := Real.sqrt (d : ℝ)
  have hp : Continuous p := orbit_continuous hF o
  have hp0 : p 0 = o := hF.1 o
  have hinvo : involution s o = o := (ClCover.involution_fixed s o).mpr ho
  have hInvω (c e : Chart s) :
      EqOn (pullCoefficient (e.chart ∘ involution s ∘ c.chart.symm) (omega e))
        (fun u => (-1 : ℂ) * omega c u)
        (c.chart.target ∩ c.chart.symm ⁻¹' (involution s ⁻¹' e.chart.source)) := by
    simpa only [neg_one_mul] using ClCover.involution_pull_omega s c e
  have hneg : ∀ u, involution s (p u) = p (-u) := by
    have hInv := ClCover.involution_holomorphic s
    have heq := eq_of_same_pullback ((continuousOn_univ.mp hInv.2.1).comp hp)
      (hp.comp (continuous_const.mul continuous_id |>.add continuous_const :
        Continuous (fun u : ℂ => (-1 : ℂ) * u + 0)))
      (map_orbit_pullback hF o hInv hInvω) (affine_orbit_pullback hF o (-1) 0)
      (by simp [Function.comp_apply, hp0, hinvo])
    intro u
    have hu := heq u
    change involution s (p u) = p ((-1 : ℂ) * u + 0) at hu
    simpa only [neg_one_mul, add_zero] using hu
  obtain ⟨b, hb⟩ := hF.2.2.2.1 o (T o)
  have haffine : ∀ u, T (p u) = p ((k : ℂ) * u + b) :=
    eq_of_same_pullback ((continuousOn_univ.mp hT.2.1).comp hp)
      (hp.comp ((continuous_const.mul continuous_id).add continuous_const :
        Continuous (fun u : ℂ => (k : ℂ) * u + b)))
      (map_orbit_pullback hF o hT hTω) (affine_orbit_pullback hF o (k : ℂ) b)
      (by simpa only [Function.comp_apply, hp0, mul_zero, zero_add] using hb.symm)
  have hbper : b + b ∈ U.periods.carrier := by
    have heq : p b = p (-b) := by
      change F b o = p (-b)
      rw [hb, ← hneg, show p b = T o from hb, ← hcomm, hinvo]
    simpa only [sub_neg_eq_add] using (U.orbit_fibers b (-b)).mp heq
  have hperiod (a : ℂ) (ha : a ∈ U.periods.carrier) :
      (k : ℂ) * a ∈ U.periods.carrier := by
    have heq := (haffine a).symm.trans (congrArg T ((U.mem_periods a).mp ha))
    have h := (U.orbit_fibers ((k : ℂ) * a + b) b).mp (heq.trans hb.symm)
    rwa [add_sub_cancel_right] at h
  obtain ⟨m, hm⟩ := lattice_real_multiplier U.periods U.basis U.span_basis k hperiod
  have hsquare : k ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  have hnonneg : 0 ≤ k := Real.sqrt_nonneg _
  have hm_two : 2 ≤ m := by
    by_contra! hlt
    have hle : m ≤ 1 := by omega
    have hk_le : k ≤ 1 := by rw [← hm]; exact_mod_cast hle
    have hdreal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hdeg : d = m.toNat ^ 2 := by
    have hcast : (m.toNat : ℝ) = k := by
      rw [← hm]
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ m by omega)
    exact_mod_cast (hsquare.symm.trans (congrArg (fun x : ℝ => x ^ 2) hcast.symm))
  let Pπ : FlatTorus U.periods → S := projection s ∘ U.equiv
  have hqsurj : Surjective (flatProjection U.periods) := QuotientAddGroup.mk_surjective
  have hinv (u : FlatTorus U.periods) : involution s (U.equiv u) = U.equiv (-u) := by
    obtain ⟨z, rfl⟩ := hqsurj u
    rw [← map_neg, U.equiv_projection, U.equiv_projection]
    exact hneg z
  have hsign : IsFlatSignQuotient U.periods Pπ := by
    refine ⟨(ClCover.projection_surjective s).comp U.equiv.surjective,
      orbit_projection_holomorphic hF U, ?_⟩
    intro u v
    have hfiber : Pπ u = Pπ v ↔ U.equiv v ∈ ({U.equiv u, involution s (U.equiv u)} : Set (Curve s)) := by
      rw [← ClCover.projection_fiber s (U.equiv u)]
      exact eq_comm
    rw [hfiber, hinv, mem_insert_iff, mem_singleton_iff]
    exact or_congr U.equiv.injective.eq_iff U.equiv.injective.eq_iff
  have hb2 : (2 : ℕ) • flatProjection U.periods b = 0 := by
    rw [two_nsmul, ← map_add]
    apply U.equiv.injective
    rw [U.equiv_projection, (U.mem_periods (b + b)).mp hbper, ← map_zero (flatProjection U.periods),
      U.equiv_projection, hF.1]
  have hmul (z : ℂ) : m • z = (k : ℂ) * z := by
    rw [← hm, Complex.ofReal_intCast, zsmul_eq_mul]
  let P : FlexiblePresentation f :=
    { lattice := U.periods
      projection := Pπ
      signQuotient := hsign
      m := m
      m_ge_two := hm_two
      beta := flatProjection U.periods b
      beta_two_torsion := hb2
      semiconj := by
        intro u
        obtain ⟨z, rfl⟩ := hqsurj u
        change Pπ (m • flatProjection U.periods z + flatProjection U.periods b) = _
        rw [← map_zsmul, ← map_add, hmul]
        change projection s (U.equiv (flatProjection U.periods ((k : ℂ) * z + b))) =
          f.val (projection s (U.equiv (flatProjection U.periods z)))
        rw [U.equiv_projection, U.equiv_projection]
        change projection s (p ((k : ℂ) * z + b)) = f.val (projection s (p z))
        rw [← haffine z, hπT] }
  have hbranch : flatSignBranchValues U.periods Pπ = ClCoverSpec.branchValues s := by
    ext y
    change y ∈ Pπ '' flatTorsion U.periods 2 ↔ _
    have hfixed (u : FlatTorus U.periods) :
        u ∈ flatTorsion U.periods 2 ↔ projection s (U.equiv u) ∈ ClCoverSpec.branchValues s := by
      rw [← ClCover.involution_fixed s, hinv, U.equiv.injective.eq_iff]
      change (2 : ℕ) • u = 0 ↔ -u = u
      rw [two_nsmul]
      exact ⟨fun h => (eq_neg_of_add_eq_zero_left h).symm,
        fun h => (congrArg (u + ·) h.symm).trans (add_neg_cancel u)⟩
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hfixed u).mp hu
    · intro hy
      obtain ⟨x, hx⟩ := ClCover.projection_surjective s y
      obtain ⟨u, hu⟩ := U.equiv.surjective x
      have he : Pπ u = y := (congrArg (projection s) hu).trans hx
      exact ⟨u, (hfixed u).mpr (show Pπ u ∈ ClCoverSpec.branchValues s by rwa [he]), he⟩
  exact ⟨T, F, o, U, b, P, hT, hπT, hcomm, hTω, ho, hF, hneg, haffine, hbper,
    hperiod, ⟨rfl, fun _ => rfl, rfl⟩, hm, hdeg, hbranch⟩

theorem flexible_presentation_change_coordinate :
    QuotientSpec.flexible_presentation_change_coordinate_type := by
  intro d g f M hM hconj P
  have hMbij := mobiusMap_bijective M hM
  let P' : FlexiblePresentation f :=
    { lattice := P.lattice
      projection := mobiusMap M ∘ P.projection
      signQuotient :=
        { surjective := hMbij.2.comp P.signQuotient.surjective
          holomorphic := by
            refine ⟨isOpen_univ, ?_⟩
            intro z hz
            exact D12Complex.Reflection.planeSphereHolomorphicAt_comp
              ((mobiusMap_holomorphic M hM).2 _ (mem_univ _))
              (P.signQuotient.holomorphic.2 z hz)
          fiber_iff := fun u v =>
            hMbij.1.eq_iff.trans (P.signQuotient.fiber_iff u v) }
      m := P.m
      m_ge_two := P.m_ge_two
      beta := P.beta
      beta_two_torsion := P.beta_two_torsion
      semiconj := fun u =>
        (congrArg (mobiusMap M) (P.semiconj u)).trans (hconj (P.projection u)) }
  refine ⟨P', rfl, ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
  exact (image_image (mobiusMap M) P.projection (flatTorsion P.lattice 2)).symm

end YeChenII
