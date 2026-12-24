import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDescend
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSign
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClHaar
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section

open Set Filter MeasureTheory Function Topology
open scoped ENNReal

namespace YeChenII

open FieldSpec (BoundedSphereCoefficients)
open ChangeSpec (area)
open D12Complex (SphereCoordinate sphereCoordinate)
open private sign_coordinate_order sign_coordinate_data from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClSign
open private flatArea_projection_null_iff from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClHaar
open private areaNoAtoms from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
open private rat_coefficient_context from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field

private theorem liftConditions (Λ : FullLattice) (π : FlatTorus Λ → S)
    (hπ : IsFlatSignQuotient Λ π) :
    GermSpec.Holomorphic (M := .plane) (N := .sphere) univ (π ∘ flatProjection Λ) ∧
      GermSpec.ComponentwiseNonconstant univ (π ∘ flatProjection Λ) := by
  classical
  have hsurj : Surjective (π ∘ flatProjection Λ) :=
    hπ.surjective.comp QuotientAddGroup.mk_surjective
  refine ⟨?_, ?_⟩
  · simpa only [GermSpec.Holomorphic, ClFlatSpec.FlatSphereHolomorphicOn, preimage_univ]
      using hπ.holomorphic
  · intro z _ h
    obtain ⟨w, hw⟩ := hsurj (if (π ∘ flatProjection Λ) z = sphereInfty
      then sphereFinite 0 else sphereInfty)
    have hwc : w ∈ connectedComponentIn univ z := by
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ w
    have he := h hwc
    change (π ∘ flatProjection Λ) w = (π ∘ flatProjection Λ) z at he
    rw [hw] at he
    split at he <;> simp_all [sphereInfty, sphereFinite, DiskSpec.sphereInfty,
      DiskSpec.sphereFinite, D12Complex.sphereInfty, D12Complex.sphereFinite]

private theorem signOpenQuotient {Λ : FullLattice} {π : FlatTorus Λ → S}
    (hπ : IsFlatSignQuotient Λ π) : IsOpenQuotientMap π := by
  have hq : IsOpenQuotientMap (flatProjection Λ) := QuotientAddGroup.isOpenQuotientMap_mk
  have hc : Continuous π := hq.continuous_comp_iff.mp
    (continuous_iff_continuousAt.mpr fun z => (sign_coordinate_data hπ z).1)
  refine ⟨hπ.surjective, hc, fun U hU => ?_⟩
  have hpre : π ⁻¹' (π '' U) = U ∪ (fun u : FlatTorus Λ => -u) ⁻¹' U := by
    ext u
    constructor
    · rintro ⟨v, hv, he⟩
      rcases (hπ.fiber_iff u v).mp he.symm with rfl | rfl
      · exact Or.inl hv
      · exact Or.inr hv
    · rintro (hu | hu)
      · exact mem_image_of_mem π hu
      · exact ⟨-u, hu, ((hπ.fiber_iff u (-u)).mpr (Or.inr rfl)).symm⟩
  let : CompactSpace (FlatTorus Λ) := ⟨flatTorus_compact Λ⟩
  have hquot := hc.isClosedMap.isQuotientMap hc hπ.surjective
  exact hquot.isCoinducing.isOpen_preimage.mp (hpre ▸ hU.union (hU.preimage continuous_neg))

/-- Lattice translations preserve the derivative, and negation changes only its sign. -/
private theorem liftFactor_fiber {Λ : FullLattice} {π : FlatTorus Λ → S}
    (hπ : IsFlatSignQuotient Λ π) {z w : ℂ}
    (h : π (flatProjection Λ z) = π (flatProjection Λ w)) :
    planeSphereBeltramiFactor (π ∘ flatProjection Λ) z =
      planeSphereBeltramiFactor (π ∘ flatProjection Λ) w := by
  classical
  let q := flatProjection Λ
  let H := π ∘ q
  let g := finiteChart ∘ H
  have htrans {a : ℂ} (ha : q a = 0) : (fun t => g (t + a)) = g := by
    funext t
    change finiteChart (π (q (t + a))) = finiteChart (π (q t))
    rw [map_add, ha, add_zero]
  have hneg : (fun t => g (-t)) = g := by
    funext t
    change finiteChart (π (q (-t))) = finiteChart (π (q t))
    rw [map_neg, ← (hπ.fiber_iff (q t) (-q t)).mpr (Or.inr rfl)]
  have ht {a b : ℂ} (hab : q b = q a) : deriv g b = deriv g a := by
    have ha : q (b - a) = 0 := by rw [map_sub, hab, sub_self]
    have he := deriv_comp_add_const g (b - a) a
    rw [htrans ha, show a + (b - a) = b by abel] at he
    exact he.symm
  have hdz := deriv_comp_neg g z
  rw [hneg] at hdz
  change H z = H w at h
  unfold planeSphereBeltramiFactor CoefficientSpec.planeSphereBeltramiFactor
  change (if H z = sphereInfty then 0 else CoefficientSpec.beltramiPullValue (deriv g z) 1) =
      (if H w = sphereInfty then 0 else CoefficientSpec.beltramiPullValue (deriv g w) 1)
  rw [h]
  rcases (hπ.fiber_iff (q z) (q w)).mp h with he | he
  · rw [ht he]
  · rw [← map_neg] at he
    rw [ht he, show deriv g (-z) = -deriv g z by rw [hdz, neg_neg]]
    simp [CoefficientSpec.beltramiPullValue]

private theorem phase_data {Λ : FullLattice} {π : FlatTorus Λ → S}
    (hπ : IsFlatSignQuotient Λ π) :
    ∃ a : S → ℂ, Measurable a ∧ (∀ y, ‖a y‖ ≤ 1) ∧
      (∀ᵐ y ∂sphericalArea, ‖a y‖ = 1) ∧
      (∀ z, a (π (flatProjection Λ z)) =
        planeSphereBeltramiFactor (π ∘ flatProjection Λ) z) := by
  classical
  let H := π ∘ flatProjection Λ
  let F := planeSphereBeltramiFactor H
  have hH := (signOpenQuotient hπ).comp
    (show IsOpenQuotientMap (flatProjection Λ) from QuotientAddGroup.isOpenQuotientMap_mk)
  let a : S → ℂ := fun y => F (hH.surjective y).choose
  have ha (z : ℂ) : a (H z) = F z :=
    liftFactor_fiber hπ (hH.surjective (H z)).choose_spec
  let E := insert sphereInfty (flatSignBranchValues Λ π)
  have hE : E.Finite := (flatSign_branchValues Λ π hπ).2.1.insert _
  have hfinite {z : ℂ} (hz : H z ∉ E) : H z ≠ sphereInfty :=
    fun he => hz (he ▸ mem_insert _ _)
  have han {z : ℂ} (hz : H z ∉ E) : AnalyticAt ℂ (finiteChart ∘ H) z := by
    have hc : H z ∈ (sphereCoordinate .finite).source := by
      exact hfinite hz
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((D12Complex.holomorphicGermAt_iff_eventually _ _).mp
        ((sign_coordinate_data hπ z).2 .finite hc))
  have hn {z : ℂ} (hz : H z ∉ E) : deriv (finiteChart ∘ H) z ≠ 0 := by
    have htor : ¬ (2 : ℕ) • flatProjection Λ z = 0 := by
      intro ht
      exact hz (mem_insert_of_mem _ ⟨flatProjection Λ z, ht, rfl⟩)
    have hc : H z ∈ (sphereCoordinate .finite).source := hfinite hz
    have ho := sign_coordinate_order hπ z .finite hc
    have horder := (han hz).analyticOrderAt_deriv_add_one
    change analyticOrderAt (fun w => (finiteChart ∘ H) w - (finiteChart ∘ H) z) z = _ at ho
    rw [ho] at horder
    have hzero : analyticOrderAt (deriv (finiteChart ∘ H)) z = 0 := by
      have hindex : flatSignLocalDegree Λ (flatProjection Λ z) = 1 := by
        simp [flatSignLocalDegree, ClSignSpec.flatSignLocalDegree, htor]
      rw [hindex, Nat.cast_one] at horder
      exact WithTop.add_right_cancel (by decide : (1 : ℕ∞) ≠ ⊤) (horder.trans (zero_add 1).symm)
    exact (han hz).deriv.analyticOrderAt_eq_zero.mp hzero
  have hnorm (z : ℂ) : ‖F z‖ ≤ 1 := by
    by_cases hz : H z = sphereInfty
    · simp [F, planeSphereBeltramiFactor, CoefficientSpec.planeSphereBeltramiFactor, hz]
    · by_cases hd : deriv (finiteChart ∘ H) z = 0
      · simp [F, planeSphereBeltramiFactor, CoefficientSpec.planeSphereBeltramiFactor,
          CoefficientSpec.beltramiPullValue, hz, hd]
      · simp [F, planeSphereBeltramiFactor, CoefficientSpec.planeSphereBeltramiFactor,
          CoefficientSpec.beltramiPullValue, hz, div_self (norm_ne_zero_iff.mpr hd)]
  have hcont : ContinuousOn a Eᶜ := by
    intro y hy
    obtain ⟨z, rfl⟩ := hH.surjective y
    apply ContinuousAt.continuousWithinAt
    apply hH.continuousAt_comp_iff.mp
    have hh : ∀ᶠ w in 𝓝 z, H w ≠ sphereInfty :=
      hH.continuous.continuousAt (isOpen_compl_singleton.mem_nhds (hfinite hy))
    have hder := (han hy).deriv.continuousAt
    refine ((Complex.continuous_conj.continuousAt.comp hder).div hder (hn hy)).congr ?_
    filter_upwards [hh] with w hw
    change star (deriv (finiteChart ∘ H) w) / deriv (finiteChart ∘ H) w = a (H w)
    rw [ha]
    simp [F, planeSphereBeltramiFactor,
      CoefficientSpec.planeSphereBeltramiFactor, CoefficientSpec.beltramiPullValue, hw]
  refine ⟨a, hcont.measurable_of_countable_compl (by simpa using hE.countable), ?_, ?_, ha⟩
  · intro y
    obtain ⟨z, rfl⟩ := hH.surjective y
    rw [ha]
    exact hnorm z
  · let : NullSingletonClass sphericalArea := areaNoAtoms .sphere
    have hEae : ∀ᵐ y ∂sphericalArea, y ∉ E := by
      rw [ae_iff]
      simpa using hE.countable.measure_zero sphericalArea
    filter_upwards [hEae] with y hy
    obtain ⟨z, rfl⟩ := hH.surjective y
    rw [ha]
    simp [F, planeSphereBeltramiFactor, CoefficientSpec.planeSphereBeltramiFactor,
      CoefficientSpec.beltramiPullValue, hfinite hy, div_self (norm_ne_zero_iff.mpr (hn hy))]

/-- The plane covering and the holomorphic lift transport area null sets in both directions. -/
private theorem signNull_iff {Λ : FullLattice} {π : FlatTorus Λ → S}
    (hπ : IsFlatSignQuotient Λ π) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (range b) = Λ.carrier) {A : Set S} (hA : MeasurableSet A) :
    flatArea Λ b hb (π ⁻¹' A) = 0 ↔ sphericalArea A = 0 := by
  let H := π ∘ flatProjection Λ
  have h := liftConditions Λ π hπ
  have hsurj : Surjective H := hπ.surjective.comp QuotientAddGroup.mk_surjective
  rw [flatArea_projection_null_iff Λ b hb _ ((signOpenQuotient hπ).continuous.measurable hA)]
  change area .plane (H ⁻¹' A) = 0 ↔ area .sphere A = 0
  constructor
  · intro hn
    have hi := Null.image_null h.1 h.2 (subset_univ (H ⁻¹' A)) hn
    rwa [hsurj.image_preimage] at hi
  · intro hn
    simpa only [univ_inter] using Null.preimage_null h.1 h.2 hn

private theorem qmp_of_preimage_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {g : X → Y} (hg : Measurable g)
    (h : ∀ A : Set Y, MeasurableSet A → ν A = 0 → μ (g ⁻¹' A) = 0) :
    QuasiMeasurePreserving g μ ν :=
  ⟨hg, Measure.AbsolutelyContinuous.mk fun A hA h0 => by rw [Measure.map_apply hg hA]; exact h A hA h0⟩

private theorem aeEq_of_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {g : X → Y} {v w : Y → ℂ}
    (hv : Measurable v) (hw : Measurable w)
    (h : ∀ A : Set Y, MeasurableSet A → μ (g ⁻¹' A) = 0 → ν A = 0)
    (he : (v ∘ g) =ᵐ[μ] (w ∘ g)) : v =ᵐ[ν] w := by
  rw [Filter.EventuallyEq, ae_iff] at he ⊢
  exact h _ (measurableSet_eq_fun hv hw).compl he

private theorem bounded_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : Lp ℂ ∞ μ) : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖v x‖ ≤ C := by
  have h := (Lp.memLp v).eLpNorm_lt_top
  rw [eLpNorm_exponent_top (Lp.memLp v).aestronglyMeasurable] at h
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp h
  exact ⟨C, hC⟩

private theorem rat_pullback_memLp {d : ℕ} (f : Rat d) (v : BoundedSphereCoefficients) :
    MemLp (sphereBeltramiPull f.val v) ∞ (sphericalArea.restrict univ) := by
  have h := rat_coefficient_context f
  obtain ⟨C, hC⟩ := bounded_ae v
  obtain ⟨hf, ha⟩ := coefficientPull_measurable h.1
  let g := CoefficientLawsSpec.coefficientDeriv (M := .sphere) (N := .sphere) f.val
  have hm : AEMeasurable (fun x : S => star (g x) / g x) (sphericalArea.restrict univ) := by
    change AEMeasurable (fun x : S => CoefficientSpec.beltramiPullValue (g x) 1)
      (sphericalArea.restrict univ) at ha
    simpa only [CoefficientSpec.beltramiPullValue, one_mul] using ha
  have hv : Measurable (v : S → ℂ) := v.val.measurable
  change AEMeasurable f.val (sphericalArea.restrict univ) at hf
  change MemLp (CoefficientSpec.sphereBeltramiPull f.val v) ∞ (sphericalArea.restrict univ)
  rw [← coefficientPull_coordinates.2.2 f.val (v : S → ℂ)]
  have hbound := (coefficientPull_norm (M := .sphere) (N := .sphere)
    (v : S → ℂ) h.1 h.2 isOpen_univ (mapsTo_univ f.val univ)).2 C hC
  refine memLp_top_of_bound ?_ C hbound
  change AEStronglyMeasurable (fun x : S => v (f.val x) * (star (g x) / g x))
    (sphericalArea.restrict univ)
  exact ((hv.comp_aemeasurable hf).mul hm).aestronglyMeasurable

private theorem plane_affine_pull (H : ℂ → S) (v : S → ℂ) {m : ℤ} (hm : m ≠ 0)
    (b : ℂ) (z : ℂ) :
    planeSphereBeltramiPull (H ∘ fun z : ℂ => (m : ℂ) * z + b) v z =
      planeSphereBeltramiPull H v ((m : ℂ) * z + b) := by
  classical
  let g := finiteChart ∘ H
  let A : ℂ → ℂ := fun t => (m : ℂ) * t + b
  have hder : deriv (finiteChart ∘ (H ∘ A)) z = (m : ℂ) * deriv g (A z) := by
    change deriv (fun t => g ((m : ℂ) * t + b)) z = _
    rw [deriv_comp_mul_left (m : ℂ) (fun t => g (t + b)), deriv_comp_add_const, smul_eq_mul]
  have hmc : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  change v (H (A z)) * planeSphereBeltramiFactor (H ∘ A) z =
    v (H (A z)) * planeSphereBeltramiFactor H (A z)
  congr 1
  unfold planeSphereBeltramiFactor CoefficientSpec.planeSphereBeltramiFactor
  change (if H (A z) = sphereInfty then 0
    else CoefficientSpec.beltramiPullValue (deriv (finiteChart ∘ (H ∘ A)) z) 1) = _
  rw [hder]
  split_ifs with h
  · rfl
  · simp only [CoefficientSpec.beltramiPullValue, one_mul, star_mul, star_intCast]
    rw [mul_comm (m : ℂ) (deriv g (A z)), ← div_mul_div_comm, div_self hmc, mul_one]

private theorem affine_lift_commutes {d : ℕ} {f : Rat d} (p : FlexiblePresentation f)
    (v : S → ℂ) (b : ℂ) (hb : flatProjection p.lattice b = p.beta) :
    let H := p.projection ∘ flatProjection p.lattice
    planeSphereBeltramiPull H (sphereBeltramiPull f.val v) =ᵐ[planeArea]
      fun z => planeSphereBeltramiPull H v ((p.m : ℂ) * z + b) := by
  dsimp only
  let H := p.projection ∘ flatProjection p.lattice
  let A : ℂ → ℂ := fun z => (p.m : ℂ) * z + b
  have hsemi : f.val ∘ H = H ∘ A := by
    funext z
    change f.val (p.projection (flatProjection p.lattice z)) =
      p.projection (flatProjection p.lattice ((p.m : ℂ) * z + b))
    rw [map_add, hb, ← zsmul_eq_mul, map_zsmul]
    exact (p.semiconj _).symm
  have h := coefficientPull_comp (M := .plane) (N := .sphere) (P := .sphere)
    v (liftConditions _ _ p.signQuotient).1 (liftConditions _ _ p.signQuotient).2
    (rat_coefficient_context f).1 (mapsTo_univ H univ)
  rw [coefficientPull_coordinates.2.1, coefficientPull_coordinates.2.1,
    coefficientPull_coordinates.2.2, hsemi, Measure.restrict_univ] at h
  exact h.symm.trans (Eventually.of_forall
    (plane_affine_pull H v (by have := p.m_ge_two; omega) b))

theorem flatBeltramiDescent : ClDescendSpec.flatBeltramiDescent_type := by
  classical
  intro d f p b hb
  let Λ := p.lattice
  let π := p.projection
  let q := flatProjection Λ
  let H := π ∘ q
  let ν := flatArea Λ b hb
  let μ := sphericalArea.restrict univ
  let T : FlatTorus Λ → FlatTorus Λ := fun u => p.m • u + p.beta
  have hπm : Measurable π := (signOpenQuotient p.signQuotient).continuous.measurable
  have hqm : Measurable q := QuotientAddGroup.continuous_mk.measurable
  have hqNull (A : Set (FlatTorus Λ)) (hA : MeasurableSet A) :
      ν A = 0 ↔ planeArea (q ⁻¹' A) = 0 :=
    flatArea_projection_null_iff Λ b hb A hA
  have hπNull (A : Set S) (hA : MeasurableSet A) :
      ν (π ⁻¹' A) = 0 ↔ μ A = 0 := by
    simpa only [μ, Measure.restrict_univ] using signNull_iff p.signQuotient b hb hA
  have hq := qmp_of_preimage_null hqm (fun A hA => (hqNull A hA).mp)
  have hπ := qmp_of_preimage_null hπm (fun A hA => (hπNull A hA).mpr)
  have hH := hπ.comp hq
  have hT : MeasurePreserving T ν ν := by
    have hm := p.m_ge_two
    have he : (p.m.toNat : ℤ) = p.m := Int.toNat_of_nonneg (by omega)
    have htn : 2 ≤ p.m.toNat := by omega
    convert flatAffine_measurePreserving Λ b hb p.m.toNat htn p.beta using 1
    funext u
    change p.m • u + p.beta = p.m.toNat • u + p.beta
    exact congrArg (fun n : ℤ => n • u + p.beta) he.symm
  obtain ⟨a, ham, haBound, haUnit, haEval⟩ := phase_data p.signQuotient
  change ∀ z, a (H z) = planeSphereBeltramiFactor H z at haEval
  have haOne : ∀ᵐ y ∂μ, ‖a y‖ = 1 := by
    simpa only [μ, Measure.restrict_univ] using haUnit
  have haNe : ∀ᵐ y ∂μ, a y ≠ 0 := haOne.mono fun y hy h0 => by simp [h0] at hy
  let P (v : BoundedSphereCoefficients) (u : FlatTorus Λ) := v (π u) * a (π u)
  have hPm (v : BoundedSphereCoefficients) : Measurable (P v) :=
    (v.val.measurable.comp hπm).mul (ham.comp hπm)
  have hPb (v : BoundedSphereCoefficients) : MemLp (P v) ∞ ν := by
    obtain ⟨C, hC⟩ := bounded_ae v
    refine memLp_top_of_bound (hPm v).aestronglyMeasurable C ?_
    filter_upwards [hπ.ae hC] with u hu
    change ‖v (π u) * a (π u)‖ ≤ C
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (haBound _)).trans hu
  let pull : BoundedSphereCoefficients →ₗ[ℂ] Lp ℂ ∞ ν :=
    { toFun := fun v => (hPb v).toLp (P v)
      map_add' := fun v w => by
        apply Lp.ext
        filter_upwards [(hPb (v + w)).coeFn_toLp, (hPb v).coeFn_toLp, (hPb w).coeFn_toLp,
          Lp.coeFn_add ((hPb v).toLp (P v)) ((hPb w).toLp (P w)),
          hπ.ae (Lp.coeFn_add v w)] with u huv hu hv hsum hs
        rw [huv, hsum]
        change (v + w) (π u) * a (π u) =
          ((hPb v).toLp (P v)) u + ((hPb w).toLp (P w)) u
        rw [hu, hv]
        change (v + w) (π u) * a (π u) = v (π u) * a (π u) + w (π u) * a (π u)
        change (v + w) (π u) = v (π u) + w (π u) at hs
        rw [hs, add_mul]
      map_smul' := fun c v => by
        apply Lp.ext
        filter_upwards [(hPb (c • v)).coeFn_toLp, (hPb v).coeFn_toLp,
          Lp.coeFn_smul c ((hPb v).toLp (P v)), hπ.ae (Lp.coeFn_smul c v)] with u hu hv hs hcv
        simp only [RingHom.id_apply]
        rw [hu, hs]
        change (c • v) (π u) * a (π u) = c * ((hPb v).toLp (P v)) u
        rw [hv]
        change (c • v) (π u) * a (π u) = c * (v (π u) * a (π u))
        change (c • v) (π u) = c * v (π u) at hcv
        rw [hcv, mul_assoc] }
  have hpull (v : BoundedSphereCoefficients) : (pull v : FlatTorus Λ → ℂ) =ᵐ[ν] P v :=
    (hPb v).coeFn_toLp
  have hpullEval (v : BoundedSphereCoefficients) :
      (fun z : ℂ => pull v (q z)) =ᵐ[planeArea] planeSphereBeltramiPull H v := by
    filter_upwards [hq.ae (hpull v)] with z hz
    rw [hz]
    change v (H z) * a (H z) = v (H z) * planeSphereBeltramiFactor H z
    rw [haEval]
  have hpullInj : Injective pull := by
    intro v w hvw
    have he : P v =ᵐ[ν] P w := (hpull v).symm.trans (hvw ▸ hpull w)
    have hw : ∀ᵐ u ∂ν, v (π u) = w (π u) := by
      filter_upwards [he, hπ.ae haNe] with u hu hn
      exact mul_right_cancel₀ hn hu
    exact Lp.ext (aeEq_of_preimage v.val.measurable w.val.measurable
      (fun A hA => (hπNull A hA).mp) hw)
  let D (c : ℂ) (y : S) := c * (a y)⁻¹
  have hDb (c : ℂ) : MemLp (D c) ∞ μ := by
    refine memLp_top_of_bound (measurable_const.mul ham.inv).aestronglyMeasurable ‖c‖ ?_
    filter_upwards [haOne] with y hy
    change ‖c * (a y)⁻¹‖ ≤ ‖c‖
    simp [hy]
  let desc : ℂ →ₗ[ℂ] BoundedSphereCoefficients :=
    { toFun := fun c => (hDb c).toLp (D c)
      map_add' := fun c e => by
        apply Lp.ext
        filter_upwards [(hDb (c + e)).coeFn_toLp, (hDb c).coeFn_toLp, (hDb e).coeFn_toLp,
          Lp.coeFn_add ((hDb c).toLp (D c)) ((hDb e).toLp (D e))] with y hy hc he hs
        rw [hy, hs]
        change (c + e) * (a y)⁻¹ =
          ((hDb c).toLp (D c)) y + ((hDb e).toLp (D e)) y
        rw [hc, he]
        exact add_mul _ _ _
      map_smul' := fun c e => by
        apply Lp.ext
        filter_upwards [(hDb (c • e)).coeFn_toLp, (hDb e).coeFn_toLp,
          Lp.coeFn_smul c ((hDb e).toLp (D e))] with y hy he hs
        simp only [RingHom.id_apply]
        rw [hy, hs]
        change (c * e) * (a y)⁻¹ = c * ((hDb e).toLp (D e)) y
        rw [he]
        exact mul_assoc _ _ _ }
  have hleft (c : ℂ) : (pull (desc c) : FlatTorus Λ → ℂ) =ᵐ[ν] fun _ => c := by
    filter_upwards [hpull (desc c), hπ.ae (hDb c).coeFn_toLp, hπ.ae haNe] with u hu hc hn
    rw [hu]
    change desc c (π u) * a (π u) = c
    rw [show desc c (π u) = D c (π u) from hc]
    change a (π u) ≠ 0 at hn
    simp [D, hn]
  have hcomm (v : BoundedSphereCoefficients) : ∃ w : BoundedSphereCoefficients,
      (w : S → ℂ) =ᵐ[μ] sphereBeltramiPull f.val v ∧
      (pull w : FlatTorus Λ → ℂ) =ᵐ[ν] fun u => pull v (T u) := by
    let hmem := rat_pullback_memLp f v
    let w := hmem.toLp (sphereBeltramiPull f.val v)
    have hw : (w : S → ℂ) =ᵐ[μ] sphereBeltramiPull f.val v := hmem.coeFn_toLp
    refine ⟨w, hw, aeEq_of_preimage (pull w).val.measurable
      ((pull v).val.measurable.comp hT.measurable) (fun A hA => (hqNull A hA).mpr) ?_⟩
    obtain ⟨r, hr⟩ : ∃ r, q r = p.beta := QuotientAddGroup.mk_surjective _
    let A : ℂ → ℂ := fun z => (p.m : ℂ) * z + r
    have hA (z : ℂ) : q (A z) = T (q z) := by
      change q ((p.m : ℂ) * z + r) = p.m • q z + p.beta
      rw [map_add, hr, ← zsmul_eq_mul, map_zsmul]
    filter_upwards [hpullEval w, hH.ae hw, affine_lift_commutes p v r hr,
      hq.ae (hT.quasiMeasurePreserving.ae (hpull v))] with z hz hwz hcz hTz
    change pull w (q z) = pull v (T (q z))
    rw [hz]
    change w (H z) * planeSphereBeltramiFactor H z = pull v (T (q z))
    change w (H z) = sphereBeltramiPull f.val v (H z) at hwz
    rw [hwz]
    change planeSphereBeltramiPull H (sphereBeltramiPull f.val v) z = pull v (T (q z))
    rw [hcz, hTz, ← hA]
    change v (H (A z)) * planeSphereBeltramiFactor H (A z) = v (H (A z)) * a (H (A z))
    rw [haEval]
  refine ⟨pull, desc, hpullInj, hpullEval, hleft, ?_, hcomm⟩
  intro c
  obtain ⟨w, hw, hTw⟩ := hcomm (desc c)
  have hc : (fun u => pull (desc c) (T u)) =ᵐ[ν] (fun _ => c) :=
    hT.quasiMeasurePreserving.ae (hleft c)
  have he : w = desc c := hpullInj (Lp.ext (hTw.trans (hc.trans (hleft c).symm)))
  change sphereBeltramiPull f.val (desc c) =ᵐ[μ] (desc c : S → ℂ)
  simpa only [he] using hw.symm

end YeChenII
