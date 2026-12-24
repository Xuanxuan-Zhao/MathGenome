import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClTransportWander
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.CompatibleExhaustion
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Batteries.Tactic.OpenPrivate

open Set Function Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace YeChenII

open ClTransportWanderSpec
open DiskSpec (S unitDisk sphereInfty planeArea sphericalArea)
open DynSpec (fatouSet fatouComponent juliaSet)
open RatdefsSpec (Rat)
open GermSpec (Model Holomorphic ComponentwiseNonconstant chart coordinateMap)
open ChangeSpec (area)
open CoefficientSpec (beltramiPullValue)
open D12Complex.Mobius (mobiusMap mobiusMap_holomorphic mobiusMap_bijective)
open D12Complex.Reflection (chartProjection chartParam chartProjection_param)
open FieldSpec (BoundedSphereCoefficients)

open private chart_inverse_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private coefficientPull_local_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CoefficientLaws
open private rat_coefficient_context from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Field
open private iterate_mem_of_preimage open_infinite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia

private theorem tail_open {d : ℕ} {f : Rat d} {U : ℕ → Set S}
    (ht : WanderingTail f U) (n : ℕ) : IsOpen (U n) := by
  let : LocallyConnectedSpace S := D12Complex.Ch15.sphere_locallyConnected
  obtain ⟨x, _, he⟩ := ht.component n
  rw [he]
  exact (fatouSet_open f).connectedComponentIn

private theorem tail_nonempty {d : ℕ} {f : Rat d} {U : ℕ → Set S}
    (ht : WanderingTail f U) (n : ℕ) : (U n).Nonempty := by
  obtain ⟨x, hx, he⟩ := ht.component n
  rw [he]
  exact ⟨x, mem_connectedComponentIn hx⟩

theorem wandering_disk_chart : wandering_disk_chart_type := by
  intro d f U ht
  obtain ⟨p, hp⟩ := tail_nonempty ht 1
  obtain ⟨M, hM, hMp⟩ := exists_mobius_pole p
  have hsub : U 0 ⊆ (U 1)ᶜ :=
    disjoint_left.mp (ht.disjoint (by decide : (0 : ℕ) ≠ 1))
  have hp₀ : p ∉ U 0 := fun h => hsub h hp
  have hbounded : Bornology.IsBounded (PlanarSpec.chartDomain M (U 0)) := by
    have hm : Continuous (mobiusMap M) := continuous_iff_continuousAt.mpr
      (fun x => ((mobiusMap_holomorphic M hM).2 x trivial).1)
    have hproj : ContinuousOn (chartProjection M) (U 1)ᶜ :=
      D12Complex.continuousOn_finiteCoordinate.comp hm.continuousOn (by
        intro y hy he
        have h : y = p := (mobiusMap_bijective M hM).1 (he.trans hMp.symm)
        exact hy (h.symm ▸ hp))
    apply ((tail_open ht 1).isClosed_compl.isCompact.image_of_continuousOn hproj).isBounded.subset
    intro z hz
    exact ⟨chartParam M z, hsub hz, chartProjection_param M hM z⟩
  refine ⟨p, M, hp, hM, hMp, hbounded, ?_⟩
  obtain ⟨q, hq⟩ := tail_nonempty ht 2
  obtain ⟨x, hx⟩ := tail_nonempty ht 0
  have hq₀ : q ∉ U 0 := fun h => disjoint_left.mp (ht.disjoint (by decide : (0 : ℕ) ≠ 2)) h hq
  have hpq : p ≠ q := fun e =>
    disjoint_left.mp (ht.disjoint (by decide : (1 : ℕ) ≠ 2)) hp (by simpa only [e] using hq)
  have hc : IsConnected (U 0) := by
    obtain ⟨y, hy, he⟩ := ht.component 0
    rw [he]
    exact isConnected_connectedComponentIn_iff.mpr hy
  obtain ⟨a, g, ha, hg, ham, hgm, hleft, hright, _⟩ :=
    normalized_sphere_riemann_pair (U 0) p q M (tail_open ht 0) hc
      (ht.simplyConnected 0) hp₀ hq₀ hpq hM hMp x hx
  exact ⟨g, a, hg, ha, hgm, ham, hright, hleft⟩

private theorem holo_mono {M N : Model} {A B : Set M.Point} {p : M.Point → N.Point}
    (hp : Holomorphic B p) (hA : IsOpen A) (hAB : A ⊆ B) : Holomorphic A p :=
  (Germs.holomorphic_iff A p).mpr ⟨hA, fun x hx =>
    (Germs.holomorphic_iff B p).mp hp |>.2 x (hAB hx)⟩

private theorem coord_eventually_eq {M N : Model} {p q : M.Point → N.Point}
    {x : M.Point} (c : M.Chart) (e : N.Chart) (hc : x ∈ (chart c).source)
    (he : p =ᶠ[𝓝 x] q) :
    coordinateMap c e p =ᶠ[𝓝 (chart c x)] coordinateMap c e q := by
  have h := chart_inverse_continuous c ((chart c).map_source hc)
  have hh := h.eventually (show ∀ᶠ y in 𝓝 ((chart c).symm (chart c x)), p y = q y by
    rwa [(chart c).left_inv hc])
  exact hh.mono fun z hz => congrArg (chart e) hz

private theorem pull_eqOn {M N : Model} {A : Set M.Point} {p q : M.Point → N.Point}
    (ho : IsOpen A) (he : EqOn p q A) (v : N.Point → ℂ) :
    EqOn (CoefficientLawsSpec.coefficientPull p v) (CoefficientLawsSpec.coefficientPull (M := M) (N := N) q v) A := by
  classical
  intro x hx
  have hh := he.eventuallyEq_of_mem (ho.mem_nhds hx)
  let c := CoefficientLawsSpec.coefficientChart M
  let e := CoefficientLawsSpec.coefficientChart N
  have hval := he hx
  change beltramiPullValue (CoefficientLawsSpec.coefficientDeriv p x) (v (p x)) =
    beltramiPullValue (CoefficientLawsSpec.coefficientDeriv (M := M) (N := N) q x) (v (q x))
  rw [hval]
  congr 1
  unfold CoefficientLawsSpec.coefficientDeriv
  change (if x ∈ (chart c).source ∧ p x ∈ (chart e).source then _ else _) =
    (if x ∈ (chart c).source ∧ q x ∈ (chart e).source then _ else _)
  by_cases h : x ∈ (chart c).source ∧ p x ∈ (chart e).source
  · rw [ite_eq_left h, ite_eq_left (hval ▸ h)]
    exact (coord_eventually_eq c e h.1 hh).deriv_eq
  · rw [ite_eq_right h, ite_eq_right (hval ▸ h)]

private theorem ratIterate_holo {d : ℕ} (f : Rat d) (k : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (RatdefsSpec.ratIterate f k) := by
  obtain ⟨r, hr⟩ := rat_iterate f k
  rw [← hr]
  exact rat_holomorphic r

private theorem holo_continuous {M N : Model} {p : M.Point → N.Point}
    (hp : Holomorphic univ p) : Continuous p :=
  continuous_iff_continuousAt.mpr fun x => ((Germs.holomorphic_iff univ p).mp hp).2 x trivial |>.1

/-- The inverse coordinate on each component, obtained from the preceding one. -/
private theorem tail_coordinates {d : ℕ} {f : Rat d} {U : ℕ → Set S}
    (ht : WanderingTail f U) {h : S → ℂ}
    (hh : Holomorphic (M := .sphere) (N := .plane) (U 0) h)
    (hm : MapsTo h (U 0) unitDisk) (hi : InjOn h (U 0)) :
    ∃ H : ℕ → S → ℂ, H 0 = h ∧
      (∀ n, Holomorphic (M := .sphere) (N := .plane) (U n) (H n)) ∧
      (∀ n, MapsTo (H n) (U n) unitDisk) ∧
      (∀ n, InjOn (H n) (U n)) ∧
      (∀ n, MapsTo f.val (U n) (U (n + 1))) ∧
      (∀ n, EqOn (H (n + 1) ∘ f.val) (H n) (U n)) := by
  choose b hb hforward hback hleft hright using ht.transition
  let H : ℕ → S → ℂ := Nat.rec h (fun n prev => prev ∘ b n)
  have hH (n : ℕ) : Holomorphic (M := .sphere) (N := .plane) (U n) (H n) ∧
      MapsTo (H n) (U n) unitDisk ∧ InjOn (H n) (U n) := by
    induction n with
    | zero => exact ⟨hh, hm, hi⟩
    | succ n ih =>
      exact ⟨Germs.holomorphic_comp (M := .sphere) (N := .sphere) (P := .plane) (hb n) ih.1 (hback n), ih.2.1.comp (hback n),
        ih.2.2.comp (by exact (hright n).injOn) (hback n)⟩
  exact ⟨H, rfl, fun n => (hH n).1, fun n => (hH n).2.1, fun n => (hH n).2.2,
    hforward, fun n x hx => congrArg (H n) (hleft n hx)⟩

private theorem coordinate_advance {d : ℕ} {f : Rat d} {U : ℕ → Set S}
    {H : ℕ → S → ℂ} (hf : ∀ n, MapsTo f.val (U n) (U (n + 1)))
    (he : ∀ n, EqOn (H (n + 1) ∘ f.val) (H n) (U n)) (n k : ℕ)
    {x : S} (hx : x ∈ U n) :
    RatdefsSpec.ratIterate f k x ∈ U (n + k) ∧ H (n + k) (RatdefsSpec.ratIterate f k x) = H n x := by
  induction k with
  | zero => exact ⟨hx, rfl⟩
  | succ k ih =>
    change f.val^[k + 1] x ∈ U (n + (k + 1)) ∧ _
    simp only [RatdefsSpec.ratIterate, iterate_succ_apply', ← Nat.add_assoc]
    exact ⟨hf _ ih.1, (he _ ih.1).trans ih.2⟩

private theorem entry_coordinate {d : ℕ} {f : Rat d} {U : ℕ → Set S}
    (ht : WanderingTail f U) {h : S → ℂ}
    (hh : Holomorphic (M := .sphere) (N := .plane) (U 0) h)
    (hm : MapsTo h (U 0) unitDisk) (hi : InjOn h (U 0)) :
    ∃ q : S → ℂ, Holomorphic (M := .sphere) (N := .plane) (entrySet f U) q ∧
      ComponentwiseNonconstant (entrySet f U) q ∧ MapsTo q (entrySet f U) unitDisk ∧
      EqOn q h (U 0) ∧ f.val ⁻¹' entrySet f U = entrySet f U ∧
      EqOn (q ∘ f.val) q (entrySet f U) := by
  classical
  obtain ⟨H, H₀, hH, hmap, hinj, hf, hstep⟩ := tail_coordinates ht hh hm hi
  have consistent {x : S} {k l n m : ℕ} (hk : RatdefsSpec.ratIterate f k x ∈ U n)
      (hl : RatdefsSpec.ratIterate f l x ∈ U m) :
      H n (RatdefsSpec.ratIterate f k x) = H m (RatdefsSpec.ratIterate f l x) := by
    have aux {a b i j : ℕ} (ha : RatdefsSpec.ratIterate f a x ∈ U i) (hb : RatdefsSpec.ratIterate f b x ∈ U j)
        (hab : a ≤ b) : H i (RatdefsSpec.ratIterate f a x) = H j (RatdefsSpec.ratIterate f b x) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hs := coordinate_advance hf hstep i r ha
      have hit : RatdefsSpec.ratIterate f (a + r) x = RatdefsSpec.ratIterate f r (RatdefsSpec.ratIterate f a x) := by
        rw [Nat.add_comm a r]
        exact iterate_add_apply f.val r a x
      rw [← hit] at hs
      have hej : i + r = j := by
        by_contra he
        exact disjoint_left.mp (ht.disjoint he) hs.1 hb
      rw [hej] at hs
      exact hs.2.symm
    exact (le_total k l).elim (aux hk hl) (fun hle => (aux hl hk hle).symm)
  let B := entrySet f U
  let W (k n : ℕ) := RatdefsSpec.ratIterate f k ⁻¹' U n
  have hW (k n : ℕ) : IsOpen (W k n) :=
    (tail_open ht n).preimage (holo_continuous (ratIterate_holo f k))
  have hB : IsOpen B := by
    have he : B = ⋃ k, ⋃ n, W k n := by ext x; simp [B, entrySet, W]
    rw [he]
    exact isOpen_iUnion fun k => isOpen_iUnion (hW k)
  let q (x : S) : ℂ :=
    if hx : x ∈ B then H hx.choose_spec.choose (RatdefsSpec.ratIterate f hx.choose x) else 0
  have hq {x : S} {k n : ℕ} (hx : x ∈ W k n) : q x = H n (RatdefsSpec.ratIterate f k x) := by
    have hxB : x ∈ B := ⟨k, n, hx⟩
    dsimp only [q]
    rw [dite_eq_left hxB]
    exact consistent hxB.choose_spec.choose_spec hx
  have hlocal (k n : ℕ) : Holomorphic (M := .sphere) (N := .plane) (W k n)
      (H n ∘ RatdefsSpec.ratIterate f k) :=
    Germs.holomorphic_comp (holo_mono (ratIterate_holo f k) (hW k n) (subset_univ _))
      (hH n) (fun _ hx => hx)
  refine ⟨q, (Germs.holomorphic_iff (M := .sphere) (N := .plane) B q).mpr ⟨hB, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨k, n, hx⟩
    have hxW : x ∈ W k n := hx
    have he : q =ᶠ[𝓝 x] H n ∘ RatdefsSpec.ratIterate f k :=
      Filter.mem_of_superset ((hW k n).mem_nhds hxW) (fun y hy => hq hy)
    have hl := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) _ _).mp (hlocal k n)).2 x hxW
    refine ⟨hl.1.congr he.symm, fun c e hc hd => ?_⟩
    rw [he.eq_of_nhds] at hd
    exact (hl.2 c e hc hd).congr (coord_eventually_eq c e hc he).symm
  · intro x hx he
    obtain ⟨k, n, hxW⟩ := hx
    let : LocallyConnectedSpace S := D12Complex.Ch15.sphere_locallyConnected
    let V := W k n ∩ connectedComponentIn B x
    have hV : IsOpen V := (hW k n).inter hB.connectedComponentIn
    have hxV : x ∈ V := ⟨hxW, mem_connectedComponentIn ⟨k, n, hxW⟩⟩
    obtain ⟨r, hr⟩ := rat_iterate f k
    apply open_infinite hV ⟨x, hxV⟩
    apply (rat_fibers_finite r (r.val x)).subset
    intro y hy
    change r.val y = r.val x
    rw [hr]
    apply hinj n hy.1 hxW
    rw [← hq hy.1, ← hq hxW]
    exact he hy.2
  · rintro x ⟨k, n, hx⟩
    change q x ∈ unitDisk
    rw [hq (k := k) (n := n) hx]
    exact hmap n hx
  · intro x hx
    exact (hq (k := 0) (n := 0) hx).trans (congrFun H₀ x)
  · ext x
    constructor
    · rintro ⟨k, n, hx⟩
      exact ⟨k + 1, n, by simpa only [RatdefsSpec.ratIterate, iterate_succ_apply] using hx⟩
    · rintro ⟨k, n, hx⟩
      change f.val x ∈ B
      cases k with
      | zero => exact ⟨0, n + 1, hf n hx⟩
      | succ k => exact ⟨k, n, by simpa only [RatdefsSpec.ratIterate, iterate_succ_apply] using hx⟩
  · rintro x ⟨k, n, hx⟩
    have hqx := hq (k := k) (n := n) hx
    change q (f.val x) = q x
    cases k with
    | zero =>
      exact (hq (k := 0) (n := n + 1) (hf n hx)).trans ((hstep n hx).trans hqx.symm)
    | succ k =>
      have hy : f.val x ∈ W k n := by simpa only [W, mem_preimage, RatdefsSpec.ratIterate, iterate_succ_apply] using hx
      rw [hq hy, hqx]
      rfl

private theorem ratIterate_nonconstant_on {d : ℕ} (f : Rat d) (k : ℕ)
    {B : Set S} (hB : IsOpen B) :
    ComponentwiseNonconstant B (RatdefsSpec.ratIterate f k) := by
  let : LocallyConnectedSpace S := D12Complex.Ch15.sphere_locallyConnected
  obtain ⟨r, hr⟩ := rat_iterate f k
  rw [← hr]
  intro x hx he
  exact open_infinite hB.connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩
    ((rat_fibers_finite r (r.val x)).subset he)

set_option maxHeartbeats 400000 in
theorem wandering_transport : wandering_transport_type := by
  classical
  intro d f U ht g h hgh
  let B := entrySet f U
  have hhi : InjOn h (U 0) := hgh.2.2.2.2.2.injOn
  obtain ⟨q, hq, hqn, hqm, hq₀, hfB, hqf⟩ :=
    entry_coordinate ht hgh.2.1 hgh.2.2.2.1 hhi
  have hB : IsOpen B := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) _ _).mp hq).1
  have hD : IsOpen unitDisk := hgh.1.1
  have hf : Holomorphic (M := .sphere) (N := .sphere) B f.val :=
    holo_mono (rat_coefficient_context f).1 hB (subset_univ _)
  have hfn : ComponentwiseNonconstant B f.val := by
    simpa only [RatdefsSpec.ratIterate, iterate_one] using ratIterate_nonconstant_on f 1 hB
  have hfm : MapsTo f.val B B := fun x hx => show x ∈ f.val ⁻¹' B from hfB.symm ▸ hx
  have hgm : MapsTo g unitDisk B := fun z hz => ⟨0, 0, hgh.2.2.1 hz⟩
  have hBg : EqOn (q ∘ g) id unitDisk :=
    fun z hz => (hq₀ (hgh.2.2.1 hz)).trans (hgh.2.2.2.2.1 hz)
  -- The source chart is injective, hence nonconstant on each component of the disk.
  have hgn : ComponentwiseNonconstant unitDisk g := by
    intro x hx hconst
    have hinj := hgh.2.2.2.2.1.injOn
    have hopen := hD.connectedComponentIn (x := x)
    have hsingle : connectedComponentIn unitDisk x ⊆ ({x} : Set ℂ) := by
      intro y hy
      exact mem_singleton_iff.mpr (hinj (connectedComponentIn_subset _ _ hy) hx (hconst hy))
    have he : connectedComponentIn unitDisk x = {x} :=
      Subset.antisymm hsingle (singleton_subset_iff.mpr (mem_connectedComponentIn hx))
    exact (not_isOpen_singleton x) (he ▸ hopen)
  have hFatou : B ⊆ fatouSet f := by
    rintro x ⟨k, n, hx⟩
    obtain ⟨y, _, he⟩ := ht.component n
    rw [he] at hx
    exact (iterate_mem_of_preimage (fatouSet_preimage f) k x).mp
      (connectedComponentIn_subset _ _ hx)

  let raw (ω : BoundedDiskCoefficients) : S → ℂ :=
    B.indicator (CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .plane) q ω)
  let μ := sphericalArea.restrict (univ : Set S)
  have hμ : μ = sphericalArea := Measure.restrict_univ
  have hraw (ω : BoundedDiskCoefficients) :
      raw ω =ᵐ[sphericalArea.restrict B] CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .plane) q ω := by
    filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
    exact indicator_of_mem hx _
  have hzero (ω : BoundedDiskCoefficients) :
      ∀ᵐ x ∂sphericalArea.restrict Bᶜ, raw ω x = 0 := by
    filter_upwards [ae_restrict_mem hB.measurableSet.compl] with x hx
    exact indicator_of_notMem hx _
  have hbound (ω : BoundedDiskCoefficients) : ∀ᵐ x ∂μ, ‖raw ω x‖ ≤ ‖ω‖ := by
    rw [hμ]
    apply ae_of_ae_restrict_of_ae_restrict_compl B
    · have hω : ∀ᵐ z ∂planeArea.restrict unitDisk, ‖ω z‖ ≤ ‖ω‖ :=
        ae_le_lpNorm_exponent_top (Lp.memLp ω)
      have hb := (coefficientPull_norm (M := .sphere) (N := .plane) (fun z => ω z)
        hq hqn hD hqm).2 ‖ω‖ hω
      filter_upwards [hb, hraw ω] with x hx he
      exact he ▸ hx
    · filter_upwards [hzero ω] with x hx
      simp [hx]
  have hmem (ω : BoundedDiskCoefficients) : MemLp (raw ω) ∞ μ := by
    have hm := coefficientPull_measurable (M := .sphere) (N := .plane) hq
    have hm' : AEMeasurable (CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .plane) q ω)
        (sphericalArea.restrict B) := by
      change AEMeasurable (fun x => ω (q x) * (star (CoefficientLawsSpec.coefficientDeriv (M := .sphere) (N := .plane) q x) / CoefficientLawsSpec.coefficientDeriv (M := .sphere) (N := .plane) q x))
        (sphericalArea.restrict B)
      exact (ω.val.measurable.comp_aemeasurable hm.1).mul (by
        simpa only [beltramiPullValue, CoefficientSpec.beltramiPullValue, one_mul] using hm.2)
    apply memLp_top_of_bound _ ‖ω‖ (hbound ω)
    rw [hμ]
    exact ((aemeasurable_indicator_iff hB.measurableSet).mpr hm').aestronglyMeasurable
  let T₀ (ω : BoundedDiskCoefficients) : BoundedSphereCoefficients := (hmem ω).toLp (raw ω)
  have hT (ω : BoundedDiskCoefficients) : (T₀ ω : S → ℂ) =ᵐ[sphericalArea] raw ω := by
    rw [← hμ]
    exact MemLp.coeFn_toLp (hmem ω)
  have hTon (ω : BoundedDiskCoefficients) :
      (T₀ ω : S → ℂ) =ᵐ[sphericalArea.restrict B] CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .plane) q ω :=
    (hT ω).restrict.trans (hraw ω)
  have hToff (ω : BoundedDiskCoefficients) : ∀ᵐ x ∂sphericalArea.restrict Bᶜ, T₀ ω x = 0 :=
    (hT ω).restrict.trans (hzero ω)
  let T : BoundedDiskCoefficients →ₗ[ℂ] BoundedSphereCoefficients :=
    { toFun := T₀
      map_add' := by
        intro u v
        apply Lp.ext
        simp only [Measure.restrict_univ]
        apply ae_of_ae_restrict_of_ae_restrict_compl B
        · have he := coefficientPull_ae (M := .sphere) (N := .plane) hq hqn hD hqm (Lp.coeFn_add u v)
          have hadd : (⇑(T₀ u + T₀ v)) =ᵐ[sphericalArea.restrict B] ⇑(T₀ u) + ⇑(T₀ v) :=
            ae_mono (hμ ▸ Measure.restrict_le_self) (Lp.coeFn_add _ _)
          filter_upwards [hTon (u + v), hTon u, hTon v, he, hadd] with x hx hu hv he ha
          rw [hx, he, ha]
          change CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .plane) q (fun z => u z + v z) x = T₀ u x + T₀ v x
          rw [hu, hv]
          simpa only [one_mul] using (coefficientPull_linear (M := .sphere) (N := .plane) q u v 1 1 x)
        · have hadd : (⇑(T₀ u + T₀ v)) =ᵐ[sphericalArea.restrict Bᶜ] ⇑(T₀ u) + ⇑(T₀ v) :=
            ae_mono (hμ ▸ Measure.restrict_le_self) (Lp.coeFn_add _ _)
          filter_upwards [hToff (u + v), hToff u, hToff v, hadd] with x hx hu hv ha
          rw [hx, ha]
          simp [hu, hv]
      map_smul' := by
        intro c u
        apply Lp.ext
        simp only [Measure.restrict_univ, RingHom.id_apply]
        apply ae_of_ae_restrict_of_ae_restrict_compl B
        · have he := coefficientPull_ae (M := .sphere) (N := .plane) hq hqn hD hqm (Lp.coeFn_smul c u)
          have hs : (⇑(c • T₀ u)) =ᵐ[sphericalArea.restrict B] c • ⇑(T₀ u) :=
            ae_mono (hμ ▸ Measure.restrict_le_self) (Lp.coeFn_smul _ _)
          filter_upwards [hTon (c • u), hTon u, he, hs] with x hx hu he hs
          rw [hx, he, hs]
          change beltramiPullValue (CoefficientLawsSpec.coefficientDeriv (M := .sphere) (N := .plane) q x) (c * u (q x)) = c * T₀ u x
          rw [hu]
          simp only [CoefficientLawsSpec.coefficientPull,
            beltramiPullValue, CoefficientSpec.beltramiPullValue, mul_assoc]
        · have hs : (⇑(c • T₀ u)) =ᵐ[sphericalArea.restrict Bᶜ] c • ⇑(T₀ u) :=
            ae_mono (hμ ▸ Measure.restrict_le_self) (Lp.coeFn_smul _ _)
          filter_upwards [hToff (c • u), hToff u, hs] with x hx hu hs
          rw [hx, hs]
          simp [hu] }
  refine ⟨T, fun ω => ?_⟩
  change CoefficientSpec.sphereCoefficientInvariant f.val (T₀ ω).val ∧
    (∀ᵐ x ∂sphericalArea.restrict Bᶜ, T₀ ω x = 0) ∧ _
  refine ⟨?_, hToff ω, ae_mono (Measure.restrict_mono (compl_subset_compl.mpr hFatou) le_rfl)
    (hToff ω), ?_, ?_⟩
  · change CoefficientSpec.sphereBeltramiPull f.val (T₀ ω) =ᵐ[μ] (T₀ ω : S → ℂ)
    rw [← coefficientPull_coordinates.2.2, hμ]
    apply ae_of_ae_restrict_of_ae_restrict_compl B
    · exact (coefficientPull_ae (M := .sphere) (N := .sphere) hf hfn hB hfm (hTon ω)).trans
        ((coefficientPull_comp (M := .sphere) (N := .sphere) (P := .plane) (fun z => ω z) hf hfn hq hfm).symm.trans
          ((by
            filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
            exact pull_eqOn (M := .sphere) (N := .plane) hB hqf (fun z => ω z) hx :
            CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .plane) (q ∘ f.val) ω =ᵐ[sphericalArea.restrict B] CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .plane) q ω).trans
            (hTon ω).symm))
    · have hfc : MapsTo f.val Bᶜ Bᶜ := by
        intro x hx hy
        change x ∉ B at hx
        change x ∈ f.val ⁻¹' B at hy
        rw [hfB] at hy
        exact hx hy
      have he := coefficientPull_ae (M := .sphere) (N := .sphere) (rat_coefficient_context f).1 (rat_coefficient_context f).2
        isOpen_univ (mapsTo_univ _ _) (ae_restrict_of_ae (hT ω))
      have he' : CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) f.val (T₀ ω) =ᵐ[sphericalArea]
          CoefficientLawsSpec.coefficientPull (M := .sphere) (N := .sphere) f.val (raw ω) := by
        simpa only [area, Measure.restrict_univ] using he
      filter_upwards [he'.restrict (s := Bᶜ), ae_restrict_mem hB.measurableSet.compl, hToff ω]
        with x he hx hz
      rw [he, hz]
      change beltramiPullValue _ (B.indicator _ (f.val x)) = 0
      rw [indicator_of_notMem (hfc hx)]
      exact zero_mul _
  · rw [← coefficientPull_coordinates.2.1]
    exact (coefficientPull_ae (M := .plane) (N := .sphere) hgh.1 hgn hB hgm (hTon ω)).trans
      ((coefficientPull_comp (M := .plane) (N := .sphere) (P := .plane) (fun z => ω z) hgh.1 hgn hq hgm).symm.trans
        (coefficientPull_local_id (M := .plane) hD hBg _))
  · change ‖(hmem ω).toLp (raw ω)‖ ≤ ‖ω‖
    rw [Lp.norm_toLp, eLpNorm_exponent_top (hmem ω).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (hbound ω))).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg _))

end YeChenII
