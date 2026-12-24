import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClWandertail
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FatouComponents
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnFill
import Batteries.Tactic.OpenPrivate

open Set Filter Function
open scoped Topology

namespace YeChenII

open ClWandertailSpec
open DiskSpec (S)
open RatdefsSpec (Rat)
open GermSpec (Holomorphic criticalPoints ComponentwiseNonconstant)
open LiftSpec (HolomorphicCover SurjectiveCover)

open private fatouComponent_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.FatouComponents
open private normalOn_fatouSet iterate_holomorphic iterate_continuous rat_openMap mem_fatouSet_iff
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private model_basis locallyPathConnected_of_basis from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift
open private critical_closed nonconstant_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
open private sphericalDiam_le sphericalDist_le_diam from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Fill

private theorem dist_eq_spherical (x y : S) :
    @dist S sphericalSpace.toDist x y = DiskSpec.sphericalDist x y :=
  sphericalSpace_dist x y

private theorem iterate_mem_fatou {d : ℕ} (f : Rat d) {x : S}
    (hx : x ∈ DynSpec.fatouSet f) (n : ℕ) : RatdefsSpec.ratIterate f n x ∈ DynSpec.fatouSet f := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    change f.val^[n + 1] x ∈ DynSpec.fatouSet f
    rw [iterate_succ_apply']
    change f.val^[n] x ∈ f.val ⁻¹' DynSpec.fatouSet f
    rw [fatouSet_preimage f]
    exact ih

private theorem orbitComponent_step {d : ℕ} (f : Rat d) {x : S}
    (hx : x ∈ DynSpec.fatouSet f) (n : ℕ) :
    ProperSpec.ProperOn (M := .sphere) (N := .sphere)
      (orbitComponent f x n) (orbitComponent f x (n + 1)) f.val ∧
    SurjOn f.val (orbitComponent f x n) (orbitComponent f x (n + 1)) := by
  have h := fatouComponent_proper f (iterate_mem_fatou f hx n)
  simpa only [orbitComponent, RatdefsSpec.ratIterate, iterate_succ_apply'] using h

private theorem orbitComponent_mapsTo {d : ℕ} (f : Rat d) {x : S}
    (hx : x ∈ DynSpec.fatouSet f) (m n : ℕ) :
    MapsTo (RatdefsSpec.ratIterate f n) (orbitComponent f x m) (orbitComponent f x (m + n)) := by
  induction n with
  | zero => simpa [RatdefsSpec.ratIterate] using (mapsTo_id (orbitComponent f x m))
  | succ n ih =>
    obtain ⟨h, _⟩ := (orbitComponent_step f hx (m + n)).1
    intro y hy
    change f.val^[n + 1] y ∈ orbitComponent f x ((m + n) + 1)
    rw [iterate_succ_apply']
    exact h (ih hy)

private theorem orbitComponent_connected {d : ℕ} (f : Rat d) {x : S}
    (hx : x ∈ DynSpec.fatouSet f) (n : ℕ) : IsConnected (orbitComponent f x n) :=
  isConnected_connectedComponentIn_iff.mpr (iterate_mem_fatou f hx n)

private theorem diameter_nonneg {E : Set S} (hE : E.Nonempty) : 0 ≤ DiskSpec.sphericalDiam E := by
  obtain ⟨x, hx⟩ := hE
  have h := sphericalDist_le_diam hx hx
  let := sphericalSpace
  rw [← dist_eq_spherical, dist_self] at h
  exact h

theorem wandering_diameter : wandering_diameter_type := by
  intro d f _ x hx hpair m E hE hEc hEU
  let U := orbitComponent f x m
  have hU : IsOpen U := fatouComponent_open f _
  have hUc := orbitComponent_connected f hx m
  have hnorm := NormalOn.mono (normalOn_fatouSet f) hU (connectedComponentIn_subset _ _)
  have hnE (n : ℕ) : (RatdefsSpec.ratIterate f n '' E).Nonempty := hEc.nonempty.image _
  apply tendsto_order.mpr
  refine ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (diameter_nonneg (hnE n)), ?_⟩
  intro ε hε
  by_contra h
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  let F : ℕ → S → S := fun n => RatdefsSpec.ratIterate f (σ n)
  obtain ⟨τ, g, hτ, _, hg⟩ := hnorm.2 F (fun n => ⟨σ n, rfl⟩)
  have hconv : CompactConvergenceSpec.HolomorphicConvergence (M := .sphere) (N := .sphere)
      atTop (fun _ => U) (F ∘ τ) U g :=
    ⟨hU, Eventually.of_forall fun n =>
      holomorphic_restrict (iterate_holomorphic f (σ (τ n))) hU (subset_univ U), hg⟩
  obtain ⟨a, ha⟩ := hUc.nonempty
  have hkey : ∃ w, EqOn g (fun _ => w) U := by
    by_contra hnc
    have hcomp : ComponentwiseNonconstant U g := by
      intro y hy he
      rw [hUc.isPreconnected.connectedComponentIn hy] at he
      exact hnc ⟨g y, he⟩
    -- A fixed value can occur in at most one of the disjoint image components.
    have hfree : ∀ᶠ n in atTop, ∀ y ∈ U, (F ∘ τ) n y ≠ g a := by
      classical
      by_cases hh : ∃ n : ℕ, g a ∈ orbitComponent f x (m + σ (τ n))
      · obtain ⟨k, hk⟩ := hh
        filter_upwards [eventually_ge_atTop (k + 1)] with n hn y hy he
        have hne : m + σ (τ k) ≠ m + σ (τ n) :=
          Nat.add_lt_add_left ((hσ.comp hτ) (show k < n by omega)) m |>.ne
        exact Set.disjoint_left.mp (hpair hne) hk
          (he ▸ orbitComponent_mapsTo f hx m (σ (τ n)) hy)
      · exact Eventually.of_forall fun n y hy he =>
          hh ⟨n, he ▸ orbitComponent_mapsTo f hx m (σ (τ n)) hy⟩
    exact (omittedValuePersistence (g a) hconv hcomp hfree a ha) rfl
  obtain ⟨w, hw⟩ := hkey
  obtain ⟨n, hn⟩ := (hg.2 E hE hEU (ε / 3) (by positivity)).exists
  apply hbad (τ n)
  apply lt_of_le_of_lt (sphericalDiam_le (hnE (σ (τ n))) ?_) (show ε / 3 + ε / 3 < ε by linarith)
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  have hy' := hn y hy
  have hz' := hn z hz
  rw [hw (hEU hy)] at hy'
  rw [hw (hEU hz)] at hz'
  let := sphericalSpace
  rw [← dist_eq_spherical] at hy' hz' ⊢
  exact (dist_triangle_right _ _ w).trans (add_le_add hy'.le hz'.le)


private theorem rat_componentwise {d : ℕ} (f : Rat d) :
    ComponentwiseNonconstant (univ : Set S) f.val := by
  apply Proper.sphere_componentwiseNonconstant
  by_contra! h
  exact rat_nonconstant f ⟨f.val sphereInfty, funext fun y => h y sphereInfty⟩

private theorem rat_critical_finite {d : ℕ} (f : Rat d) :
    (criticalPoints (M := .sphere) (N := .sphere) univ f.val).Finite := by
  let C := criticalPoints (M := .sphere) (N := .sphere) univ f.val
  have hdisc : IsDiscrete C := (Germs.discrete_critical (M := .sphere) (N := .sphere) (rat_holomorphic f) (rat_componentwise f)).1
  have hclosed := critical_closed (M := .sphere) (N := .sphere) (rat_holomorphic f) (rat_componentwise f)
  have hC : IsClosed C := by
    have h := (isClosed_univ : IsClosed (univ : Set S)).isClosedMap_subtype_val _ hclosed
    simpa [Subtype.image_preimage_coe, C] using h
  exact hC.isCompact.finite hdisc

private theorem wandering_regular {d : ℕ} (f : Rat d) {x : S}
    (hpair : Pairwise (Disjoint on orbitComponent f x)) :
    ∃ N : ℕ, ∀ n ≥ N,
      Disjoint (orbitComponent f x n) (criticalPoints (M := .sphere) (N := .sphere) univ f.val) := by
  classical
  let C := criticalPoints (M := .sphere) (N := .sphere) univ f.val
  let i (c : S) : ℕ :=
    if h : ∃ n, c ∈ orbitComponent f x n then h.choose else 0
  obtain ⟨b, hb⟩ := ((rat_critical_finite f).image i).bddAbove
  refine ⟨b + 1, fun n hn => Set.disjoint_left.mpr fun c hc hcrit => ?_⟩
  have hi : c ∈ orbitComponent f x (i c) := by
    have h : ∃ n, c ∈ orbitComponent f x n := ⟨n, hc⟩
    simpa only [i, dite_eq_left h] using h.choose_spec
  have heq : i c = n := by
    by_contra hne
    exact Set.disjoint_left.mp (hpair hne) hi hc
  have hib := hb (mem_image_of_mem i hcrit)
  omega

private theorem orbitComponent_cover {d : ℕ} (f : Rat d) {x : S}
    (hx : x ∈ DynSpec.fatouSet f) (n : ℕ)
    (hreg : Disjoint (orbitComponent f x n)
      (criticalPoints (M := .sphere) (N := .sphere) univ f.val)) :
    HolomorphicCover (E := .sphere) (B := .sphere)
        (orbitComponent f x n) (orbitComponent f x (n + 1)) f.val ∧
      (∀ y, {z ∈ orbitComponent f x n | f.val z = y}.Finite) := by
  let U := orbitComponent f x n
  let V := orbitComponent f x (n + 1)
  have hU : IsOpen U := fatouComponent_open f _
  have hV : IsOpen V := fatouComponent_open f _
  have hp := (orbitComponent_step f hx n).1
  have hf := holomorphic_restrict (M := .sphere) (N := .sphere) (rat_holomorphic f) hU (subset_univ U)
  have hnc := nonconstant_restrict (M := .sphere) (N := .sphere) (rat_holomorphic f) (rat_componentwise f) hU (subset_univ U)
  have hcov := Proper.regular_cover hf hnc (orbitComponent_connected f hx n).nonempty hV
    (orbitComponent_connected f hx (n + 1)) hp
  have hr : ProperSpec.CriticalValues (M := .sphere) (N := .sphere) U f.val = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨z, ⟨hz, hdeg⟩, rfl⟩
    exact Set.disjoint_left.mp hreg hz ⟨mem_univ z, hdeg⟩
  have hm : U ∩ f.val ⁻¹' V = U :=
    inter_eq_left.mpr hp.choose
  exact ⟨by simpa [hr, hm] using hcov, Proper.finite_fibers hf hnc hp⟩

private theorem fatou_of_shrinking_images {d : ℕ} (f : Rat d) {K : Set S}
    (hK : K.Nonempty)
    (hdiam : Tendsto (fun n => DiskSpec.sphericalDiam (RatdefsSpec.ratIterate f n '' K)) atTop (𝓝 0)) :
    interior K ⊆ DynSpec.fatouSet f := by
  let := sphericalSpace
  suffices hnorm : NormalOn (interior K) (DynSpec.iterateFamily f) by
    exact fun x hx => mem_fatouSet_iff.mpr ⟨interior K, hx, hnorm⟩
  refine ⟨isOpen_interior, ?_⟩
  intro F hF
  choose a ha using hF
  -- Normality tests all sequences of iterates, including repeated exponents.
  by_cases h : ∃ k : ℕ, ∃ᶠ n in atTop, a n = k
  · obtain ⟨k, hk⟩ := h
    obtain ⟨σ, hσ, hconst⟩ := extraction_of_frequently_atTop hk
    refine ⟨σ, RatdefsSpec.ratIterate f k, hσ, (iterate_continuous f k).continuousOn,
      fun L _ hL => Eventually.of_forall fun _ => hL, ?_⟩
    intro L _ _ ε hε
    exact Eventually.of_forall fun n y _ => by
      simp only [comp_apply, ← ha (σ n), hconst n, ← dist_eq_spherical, dist_self, hε]
  · have haTop : Tendsto a atTop atTop := by
      apply tendsto_atTop.mpr
      intro k
      have hne : ∀ j ∈ Iio k, ∀ᶠ n in atTop, a n ≠ j :=
        fun j _ => not_frequently.mp fun hj => h ⟨j, hj⟩
      filter_upwards [(finite_Iio k).eventually_all.mpr hne] with n hn
      exact le_of_not_gt fun hh => hn (a n) hh rfl
    obtain ⟨p, hp⟩ := hK
    obtain ⟨w, σ, hσ, hw⟩ :=
      CompactSpace.tendsto_subseq (fun n => RatdefsSpec.ratIterate f (a n) p)
    refine ⟨σ, fun _ => w, hσ, continuousOn_const,
      fun L _ hL => Eventually.of_forall fun _ => hL, ?_⟩
    intro L _ hL ε hε
    have hsmall := (tendsto_order.mp (hdiam.comp (haTop.comp hσ.tendsto_atTop))).2
      (ε / 2) (by positivity)
    filter_upwards [hsmall, Metric.tendsto_nhds.mp hw (ε / 2) (by positivity)] with n hn hs y hy
    have hd := sphericalDist_le_diam
      (mem_image_of_mem (RatdefsSpec.ratIterate f (a (σ n))) (interior_subset (hL hy)))
      (mem_image_of_mem (RatdefsSpec.ratIterate f (a (σ n))) hp)
    rw [← dist_eq_spherical] at hd ⊢
    rw [comp_apply, ← ha (σ n)]
    simp only [comp_apply] at hn hs
    exact (dist_triangle _ (RatdefsSpec.ratIterate f (a (σ n)) p) _).trans_lt (by linarith)

private theorem filled_iterate_in_component {d : ℕ} (f : Rat d) (hd : 2 ≤ d) {x : S}
    (hx : x ∈ DynSpec.fatouSet f) (hpair : Pairwise (Disjoint on orbitComponent f x))
    {m : ℕ} {E : Set S} (hE : IsCompact E) (hEc : IsConnected E)
    (hEU : E ⊆ orbitComponent f x m) :
    ∃ k : ℕ, DiskSpec.sphericalDiam (RatdefsSpec.ratIterate f k '' E) < Real.pi / 10 ∧
      FillSpec.fill (RatdefsSpec.ratIterate f k '' E) ⊆ orbitComponent f x (m + k) := by
  obtain ⟨ν, hν, hνmax, _, hfill⟩ := en_fill hd f
  have hdecay := wandering_diameter f hd hx hpair m E hE hEc hEU
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_order.mp hdecay).2 ν hν)
  let A := RatdefsSpec.ratIterate f k '' E
  have hAc : IsCompact A := hE.image (iterate_continuous f k)
  have hAconn : IsConnected A := hEc.image _ (iterate_continuous f k).continuousOn
  have hApi : DiskSpec.sphericalDiam A < Real.pi / 10 := (hk k le_rfl).trans_le hνmax
  refine ⟨k, hApi, ?_⟩
  have hassoc (j : ℕ) : RatdefsSpec.ratIterate f j '' A = RatdefsSpec.ratIterate f (k + j) '' E := by
    simp only [A, image_image, Nat.add_comm k j, RatdefsSpec.ratIterate, iterate_add_apply]
  have hsm (j : ℕ) : DiskSpec.sphericalDiam (RatdefsSpec.ratIterate f j '' A) < ν := by
    rw [hassoc]
    exact hk _ (by omega)
  obtain ⟨hAsub, hfc, hfconn, hbd, _⟩ := fill_properties A hAc hAconn hApi
  -- The filling threshold holds for the entire remaining sequence.
  have hfi (j : ℕ) : RatdefsSpec.ratIterate f j '' FillSpec.fill A ⊆ FillSpec.fill (RatdefsSpec.ratIterate f j '' A) :=
    hfill A j hAc hAconn (fun i _ => hsm i) j le_rfl
  have hbound (j : ℕ) :
      DiskSpec.sphericalDiam (RatdefsSpec.ratIterate f j '' FillSpec.fill A) ≤
        2 * DiskSpec.sphericalDiam (RatdefsSpec.ratIterate f (k + j) '' E) := by
    have hprop := fill_properties (RatdefsSpec.ratIterate f j '' A)
      (hAc.image (iterate_continuous f j))
      (hAconn.image _ (iterate_continuous f j).continuousOn) ((hsm j).trans_le hνmax)
    rw [← hassoc]
    exact (sphericalDiam_le ((hAconn.nonempty.mono hAsub).image _) fun _ hp _ hq =>
      sphericalDist_le_diam (hfi j hp) (hfi j hq)).trans hprop.2.2.2.2
  have hdia : Tendsto (fun j => DiskSpec.sphericalDiam (RatdefsSpec.ratIterate f j '' FillSpec.fill A)) atTop (𝓝 0) := by
    have hadd : Tendsto (fun j : ℕ => k + j) atTop atTop := by
      simpa only [Nat.add_comm k] using tendsto_add_atTop_nat k
    have hh : Tendsto (fun j => (2 : ℝ) * DiskSpec.sphericalDiam (RatdefsSpec.ratIterate f (k + j) '' E)) atTop (𝓝 0) := by
      simpa only [mul_zero, comp_apply] using tendsto_const_nhds.mul
        (hdecay.comp hadd)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun j => diameter_nonneg ((hAconn.nonempty.mono hAsub).image _)) hbound
  have hAU : A ⊆ orbitComponent f x (m + k) := by
    rintro _ ⟨p, hp, rfl⟩
    exact orbitComponent_mapsTo f hx m k (hEU hp)
  have hAF := hAU.trans (connectedComponentIn_subset _ _)
  have hfillF : FillSpec.fill A ⊆ DynSpec.fatouSet f := by
    intro y hy
    by_cases hiy : y ∈ interior (FillSpec.fill A)
    · exact fatou_of_shrinking_images f (hAconn.nonempty.mono hAsub) hdia hiy
    · exact hAF (hbd ⟨subset_closure hy, hiy⟩)
  obtain ⟨z, hz⟩ := hAconn.nonempty
  have hpart := hfconn.isPreconnected.subset_connectedComponentIn (hAsub hz) hfillF
  rwa [← connectedComponentIn_eq (hAU hz)] at hpart


private theorem compact_connected_neighborhood {K U : Set S}
    (hK : IsCompact K) (hconn : IsConnected K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ E : Set S, IsCompact E ∧ IsConnected E ∧ K ⊆ interior E ∧ E ⊆ U := by
  let : LocallyConnectedSpace S := D12Complex.Ch15.sphere_locallyConnected
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨a, ha⟩ := hconn.nonempty
  let E := connectedComponentIn L a
  have haL : a ∈ L := interior_subset (hKL ha)
  have hcomp : IsCompact E := by
    let : CompactSpace L := isCompact_iff_compactSpace.mp hL
    rw [show E = connectedComponentIn L a from rfl, connectedComponentIn_eq_image haL]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hinside : K ⊆ connectedComponentIn (interior L) a :=
    hconn.isPreconnected.subset_connectedComponentIn ha hKL
  exact ⟨E, hcomp, isConnected_connectedComponentIn_iff.mpr haL,
    hinside.trans (interior_maximal (connectedComponentIn_mono a interior_subset)
      (isOpen_interior.connectedComponentIn)), (connectedComponentIn_subset _ _).trans hLU⟩

private theorem loop_null_of_range {U D : Set S} (hDU : D ⊆ U) (hD : IsSimplyConnected D)
    {a : U} (γ : Path a a) (hγ : ∀ t, (γ t : S) ∈ D) :
    γ.Homotopic (Path.refl a) := by
  let b : D := ⟨a.val, by simpa using hγ 0⟩
  let δ : Path b b :=
    { toFun := fun t => ⟨(γ t).val, hγ t⟩
      continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun z : U => z.val) γ.source)
      target' := Subtype.ext (congrArg (fun z : U => z.val) γ.target) }
  let i : C(D, U) := ⟨fun z => ⟨z.val, hDU z.property⟩, continuous_subtype_val.subtype_mk _⟩
  have h := (simply_connected_iff_loops_nullhomotopic.mp hD).2 b δ
  have he : δ.map i.continuous = γ := by ext t; rfl
  have hr : (Path.refl b).map i.continuous = Path.refl a := by ext t; rfl
  simpa only [he, hr] using h.map i

private theorem wandering_simplyConnected {d : ℕ} (f : Rat d) (hd : 2 ≤ d) {x : S}
    (hx : x ∈ DynSpec.fatouSet f) (hpair : Pairwise (Disjoint on orbitComponent f x))
    {m : ℕ} (hcover : ∀ n,
      HolomorphicCover (E := .sphere) (B := .sphere)
        (orbitComponent f x (m + n)) (orbitComponent f x (m + (n + 1))) f.val) :
    IsSimplyConnected (orbitComponent f x m) := by
  let U (n : ℕ) := orbitComponent f x (m + n)
  let : LocallyPathConnectedSpace S :=
    locallyPathConnected_of_basis (model_basis (M := .sphere))
  have ho (n : ℕ) : IsOpen (U n) := fatouComponent_open f _
  change SimplyConnectedSpace (U 0)
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp
    ((ho 0).isConnected_iff_isPathConnected.mp (orbitComponent_connected f hx (m + 0))), ?_⟩
  intro a γ
  have hc : Continuous (fun t => (γ t : S)) := continuous_subtype_val.comp γ.continuous
  obtain ⟨E, hE, hEc, hKE, hEU⟩ := compact_connected_neighborhood
    (isCompact_range hc) (isConnected_range hc) (ho 0) (fun _ ⟨t, ht⟩ => ht ▸ (γ t).property)
  obtain ⟨k, hsmall, hfill⟩ := filled_iterate_in_component f hd hx hpair hE hEc hEU
  let p (n : ℕ) : U n → U (n + 1) := fun z =>
    ⟨f.val z, (hcover n).2.2.1.choose z.property⟩
  have hp (n : ℕ) : SurjectiveCover (p n) := (hcover n).2.2.1.choose_spec
  let a' : (n : ℕ) → U n := Nat.rec a fun n z => p n z
  let γ' : (n : ℕ) → Path (a' n) (a' n) :=
    Nat.rec (motive := fun n => Path (a' n) (a' n)) γ
      (fun n δ => δ.map (hp n).2.continuous)
  have hγ' (n : ℕ) (t : unitInterval) : ((γ' n).toContinuousMap.toFun t).val = RatdefsSpec.ratIterate f n (γ t) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change f.val ((γ' n).toContinuousMap.toFun t).val = f.val^[n + 1] (γ t : S)
      rw [iterate_succ_apply', ih]
      rfl
  by_contra hn
  -- Lifting a null homotopy along a covering would contract the original loop.
  have hnon (n : ℕ) : ¬ (γ' n).Homotopic (Path.refl (a' n)) := by
    induction n with
    | zero => exact hn
    | succ n ih => exact Lift.nonnull_projected_loop (hp n) (γ' n) ih
  let A := RatdefsSpec.ratIterate f k '' E
  have hAc : IsCompact A := hE.image (iterate_continuous f k)
  have hAconn : IsConnected A := hEc.image _ (iterate_continuous f k).continuousOn
  have hAsub := (fill_properties A hAc hAconn hsmall).1
  have himage : RatdefsSpec.ratIterate f k '' interior E ⊆ interior (FillSpec.fill A) := by
    have hopen (j : ℕ) : IsOpenMap (RatdefsSpec.ratIterate f j) := by
      induction j with
      | zero => exact IsOpenMap.id
      | succ j ih =>
        rw [RatdefsSpec.ratIterate, iterate_succ']
        exact (rat_openMap f).comp ih
    have hop := hopen k
    exact interior_maximal ((image_mono interior_subset).trans hAsub) (hop _ isOpen_interior)
  let W := interior (FillSpec.fill A)
  have hγW (t : unitInterval) : ((γ' k).toContinuousMap.toFun t).val ∈ W := by
    rw [hγ']
    exact himage (mem_image_of_mem _ (hKE (mem_range_self t)))
  let b : S := ((γ' k).toContinuousMap.toFun 0).val
  let D := connectedComponentIn W b
  have hD : IsSimplyConnected D := fill_interior_components A hAc hAconn hsmall b (hγW 0)
  have hc' : Continuous (fun t => ((γ' k).toContinuousMap.toFun t).val) := continuous_subtype_val.comp (γ' k).continuous
  have hγD (t : unitInterval) : ((γ' k).toContinuousMap.toFun t).val ∈ D :=
    (isConnected_range hc').isPreconnected.subset_connectedComponentIn
      (mem_range_self 0) (range_subset_iff.mpr hγW) (mem_range_self t)
  exact hnon k (loop_null_of_range
    ((connectedComponentIn_subset W b).trans (interior_subset.trans hfill)) hD (γ' k) hγD)

private theorem biholomorphic_of_cover {U V : Set S} {p : S → S}
    (hp : HolomorphicCover (E := .sphere) (B := .sphere) U V p)
    (hU : IsConnected U) (hV : IsSimplyConnected V) :
    ∃ g : S → S, Holomorphic (M := .sphere) (N := .sphere) V g ∧
      MapsTo p U V ∧ MapsTo g V U ∧ LeftInvOn g p U ∧ RightInvOn g p V := by
  let := isConnected_iff_connectedSpace.mp hU
  obtain ⟨a, ha⟩ := hU.nonempty
  have hm := hp.2.2.1.choose
  obtain ⟨W, g, hWo, hWU, hga, hg, hgW, _, hl, hr⟩ :=
    Lift.holomorphic_sheet hp hp.2.1 hV Subset.rfl (hm ha) ha rfl
  have hc₁ := (Germs.holomorphic_iff (M := .sphere) (N := .sphere) U p).mp hp.1
  have hc₂ := (Germs.holomorphic_iff (M := .sphere) (N := .sphere) V g).mp hg
  have hcp : ContinuousOn p U := fun z hz => (hc₁.2 z hz).1.continuousWithinAt
  have hcg : ContinuousOn g V := fun z hz => (hc₂.2 z hz).1.continuousWithinAt
  have hc : Continuous (fun z : U => g (p z.val)) := (hcg.comp hcp hm).domRestrict
  -- A sheet over all of V is also closed in U, by its inverse equation.
  have hW : (Subtype.val ⁻¹' W : Set U) = {z | g (p z.val) = z.val} := by
    ext z
    refine ⟨fun hz => hl hz, fun hz => ?_⟩
    change g (p z.val) = z.val at hz
    change z.val ∈ W
    rw [← hz]
    exact hgW (hm z.property)
  have hcl : IsClopen (Subtype.val ⁻¹' W : Set U) :=
    ⟨hW ▸ isClosed_eq hc continuous_subtype_val, hWo.preimage continuous_subtype_val⟩
  have haW : a ∈ W := hga ▸ hgW (hm ha)
  have hfull := hcl.eq_univ ⟨⟨a, ha⟩, haW⟩
  refine ⟨g, hg, hm, hgW.mono Subset.rfl hWU, ?_, hr⟩
  intro z hz
  apply hl
  have hu : (⟨z, hz⟩ : U) ∈ (univ : Set U) := mem_univ _
  rwa [← hfull] at hu

theorem wandering_tail : wandering_tail_type := by
  intro d f hd x hx hpair
  obtain ⟨N, hN⟩ := wandering_regular f hpair
  have hc (n : ℕ) (hn : N ≤ n) := orbitComponent_cover f hx n (hN n hn)
  have hs (n : ℕ) (hn : N ≤ n) : IsSimplyConnected (orbitComponent f x n) :=
    wandering_simplyConnected f hd hx hpair (fun k => (hc (n + k) (by omega)).1)
  exact ⟨N, fun n hn => ⟨hN n hn, (hc n hn).1, fun y _ => (hc n hn).2 y, hs n hn,
    biholomorphic_of_cover (hc n hn).1 (orbitComponent_connected f hx n)
      (hs (n + 1) (by omega))⟩⟩

end YeChenII
