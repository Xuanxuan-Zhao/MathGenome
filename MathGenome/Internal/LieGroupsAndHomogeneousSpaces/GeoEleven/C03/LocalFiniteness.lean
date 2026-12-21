import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.LocalFiniteness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SliceSphere
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Algebra.Group.Action.TransferInstance

open Function Set Topology
open scoped ContDiff Manifold Pointwise

namespace GeoEleven.LocalFiniteness

open Specs.GeoEleven Specs.GeoEleven.LocalFiniteness Specs.GeoEleven.SliceSphere
open OrbitTypes SmoothActions

private theorem component_eq_of_mem {Q A : Type*} [TopologicalSpace Q]
    (t : Q → A) {p q : Q} (h : q ∈ connectedComponentIn (t ⁻¹' {t p}) p) :
    connectedComponentIn (t ⁻¹' {t p}) p = connectedComponentIn (t ⁻¹' {t q}) q := by
  have ht := connectedComponentIn_subset (t ⁻¹' {t p}) p h
  change t q = t p at ht
  rw [ht]
  exact connectedComponentIn_eq h

/-- A neighborhood covered by finitely many preconnected sets of constant type
meets finitely many connected components of type loci. -/
private theorem finite_components_meeting {Q A : Type*} [TopologicalSpace Q]
    (t : Q → A) {U : Set Q} {ι : Type*} [Finite ι] (D : ι → Set Q)
    (hc : ∀ i, IsPreconnected (D i)) (ht : ∀ i p q, p ∈ D i → q ∈ D i → t p = t q)
    (hU : U ⊆ ⋃ i, D i) :
    {S : range (fun q => connectedComponentIn (t ⁻¹' {t q}) q) |
      ((S : Set Q) ∩ U).Nonempty}.Finite := by
  classical
  let C (q : Q) : range (fun p => connectedComponentIn (t ⁻¹' {t p}) p) :=
    ⟨_, mem_range_self q⟩
  let choosePoint (i : {i // (D i).Nonempty}) := i.property.choose
  refine (finite_range (fun i => C (choosePoint i))).subset ?_
  rintro ⟨S, q, rfl⟩ ⟨p, hp, hpU⟩
  obtain ⟨i, hpi⟩ := mem_iUnion.mp (hU hpU)
  let j : {i // (D i).Nonempty} := ⟨i, p, hpi⟩
  refine ⟨j, Subtype.ext ?_⟩
  change connectedComponentIn (t ⁻¹' {t (choosePoint j)}) (choosePoint j) = _
  have hj : choosePoint j ∈ D i := j.property.choose_spec
  have hmem := (hc i).subset_connectedComponentIn hj
    (fun z hz => ht i z (choosePoint j) hz hj) hpi
  exact (component_eq_of_mem t hmem).trans (component_eq_of_mem t hp).symm

private theorem stratum_mem {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
    (q : LeftOrbitSpaceValue G M) : q ∈ quotientOrbitStratumValue q :=
  mem_connectedComponentIn rfl

private theorem stratum_sameType {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
    {S : Set (LeftOrbitSpaceValue G M)} (hS : S ∈ quotientOrbitStrataValue G M)
    {q q' : LeftOrbitSpaceValue G M} (hq : q ∈ S) (hq' : q' ∈ S) :
    quotientOrbitTypeValue q = quotientOrbitTypeValue q' := by
  obtain ⟨p, rfl⟩ := hS
  have h₁ : q ∈ orbitTypeLocusValue (quotientOrbitTypeValue p) := connectedComponentIn_subset _ p hq
  have h₂ : q' ∈ orbitTypeLocusValue (quotientOrbitTypeValue p) := connectedComponentIn_subset _ p hq'
  exact (show quotientOrbitTypeValue q = _ from h₁).trans (Eq.symm h₂)

private theorem map_conjugate {H G : Type*} [Group H] [Group G] (f : H →* G)
    {J K : Subgroup H} (h : orbitTypeOfSubgroupValue J = orbitTypeOfSubgroupValue K) :
    orbitTypeOfSubgroupValue (J.map f) = orbitTypeOfSubgroupValue (K.map f) := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  change MulAut.conj g • J = K at hg
  apply Quotient.sound
  refine ⟨f g, ?_⟩
  rw [← hg]
  change (J.map f).map (MulAut.conj (f g)).toMonoidHom =
    (J.map (MulAut.conj g).toMonoidHom).map f
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

private theorem quotient_strata_compact {G M : Type*} [Group G] [MulAction G M]
    [TopologicalSpace M] [CompactSpace (LeftOrbitSpaceValue G M)]
    (h : LocallyFinite (fun S : quotientOrbitStrataValue G M =>
      (S : Set (LeftOrbitSpaceValue G M)))) :
    Finite (quotientOrbitStrataValue G M) := by
  apply Set.finite_univ_iff.mp
  apply h.finite_of_compact
  rintro ⟨S, q, rfl⟩
  exact ⟨q, stratum_mem q⟩

universe e g

/-- The induction quantifies over the acting group as well as the acted-on
manifold. The sphere can be placed in finite-dimensional Euclidean coordinates
in the lowest universe before applying the induction hypothesis. -/
private def SmallLocalFiniteness (d : ℕ) : Prop :=
  ∀ {E : Type e} {G : Type g} {F M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M],
    Module.finrank ℝ F = d →
    SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F) →
    ProperLeftActionValue G M →
    LocallyFinite (fun S : quotientOrbitStrataValue G M => (S : Set (LeftOrbitSpaceValue G M)))


private theorem spherePieces {A : Type e} {H : Type g} {W : Type*}
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [CompactSpace H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [ChartedSpace A H] [LieGroup 𝓘(ℝ, A) ∞ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {n : ℕ} [Fact (Module.finrank ℝ W = n + 1)] [IsManifold (𝓡 n) ∞ (UnitSphere W)]
    [MulAction H (UnitSphere W)] (hs : SmoothLeftActionValue (E := A) (G := H)
      (M := UnitSphere W) (𝓡 n)) (ih : SmallLocalFiniteness.{e,g} n) :
    ∃ (ι : Type) (_ : Finite ι) (D : ι → Set (LeftOrbitSpaceValue H (UnitSphere W))),
      (∀ i, IsPreconnected (D i)) ∧
      (∀ i p q, p ∈ D i → q ∈ D i → quotientOrbitTypeValue p = quotientOrbitTypeValue q) ∧
      (∀ q, ∃ i, q ∈ D i) := by
  let V := EuclideanSpace ℝ (Fin (n + 1))
  letI : Fact (Module.finrank ℝ V = n + 1) := ⟨by simp [V]⟩
  let l : W ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr (Fact.out :
      Module.finrank ℝ W = n + 1))).repr
  let S := UnitSphere V
  let b : S ≃ UnitSphere W :=
    { toFun := fun v => ⟨l.symm v.val, by
        change l.symm v.val ∈ Metric.sphere (0 : W) 1
        simpa [Metric.mem_sphere, dist_zero_right] using v.property⟩
      invFun := fun w => ⟨l w.val, by
        change l w.val ∈ Metric.sphere (0 : V) 1
        rw [Metric.mem_sphere, dist_zero_right, l.norm_map]
        exact norm_eq_of_mem_sphere w⟩
      left_inv := fun v => Subtype.ext (l.apply_symm_apply v.val)
      right_inv := fun v => Subtype.ext (l.symm_apply_apply v.val) }
  letI : IsManifold (𝓡 n) ∞ S := IsManifold.of_le (by simp : (∞ : ℕ∞ω) ≤ ω)
  have hb : ContMDiff (𝓡 n) (𝓡 n) ∞ b := by
    apply ContMDiff.codRestrict_sphere
    exact l.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere
  have hbs : ContMDiff (𝓡 n) (𝓡 n) ∞ b.symm := by
    apply ContMDiff.codRestrict_sphere
    exact l.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere
  letI : MulAction H S := b.mulAction H
  have hsmul (h : H) (v : S) : b (h • v) = h • b v :=
    b.apply_symm_apply _
  have hsm : ContMDiff (𝓘(ℝ, A).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : H × S => p.1 • p.2) :=
    hbs.comp (hs.contMDiff_smul.comp (contMDiff_fst.prodMk (hb.comp contMDiff_snd)))
  have hproper : ProperLeftActionValue H S :=
    ⟨(hsm.continuous.prodMk continuous_snd).isProperMap⟩
  have hloc := ih (F := EuclideanSpace ℝ (Fin n)) (M := S) (by simp) ⟨hsm⟩ hproper
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI : Finite (quotientOrbitStrataValue H S) := quotient_strata_compact hloc
  have horbit (x y : S) (h : MulAction.orbitRel H S x y) :
      leftOrbitProjectionValue (G := H) (b x) = leftOrbitProjectionValue (G := H) (b y) := by
    obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact Quotient.sound (MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨k, (hsmul k y).symm.trans (congrArg b hk)⟩))
  let f : LeftOrbitSpaceValue H S → LeftOrbitSpaceValue H (UnitSphere W) :=
    Quotient.lift (fun v => leftOrbitProjectionValue (G := H) (b v)) horbit
  have hf : Continuous f := (continuous_quotient_mk'.comp hb.continuous).quotient_lift horbit
  have htype (q : LeftOrbitSpaceValue H S) : quotientOrbitTypeValue (f q) = quotientOrbitTypeValue q := by
    induction q using Quotient.inductionOn with
    | _ v =>
      change orbitTypeOfSubgroupValue (leftStabilizerValue (G := H) (b v)) =
        orbitTypeOfSubgroupValue (leftStabilizerValue (G := H) v)
      congr 1
      ext k
      simp only [MulAction.mem_stabilizer_iff]
      rw [← hsmul]
      exact b.injective.eq_iff
  refine ⟨quotientOrbitStrataValue H S, inferInstance, fun T => f '' (T : Set _), ?_, ?_, ?_⟩
  · rintro ⟨T, v, rfl⟩
    exact isPreconnected_connectedComponentIn.image _ hf.continuousOn
  · rintro T _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    simpa only [htype] using stratum_sameType T.property hv hw
  · intro q
    induction q using Quotient.inductionOn with
    | _ w =>
      let v := leftOrbitProjectionValue (G := H) (b.symm w)
      refine ⟨⟨quotientOrbitStratumValue v, mem_range_self v⟩, v, stratum_mem v, ?_⟩
      exact congrArg (leftOrbitProjectionValue (G := H)) (b.apply_symm_apply w)


private theorem slicePieces {G H P W : Type*} [Group G] [Group H]
    {M : Type*} [TopologicalSpace M] [MulAction G M]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℝ} (hr : 0 < r) (τ : H →* (W ≃ₗ[ℝ] W)) (hi : ∀ h w, ‖τ h w‖ = ‖w‖)
    (f : H →* G) :
    letI := restrictedAction τ (Metric.ball (0 : W) r) (by
      intro h w; simp [Metric.mem_ball, dist_zero_right, hi])
    letI := restrictedAction τ (Metric.sphere (0 : W) 1) (by intro h w; simp [hi])
    ∀ (a : OpenBall P r × LeftOrbitSpaceValue H (OpenBall W r) → LeftOrbitSpaceValue G M),
    Continuous a →
    (∀ u (w : OpenBall W r),
      quotientOrbitTypeValue (a (u, leftOrbitProjectionValue (G := H) w)) =
        orbitTypeOfSubgroupValue ((leftStabilizerValue (G := H) w).map f)) →
    (Subsingleton W ∨
      (radialQuotients τ hi r hr ∧
        (∀ (t : PositiveRadius r) (u : UnitSphere W),
          leftStabilizerValue (G := H)
            (radialBallPoint ⟨t.val, t.property.1.le, t.property.2⟩ u) =
          leftStabilizerValue (G := H) u) ∧
        ∃ (ι : Type) (_ : Finite ι) (D : ι → Set (LeftOrbitSpaceValue H (UnitSphere W))),
          (∀ i, IsPreconnected (D i)) ∧
          (∀ i p q, p ∈ D i → q ∈ D i → quotientOrbitTypeValue p = quotientOrbitTypeValue q) ∧
          (∀ q, ∃ i, q ∈ D i))) →
    {S : quotientOrbitStrataValue G M | ((S : Set (LeftOrbitSpaceValue G M)) ∩ range a).Nonempty}.Finite := by
  classical
  intro a ha ht h
  letI := restrictedAction τ (Metric.ball (0 : W) r) (by
    intro h w; simp [Metric.mem_ball, dist_zero_right, hi])
  letI := restrictedAction τ (Metric.sphere (0 : W) 1) (by intro h w; simp [hi])
  let w₀ : OpenBall W r := ⟨0, by simpa using hr⟩
  let q₀ := leftOrbitProjectionValue (G := H) w₀
  let Z := range (fun u => a (u, q₀))
  have hP : IsPreconnected (univ : Set (OpenBall P r)) :=
    letI := isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : P) r).isPreconnected
    isPreconnected_univ
  have hZ : IsPreconnected Z := by
    rw [show Z = (fun u => a (u, q₀)) '' univ from image_univ.symm]
    exact hP.image _ (ha.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hztype p q (hp : p ∈ Z) (hq : q ∈ Z) : quotientOrbitTypeValue p = quotientOrbitTypeValue q := by
    obtain ⟨u, rfl⟩ := hp
    obtain ⟨v, rfl⟩ := hq
    exact (ht u w₀).trans (ht v w₀).symm
  rcases h with hzero | ⟨hrad, hstab, ι, hι, D, hD, hDt, hcover⟩
  · letI := hzero
    apply finite_components_meeting quotientOrbitTypeValue (fun _ : Unit => Z)
      (fun _ => hZ) (fun _ => hztype)
    rintro _ ⟨⟨u, w⟩, rfl⟩
    induction w using Quotient.inductionOn with
    | _ w =>
      have hw : w = w₀ := Subtype.ext (Subsingleton.elim w.val w₀.val)
      subst w
      exact mem_iUnion.mpr ⟨(), u, rfl⟩
  · obtain ⟨_, c, _, hc, j, hj, hjr, hjc⟩ := hrad
    let b (p : OpenBall P r × (PositiveRadius r × LeftOrbitSpaceValue H (UnitSphere W))) :=
      a (p.1, j p.2)
    have hb : Continuous b := ha.comp (continuous_fst.prodMk (hj.continuous.comp continuous_snd))
    have hR : IsPreconnected (univ : Set (PositiveRadius r)) :=
      letI : PreconnectedSpace (PositiveRadius r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
      isPreconnected_univ
    have hbt (u : OpenBall P r) (t : PositiveRadius r) (v : UnitSphere W) :
        quotientOrbitTypeValue (b (u, t, leftOrbitProjectionValue (G := H) v)) =
          orbitTypeOfSubgroupValue ((leftStabilizerValue (G := H) v).map f) := by
      change quotientOrbitTypeValue (a (u, j (t, leftOrbitProjectionValue (G := H) v))) = _
      rw [hjc, hc, ht, hstab]
    let C : Option ι → Set (LeftOrbitSpaceValue G M) :=
      fun i => i.elim Z (fun k => b '' (univ ×ˢ (univ ×ˢ D k)))
    apply finite_components_meeting quotientOrbitTypeValue C
    · intro i
      cases i with
      | none => exact hZ
      | some k => exact (hP.prod (hR.prod (hD k))).image _ hb.continuousOn
    · intro i
      cases i with
      | none => exact hztype
      | some k =>
        rintro _ _ ⟨⟨u, t, v⟩, hv, rfl⟩ ⟨⟨u', t', v'⟩, hv', rfl⟩
        induction v using Quotient.inductionOn with
        | _ v =>
          induction v' using Quotient.inductionOn with
          | _ v' =>
            exact (hbt u t v).trans
              ((map_conjugate f (hDt k _ _ hv.2.2 hv'.2.2)).trans (hbt u' t' v').symm)
    · rintro _ ⟨⟨u, w⟩, rfl⟩
      by_cases hw : w = q₀
      · subst w
        exact mem_iUnion.mpr ⟨none, u, rfl⟩
      · have hw' : w ∈ range j := hjr.symm ▸ hw
        obtain ⟨⟨t, v⟩, rfl⟩ := hw'
        obtain ⟨i, hvi⟩ := hcover v
        exact mem_iUnion.mpr ⟨some i, (u, t, v), ⟨trivial, trivial, hvi⟩, rfl⟩

open NormalSlice SliceLocal CosetPrincipal in
private theorem locallyFinite_step {E : Type e} {G : Type g} {F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M]
    (ih : ∀ n < Module.finrank ℝ F, SmallLocalFiniteness.{e,g} n)
    (hs : SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F))
    (hp : ProperLeftActionValue G M) :
    LocallyFinite (fun S : quotientOrbitStrataValue G M => (S : Set (LeftOrbitSpaceValue G M))) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    let H := leftStabilizerValue (G := G) x
    let T := orbitTangent (E := E) (F := F) (G := G) x
    letI : IsClosed (T : Set F) := T.closed_of_finiteDimensional
    letI := rightMulAction H
    obtain ⟨A, cH, lH, hH, _, X, ng, ns, fd, L, ρ, σ, b, _, _, _, hi, τ, hτ, _,
      a, _, R, δ, r, hr, hδR, hB, hD, K, cQ, o, s, _, _, _, _, j, hj, hform, hx,
      hstab, _, _, _, hrad⟩ := GeoEleven.SliceSphere.exists_sliceSphere hs hp x
    letI := cH
    letI := lH
    letI := hH
    letI : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
    letI := ng
    letI := ns
    letI := fd
    let P := fixedSpace σ
    let W := Pᗮ
    letI := restrictedAction τ (Metric.ball (0 : W) r) (by
      intro h w; simp [Metric.mem_ball, dist_zero_right, hτ])
    letI := restrictedAction τ (Metric.sphere (0 : W) 1) (by intro h w; simp [hτ])
    refine ⟨range j, hj.isOpen_range.mem_nhds hx, ?_⟩
    apply slicePieces hr τ hτ H.subtype j hj.continuous
    · intro u w
      rw [hform]
      change orbitTypeOfSubgroupValue (leftStabilizerValue (G := G) _) = _
      rw [hstab]
    · by_cases hW : W = ⊥
      · left
        change Subsingleton ↥W
        rw [hW]
        infer_instance
      · right
        obtain ⟨hpolar, _, _, n, hn, hlt, hm, hsm, _, hradstab⟩ := hrad hW
        letI := hn
        letI := hm
        exact ⟨hpolar, hradstab, spherePieces hsm (ih n hlt)⟩

private theorem smallLocallyFinite (d : ℕ) : SmallLocalFiniteness.{e,g} d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hs hp
    exact locallyFinite_step (hd ▸ ih) hs hp

theorem orbitStrata_locallyFinite : orbitStrata_locallyFiniteType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hp
  have h := locallyFinite_step (fun n _ => smallLocallyFinite n) hs hp
  refine ⟨h, ?_⟩
  let q := leftOrbitProjectionValue (G := G) (M := M)
  have hq : Continuous q := continuous_quotient_mk'
  have hpull : LocallyFinite (fun S : quotientOrbitStrataValue G M =>
      q ⁻¹' (S : Set (LeftOrbitSpaceValue G M))) := by
    intro x
    obtain ⟨U, hU, hfin⟩ := h (q x)
    refine ⟨q ⁻¹' U, hq.continuousAt.preimage_mem_nhds hU, hfin.subset ?_⟩
    rintro S ⟨y, hy, hyU⟩
    exact ⟨q y, hy, hyU⟩
  have heq : range (fun S : quotientOrbitStrataValue G M =>
      q ⁻¹' (S : Set (LeftOrbitSpaceValue G M))) = orbitStrataValue G M := by
    ext S
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩
  rw [← heq]
  exact hpull.on_range

end GeoEleven.LocalFiniteness
