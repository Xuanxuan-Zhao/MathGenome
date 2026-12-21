import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ActionLeaves
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ActionCover
import Mathlib.Topology.Homotopy.Lifting
import Batteries.Tactic.OpenPrivate

open Function Set Filter
open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
  SmoothManifolds.DistributionData SmoothManifolds.BundleOperationsData
  SmoothManifolds.MaximalFlowData

namespace GeoEleven.ActionCover

open ActionLeaves FrobeniusLeaves Specs.GeoEleven.ActionCover

open private leafProjection_localDiffeomorph from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ActionLeaves
open private wholeTime from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section Curves

variable {E F G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, F) ∞ M]

local instance : ChartedSpace (E × F) (G × M) := prodChartedSpace E G F M

local notation "IG" => 𝓘(ℝ, E)
local notation "IM" => 𝓘(ℝ, F)
local notation "IP" => 𝓘(ℝ, E × F)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "𝔤" => GroupLieAlgebra IG G

local instance : IsManifold IP ∞ (G × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod G M

private theorem exists_smooth_integralCurve
    (Y : ∀ m : M, TangentSpace IM m) (hY : Specs.GeoEleven.Fields.SmoothFieldValue IM Y)
    (hcomplete : Specs.GeoEleven.Fields.CompleteFieldValue IM Y) (m : M) :
    ∃ c : ℝ → M, c 0 = m ∧ ContMDiff IR IM ∞ c ∧ IsMIntegralCurve (I := IM) c Y := by
  obtain ⟨c, hzero, hc⟩ := hcomplete m
  obtain ⟨B, hB⟩ := SmoothFlows.maximalFamily_exists Y hY
  obtain ⟨hsub, heq⟩ := (hB m).2.2.2 wholeTime c (mem_univ _) hzero
    (hc.isMIntegralCurveOn wholeTime.carrier)
  have hFlow := (SmoothFlows.domain_open_smooth Y hY B hB).2
  have hSlice : ContMDiff IR ((IR).prod IM) ∞ (fun t : ℝ => (t, m)) :=
    contMDiff_id.prodMk contMDiff_const
  have hs := hFlow.comp_contMDiff hSlice (fun t => hsub (mem_univ t))
  have hEq : (fun t : ℝ => flow B (t, m)) = c :=
    funext fun t => heq (mem_univ t)
  exact ⟨c, hzero, hEq ▸ hs, hc⟩

private theorem translated_gamma_integral (X : 𝔤) (g : G) :
    IsMIntegralCurve (I := IG) (fun t => g * Exponential.gamma X t)
      (mulInvariantVectorField (I := IG) X) := by
  have h := OneParameter.homomorphism_integralCurve X _ (Exponential.gamma_hasInitialVelocity X)
  intro t
  have hLeft : MDifferentiableAt IG IG (g * ·) (Exponential.gamma X t) :=
    (contMDiff_mul_left (I := IG) (n := ∞)).mdifferentiableAt (by simp)
  apply (hLeft.hasMFDerivAt.comp t (h t)).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  let s : ℝ := r
  change mfderiv IG IG (g * ·) (Exponential.gamma X t)
      (s • mulInvariantVectorField (I := IG) X (Exponential.gamma X t)) =
    s • mulInvariantVectorField (I := IG) X (g * Exponential.gamma X t)
  rw [map_smul]
  exact congrArg (fun v : E => s • v)
    ((leftInvariantExtension (E := E) X).2 g (Exponential.gamma X t))

private theorem exists_lift
    (ρ : FieldMap (E := E) (F := F) (G := G) (M := M))
    (hsm : ∀ X, Specs.GeoEleven.Fields.SmoothFieldValue IM (ρ X))
    (hcomplete : ∀ X, Specs.GeoEleven.Fields.CompleteFieldValue IM (ρ X))
    {n k : ℕ} {a : (E × F) ≃L[ℝ] Euclidean n}
    {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean (G × M)} (hS : GenomeAtlas.Matches a S)
    {C : CotangentBundle S} (D : SmoothDistribution C k)
    (K : ∀ p : G × M, TangentSpace IP p ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p)
    (hK : ∀ p, GenomeTangent.Evaluates p (K p))
    (hP : ∀ p, (D.fiber p).comap (K p).toLinearMap = plane ρ p)
    (A : Set (ModelChart n .euclidean (G × M))) (hA : IsCountableAdaptedAtlas D A)
    {p : G × M} (L : Leaf (fun x => (D.fiber x).comap (K x).toLinearMap) A k p) :
    letI := leafTopology A k p
    ∀ (X : 𝔤) (x : leafSet A k p), ∃ ℓ : ℝ → leafSet A k p,
      Continuous ℓ ∧ ℓ 0 = x ∧ ∀ t, (ℓ t).val.1 = x.val.1 * Exponential.gamma X t := by
  letI := leafTopology A k p
  letI := L.charts
  intro X x
  obtain ⟨c, hzero, hcs, hc⟩ := exists_smooth_integralCurve (ρ X) (hsm X) (hcomplete X) x.val.2
  let γ : ℝ → G := fun t => x.val.1 * Exponential.gamma X t
  let f : ℝ → G × M := fun t => (γ t, c t)
  have hγ := Exponential.gamma_hasInitialVelocity X
  have hf : ContMDiff IR IP ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact ((contMDiff_mul_left (I := IG) (n := ∞)).comp hγ.1).prodMk hcs
  have ht (t : ℝ) : LinearMap.range (mfderiv IR IP f t).toLinearMap ≤
      (D.fiber (f t)).comap (K (f t)).toLinearMap := by
    rw [hP]
    have hd : HasMFDerivAt IR IP f t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (pairedField ρ X (f t))) := by
      rw [modelWithCornersSelf_prod]
      apply (((translated_gamma_integral X x.val.1) t).prodMk (hc t)).congr_mfderiv
      apply ContinuousLinearMap.ext
      intro r
      rfl
    rintro v ⟨r, rfl⟩
    rw [ContinuousLinearMap.coe_coe, hd.mfderiv]
    let s : ℝ := r
    change s • pairedField ρ X (f t) ∈ plane ρ (f t)
    exact Submodule.smul_mem _ s (LinearMap.mem_range_self (pairedFieldAt ρ (f t)) X)
  have h0 : f 0 = x.val := by simp [f, γ, hγ.2.1, hzero]
  obtain ⟨ℓ, ⟨hval, hs⟩, _⟩ := TangentFactorization.tangentFactorization
    hS D K hK A hA L f hf ht 0 (h0.symm ▸ x.property)
  exact ⟨ℓ, hs.continuous, Subtype.ext ((hval 0).trans h0), fun t => congrArg Prod.fst (hval t)⟩

end Curves

section Covering

variable {N B : Type*} [TopologicalSpace N] [TopologicalSpace B] {π : N → B}

/-- Transport to and from the central fiber gives a trivialization over the open set. -/
private theorem evenlyCovered_of_transport (hπ : IsLocalHomeomorph π)
    {g : B} {U : Set B} (hU : IsOpen U) (hg : g ∈ U)
    (out back : U × N → N) (hout : Continuous out) (hback : Continuous back)
    (houtπ : ∀ (u : U) (x : π ⁻¹' {g}), π (out (u, x.val)) = u.val)
    (hbackπ : ∀ x : π ⁻¹' U, π (back (⟨π x.val, x.property⟩, x.val)) = g)
    (hleft : ∀ u x, out (u, back (u, x)) = x)
    (hright : ∀ u x, back (u, out (u, x)) = x) :
    IsEvenlyCovered π g (π ⁻¹' {g}) := by
  have hdiscrete : DiscreteTopology (π ⁻¹' {g}) :=
    (IsDiscrete.of_openPartialHomeomorph π subset_rfl fun x _ => by
      obtain ⟨e, hx, he⟩ := hπ x
      exact ⟨e, hx, he.symm⟩).1
  let base : (π ⁻¹' U) → U := fun x => ⟨π x.val, x.property⟩
  have hbase : Continuous base := (hπ.continuous.comp continuous_subtype_val).subtype_mk _
  have houtU (u : U) (x : π ⁻¹' {g}) : out (u, x.val) ∈ π ⁻¹' U := by
    change π (out (u, x.val)) ∈ U
    rw [houtπ]
    exact u.property
  let e : (π ⁻¹' U) ≃ₜ U × (π ⁻¹' {g}) :=
    { toFun := fun x => (base x, ⟨back (base x, x.val), hbackπ x⟩)
      invFun := fun ux => ⟨out (ux.1, ux.2.val), houtU ux.1 ux.2⟩
      left_inv := fun x => Subtype.ext (hleft (base x) x.val)
      right_inv := by
        rintro ⟨u, x⟩
        have hb : base ⟨out (u, x.val), houtU u x⟩ = u :=
          Subtype.ext (houtπ u x)
        apply Prod.ext
        · exact hb
        · apply Subtype.ext
          change back (base ⟨out (u, x.val), houtU u x⟩,
            out (u, x.val)) = x.val
          rw [hb, hright]
      continuous_toFun := hbase.prodMk
        ((hback.comp (hbase.prodMk continuous_subtype_val)).subtype_mk _)
      continuous_invFun := (hout.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _ }
  exact ⟨hdiscrete, U, hg, hU, hU.preimage hπ.continuous, e, fun _ => rfl⟩

private theorem surjective_of_covering [PreconnectedSpace B] [Nonempty N]
    (hπ : IsCoveringMap π) : Surjective π := by
  have hclosed : IsClosed (range π) := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
    obtain ⟨_, U, hgU, ho, _, e, _⟩ := hπ g
    refine mem_of_superset (ho.mem_nhds hgU) ?_
    rintro _ hy ⟨x, rfl⟩
    exact hg ⟨(e ⟨x, hy⟩).2.val, (e ⟨x, hy⟩).2.property⟩
  exact range_eq_univ.mp (IsClopen.eq_univ ⟨hclosed, hπ.isOpenMap.isOpen_range⟩ (range_nonempty π))

end Covering

section LiftedExponentials
open scoped unitInterval

variable {E G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [TopologicalSpace N] [T2Space N]
  {π : N → G}

local notation "γ" => Exponential.gamma (E := E) (G := G)
local notation "expG" => Exponential.exp (E := E) (G := G)

private theorem covering_of_exponential_lifts (hπ : IsLocalHomeomorph π)
    (hex : ∀ (X : E) (x : N), ∃ ℓ : ℝ → N,
      Continuous ℓ ∧ ℓ 0 = x ∧ ∀ t, π (ℓ t) = π x * γ X t) :
    IsCoveringMap π := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  choose lift hcont hzero hproj using hex
  have hGammaAdd (X : E) (s t : ℝ) : γ X (s + t) = γ X s * γ X t :=
    (Exponential.gamma_hasInitialVelocity (G := G) X).2.2.1 s t
  have hadd (X : E) (x : N) (s t : ℝ) :
      lift X (lift X x s) t = lift X x (s + t) := by
    have heq : lift X (lift X x s) = (fun t => lift X x (s + t)) :=
      (T2Space.isSeparatedMap π).eq_of_comp_eq hπ.isLocallyInjective (hcont _ _)
        ((hcont X x).comp (continuous_const.add continuous_id))
        (funext fun r => by simp only [comp_apply, hproj, hGammaAdd, mul_assoc])
        0 (by simp only [hzero, add_zero])
    exact congrFun heq t
  have hend (r : ℝ) : Continuous (fun q : E × N => lift q.1 q.2 r) := by
    let P : C(I × (E × N), G) :=
      ⟨fun q => π q.2.2 * γ q.2.1 ((q.1 : ℝ) * r),
       (hπ.continuous.comp (continuous_snd.comp continuous_snd)).mul
        ((Exponential.contMDiff_gamma (E := E) (G := G)).continuous.comp
          (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
            (continuous_fst.comp continuous_snd)))⟩
    let H : I × (E × N) → N := fun q => lift q.2.1 q.2.2 ((q.1 : ℝ) * r)
    have hH : Continuous H :=
      hπ.continuous_lift (T2Space.isSeparatedMap π) P (funext fun q => hproj _ _ _)
        (by simpa [H, hzero] using (continuous_snd : Continuous (Prod.snd : E × N → N)))
        (fun q => (hcont q.1 q.2).comp (continuous_subtype_val.mul continuous_const))
    simpa [H, Function.comp_def] using hH.comp
      (continuous_const.prodMk continuous_id : Continuous (fun q : E × N => ((1 : I), q)))
  obtain ⟨d, _, hOne, _, _, hlog, _⟩ := ExpLocal.exists_localLog (E := E) (G := G)
  intro g
  let U : Set G := (g⁻¹ * ·) ⁻¹' d.target
  have hU : IsOpen U := d.open_target.preimage (continuous_const.mul continuous_id)
  have hg : g ∈ U := by simpa [U] using hOne
  let a : U → E := fun u => d.symm (g⁻¹ * u.val)
  have ha : Continuous a := d.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (continuous_const.mul continuous_subtype_val) (fun u => u.property)
  have hExp (u : U) : expG (a u) = g⁻¹ * u.val := hlog u.property
  have hMinus (X : E) : γ X (-1) = (expG X)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact (hGammaAdd X (-1) 1).symm.trans (by simp [(Exponential.gamma_hasInitialVelocity X).2.1])
  refine evenlyCovered_of_transport hπ hU hg
    (fun q => lift (a q.1) q.2 1) (fun q => lift (a q.1) q.2 (-1))
    ((hend 1).comp ((ha.comp continuous_fst).prodMk continuous_snd))
    ((hend (-1)).comp ((ha.comp continuous_fst).prodMk continuous_snd))
    ?_ ?_ ?_ ?_
  · intro u x
    change π (lift (a u) x.val 1) = u.val
    rw [hproj, show γ (a u) 1 = expG (a u) from rfl, hExp]
    rw [show π x.val = g from x.property]
    simp
  · intro x
    let u : U := ⟨π x.val, x.property⟩
    change π (lift (a u) x.val (-1)) = g
    rw [hproj, hMinus, hExp]
    simp [u]
  · intro u x
    rw [hadd, neg_add_cancel, hzero]
  · intro u x
    rw [hadd, add_neg_cancel, hzero]

end LiftedExponentials

theorem projectionCovering : projectionCoveringType := by
  intro E F G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hρ hcomplete n k a S hS C D K hK hP A hA p hp L
  letI : ChartedSpace (E × F) (G × M) := prodChartedSpace E G F M
  letI := leafTopology A k p
  letI := L.charts
  letI : IsManifold 𝓘(ℝ, E × F) ∞ (G × M) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod G M
  letI := L.genome.topologicalManifold.hausdorff
  letI : Nonempty (leafSet A k p) := ⟨⟨p, hp⟩⟩
  have hπ := (leafProjection_localDiffeomorph ρ hP L).isLocalHomeomorph
  have hcov := covering_of_exponential_lifts (E := E) hπ
    (exists_lift ρ hρ.1 hcomplete hS D K hK hP A hA L)
  exact ⟨hcov, surjective_of_covering hcov⟩

end GeoEleven.ActionCover
