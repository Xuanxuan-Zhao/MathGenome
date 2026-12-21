import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ActionCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SimplyConnectedSheet
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.CompleteAction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.Algebra.OpenSubgroup

open Function Set Filter
open scoped ContDiff Manifold Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.LeafData
  SmoothManifolds.DistributionData SmoothManifolds.BundleOperationsData
  SmoothManifolds.MaximalFlowData

namespace GeoEleven.CompleteAction

open ActionLeaves FrobeniusLeaves
open private wholeTime from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.Exponential
open private exists_smooth_integralCurve from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ActionCover

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

variable {E F G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace E G]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace F M]
  [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [IsManifold 𝓘(ℝ, F) ∞ M]

local notation "IG" => 𝓘(ℝ, E)
local notation "IM" => 𝓘(ℝ, F)
local notation "IP" => 𝓘(ℝ, E × F)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "γ" => Exponential.gamma (E := E) (G := G)
local notation "expG" => Exponential.exp (E := E) (G := G)

local instance : ChartedSpace (E × F) (G × M) := prodChartedSpace E G F M
local instance : IsManifold IP ∞ (G × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod G M

/-- Read the translated leaves as graphs and lift the prescribed integral curves. -/
private theorem graphs [ConnectedSpace G] [SimplyConnectedSpace G]
    (ρ : FieldMap (E := E) (F := F) (G := G) (M := M))
    (hρ : letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
      IsInfinitesimalAction ρ)
    (hc : ∀ X, Specs.GeoEleven.Fields.CompleteFieldValue IM (ρ X)) :
    ∃ a : M → G → M, (∀ m, a m 1 = m) ∧ (∀ m g h, a (a m g) h = a m (g * h)) ∧
      ∀ (X : E) (m : M) (c : ℝ → M), c 0 = m → ContMDiff IR IM ∞ c →
        IsMIntegralCurve (I := IM) c (ρ X) → ∀ t, a m (γ X t) = c t := by
  letI := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let b := Module.finBasis ℝ E
  obtain ⟨a₀, S, C, D, K, A, hS, hK, hP, _, hA, hmem, hpart, L, hlocal, htrans⟩ :=
    ActionLeaves.existsLeaves ρ hρ b
  have hsheet (p : G × M) :
      ∃ s : G → leafSet A (Module.finrank ℝ E) p, (∀ g, (s g).val.1 = g) ∧
        Injective (fun x : leafSet A (Module.finrank ℝ E) p => x.val.1) := by
    letI := leafTopology A (Module.finrank ℝ E) p
    letI := (L p).charts
    letI := (L p).smooth
    letI := (L p).connected
    letI := (L p).genome.topologicalManifold.hausdorff
    letI := (L p).genome.topologicalManifold.secondCountable
    let π : leafSet A (Module.finrank ℝ E) p → G := fun x => x.val.1
    obtain ⟨hcov, hsurj⟩ := ActionCover.projectionCovering ρ hρ hc hS D K hK hP A hA (hmem p) (L p)
    have hbased : GeoEleven.D02.BasedCover π ⟨p, hmem p⟩ p.1 :=
      ⟨hcov, hsurj, rfl⟩
    obtain ⟨d, _, hd⟩ := GeoEleven.D02.simplyConnectedCoverDiffeomorph hbased (hlocal p)
    refine ⟨d.symm, fun g => (hd (d.symm g)).symm.trans (d.apply_symm_apply g), ?_⟩
    change Injective π
    rw [← funext hd]
    exact d.injective
  choose s hs hinj using hsheet
  let a : M → G → M := fun m g => (s (1, m) g).val.2
  have hgraph (m : M) (g : G) : (g, a m g) ∈ leafSet A (Module.finrank ℝ E) (1, m) := by
    have h := (s (1, m) g).property
    rwa [show (s (1, m) g).val = (g, a m g) from Prod.ext (hs _ _) rfl] at h
  have hval (m : M) (g : G) (n : M) (hn : (g, n) ∈ leafSet A (Module.finrank ℝ E) (1, m)) :
      a m g = n := by
    let x : leafSet A (Module.finrank ℝ E) (1, m) := ⟨(g, n), hn⟩
    have he : s (1, m) g = x := hinj (1, m) (hs _ _)
    exact congrArg (fun y : leafSet A (Module.finrank ℝ E) (1, m) => y.val.2) he
  refine ⟨a, fun m => hval m 1 m (hmem _), ?_, ?_⟩
  · intro m g h
    obtain ⟨d, hd⟩ := htrans g (1, a m g)
    have hp : (g, a m g) = (g * (1 : G), a m g) := by simp
    have hEq : leafSet A (Module.finrank ℝ E) (g * (1 : G), a m g) = leafSet A (Module.finrank ℝ E) (1, m) := by
      rcases hpart (g * (1 : G), a m g) (1, m) with heq | hdj
      · exact heq
      · exact False.elim (Set.disjoint_left.mp hdj (hmem _) (hp ▸ hgraph m g))
    have hm := (d (s (1, a m g) h)).property
    rw [hd, hs, hEq] at hm
    exact (hval m (g * h) _ hm).symm
  · intro X m c h0 hcs hci t
    let f : ℝ → G × M := fun s => (γ X s, c s)
    have hγ := Exponential.gamma_hasInitialVelocity (G := G) X
    have hf : ContMDiff IR IP ∞ f := by
      rw [modelWithCornersSelf_prod]
      exact hγ.1.prodMk hcs
    have ht (r : ℝ) : LinearMap.range (mfderiv IR IP f r).toLinearMap ≤
        (D.fiber (f r)).comap (K (f r)).toLinearMap := by
      rw [hP]
      have hd : HasMFDerivAt IR IP f r
          ((1 : ℝ →L[ℝ] ℝ).smulRight (pairedField ρ X (f r))) := by
        rw [modelWithCornersSelf_prod]
        apply (((OneParameter.homomorphism_integralCurve X _ hγ) r).prodMk (hci r)).congr_mfderiv
        apply ContinuousLinearMap.ext
        intro r
        rfl
      rintro v ⟨z, rfl⟩
      rw [ContinuousLinearMap.coe_coe, hd.mfderiv]
      let s : ℝ := z
      change s • pairedField ρ X (f r) ∈ plane ρ (f r)
      exact Submodule.smul_mem _ s (LinearMap.mem_range_self (pairedFieldAt ρ (f r)) X)
    have hf0 : f 0 = (1, m) := Prod.ext hγ.2.1 h0
    obtain ⟨ℓ, ⟨hℓ, _⟩, _⟩ := TangentFactorization.tangentFactorization
      hS D K hK A hA (L (1, m)) f hf ht 0 (hf0.symm ▸ hmem _)
    apply hval m (γ X t) (c t)
    change f t ∈ _
    rw [← hℓ t]
    exact (ℓ t).property

local notation "IQ" => 𝓘(ℝ, E × F)

local instance : ChartedSpace (E × F) (E × M) := prodChartedSpace E E F M
local instance : IsManifold IQ ∞ (E × M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod E M

private def parameterField (ρ : FieldMap (E := E) (F := F) (G := G) (M := M))
    (p : E × M) : TangentSpace IQ p := (0, ρ p.1 p.2)

private theorem parameterField_smooth
    (ρ : FieldMap (E := E) (F := F) (G := G) (M := M))
    (hρ : ∀ X, Specs.GeoEleven.Fields.SmoothFieldValue IM (ρ X)) :
    Specs.GeoEleven.Fields.SmoothFieldValue IQ (parameterField ρ) := by
  let J := (IG).prod IM
  let b := Module.finBasis ℝ E
  let V (i : Fin (Module.finrank ℝ E)) (p : E × M) : TangentSpace J p :=
    (0, ρ (b i) p.2)
  have hV (i) : ContMDiff J J.tangent ∞
      (fun p : E × M => (⟨p, V i p⟩ : TangentBundle J (E × M))) := by
    have hZero : ContMDiff J (IG).tangent ∞
        (fun p : E × M => Bundle.zeroSection E (TangentSpace IG : E → Type _) p.1) :=
      (Bundle.contMDiff_zeroSection ℝ _).comp contMDiff_fst
    exact contMDiff_equivTangentBundleProd_symm.comp
      (hZero.prodMk ((hρ (b i)).comp contMDiff_snd))
  let C (i : Fin (Module.finrank ℝ E)) (p : E × M) : ℝ := b.coord i p.1
  have hC (i) : ContMDiff J IR ∞ (C i) :=
    (b.coord i).toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_fst
  let W (p : E × M) : TangentSpace J p := ∑ i, C i p • V i p
  have hW : ContMDiff J J.tangent ∞
      (fun p : E × M => (⟨p, W p⟩ : TangentBundle J (E × M))) := by
    exact ContMDiff.sum_section (s := Finset.univ) (fun i _ => (hC i).smul_section (hV i))
  have hEq (p : E × M) : W p = (0, ρ p.1 p.2) := by
    apply Prod.ext
    · change (∑ i, (C i p • (0, ρ (b i) p.2) : E × F)).1 = 0
      rw [Prod.fst_sum]
      change (∑ i, C i p • (0 : E)) = 0
      simp
    · change (∑ i, (C i p • (0, ρ (b i) p.2) : E × F)).2 = ρ p.1 p.2
      rw [Prod.snd_sum]
      let R : E →ₗ[ℝ] (M → F) := ρ
      change (∑ i, C i p • R (b i) p.2) = R p.1 p.2
      have hb : (∑ i, C i p • b i) = p.1 := b.sum_repr p.1
      have h : R (∑ i, C i p • b i) p.2 = R p.1 p.2 := congrArg (fun X => R X p.2) hb
      rw [map_sum] at h
      simpa only [map_smul, Finset.sum_apply, Pi.smul_apply] using h
  have hW' : ContMDiff J J.tangent ∞
      (fun p : E × M => (⟨p, (0, ρ p.1 p.2)⟩ : TangentBundle J (E × M))) := by
    have he : (fun p : E × M => (⟨p, W p⟩ : TangentBundle J (E × M))) =
        (fun p : E × M => (⟨p, (0, ρ p.1 p.2)⟩ : TangentBundle J (E × M))) :=
      funext fun p => congrArg (fun v : TangentSpace J p => (⟨p, v⟩ : TangentBundle J (E × M))) (hEq p)
    rw [← he]
    exact hW
  let SmoothSection (K : ModelWithCorners ℝ (E × F) (E × F)) : Prop :=
    ∀ [IsManifold K 1 (E × M)], ContMDiff K K.tangent ∞
      (fun p : E × M => (⟨p, (0, ρ p.1 p.2)⟩ : TangentBundle K (E × M)))
  have hSelf : SmoothSection IQ := by
    rw [modelWithCornersSelf_prod]
    intro
    exact hW'
  exact hSelf

/-- Adjoin the Lie algebra vector as a constant component of the flow. -/
private theorem completeFlows
    (ρ : FieldMap (E := E) (F := F) (G := G) (M := M))
    (hρ : ∀ X, Specs.GeoEleven.Fields.SmoothFieldValue IM (ρ X))
    (hc : ∀ X, Specs.GeoEleven.Fields.CompleteFieldValue IM (ρ X)) :
    ∃ c : E → M → ℝ → M,
      (∀ X m, c X m 0 = m ∧ ContMDiff IR IM ∞ (c X m) ∧
        IsMIntegralCurve (I := IM) (c X m) (ρ X)) ∧
      ContMDiff ((IG).prod IM) IM ∞ (fun p : E × M => c p.1 p.2 1) := by
  choose c h0 hsm hi using fun X m => exists_smooth_integralCurve (ρ X) (hρ X) (hc X) m
  let Y := parameterField ρ
  have hY := parameterField_smooth ρ hρ
  obtain ⟨B, hB⟩ := SmoothFlows.maximalFamily_exists Y hY
  have hLift (p : E × M) :
      IsMIntegralCurve (I := IQ) (fun t => (p.1, c p.1 p.2 t)) Y := by
    intro t
    have hConst : HasMFDerivAt IR IG (fun _ : ℝ => p.1) t 0 := hasMFDerivAt_const p.1 t
    have hPair := hConst.prodMk (hi p.1 p.2 t)
    rw [modelWithCornersSelf_prod]
    apply hPair.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro z
    let r : ℝ := z
    change ((0 : E), r • ρ p.1 (c p.1 p.2 t)) = r • ((0 : E), ρ p.1 (c p.1 p.2 t))
    simp
  have hCompare (p : E × M) :=
    (hB p).2.2.2 wholeTime (fun t => (p.1, c p.1 p.2 t)) (mem_univ _)
      (Prod.ext rfl (h0 p.1 p.2)) ((hLift p).isMIntegralCurveOn wholeTime.carrier)
  have hSlice : ContMDiff ((IG).prod IM) ((IR).prod IQ) ∞ (fun p : E × M => ((1 : ℝ), p)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_const.prodMk contMDiff_id
  have hEval := (SmoothFlows.domain_open_smooth Y hY B hB).2.comp_contMDiff hSlice
    (fun p => (hCompare p).1 (mem_univ 1))
  have hProj : ContMDiff IQ IM ∞ (Prod.snd : E × M → M) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  refine ⟨c, fun X m => ⟨h0 X m, hsm X m, hi X m⟩, ?_⟩
  convert hProj.comp hEval using 1
  funext p
  exact (congrArg Prod.snd ((hCompare p).2 (mem_univ 1))).symm

private theorem induction_on_exp [ConnectedSpace G] {P : G → Prop}
    (he : ∀ X : E, P (expG X)) (h1 : P 1)
    (hmul : ∀ g h, P g → P h → P (g * h)) (g : G) : P g := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  let H := Subgroup.closure (range expG)
  obtain ⟨d, _, hone, _, _, hlog, _⟩ := ExpLocal.exists_localLog (E := E) (G := G)
  have hopen : IsOpen (H : Set G) := H.isOpen_of_mem_nhds
    (Filter.mem_of_superset (d.open_target.mem_nhds hone)
      (fun x hx => Subgroup.subset_closure ⟨d.symm x, hlog hx⟩))
  let Hopen : OpenSubgroup G := ⟨H, hopen⟩
  have hg : g ∈ H := by
    change g ∈ (Hopen : Set G)
    rw [IsClopen.eq_univ ⟨Hopen.isClosed, hopen⟩ ⟨1, H.one_mem⟩]
    exact mem_univ _
  suffices P g ∧ P g⁻¹ from this.1
  refine Subgroup.closure_induction (p := fun h _ => P h ∧ P h⁻¹) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨X, rfl⟩
    exact ⟨he X, Exponential.exp_neg X ▸ he (-X)⟩
  · simpa using And.intro h1 h1
  · intro x y _ _ hx hy
    exact ⟨hmul _ _ hx.1 hy.1, by rw [mul_inv_rev]; exact hmul _ _ hy.2 hx.2⟩
  · intro x _ hx
    simpa using And.intro hx.2 hx.1

private theorem smooth_action [ConnectedSpace G] (a : M → G → M)
    (h1 : ∀ m, a m 1 = m) (hmul : ∀ m g h, a (a m g) h = a m (g * h))
    (hex : ContMDiff ((IG).prod IM) IM ∞ (fun p : E × M => a p.2 (expG p.1))) :
    ContMDiff ((IM).prod IG) IM ∞ (fun p : M × G => a p.1 p.2) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  have hs (g : G) : ContMDiff IM IM ∞ (fun m => a m g) := by
    apply induction_on_exp (E := E) (P := fun g => ContMDiff IM IM ∞ (fun m => a m g)) _ _ _ g
    · intro X
      exact hex.comp (contMDiff_const.prodMk contMDiff_id)
    · simp only [h1]
      exact contMDiff_id
    · intro g h hg hh
      simpa only [Function.comp_def, hmul] using hh.comp hg
  obtain ⟨d, _, hone, _, _, hlog, _⟩ := ExpLocal.exists_localLog (E := E) (G := G)
  intro p
  let g := p.2
  let u : M × G → G := fun q => g⁻¹ * q.2
  have hu : ContMDiff ((IM).prod IG) IG ∞ u :=
    (contMDiff_mul_left (I := IG) (n := ∞)).comp contMDiff_snd
  have hup : u p ∈ d.target := by simpa [u, g] using hone
  have hd := (d.symm.contMDiffOn.contMDiffAt (d.open_target.mem_nhds hup)).comp p hu.contMDiffAt
  have hpair : ContMDiffAt ((IM).prod IG) ((IG).prod IM) ∞
      (fun q : M × G => (d.symm (u q), a q.1 g)) p :=
    hd.prodMk ((hs g).contMDiffAt.comp p contMDiff_fst.contMDiffAt)
  apply (hex.contMDiffAt.comp p hpair).congr_of_eventuallyEq
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds (d.open_target.mem_nhds hup)] with q hq
  change a q.1 q.2 = a (a q.1 g) (expG (d.symm (u q)))
  have heq : expG (d.symm (u q)) = u q := hlog hq
  rw [hmul, heq]
  simp [u]

private theorem orbit_integral (ρ : FieldMap (E := E) (F := F) (G := G) (M := M))
    (a : M → G → M)
    (hmul : ∀ m g h, a (a m g) h = a m (g * h))
    (hsm : ContMDiff ((IM).prod IG) IM ∞ (fun p : M × G => a p.1 p.2))
    (hder : ∀ X m, mfderiv IG IM (a m) (1 : G) X = ρ X m)
    (X : E) (m : M) :
    IsMIntegralCurve (I := IM) (fun t => a m (γ X t)) (ρ X) := by
  have hA (n : M) : ContMDiff IG IM ∞ (a n) :=
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hγ := Exponential.gamma_hasInitialVelocity (G := G) X
  intro t
  have hEq : (fun s : ℝ => a m (γ X (t + s))) = (fun s => a (a m (γ X t)) (γ X s)) :=
    funext fun s => by rw [hγ.2.2.1, hmul]
  have hComp := ((hA (a m (γ X t))).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
    ((hγ.1.mdifferentiableAt (by simp)).hasMFDerivAt)
  let shift : ℝ → ℝ := fun s => s - t
  have hShift : HasMFDerivAt IR IR shift t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
  have hR : HasMFDerivAt IR IM (fun s => a (a m (γ X t)) (γ X s)) (shift t)
      ((mfderiv IG IM (a (a m (γ X t))) (γ X 0)).comp (mfderiv IR IG (γ X) 0)) := by
    rw [show shift t = 0 by simp [shift]]
    exact hComp
  have h := hR.comp t hShift
  rw [← hEq] at h
  have he : (fun s => a m (γ X (t + s))) ∘ shift = (fun s => a m (γ X s)) := by
    funext s
    simp [shift, add_sub_cancel]
  rw [he] at h
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  let s : ℝ := r
  have hlin (D : ℝ →L[ℝ] E) : D s = s • D 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  change mfderiv IG IM (a (a m (γ X t))) (γ X 0) (mfderiv IR IG (γ X) 0 s) =
    s • ρ X (a m (γ X t))
  have hdγ : mfderiv IR IG (γ X) 0 s = s • X :=
    (hlin (mfderiv IR IG (γ X) 0)).trans (congrArg (fun v : E => s • v) hγ.2.2.2)
  erw [hdγ, map_smul, hγ.2.1, hder]
  rfl

theorem integration : Specs.GeoEleven.CompleteAction.integrationType := by
  intro E F G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hρ hc
  obtain ⟨a, h1, hmul, ha⟩ := graphs ρ hρ hc
  obtain ⟨c, hci, hcs⟩ := completeFlows ρ hρ.1 hc
  have hflow (X : E) (m : M) (t : ℝ) : a m (Exponential.gamma (E := E) (G := G) X t) = c X m t :=
    ha X m (c X m) (hci X m).1 (hci X m).2.1 (hci X m).2.2 t
  have hsm := smooth_action a h1 hmul (by
    change ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      (fun p : E × M => a p.2 (Exponential.gamma (E := E) (G := G) p.1 1))
    simpa only [hflow] using hcs)
  have hder (X : E) (m : M) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (a m) (1 : G) X = ρ X m := by
    have ham : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (a m) := hsm.comp (contMDiff_const.prodMk contMDiff_id)
    have hγ := Exponential.gamma_hasInitialVelocity (G := G) X
    have hD := ((ham.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
      ((hγ.1.mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv
    have hEq : (a m) ∘ Exponential.gamma (E := E) (G := G) X = c X m := funext fun t => hflow X m t
    rw [hEq, ((hci X m).2.2 0).mfderiv] at hD
    have h := congrArg (fun D : ℝ →L[ℝ] F => D 1) hD
    change (1 : ℝ) • ρ X (c X m 0) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (a m) (Exponential.gamma (G := G) X 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (Exponential.gamma (G := G) X) 0 (1 : ℝ)) at h
    erw [hγ.2.2.2, hγ.2.1, (hci X m).1, one_smul] at h
    exact h.symm
  refine ⟨a, ⟨h1, hmul, hsm, hder⟩, ?_⟩
  rintro b ⟨hb1, hbmul, hbsm, hbder⟩
  have he (X : E) (m : M) :
      b m (Exponential.exp (G := G) X) = a m (Exponential.exp (G := G) X) := by
    have h := SmoothFlows.overlap_unique (ρ X) (hρ.1 X) wholeTime wholeTime
      (fun t => b m (Exponential.gamma (E := E) (G := G) X t)) (c X m)
      ((orbit_integral ρ b hbmul hbsm hbder X m).isMIntegralCurveOn wholeTime.carrier)
      ((hci X m).2.2.isMIntegralCurveOn wholeTime.carrier)
      0 ⟨mem_univ _, mem_univ _⟩
      (by rw [(Exponential.gamma_hasInitialVelocity (G := G) X).2.1, hb1, (hci X m).1])
    exact (h (show (1 : ℝ) ∈ wholeTime.carrier ∩ wholeTime.carrier from ⟨mem_univ _, mem_univ _⟩)).trans
      (hflow X m 1).symm
  funext m g
  refine induction_on_exp (E := E) (P := fun g => ∀ m, b m g = a m g) he
    (fun m => (hb1 m).trans (h1 m).symm) ?_ g m
  intro g h hg hh m
  rw [← hbmul, ← hmul, hh, hg]

end GeoEleven.CompleteAction
