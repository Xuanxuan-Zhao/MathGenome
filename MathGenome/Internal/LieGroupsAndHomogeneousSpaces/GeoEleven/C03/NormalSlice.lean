import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.NormalSlice
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ProperOrbit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.CompactInner
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.SmoothParameterIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Batteries.Tactic.OpenPrivate

open Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace GeoEleven.C03

open _root_.Specs.GeoEleven.NormalSlice _root_.Specs.GeoEleven.SmoothActions

/-- Write the manifold derivative in the models of the two preferred charts. -/
private noncomputable def modelDerivative
    {E M F N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    (f : M → N) (x : M) : E →L[ℝ] F :=
  tangentSpaceCastModel 𝓘(ℝ, F) (f x) ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x ∘L
    (tangentSpaceCastModel 𝓘(ℝ, E) x).symm

private theorem modelDerivative_comp
    {E M F N D P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    [TopologicalSpace P] [ChartedSpace D P]
    {f : M → N} {g : N → P} {x : M}
    (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, D) g (f x))
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :
    modelDerivative (E := E) (F := D) (g ∘ f) x = modelDerivative (E := F) g (f x) ∘L modelDerivative (F := F) f x := by
  unfold modelDerivative
  rw [mfderiv_comp x hg hf]
  rfl

section Action

variable {E G F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [IsManifold 𝓘(ℝ, F) ∞ M] [act : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G M]

variable (x : M)
local notation "H" => leftStabilizerValue (G := G) x
local notation "T" => orbitTangent (E := E) (G := G) x
local notation "A" => stabilizerDifferential (G := G) (F := F) x

private theorem stabilizer_fixes (h : H) : (h : G) • x = x :=
  h.property

private theorem stabilizerDifferential_one : A 1 = ContinuousLinearMap.id ℝ F := by
  change modelDerivative (fun y : M ↦ (1 : G) • y) x = _
  simp only [one_smul]
  change modelDerivative (id : M → M) x = _
  unfold modelDerivative
  rw [mfderiv_id]
  rfl

include act in
private theorem stabilizerDifferential_mul (h k : H) : A (h * k) = A h ∘L A k := by
  change modelDerivative (E := F) (F := F) (fun y : M ↦ ((h : G) * (k : G)) • y) x = _
  simp only [mul_smul]
  change modelDerivative (E := F) (F := F) ((fun y : M ↦ (h : G) • y) ∘ (fun y : M ↦ (k : G) • y)) x = _
  rw [modelDerivative_comp
    ((ContMDiffSMul.contMDiff_const_smul (n := ∞) (I := 𝓘(ℝ, E))
        (I' := 𝓘(ℝ, F)) (h : G)).mdifferentiable (by simp) _)
    ((ContMDiffSMul.contMDiff_const_smul (n := ∞) (I := 𝓘(ℝ, E))
        (I' := 𝓘(ℝ, F)) (k : G)).mdifferentiable (by simp) _)]
  rw [stabilizer_fixes x k]
  rfl

private theorem orbitTangent_eq :
    T = LinearMap.range (modelDerivative (E := E) (F := F) (leftOrbitMapValue (G := G) x) (1 : G)).toLinearMap := by
  let f := leftOrbitMapValue (G := G) x
  have h : f 1 = x := one_smul _ _
  change
    (LinearMap.range
      (Eq.rec (motive := fun y _ ↦ TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ]
        TangentSpace 𝓘(ℝ, F) y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f 1) h).toLinearMap).map
      (tangentSpaceCastModel 𝓘(ℝ, F) x).toLinearMap = _
  generalize (f 1) = y at h ⊢
  subst x
  ext z
  constructor
  · rintro ⟨w, ⟨v, rfl⟩, rfl⟩
    exact ⟨tangentSpaceCastModel 𝓘(ℝ, E) (1 : G) v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨(tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).symm v, rfl⟩, rfl⟩

include act in
private theorem stabilizerDifferential_preserves (h : H) {u : F} (hu : u ∈ T) : A h u ∈ T := by
  rw [orbitTangent_eq x] at hu ⊢
  obtain ⟨v, rfl⟩ := hu
  let f := leftOrbitMapValue (G := G) x
  let a (y : M) := (h : G) • y
  let c (g : G) := (h : G) * g * (h : G)⁻¹
  have hf1 : f 1 = x := one_smul _ _
  have hc1 : c 1 = 1 := by simp [c]
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := contMDiff_id.smul contMDiff_const
  have ha : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ a :=
    ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, E)) (h : G)
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have he : a ∘ f = f ∘ c := by
    funext g
    change (h : G) • (g • x) = (((h : G) * g) * (h : G)⁻¹) • x
    have hfix : ((h⁻¹ : H) : G) • x = x := stabilizer_fixes x h⁻¹
    simp only [mul_smul, ← Subgroup.coe_inv, hfix]
  have hd := congrArg (fun p : G → M ↦ modelDerivative (E := E) (F := F) p (1 : G)) he
  rw [modelDerivative_comp (ha.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _),
    modelDerivative_comp (hf.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _),
    hf1, hc1] at hd
  exact ⟨modelDerivative (E := E) (F := E) c (1 : G) v, congrArg (fun L : E →L[ℝ] F ↦ L v) hd.symm⟩

end Action

section Linear

variable {K F : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem exists_equivariantQuotientSection
    (T : Submodule ℝ F) [IsClosed (T : Set F)] {A : K → F →L[ℝ] F}
    (hA : Continuous A) (h1 : A 1 = ContinuousLinearMap.id ℝ F)
    (hmul : ∀ h k, A (h * k) = A h ∘L A k)
    (hT : ∀ h u, u ∈ T → A h u ∈ T) :
    ∃ (ρ : K →* ((F ⧸ T) ≃ₗ[ℝ] (F ⧸ T))) (b : LinearMap.BilinForm ℝ (F ⧸ T))
      (j : (F ⧸ T) →L[ℝ] F),
      (∀ h u, ρ h (T.mkQ u) = T.mkQ (A h u)) ∧ b.IsSymm ∧
      (∀ v ≠ 0, 0 < b v v) ∧ (∀ h v w, b (ρ h v) (ρ h w) = b v w) ∧
      (∀ v, T.mkQ (j v) = v) ∧ (∀ h v, j (ρ h v) = A h (j v)) := by
  let V := F ⧸ T
  letI : NormedAddCommGroup V := inferInstanceAs (NormedAddCommGroup (F ⧸ T))
  letI : NormedSpace ℝ V := inferInstanceAs (NormedSpace ℝ (F ⧸ T))
  letI : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
  let L (h : K) : V →ₗ[ℝ] V :=
    T.mapQ T (A h).toLinearMap (fun u hu => hT h u hu)
  have Lq (h : K) (u : F) : L h (T.mkQ u) = T.mkQ (A h u) := rfl
  have L1 (v : V) : L 1 v = v := by
    obtain ⟨u, rfl⟩ := T.mkQ_surjective v
    rw [Lq, h1]
    rfl
  have Lmul (h k : K) (v : V) : L (h * k) v = L h (L k v) := by
    obtain ⟨u, rfl⟩ := T.mkQ_surjective v
    rw [Lq, Lq, Lq, hmul]
    rfl
  let ρ : K →* (V ≃ₗ[ℝ] V) :=
    { toFun := fun h =>
        { __ := L h
          invFun := L h⁻¹
          left_inv := fun v => by
            change L h⁻¹ (L h v) = v
            rw [← Lmul, inv_mul_cancel, L1]
          right_inv := fun v => by
            change L h (L h⁻¹ v) = v
            rw [← Lmul, mul_inv_cancel, L1] }
      map_one' := LinearEquiv.ext L1
      map_mul' := fun h k => LinearEquiv.ext (Lmul h k) }
  let Q : F →L[ℝ] V := T.mkQ.toContinuousLinearMap
  obtain ⟨j₀, hj₀⟩ := Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr T.mkQ_surjective)
  have hj₀' (v : V) : T.mkQ (j₀ v) = v :=
    congrArg (fun f : V →L[ℝ] V => f v) hj₀
  let R (h : K) : V →L[ℝ] V := Q ∘L A h ∘L j₀
  have hR (h : K) (v : V) : R h v = ρ h v := by
    change T.mkQ (A h (j₀ v)) = L h v
    rw [← Lq, hj₀']
  have Rc : Continuous R :=
    continuous_const.clm_comp (hA.clm_comp continuous_const)
  have ρc : Continuous (fun p : K × V => ρ p.1 p.2) := by
    have hc := (Rc.comp (continuous_fst : Continuous (Prod.fst : K × V → K))).clm_apply continuous_snd
    change Continuous (fun p : K × V => R p.1 p.2) at hc
    exact hc.congr (fun p => hR p.1 p.2)
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let e := (Module.finBasis ℝ V).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ V) → ℝ)).symm
  let b₀ : LinearMap.BilinForm ℝ V := (innerₗ (EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))).compl₁₂
    e.toLinearMap e.toLinearMap
  have hb₀ : b₀.IsSymm := ⟨fun v w => by
    change inner ℝ (e v) (e w) = inner ℝ (e w) (e v)
    exact real_inner_comm _ _⟩
  have hb₀pos (v : V) (hv : v ≠ 0) : 0 < b₀ v v := by
    exact real_inner_self_pos.mpr (fun hz => hv (e.injective (hz.trans (map_zero e).symm)))
  obtain ⟨b, _, hb, hbpos, hbinv⟩ :=
    GeoEleven.C06.CompactInner.exists_invariant_inner_product ρ ρc b₀ hb₀ hb₀pos
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  let μ := AN06.Groups.Haar.compactHaar K
  -- Average the conjugates of an arbitrary linear right inverse.
  let J (h : K) : V →L[ℝ] F := A h⁻¹ ∘L j₀ ∘L R h
  have Jc : Continuous J := (hA.comp continuous_inv).clm_comp (continuous_const.clm_comp Rc)
  let j : V →L[ℝ] F := ∫ h, J h ∂μ
  have jformula (v : V) : j v = ∫ h, A h⁻¹ (j₀ (ρ h v)) ∂μ := by
    have hJ := Jc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    have he := (ContinuousLinearMap.apply ℝ F v).integral_comp_comm hJ
    calc
      j v = ∫ h, J h v ∂μ := he.symm
      _ = ∫ h, A h⁻¹ (j₀ (ρ h v)) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun h => congrArg (fun w => A h⁻¹ (j₀ w)) (hR h v))
  have hfi (v : V) : Integrable (fun h : K => A h⁻¹ (j₀ (ρ h v))) μ :=
    ((hA.comp continuous_inv).clm_apply (j₀.continuous.comp
      (ρc.comp (continuous_id.prodMk (continuous_const (y := v)))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  refine ⟨ρ, b, j, Lq, hb, hbpos, hbinv, ?_, ?_⟩
  · intro v
    change Q (j v) = v
    rw [jformula, ← Q.integral_comp_comm (hfi v)]
    have hv (h : K) : Q (A h⁻¹ (j₀ (ρ h v))) = v := by
      change T.mkQ (A h⁻¹ (j₀ (L h v))) = v
      rw [← Lq, hj₀', ← Lmul, inv_mul_cancel, L1]
    simp [hv, μ]
  · intro k v
    rw [jformula, jformula, ← (A k).integral_comp_comm (hfi v)]
    let f (h : K) := A k (A h⁻¹ (j₀ (ρ h v)))
    have he := (GeoEleven.C06.HaarProbability.compactHaar_measurePreserving_mul_right K k).integral_comp
      (Homeomorph.mulRight k).measurableEmbedding f
    refine Eq.trans ?_ he
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    change A h⁻¹ (j₀ (L h (L k v))) = A k (A (h * k)⁻¹ (j₀ (L (h * k) v)))
    rw [← Lmul]
    have heq : A k ∘L A (h * k)⁻¹ = A h⁻¹ := by
      rw [← hmul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    exact (congrArg (fun L' : F →L[ℝ] F => L' (j₀ (L (h * k) v))) heq).symm

end Linear


section Coordinates

variable {E G F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [IsManifold 𝓘(ℝ, F) ∞ M] [act : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G M]

variable (x : M)
local notation "H" => leftStabilizerValue (G := G) x
local notation "A" => stabilizerDifferential (G := G) (F := F) x
local notation "C" => (chartAt F x)

include act in
private theorem action_continuous : Continuous (fun p : G × M => p.1 • p.2) :=
  (contMDiff_smul (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) (n := ∞)).continuous

include act in
private theorem chartAction_contDiffOn (g : G) :
    let b := chartAt E g
    let O := (b.target ×ˢ (C).target) ∩ {p : E × F | b.symm p.1 • (C).symm p.2 ∈ (C).source}
    IsOpen O ∧ ContDiffOn ℝ ∞ (fun p : E × F => C (b.symm p.1 • (C).symm p.2) - C x) O := by
  intro b O
  have hb : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ b.symm b.target :=
    contMDiffOn_chart_symm
  have hc : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (C).symm (C).target :=
    contMDiffOn_chart_symm
  have hs : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      (fun p : E × F => b.symm p.1 • (C).symm p.2) (b.target ×ˢ (C).target) :=
    (hb.comp contMDiffOn_fst (fun _ hp => hp.1)).smul
      (hc.comp contMDiffOn_snd (fun _ hp => hp.2))
  refine ⟨hs.continuousOn.isOpen_inter_preimage (b.open_target.prod (C).open_target) (C).open_source, ?_⟩
  have hd : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ C (C).source := contMDiffOn_chart
  have hh := hd.comp (hs.mono inter_subset_left) inter_subset_right
  have hi : ContMDiff 𝓘(ℝ, E × F) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (id : E × F → E × F) :=
    contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
  exact (hh.comp hi.contMDiffOn (fun _ hp => hp)).contDiffOn.sub contDiffOn_const

include act in
private theorem chartAction_derivative (h : H) :
    HasFDerivAt (fun z : F => C ((h : G) • (C).symm z) - C x) (A h) (C x) := by
  let f (y : M) := (h : G) • y
  have hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ f :=
    ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, E)) (h : G)
  have hx : x ∈ (C).source := mem_chart_source F x
  have hfx : f x = x := stabilizer_fixes x h
  have hs : C x ∈ (C).target := (C).map_source hx
  have hg : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fun z : F => C (f ((C).symm z))) (C x) := by
    have hi : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (C).symm (C x) :=
      contMDiffOn_chart_symm.contMDiffAt ((C).open_target.mem_nhds hs)
    have hc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ C (f ((C).symm (C x))) := by
      rw [(C).left_inv hx, hfx]
      exact contMDiffOn_chart.contMDiffAt ((C).open_source.mem_nhds hx)
    have hfa : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ f ((C).symm (C x)) := hf _
    exact hc.comp (C x) (hfa.comp (C x) hi)
  have hdiff := (hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (fun z : F => C (f ((C).symm z))) (C x) = A h := by
    change _ = modelDerivative f x
    unfold modelDerivative mfderiv
    have hm := hf.mdifferentiable (by simp) x
    simp only [hm, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    ext u
    simp only [ContinuousLinearMap.comp_apply]
    change fderiv ℝ (fun z => C (f ((C).symm z))) (C x) u =
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, F) 𝓘(ℝ, F) x f) (extChartAt 𝓘(ℝ, F) x x) u
    simp [writtenInExtChartAt, hfx]
    rfl
  rw [he] at hdiff
  exact hdiff.sub_const (C x)

include act in
private theorem stabilizerDifferential_continuous : Continuous (A : H → F →L[ℝ] F) := by
  refine continuous_iff_continuousAt.mpr fun h => ?_
  let b := chartAt E (h : G)
  let O := (b.target ×ˢ (C).target) ∩ {p : E × F | b.symm p.1 • (C).symm p.2 ∈ (C).source}
  let f (p : E × F) := C (b.symm p.1 • (C).symm p.2) - C x
  obtain ⟨hO, hf⟩ := chartAction_contDiffOn (E := E) (F := F) x (h : G)
  have hb : (h : G) ∈ b.source := mem_chart_source E _
  have hx : x ∈ (C).source := mem_chart_source F x
  have hp : (b (h : G), C x) ∈ O := by
    refine ⟨⟨b.map_source hb, (C).map_source hx⟩, ?_⟩
    change b.symm (b (h : G)) • (C).symm (C x) ∈ (C).source
    rw [b.left_inv hb, (C).left_inv hx, stabilizer_fixes x h]
    exact hx
  let l : F →L[ℝ] E × F := (0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)
  have hcoord : ContinuousAt (fun k : H => (b (k : G), C x)) h :=
    ((b.continuousOn.continuousAt (b.open_source.mem_nhds hb)).comp
      continuous_subtype_val.continuousAt).prodMk continuousAt_const
  have hDf : ContinuousAt (fun k : H => fderiv ℝ f (b (k : G), C x)) h :=
    ((hf.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hp)).comp_of_eq hcoord rfl
  refine (hDf.clm_comp (continuousAt_const (y := l))).congr ?_
  filter_upwards [hcoord.tendsto.eventually (hO.mem_nhds hp),
    continuous_subtype_val.continuousAt.tendsto.eventually (b.open_source.mem_nhds hb)] with k hk hkb
  have hd := ((hf.contDiffAt (hO.mem_nhds hk)).differentiableAt (by simp)).hasFDerivAt
  have hl : HasFDerivAt (fun z : F => (b (k : G), z)) l (C x) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hc' := hd.comp (C x) hl
  have he : (fun z : F => f (b (k : G), z)) = fun z => C ((k : G) • (C).symm z) - C x := by
    ext z
    simp only [f, b.left_inv hkb]
  change HasFDerivAt (fun z : F => f (b (k : G), z)) _ _ at hc'
  rw [he] at hc'
  exact hc'.unique (chartAction_derivative (E := E) x k)

end Coordinates

open private partialTaylor_of_ambient from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.SmoothParameterIntegral

section Averaging

variable {E G F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [IsManifold 𝓘(ℝ, F) ∞ M] [act : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G M]
    [T2Space G]

variable (x : M)
local notation "H" => leftStabilizerValue (G := G) x
local notation "A" => stabilizerDifferential (G := G) (F := F) x
local notation "C" => (chartAt F x)

include act in
private theorem isOpen_stabilizerCore [CompactSpace H] {U : Set M} (hU : IsOpen U) :
    IsOpen {y : M | ∀ h : H, (h : G) • y ∈ U} := by
  let S := {p : H × M | (p.1 : G) • p.2 ∈ U}
  have hS : IsOpen S := hU.preimage
    ((action_continuous (E := E) (F := F) (G := G) (M := M)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨_, V, _, hV, hleft, hright, hprod⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set H))
      (isCompact_singleton (x := y)) hS (fun p hp => by
        have eq : p.2 = y := hp.2
        change (p.1 : G) • p.2 ∈ U
        rw [eq]
        exact hy p.1)
  exact ⟨V, fun z hz h => hprod (show (h, z) ∈ _ ×ˢ V from ⟨hleft (mem_univ h), hz⟩), hV, hright (mem_singleton y)⟩

include act in
private theorem exists_averagedChart [CompactSpace H] :
    ∃ (W : Set F) (a : F → F),
      IsOpen W ∧ C x ∈ W ∧ W ⊆ (C).target ∧
      ContDiffOn ℝ ∞ a W ∧ a (C x) = 0 ∧
      HasFDerivAt a (ContinuousLinearMap.id ℝ F) (C x) ∧
      ∀ (z : F), z ∈ W → ∀ h : H, (h : G) • (C).symm z ∈ (C).source ∧
        C ((h : G) • (C).symm z) ∈ W ∧
        a (C ((h : G) • (C).symm z)) = A h (a z) := by
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓘(ℝ, E)) ∞
  let μ := AN06.Groups.Haar.compactHaar H
  -- Keep every stabilizer translate inside the preferred chart.
  let U := {y : M | ∀ h : H, (h : G) • y ∈ (C).source}
  let W := (C).target ∩ (C).symm ⁻¹' U
  let f (h : H) (z : F) := A h⁻¹ (C ((h : G) • (C).symm z) - C x)
  let a (z : F) := ∫ h, f h z ∂μ
  have hx : x ∈ (C).source := mem_chart_source F x
  have hxU : x ∈ U := fun h => (stabilizer_fixes x h).symm ▸ hx
  have hU : IsOpen U := isOpen_stabilizerCore (E := E) (F := F) x (C).open_source
  have hW : IsOpen W := (C).continuousOn_symm.isOpen_inter_preimage (C).open_target hU
  have hxW : C x ∈ W := ⟨(C).map_source hx, by
    change (C).symm (C x) ∈ U
    rw [(C).left_inv hx]
    exact hxU⟩
  have hA := stabilizerDifferential_continuous (E := E) (F := F) (G := G) x
  have hjet : HasLocalPartialSmoothExtensions f W := by
    intro h z hz
    let b := chartAt E (h : G)
    let O := (b.target ×ˢ (C).target) ∩ {p : E × F | b.symm p.1 • (C).symm p.2 ∈ (C).source}
    let g (p : E × F) := C (b.symm p.1 • (C).symm p.2) - C x
    obtain ⟨hO, hg⟩ := chartAction_contDiffOn (E := E) (F := F) x (h : G)
    have hbh : (h : G) ∈ b.source := mem_chart_source E _
    have hp : (b (h : G), z) ∈ O := by
      refine ⟨⟨b.map_source hbh, hz.1⟩, ?_⟩
      change b.symm (b (h : G)) • (C).symm z ∈ (C).source
      rw [b.left_inv hbh]
      exact hz.2 h
    obtain ⟨P, N, hP, hN, hhP, hzN, hPN⟩ := isOpen_prod_iff.mp hO _ _ hp
    let D := (Subtype.val : H → G) ⁻¹' (b.source ∩ b ⁻¹' P)
    have hD : IsOpen D :=
      ((b.continuousOn.isOpen_inter_preimage b.open_source hP).preimage continuous_subtype_val)
    -- The stabilizer is a compact parameter space. Feed its continuous operator
    -- coefficient to the smooth coordinate integrand as an extra parameter.
    let d (k : H) := (b (k : G), A k⁻¹)
    have hd : ContinuousOn d D :=
      ((b.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hk => hk.1)).prodMk
        (hA.comp continuous_inv).continuousOn)
    let K := {p : (E × (F →L[ℝ] F)) × F | (p.1.1, p.2) ∈ O}
    let g' (p : (E × (F →L[ℝ] F)) × F) := p.1.2 (g (p.1.1, p.2))
    have hK : IsOpen K := hO.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hg' : ContDiffOn ℝ ∞ g' K :=
      (contDiff_snd.comp contDiff_fst).contDiffOn.clm_apply
        (hg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
          (fun _ hk => hk))
    obtain ⟨J, hJ⟩ := partialTaylor_of_ambient hd hK hg'
      (fun p hp' => hPN ⟨hp'.1.2, hp'.2⟩)
    refine ⟨D, N, (fun k t => g' (d k, t)), J, hD, ⟨hbh, hhP⟩, hN, hzN, hJ, ?_⟩
    intro k hk t _
    simp only [g', d, g, f, b.left_inv hk.1]
  obtain ⟨_, ha, hdiff⟩ :=
    GeoEleven.integral_contDiffOn_and_iteratedFDerivWithin μ (f := f) (a := fun _ => (1 : ℝ))
      hW.uniqueDiffOn hjet continuous_const
  have ha' : ContDiffOn ℝ ∞ a W := by simpa only [one_smul] using ha
  have ha0 : a (C x) = 0 := by simp [a, f, (C).left_inv hx, stabilizer_fixes]
  have hf₁ (h : H) : HasFDerivAt (f h) (ContinuousLinearMap.id ℝ F) (C x) := by
    have hf := (A h⁻¹).hasFDerivAt.comp (C x) (chartAction_derivative (E := E) x h)
    rwa [← stabilizerDifferential_mul (E := E) x, inv_mul_cancel, stabilizerDifferential_one (F := F)] at hf
  have hderiv : HasFDerivAt a (ContinuousLinearMap.id ℝ F) (C x) := by
    have hda := ((ha'.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)).hasFDerivAt
    convert hda using 1
    ext u
    obtain ⟨hi, he⟩ := hdiff 1 (C x) hxW
    simp only [one_smul] at hi he
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => F) F (fun _ => u)
    have h := congrArg ev he
    rw [← ev.integral_comp_comm hi] at h
    change iteratedFDerivWithin ℝ 1 a W (C x) (fun _ => u) =
      ∫ h, iteratedFDerivWithin ℝ 1 (f h) W (C x) (fun _ => u) ∂μ at h
    have hUd : UniqueDiffWithinAt ℝ W (C x) := hW.uniqueDiffOn _ hxW
    have hfder (h : H) : fderiv ℝ (f h) (C x) = ContinuousLinearMap.id ℝ F := (hf₁ h).fderiv
    simp only [iteratedFDerivWithin_one_apply hUd,
      fderivWithin_of_mem_nhds (hW.mem_nhds hxW), hfder,
      ContinuousLinearMap.id_apply, integral_const, probReal_univ, one_smul] at h
    exact h.symm
  refine ⟨W, a, hW, hxW, inter_subset_left, ha', ha0, hderiv, ?_⟩
  intro z hz k
  have hsource : (k : G) • (C).symm z ∈ (C).source := hz.2 k
  have hU' : (k : G) • (C).symm z ∈ U := fun h => by
    simpa only [Subgroup.coe_mul, mul_smul] using hz.2 (h * k)
  refine ⟨hsource, ⟨(C).map_source hsource, ?_⟩, ?_⟩
  · change (C).symm (C ((k : G) • (C).symm z)) ∈ U
    rw [(C).left_inv hsource]
    exact hU'
  · have hc : Continuous (fun h : H => C ((h : G) • (C).symm z) - C x) := by
      have hg : Continuous (fun h : H => (h : G) • (C).symm z) :=
        (action_continuous (E := E) (F := F) (G := G) (M := M)).comp
          (continuous_subtype_val.prodMk continuous_const)
      exact (continuousOn_univ.mp ((C).continuousOn.comp hg.continuousOn (fun h _ => hz.2 h))).sub continuous_const
    have hfi : Integrable (fun h : H => f h z) μ :=
      ((hA.comp continuous_inv).clm_apply hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ h, f h (C ((k : G) • (C).symm z)) ∂μ) = A k (∫ h, f h z ∂μ)
    rw [← (A k).integral_comp_comm hfi]
    let q (h : H) := A k (f h z)
    refine Eq.trans ?_ ((GeoEleven.C06.HaarProbability.compactHaar_measurePreserving_mul_right H k).integral_comp
      (Homeomorph.mulRight k).measurableEmbedding q)
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [f, q, (C).left_inv hsource, Subgroup.coe_mul, mul_smul]
    rw [← ContinuousLinearMap.comp_apply, ← stabilizerDifferential_mul (E := E) x,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

end Averaging


private theorem invariantBall_subset_nhds {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : LinearMap.BilinForm ℝ V) (hb : b.IsSymm) (hp : ∀ v ≠ 0, 0 < b v v)
    {U : Set V} (hU : U ∈ 𝓝 (0 : V)) :
    ∃ r : ℝ, 0 < r ∧ IsOpen {v | Real.sqrt (b v v) < r} ∧
      {v | Real.sqrt (b v v) < r} ⊆ U := by
  -- Both norms give the unique real module topology in this finite dimension.
  let t : TopologicalSpace V := inferInstance
  letI : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
  have old : t = moduleTopology ℝ V := eq_moduleTopology ℝ V
  letI C : InnerProductSpace.Core ℝ V :=
    { inner := fun v w => b v w
      conj_inner_symm := fun x y => by simpa using hb.eq y x
      re_inner_nonneg := fun v => by
        change 0 ≤ b v v
        by_cases hv : v = 0
        · simp [hv]
        · exact (hp v hv).le
      add_left := by simp
      smul_left := by simp
      definite := fun v hv => by
        by_contra hn
        exact (hp v hn).ne' hv }
  let modV : Module ℝ V := inferInstance
  let fd : FiniteDimensional ℝ V := inferInstance
  let N : NormedAddCommGroup V := C.toNormedAddCommGroup
  let NS : @NormedSpace ℝ V _ N.toSeminormedAddCommGroup :=
    @InnerProductSpace.Core.toNormedSpace ℝ V _ _ modV (inferInstance : PreInnerProductSpace.Core ℝ V)
  let t' := N.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have new : t' = moduleTopology ℝ V := by
    letI : NormedAddCommGroup V := N
    letI : NormedSpace ℝ V := NS
    letI : FiniteDimensional ℝ V := fd
    letI : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
    exact eq_moduleTopology ℝ V
  have heq : t = t' := old.trans new.symm
  have hU' : U ∈ @nhds V t' 0 := by rw [← heq]; exact hU
  letI : NormedAddCommGroup V := N
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU'
  have hop : @IsOpen V t (Metric.ball (0 : V) r) := by
    rw [heq]
    exact Metric.isOpen_ball
  have hball : Metric.ball (0 : V) r = {v | Real.sqrt (b v v) < r} := by
    ext v
    rw [Metric.mem_ball, dist_zero_right]
    rfl
  rw [hball] at hop hsub
  exact ⟨r, hr, hop, hsub⟩


open private modelLocalInverse from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse

/-- The small normal ball and its smooth equivariant map into a proper action. -/
theorem exists_normalSlice : exists_normalSliceType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hAct hProper x
  letI : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G M := hAct
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let H := leftStabilizerValue (G := G) x
  let T := orbitTangent (E := E) (F := F) (G := G) x
  let V := F ⧸ T
  letI : IsClosed (T : Set F) := T.closed_of_finiteDimensional
  letI : CompactSpace H := isCompact_iff_compactSpace.mp
    (GeoEleven.properLeftStabilizer_isCompact hProper x)
  let A := stabilizerDifferential (G := G) (F := F) x
  obtain ⟨ρ, b, j, hρ, hb, hbpos, hbinv, hj, hji⟩ :=
    exists_equivariantQuotientSection T (A := A) (stabilizerDifferential_continuous (E := E) (F := F) (G := G) x)
      (stabilizerDifferential_one (G := G) (F := F) x) (stabilizerDifferential_mul (E := E) (F := F) x)
      (fun h _ hu => stabilizerDifferential_preserves (E := E) x h hu)
  refine ⟨ρ, b, j, hρ, hb, hbpos, hbinv, hj, hji, ?_⟩
  let c := chartAt F x
  have hx : x ∈ c.source := mem_chart_source F x
  obtain ⟨W, a, hW, hxW, hWt, ha, ha0, had, hae⟩ := exists_averagedChart (E := E) (F := F) (G := G) x
  have habij : Bijective (fderiv ℝ a (c x)) := by rw [had.fderiv]; exact Function.bijective_id
  obtain ⟨d, hds, hdW, hda, hdi⟩ := modelLocalInverse hW hxW ha habij
  have hd0 : d (c x) = 0 := hda ▸ ha0
  have hdt : (0 : F) ∈ d.target := hd0 ▸ d.map_source hds
  have hdz : d.symm 0 = c x := hd0 ▸ d.left_inv hds
  -- Shrink to points whose stabilizer translates stay in the inverse chart's
  -- injectivity neighborhood, then take its image in the tangent model.
  let U := c.source ∩ c ⁻¹' d.source
  have hU : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source d.open_source
  let P := {y : M | ∀ h : H, (h : G) • y ∈ U}
  have hP : IsOpen P := isOpen_stabilizerCore (E := E) (F := F) x hU
  have hxP : x ∈ P := fun h => (stabilizer_fixes x h).symm ▸ (show x ∈ U from ⟨hx, hds⟩)
  let Z := d.source ∩ c.symm ⁻¹' P
  have hZ : IsOpen Z :=
    (c.continuousOn_symm.mono (hdW.trans hWt)).isOpen_inter_preimage d.open_source hP
  have hxZ : c x ∈ Z := ⟨hds, by
    change c.symm (c x) ∈ P
    rwa [c.left_inv hx]⟩
  let D := d '' Z
  have hD : IsOpen D := d.isOpen_image_of_subset_source hZ inter_subset_left
  have hD0 : (0 : F) ∈ D := ⟨c x, hxZ, hd0⟩
  have hDz {w : F} (hw : w ∈ D) : d.symm w ∈ Z := by
    obtain ⟨z, hz, rfl⟩ := hw
    rwa [d.left_inv hz.1]
  have hDt : D ⊆ d.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact d.map_source hz.1
  obtain ⟨r, hr, hB, hBj⟩ :=
    invariantBall_subset_nhds b hb hbpos ((hD.preimage j.continuous).mem_nhds (by simpa using hD0))
  let B : Set V := {v | Real.sqrt (b v v) < r}
  let s (v : V) := c.symm (d.symm (j v))
  have h0B : (0 : V) ∈ B := by simpa [B] using hr
  have hs0 : s 0 = x := by simp [s, hdz, c.left_inv hx]
  have hdsmooth : ContDiffOn ℝ ∞ (fun v : V => d.symm (j v)) B :=
    hdi.comp j.contDiff.contDiffOn (fun _ hv => hDt (hBj hv))
  have hct : MapsTo (fun v : V => d.symm (j v)) B c.target :=
    fun _ hv => hWt (hdW (hDz (hBj hv)).1)
  have hs : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ s B :=
    contMDiffOn_chart_symm.comp hdsmooth.contMDiffOn hct
  refine ⟨r, hr, s, hs, hs0, ?_, ?_⟩
  · have hi : HasFDerivAt d.symm (ContinuousLinearMap.id ℝ F) 0 := by
      apply d.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℝ F) hdt
      rw [hdz, hda]
      exact had
    have hi' : HasFDerivAt d.symm (ContinuousLinearMap.id ℝ F) (j 0) := by
      simpa only [map_zero] using hi
    have hsub := hi'.comp (0 : V) j.hasFDerivAt
    rw [ContinuousLinearMap.id_comp] at hsub
    have hdiff := ((hs.contMDiffAt (hB.mem_nhds h0B)).mdifferentiableAt (by simp))
    change modelDerivative (E := V) (F := F) s 0 = j
    unfold modelDerivative mfderiv
    simp only [hdiff, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    have hh : writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, F) (0 : V) s =ᶠ[𝓝 (0 : V)]
        fun v => d.symm (j v) := by
      filter_upwards [hB.mem_nhds h0B] with v hv
      simp only [writtenInExtChartAt, extChartAt_coe, modelWithCornersSelf_coe,
        id_comp, comp_apply, hs0, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, s]
      exact c.right_inv (hct hv)
    ext v
    change fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, F) (0 : V) s)
      (extChartAt 𝓘(ℝ, V) (0 : V) 0) v = j v
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    change HasFDerivAt (fun v : V => d.symm (j v)) j 0 at hsub
    rw [hh.fderiv_eq, hsub.fderiv]
  · intro h v hv
    have hrv : ρ h v ∈ B := by
      change Real.sqrt (b (ρ h v) (ρ h v)) < r
      rw [hbinv]
      exact hv
    have hZ₁ := hDz (hBj hv)
    have hZ₂ := hDz (hBj hrv)
    have hU' : (h : G) • s v ∈ U := hZ₁.2 h
    have hds₁ : d (d.symm (j v)) = j v := d.right_inv (hDt (hBj hv))
    have hds₂ : d (d.symm (j (ρ h v))) = j (ρ h v) := d.right_inv (hDt (hBj hrv))
    have he := (hae _ (hdW hZ₁.1) h).2.2
    rw [← hda, hds₁, ← hji, ← hds₂] at he
    change c.symm (d.symm (j (ρ h v))) = _
    rw [← d.injOn hU'.2 hZ₂.1 he, c.left_inv hU'.1]

end GeoEleven.C03
