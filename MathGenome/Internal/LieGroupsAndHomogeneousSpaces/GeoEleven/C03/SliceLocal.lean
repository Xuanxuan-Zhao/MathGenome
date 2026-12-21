import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SliceLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.NormalSlice
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedBundle
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.CosetPrincipal
import Batteries.Tactic.OpenPrivate

open Function Set Filter Topology TopologicalSpace MulOpposite
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.SliceLocal
open Specs.GeoEleven.SmoothActions
open Specs.GeoEleven.NormalSlice
open Specs.GeoEleven.CosetPrincipal
open Specs.GeoEleven.AssociatedBundle (Total orbitSetoid)
open Specs.GeoEleven.BundleCharts (PrincipalBundleChart)

open private chartAction_contDiffOn chartAction_derivative invariantBall_subset_nhds
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.NormalSlice
open private mfderiv_open_val from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent


set_option maxHeartbeats 1500000

private theorem smooth_of_local_lifts
    {E K F EH P Q M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace EH] {I : ModelWithCorners ℝ E EH}
    [TopologicalSpace P] [ChartedSpace EH P]
    [TopologicalSpace Q] [ChartedSpace K Q]
    [TopologicalSpace M] [ChartedSpace F M]
    {m : P → Q} {f : Q → M}
    (hl : ∀ q : Q, ∃ W : Opens Q, q ∈ W ∧ ∃ l : W → P,
      ContMDiff 𝓘(ℝ, K) I ∞ l ∧ ∀ z : W, m (l z) = z.val)
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ (f ∘ m)) :
    ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, F) ∞ f := by
  intro q
  obtain ⟨W, hq, l, hls, hlm⟩ := hl q
  apply (contMDiffAt_subtype_iff (U := W) (x := ⟨q, hq⟩)).mp
  have he : (fun z : W => f z.val) = (f ∘ m) ∘ l := funext fun z => congrArg f (hlm z).symm
  rw [he]
  exact (hf.comp hls).contMDiffAt

/-- Translate a local lift in its orbit so it passes through the given representative. -/
private theorem representativeDerivative_surjective
    {E V K G B Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [TopologicalSpace B] [ChartedSpace V B]
    [TopologicalSpace Q] [ChartedSpace K Q]
    (H : Subgroup G) [MulAction H B]
    (ha : ∀ h : H, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (fun v : B => h • v))
    (m : G × B → Q)
    (hm : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, K) ∞ m)
    (hinv : ∀ (p : G × B) (h : H), m (p.1 * h.val, h⁻¹ • p.2) = m p)
    (hr : ∀ p p' : G × B, m p = m p' →
      ∃ h : H, p.1 * h.val = p'.1 ∧ h⁻¹ • p.2 = p'.2)
    (hl : ∀ q : Q, ∃ W : Opens Q, q ∈ W ∧ ∃ l : W → G × B,
      ContMDiff 𝓘(ℝ, K) (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ∞ l ∧
      ∀ z : W, m (l z) = z.val)
    (p : G × B) : Surjective (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, K) m p) := by
  obtain ⟨W, hp, l, hls, hlm⟩ := hl (m p)
  let q : W := ⟨m p, hp⟩
  obtain ⟨h, hh₁, hh₂⟩ := hr (l q) p (hlm q)
  let t : G × B → G × B := fun z => (z.1 * h.val, h⁻¹ • z.2)
  have ht : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ∞ t :=
    (contMDiff_fst.mul contMDiff_const).prodMk ((ha h⁻¹).comp contMDiff_snd)
  have he : m ∘ (t ∘ l) = (Subtype.val : W → Q) :=
    funext fun z => (hinv (l z) h).trans (hlm z)
  have hq : (t ∘ l) q = p := Prod.ext hh₁ hh₂
  have hh := mfderiv_comp_of_eq (x := q)
    (hm.mdifferentiableAt (x := p) (by simp)) ((ht.comp hls).mdifferentiableAt (by simp)) hq
  rw [he, mfderiv_open_val, hq] at hh
  intro w
  exact ⟨mfderiv 𝓘(ℝ, K) (𝓘(ℝ, E).prod 𝓘(ℝ, V)) (t ∘ l) q w,
    (congrArg (fun D : K →L[ℝ] K => D w) hh).symm⟩

/-- Differentiate the smooth action in its second coordinate at the fixed point. -/
private theorem stabilizerDifferential_smooth
    {E G F M A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [MulAction G M]
    [ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] (x : M)
    [ChartedSpace A ↥(leftStabilizerValue (G := G) x)]
    (hinc : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, E) ∞
      (Subtype.val : ↥(leftStabilizerValue (G := G) x) → G)) :
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, F →L[ℝ] F) ∞
      (stabilizerDifferential (F := F) (G := G) x) := by
  let H := leftStabilizerValue (G := G) x
  intro h
  let a := chartAt E (h : G)
  let c := chartAt F x
  let U := (a.target ×ˢ c.target) ∩ {p : E × F | a.symm p.1 • c.symm p.2 ∈ c.source}
  let f (p : E × F) := c (a.symm p.1 • c.symm p.2) - c x
  obtain ⟨hU, hf⟩ := chartAction_contDiffOn (E := E) (F := F) x (h : G)
  have ha : (h : G) ∈ a.source := mem_chart_source E _
  have hx : x ∈ c.source := mem_chart_source F x
  have hfix : (h : G) • x = x := h.property
  have hp : (a (h : G), c x) ∈ U := by
    refine ⟨⟨a.map_source ha, c.map_source hx⟩, ?_⟩
    change a.symm (a (h : G)) • c.symm (c x) ∈ c.source
    rw [a.left_inv ha, c.left_inv hx, hfix]
    exact hx
  let L : F →L[ℝ] E × F := (0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)
  have hcoord : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, E × F) ∞
      (fun k : H => (a (k : G), c x)) h := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    have hac : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a a.source := contMDiffOn_chart
    have hfirst : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ (fun k : H => a (k : G)) h :=
      (hac.contMDiffAt (a.open_source.mem_nhds ha)).comp h (hinc h)
    have hsecond : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, F) ∞ (fun _ : H => c x) h := contMDiffAt_const
    exact hfirst.prodMk hsecond
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) (a (h : G), c x) :=
    (hf.contDiffAt (hU.mem_nhds hp)).fderiv_right (by simp)
  have hcomp : ContDiff ℝ ∞ (fun D : E × F →L[ℝ] F => D ∘L L) :=
    contDiff_id.clm_comp contDiff_const
  refine (hcomp.contMDiff.contMDiffAt.comp h
    (hdf.contMDiffAt.comp h hcoord)).congr_of_eventuallyEq ?_
  filter_upwards [hcoord.continuousAt.tendsto.eventually (hU.mem_nhds hp),
    hinc.continuous.continuousAt.tendsto.eventually (a.open_source.mem_nhds ha)] with k hk hka
  have hd := ((hf.contDiffAt (hU.mem_nhds hk)).differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt (fun z : F => (a (k : G), z)) L (c x) :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hc := hd.comp (c x) hL
  have he : (fun z : F => f (a (k : G), z)) = fun z => c ((k : G) • c.symm z) - c x := by
    ext z
    simp only [f, a.left_inv hka]
  change HasFDerivAt (fun z : F => f (a (k : G), z)) _ _ at hc
  rw [he] at hc
  exact (hc.unique (chartAction_derivative (E := E) x k)).symm


open private orbitTangent_eq from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.NormalSlice
open private leftOrbitDifferential_apply_mfderiv from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.OrbitImmersion

/-- Compare the principal quotient charts with the quotient used for the orbit immersion. -/
private theorem cosetDimension
    {E G F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [MulAction G M]
    [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, F) ∞ M]
    (hact : SmoothLeftActionValue (E := E) (G := G) (M := M) 𝓘(ℝ, F)) (x : M)
    (K : Submodule ℝ E) (c : ChartedSpace K (G ⧸ leftStabilizerValue (G := G) x))
    (hc : letI := c; IsManifold 𝓘(ℝ, K) ∞ (G ⧸ leftStabilizerValue (G := G) x))
    (hs : letI := c; SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, K)
      (QuotientGroup.mk : G → G ⧸ leftStabilizerValue (G := G) x)) :
    Module.finrank ℝ K = Module.finrank ℝ (orbitTangent (E := E) (F := F) (G := G) x) := by
  let H := leftStabilizerValue (G := G) x
  obtain ⟨ht, hsc, _, K', _, _, c', hc', hs', k, _, _, hk, _, hr⟩ :=
    exists_leftOrbitImmersion (E := E) hact x
  letI : T2Space (G ⧸ H) := ht
  letI : SecondCountableTopology (G ⧸ H) := hsc
  obtain ⟨e, _⟩ := cosetSmoothStructureUnique (E := E) H c c' ⟨hc, hs⟩ ⟨hc', hs'⟩
  let π : G → G ⧸ H := QuotientGroup.mk
  have hdim : Module.finrank ℝ K = Module.finrank ℝ K' :=
    (e.mfderivToContinuousLinearEquiv (by simp) (π 1)).toLinearEquiv.finrank_eq
  letI := c'
  let D : K' →ₗ[ℝ] F := (mfderiv 𝓘(ℝ, K') 𝓘(ℝ, F) k (π 1)).toLinearMap
  have hD : LinearMap.range D = orbitTangent (E := E) (F := F) (G := G) x := by
    apply SetLike.coe_injective
    change Set.range (fun v : K' => (show F from mfderiv 𝓘(ℝ, K') 𝓘(ℝ, F) k (π 1) v)) = _
    rw [hr 1, orbitTangent_eq]
    rfl
  rw [hdim, ← hD]
  exact (LinearEquiv.ofInjective D (hk.2 (π 1))).finrank_eq

private theorem bijective_sliceDerivative
    {E V K F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ K] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    (D : E →L[ℝ] F) (T : Submodule ℝ F) (hT : T = LinearMap.range D.toLinearMap)
    (j : V →L[ℝ] F) (P : F →ₗ[ℝ] V) (hker : LinearMap.ker P = T)
    (hj : ∀ v, P (j v) = v)
    (p : E × V →L[ℝ] K × V) (d : K × V →L[ℝ] F)
    (hformula : ∀ u, d (p u) = D u.1 + j u.2)
    (hdim : Module.finrank ℝ K + Module.finrank ℝ V = Module.finrank ℝ F) :
    Bijective d := by
  have hs : Surjective d := by
    intro y
    have hy : y - j (P y) ∈ T := by
      rw [← hker, LinearMap.mem_ker, map_sub, hj, sub_self]
    obtain ⟨u, hu⟩ := hT ▸ hy
    refine ⟨p (u, P y), ?_⟩
    rw [hformula]
    change D u + j (P y) = y
    rw [show D u = y - j (P y) from hu, sub_add_cancel]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (K × V) = Module.finrank ℝ F by rw [Module.finrank_prod, hdim])
    (f := d.toLinearMap)).mpr hs, hs⟩

open Specs.GeoEleven.AssociatedBundle (mkValue)

/-- The smooth associated slice map is a local diffeomorphism on a smaller invariant ball. -/
theorem exists_sliceLocal : exists_sliceLocalType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hact hp x
  let H := leftStabilizerValue (G := G) x
  let T := orbitTangent (E := E) (F := F) (G := G) x
  let V := F ⧸ T
  letI : IsClosed (T : Set F) := T.closed_of_finiteDimensional
  letI : NormedAddCommGroup V := inferInstanceAs (NormedAddCommGroup (F ⧸ T))
  letI : NormedSpace ℝ V := inferInstanceAs (NormedSpace ℝ (F ⧸ T))
  letI : FiniteDimensional ℝ V := inferInstanceAs (FiniteDimensional ℝ (F ⧸ T))
  letI : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
  letI : MulAction Hᵐᵒᵖ G := rightMulAction H
  letI : ContMDiffSMul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ G M := hact
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨ρ, b, j, hρ, hb, hbpos, hi, hj, _, r, hr, s, hs, hs0, hds, hseq⟩ :=
    C03.exists_normalSlice (E := E) hact hp x
  let μ : V → ℝ := fun v => Real.sqrt (b v v)
  have hμ : Continuous μ := by
    exact ((IsModuleTopology.continuous_bilinear_of_finite_left b).comp
      (continuous_id.prodMk continuous_id)).sqrt
  have hB : IsOpen (normalBall b r) := isOpen_lt hμ continuous_const
  refine ⟨ρ, b, j, hρ, hb, hbpos, hj, hi, r, hr, hB, s, hs, hs0, hds, hseq, ?_⟩
  let B : Opens V := ⟨normalBall b r, hB⟩
  let o : B := ⟨0, by change Real.sqrt (b 0 0) < r; simpa using hr⟩
  letI : MulAction H B := ballAction ρ b r hi
  let Q := Total H G B
  let m : G × B → Q := fun p => mkValue (H := H) p.1 p.2
  change localSliceConclusion x b j r o Subtype.val m (leftTranslate H) s
  have hH : IsClosed (H : Set G) := leftStabilizer_isClosed (E := E) hact x
  obtain ⟨ht, hsc, A, K, cH, cK, mH, lH, hinc, mK, hsub, hpr, _⟩ :=
    cosetPrincipalBundle (E := E) H hH
  letI : T2Space (G ⧸ H) := ht
  letI : SecondCountableTopology (G ⧸ H) := hsc
  letI : ChartedSpace A H := cH
  letI : IsManifold 𝓘(ℝ, A) ∞ H := mH
  letI : LieGroup 𝓘(ℝ, A) ∞ H := lH
  letI : ChartedSpace K (G ⧸ H) := cK
  letI : IsManifold 𝓘(ℝ, K) ∞ (G ⧸ H) := mK
  let π : G → G ⧸ H := QuotientGroup.mk
  letI : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  have hst := stabilizerDifferential_smooth (E := E) (F := F) x hinc.1.1
  let P : F →L[ℝ] V := T.mkQ.toContinuousLinearMap
  have hsmooth : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun z : H × B => (z.1 • z.2 : B).val) := by
    have hh (h : H) (v : B) : (h • v : B).val = P (stabilizerDifferential (F := F) x h (j v.val)) := by
      change ρ h v.val = T.mkQ (stabilizerDifferential (F := F) x h (j v.val))
      nth_rw 1 [← hj v.val]
      exact hρ h (j v.val)
    have he : (fun z : H × B => (z.1 • z.2 : B).val) =
        fun z => P (stabilizerDifferential (F := F) x z.1 (j z.2.val)) :=
      funext fun z => hh z.1 z.2
    rw [he]
    exact P.contDiff.contMDiff.comp ((hst.comp contMDiff_fst).clm_apply
      (j.contDiff.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd)))
  letI : ContMDiffSMul 𝓘(ℝ, A) 𝓘(ℝ, V) ∞ H B :=
    ⟨(ContMDiff.subtypeVal_comp_iff B _).mp hsmooth⟩
  classical
  let charts (q : G ⧸ H) : PrincipalBundleChart (EB := K) (EP := E) (EH := A) H π :=
    (hpr.2.2.2.2 q).choose
  obtain ⟨htQ, hscQ, cQ, hmQ, _, _, hm, hl, _⟩ :=
    AssociatedBundle.associatedBundle (EB := K) (EP := E) (EH := A) (EF := V)
      (F := B) π hpr charts (fun q => ⟨q, (hpr.2.2.2.2 q).choose_spec⟩)
  letI : ChartedSpace (K × V) Q := cQ
  letI : IsManifold 𝓘(ℝ, K × V) ∞ Q := hmQ
  letI : T2Space Q := htQ
  letI : SecondCountableTopology Q := hscQ
  have hrp (p q : G × B) (he : m p = m q) :
      ∃ h : H, p.1 * h.val = q.1 ∧ h⁻¹ • p.2 = q.2 := Quotient.exact he
  have hmp (p : G × B) (h : H) : m (p.1 * h.val, h⁻¹ • p.2) = m p := by
    symm
    exact Quotient.sound (show (orbitSetoid H).r p (p.1 * h.val, h⁻¹ • p.2) from ⟨h, rfl, rfl⟩)
  have hleft (a : G) : ContMDiff 𝓘(ℝ, K × V) 𝓘(ℝ, K × V) ∞ (leftTranslate H a : Q → Q) := by
    apply smooth_of_local_lifts (m := m) hl
    change ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, K × V) ∞
      (m ∘ fun p : G × B => (a * p.1, p.2))
    exact hm.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  let f : Q → M := Quotient.lift (fun p : G × B => p.1 • s p.2.val) (by
    rintro p q ⟨h, hg, hv⟩
    change p.1 * h.val = q.1 at hg
    have hval : q.2.val = ρ h⁻¹ p.2.val := congrArg Subtype.val hv.symm
    rw [← hg, hval, hseq h⁻¹ p.2.val p.2.property, mul_smul]
    change p.1 • s p.2.val = p.1 • (h.val • h.val⁻¹ • s p.2.val)
    rw [smul_inv_smul])
  have hfmk (g : G) (v : B) : f (m (g, v)) = g • s v.val := rfl
  have hfeq (a : G) (q : Q) : f (leftTranslate H a q) = a • f q := by
    induction q using Quotient.inductionOn with
    | _ z => exact mul_smul a z.1 (s z.2.val)
  have hsB : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ (fun v : B => s v.val) :=
    fun v => contMDiffAt_subtype_iff.mpr (hs.contMDiffAt (hB.mem_nhds v.property))
  have hfm : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞ (f ∘ m) :=
    contMDiff_fst.smul (hsB.comp contMDiff_snd)
  have hf : ContMDiff 𝓘(ℝ, K × V) 𝓘(ℝ, F) ∞ f := smooth_of_local_lifts hl hfm
  have hmprod : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, K × V) ∞ m := hm
  have hlprod : ∀ q : Q, ∃ W : Opens Q, q ∈ W ∧ ∃ l : W → G × B,
      ContMDiff 𝓘(ℝ, K × V) (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ∞ l ∧
      ∀ z : W, m (l z) = z.val := hl
  let q₀ := m (1, o)
  let D : E →L[ℝ] F := leftOrbitDifferentialValue (E := E) (G := G) 𝓘(ℝ, F) x
  let d : K × V →L[ℝ] F := mfderiv 𝓘(ℝ, K × V) 𝓘(ℝ, F) f q₀
  let p : E × V →L[ℝ] K × V :=
    mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, K × V) m (1, o)
  have hsur : Surjective p :=
    representativeDerivative_surjective H (fun h =>
      ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, A)) h) m hmprod hmp hrp hlprod (1, o)
  -- The open-ball inclusion has identity differential in the quotient model.
  have hdsB : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) (fun v : B => s v.val) o : V →L[ℝ] F) = j := by
    have hdiff : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, F) s (0 : V) :=
      (hs.contMDiffAt (hB.mem_nhds o.property)).mdifferentiableAt (by simp)
    have hh := mfderiv_comp o hdiff
      ((contMDiff_subtype_val (I := 𝓘(ℝ, V)) (U := B) (n := ∞)).mdifferentiableAt (by simp))
    ext w
    have hh' := congrArg (fun L : V →L[ℝ] F => L w) hh
    change _ = (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) s 0 : V →L[ℝ] F)
      ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : B → V) o : V →L[ℝ] V) w) at hh'
    rw [mfderiv_open_val] at hh'
    exact hh'.trans (congrArg (fun L : V →L[ℝ] F => L w) hds)
  have hsum (u : E × V) : d (p u) = D u.1 + j u.2 := by
    have hchain := mfderiv_comp ((1 : G), o)
      (hf.mdifferentiableAt (by simp)) (hmprod.mdifferentiableAt (by simp))
    have hpartial := mfderiv_prod_eq_add_apply (v := u)
      (hfm.mdifferentiableAt (x := ((1 : G), o)) (by simp))
    have h₁ : (fun g : G => (f ∘ m) (g, o)) = leftOrbitMapValue x :=
      funext fun g => by rw [comp_apply, hfmk]; change g • s 0 = g • x; rw [hs0]
    have h₂ : (fun v : B => (f ∘ m) (1, v)) = fun v : B => s v.val :=
      funext fun v => (hfmk 1 v).trans (one_smul G _)
    change d (p u) = _
    have hchain' := congrArg (fun L : E × V →L[ℝ] F => L u) hchain
    rw [← show (mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) (f ∘ m) (1, o) u : F) =
      d (p u) from hchain']
    rw [hpartial, h₁, h₂, hdsB]
    exact congrArg (· + j u.2) (leftOrbitDifferential_apply_mfderiv (E := E) x u.1).symm
  have hT : T = LinearMap.range D.toLinearMap := by
    ext y
    constructor
    · rintro ⟨w, ⟨u, rfl⟩, hu⟩
      exact ⟨u, hu⟩
    · rintro ⟨u, rfl⟩
      exact ⟨D u, ⟨u, rfl⟩, rfl⟩
  have hdim : Module.finrank ℝ K + Module.finrank ℝ V = Module.finrank ℝ F := by
    rw [cosetDimension hact x K cK mK hsub, add_comm]
    exact T.finrank_quotient_add_finrank
  have hbij : Bijective d := bijective_sliceDerivative D T hT j P.toLinearMap T.ker_mkQ hj p d hsum hdim
  -- Identify the tangent quotient by descending the derivative of the representative map.
  let R := LinearMap.ker D.toLinearMap
  let L₁ := p.toLinearMap.comp (LinearMap.inl ℝ E V)
  have hL₁ : R ≤ LinearMap.ker L₁ := by
    intro u hu
    apply LinearMap.mem_ker.mpr
    change p (u, 0) = 0
    apply hbij.1
    have hu' : D u = 0 := hu
    rw [hsum, hu', map_zero, add_zero, map_zero]
  let L : (E ⧸ R) × V →ₗ[ℝ] K × V :=
    (R.liftQ L₁ hL₁).coprod (p.toLinearMap.comp (LinearMap.inr ℝ E V))
  have hL (u : E) (v : V) : L (R.mkQ u, v) = p (u, v) := by
    change p (u, 0) + p (0, v) = p (u, v)
    rw [← map_add]
    simp
  have hLbij : Bijective L := by
    constructor
    · apply (injective_iff_map_eq_zero L).mpr
      rintro ⟨a, v⟩ hz
      obtain ⟨u, rfl⟩ := R.mkQ_surjective a
      rw [hL] at hz
      have hdv := hsum (u, v)
      rw [hz, map_zero] at hdv
      have hDuT : D u ∈ T := hT.symm ▸ (show D u ∈ LinearMap.range D.toLinearMap from ⟨u, rfl⟩)
      have hDu : P (D u) = 0 := (LinearMap.mem_ker.mp (T.ker_mkQ.symm ▸ hDuT))
      have hv : v = 0 := by
        have h := congrArg P hdv
        rw [map_zero, map_add, hDu, show P (j v) = v from hj v, zero_add] at h
        exact h.symm
      have hu : D u = 0 := by simpa [hv] using hdv.symm
      have hu' : R.mkQ u = 0 := LinearMap.mem_ker.mp (R.ker_mkQ.symm ▸ (show u ∈ R from hu))
      exact Prod.ext hu' hv
    · intro w
      obtain ⟨⟨u, v⟩, hw⟩ := hsur w
      exact ⟨(R.mkQ u, v), (hL u v).trans hw⟩
  let e₀ := LinearEquiv.ofBijective L hLbij
  have hR : (R : Set E) = Specs.GeoEleven.ClosedDirections.directionsValue H :=
    leftOrbitDifferential_ker (E := E) hact x
  refine ⟨htQ, hscQ, K, cQ, hmQ, hmprod, hlprod, hleft, f, hf, hfmk, hfeq,
    ⟨hbij, hsur, hsum, hR, e₀, hL⟩, ?_⟩
  -- Shrink inside the source of one inverse chart, then use left translations.
  obtain ⟨⟨e, heq, he⟩, _⟩ := localInverse (f := f) (x := q₀) hf hbij
  let N : Opens Q := ⟨e.source, e.open_source⟩
  have hpre : m ⁻¹' (N : Set Q) ∈ 𝓝 ((1 : G), o) :=
    hmprod.continuous.continuousAt (N.isOpen.mem_nhds heq)
  obtain ⟨O, W, hO, h1, hW, ho, hOW⟩ := mem_nhds_prod_iff'.mp hpre
  have hvW : Subtype.val '' W ∈ 𝓝 (0 : V) := by
    apply (hB.isOpenEmbedding_subtypeVal.isOpenMap W hW).mem_nhds
    exact ⟨o, ho, rfl⟩
  obtain ⟨δ₀, hδ₀, _, hδW⟩ := invariantBall_subset_nhds b hb hbpos hvW
  let δ := min δ₀ r
  have hmem (g : G) (hg : g ∈ O) (v : B) (hv : v.val ∈ normalBall b δ) : m (g, v) ∈ N := by
    have hv' : v.val ∈ normalBall b δ₀ := by
      change Real.sqrt (b v.val v.val) < δ at hv
      change Real.sqrt (b v.val v.val) < δ₀
      exact lt_of_lt_of_le hv (min_le_left _ _)
    obtain ⟨w, hw, hwv⟩ := hδW hv'
    exact hOW ⟨hg, (Subtype.ext hwv : w = v) ▸ hw⟩
  refine ⟨N, ⟨O, hO⟩, δ, heq, h1, lt_min hδ₀ hr, min_le_right _ _, ?_, hmem, ?_⟩
  · intro y hy z hz h
    exact e.injOn hy hz ((he hy).symm.trans (h.trans (he hz)))
  · intro g v hv
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, K × V) 𝓘(ℝ, F) ∞ f (m (1, v)) :=
      ⟨e, hmem 1 h1 v hv, he⟩
    let a : Q ≃ₘ⟮𝓘(ℝ, K × V), 𝓘(ℝ, K × V)⟯ Q :=
      { toFun := leftTranslate H g⁻¹
        invFun := leftTranslate H g
        left_inv := by
          intro q
          induction q using Quotient.inductionOn with
          | _ z =>
            change m (g * (g⁻¹ * z.1), z.2) = m z
            rw [mul_inv_cancel_left]
        right_inv := by
          intro q
          induction q using Quotient.inductionOn with
          | _ z =>
            change m (g⁻¹ * (g * z.1), z.2) = m z
            rw [inv_mul_cancel_left]
        contMDiff_toFun := hleft _
        contMDiff_invFun := hleft _ }
    let aM : M ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ M := Diffeomorph.smul 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g
    have ha : a (m (g, v)) = m (1, v) := by
      change m (g⁻¹ * g, v) = m (1, v)
      rw [inv_mul_cancel]
    have heqf : (aM : M → M) ∘ f ∘ a = f := by
      funext q
      change g • f (leftTranslate H g⁻¹ q) = f q
      rw [hfeq, smul_inv_smul]
    have hl₁ := a.isLocalDiffeomorph (m (g, v))
    rw [← ha] at hloc
    have hl₂ := IsLocalDiffeomorphAt.comp 𝓘(ℝ, F) M hloc (aM.isLocalDiffeomorph (f (a (m (g, v)))))
    simpa only [comp_assoc, heqf] using IsLocalDiffeomorphAt.comp 𝓘(ℝ, F) M hl₁ hl₂

end GeoEleven
