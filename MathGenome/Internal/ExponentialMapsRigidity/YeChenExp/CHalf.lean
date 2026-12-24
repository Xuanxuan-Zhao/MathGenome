import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHalf
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CQuarterTurn
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInfiniteStep
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRotationDensity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CVertical
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPullback
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set Function MeasureTheory Metric
open scoped ENNReal Topology YeChenExp

namespace YeChenExp

open Specs.YeChenExp.CLogStep
open private pullback_eqOn_of_eqOn chart_nonzero component_nonconstant ae_precomp from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
open private entire_invariant_iterate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CQuarterTurn
open private logCoordinate logCoordinate_mem eventual_radius from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLogStep

private theorem open_depthHalfPlane : IsOpen depthHalfPlane :=
  depth_cayley_spec.1.1

private theorem log_chart_regular {D : Set ℂ} {φ inv : ℂ → ℂ} {z V : ℂ}
    (h : D12Complex.BiholomorphicPair D 𝔻 φ inv)
    (hδ : 0 < depthDelta φ z) (hV : V ∈ depthHalfPlane) :
    deriv (depthLogChart φ inv z) V ≠ 0 := by
  let e := logCoordinate φ z
  have he : e V ∈ 𝔻 := logCoordinate_mem hδ hV
  have hn : deriv inv (e V) ≠ 0 :=
    chart_nonzero (g := φ)
      ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩ he
  have hex : HasDerivAt e (e V * -(depthDelta φ z : ℂ)) V := by
    have hlin := ((hasDerivAt_id V).const_mul (depthDelta φ z : ℂ)).const_sub
      ((depthAngle φ z : ℂ) * Complex.I)
    change HasDerivAt (fun W => Complex.exp ((depthAngle φ z : ℂ) * Complex.I -
      (depthDelta φ z : ℂ) * W)) (e V * -(depthDelta φ z : ℂ)) V
    simpa [e, logCoordinate] using hlin.cexp
  change deriv (inv ∘ e) V ≠ 0
  rw [deriv_comp V (h.2.1.2 _ he) hex.differentiableAt, hex.deriv]
  exact mul_ne_zero hn (mul_ne_zero (Complex.exp_ne_zero _)
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hδ.ne')))

private theorem log_chart_pullback_limit {l : Filter ℕ} [l.NeBot] {D : ℕ → Set ℂ}
    {φ inv : ℕ → ℂ → ℂ} {H : ℕ → ℝ} {z : ℕ → ℂ} {μ ν : ℂ → ℂ}
    (hD : DepthDiskFamily l D φ inv H) (hz : ∀ n, z n ∈ D n)
    (hρ : Tendsto (fun n => depthRadius (φ n) (z n)) l (𝓝 1))
    (hν : DepthFieldLimit l (fun n => depthNormalizedChart (φ n) (inv n) (z n)) μ ν) :
    LocallyL1ConvergesOn l (fun _ => depthHalfPlane) depthHalfPlane
      (fun n => pullback (depthLogChart (φ n) (inv n) (z n)) μ) (pullback depthCayley ν) := by
  let C n := logarithmicCayley (φ n) (z n)
  let Λ n := depthLogChart (φ n) (inv n) (z n)
  let ψ n := depthNormalizedChart (φ n) (inv n) (z n)
  obtain ⟨hformula, hunif⟩ := logarithmic_normalization hD (Eventually.of_forall hz) hρ
  have hΛ := (hunif isCompact_empty (empty_subset depthHalfPlane)).2.mono fun _ h => h.2
  have he : ∀ᶠ n in l, D12Complex.HolomorphicOn depthHalfPlane (C n) ∧
      EqOn (pullback (C n) (pullback (ψ n) μ)) (pullback (Λ n) μ) depthHalfPlane := by
    filter_upwards [hformula, hΛ] with n hn hLn
    obtain ⟨j, hj⟩ := (depth_normalizedChart_spec (hD.1 n) (hz n)).1
    have hm : MapsTo (C n) depthHalfPlane 𝔻 := fun V hV => (hn.2.2 V hV).1
    have heq : EqOn (ψ n ∘ C n) (Λ n) depthHalfPlane := fun V hV => (hn.2.2 V hV).2.1
    have heq' : EqOn (j ∘ Λ n) (C n) depthHalfPlane := by
      intro V hV
      change j (Λ n V) = C n V
      rw [← heq hV]
      exact hj.2.2.2.2.1 (hm hV)
    have hCn : D12Complex.HolomorphicOn depthHalfPlane (C n) := by
      refine ⟨open_depthHalfPlane, fun V hV => ?_⟩
      have hmem : Λ n V ∈ D n := heq hV ▸ hj.2.2.1 (hm hV)
      exact ((hj.2.1.2 _ hmem).comp V (hLn.2 V hV)).congr_of_eventuallyEq
        (Eventually.mono (open_depthHalfPlane.mem_nhds hV) fun _ hw => (heq' hw).symm)
    refine ⟨hCn, fun V hV => ?_⟩
    exact (pullback_comp _ _ _ _ μ hCn hj.1 hm hV).symm.trans
      (pullback_eqOn_of_eqOn open_depthHalfPlane heq hV)
  have hhol : Specs.YeChenExp.Limits.HolomorphicConvergesOn l (fun _ => depthHalfPlane)
      depthHalfPlane C depthCayley :=
    ⟨depth_cayley_spec.1, he.mono fun _ h => h.1,
      fun K hK hKH => ⟨Eventually.of_forall fun _ => hKH, (hunif hK hKH).1⟩⟩
  have hconv := pullback_locallyL1_of_conformal l _ _ _ _ C depthCayley _ ν
    hhol (fun _ hV => chart_nonzero depth_cayley_spec hV)
    depth_cayley_spec.2.1.1 depth_cayley_spec.2.2.1 hν.1
  intro K hK hKH
  obtain ⟨hm, hi, ht⟩ := hconv hK hKH
  have hae : ∀ᶠ n in l, pullback (C n) (pullback (ψ n) μ)
      =ᵐ[planeArea.restrict K] pullback (Λ n) μ :=
    he.mono fun _ hn => (ae_restrict_iff' hK.measurableSet).2
      (Eventually.of_forall fun _ hw => hn.2 (hKH hw))
  refine ⟨hm, ?_, ht.congr' ?_⟩
  · filter_upwards [hi, hae] with n hn hneq
    exact ⟨hn.1, hn.2.congr hneq⟩
  · filter_upwards [hae] with n hn
    exact integral_congr_ae (hn.mono fun V hV => congrArg (fun v => ‖v - pullback depthCayley ν V‖) hV)

private def verticalTranslation (t : ℝ) (V : ℂ) : ℂ := V + (t : ℂ) * Complex.I

private theorem translation_maps (t : ℝ) :
    MapsTo (verticalTranslation t) depthHalfPlane depthHalfPlane := by
  intro V hV
  simpa [verticalTranslation, depthHalfPlane, Specs.YeChenExp.CDepthDef.depthHalfPlane,
    Complex.add_re, Complex.mul_re] using hV

private theorem holomorphic_translation (t : ℝ) :
    D12Complex.HolomorphicOn depthHalfPlane (verticalTranslation t) :=
  ⟨open_depthHalfPlane, fun V _ => (hasDerivAt_id V |>.add_const ((t : ℂ) * Complex.I)).differentiableAt⟩

@[simp] private theorem deriv_translation (t : ℝ) (V : ℂ) :
    deriv (verticalTranslation t) V = 1 :=
  (hasDerivAt_id V |>.add_const ((t : ℂ) * Complex.I)).deriv

@[simp] private theorem pullback_translation (t : ℝ) (v : ℂ → ℂ) (V : ℂ) :
    pullback (verticalTranslation t) v V = v (verticalTranslation t V) := by
  simp [Specs.YeChenExp.Field.pullback]

private theorem translation_invariance_of_log_lifts {l : Filter ℕ} [l.NeBot]
    {f μ v : ℂ → ℂ} {u : ℕ → ℕ} {Λ L : ℕ → ℂ → ℂ} {t : ℝ}
    (hf : Differentiable ℂ f) (hμ : InvariantCoefficient f μ)
    (hΛ : ∀ᶠ n in l, D12Complex.HolomorphicOn depthHalfPlane (Λ n) ∧
      ∀ V ∈ depthHalfPlane, deriv (Λ n) V ≠ 0)
    (hL : LogLift l f u Λ L)
    (ht : ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
      TendstoUniformlyOn L (verticalTranslation t) l K)
    (hconv : LocallyL1ConvergesOn l (fun _ => depthHalfPlane) depthHalfPlane
      (fun n => pullback (Λ n) μ) v) :
    pullback (verticalTranslation t) v =ᵐ[planeArea.restrict depthHalfPlane] v := by
  let A (n : ℕ) := {V ∈ depthHalfPlane | L n V ∈ depthHalfPlane ∧
    DifferentiableAt ℂ (L n) V ∧ (f^[u n]) (Λ n V) = Λ n (L n V)}
  let O (n : ℕ) := interior (A n)
  have hO (n : ℕ) : O n ⊆ depthHalfPlane := fun V hV => (interior_subset (s := A n) hV).1
  have hLhol (n : ℕ) : D12Complex.HolomorphicOn (O n) (L n) :=
    ⟨isOpen_interior, fun _ hV => (interior_subset (s := A n) hV).2.2.1⟩
  have hcompact {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ depthHalfPlane) :
      ∀ᶠ n in l, K ⊆ O n := by
    obtain ⟨e, he, hsub⟩ := hK.exists_cthickening_subset_open open_depthHalfPlane hKH
    have hc : IsCompact (cthickening e K) := hK.cthickening
    filter_upwards [hL hc hsub] with n hn
    have hsubA : cthickening e K ⊆ A n := fun V hV => ⟨hsub hV, hn V hV⟩
    exact (self_subset_thickening he K).trans
      ((thickening_subset_interior_cthickening e K).trans (interior_mono hsubA))
  have hhol : Specs.YeChenExp.Limits.HolomorphicConvergesOn l O depthHalfPlane L
      (verticalTranslation t) :=
    ⟨holomorphic_translation t, Eventually.of_forall hLhol,
      fun K hK hKH => ⟨hcompact hK hKH, ht hK hKH⟩⟩
  have hpb := pullback_locallyL1_of_conformal l O (fun _ => depthHalfPlane) depthHalfPlane
    depthHalfPlane L (verticalTranslation t) (fun n => pullback (Λ n) μ) v hhol
    (fun V _ => by simp) open_depthHalfPlane (translation_maps t) hconv
  refine ae_invariance_of_locallyL1 l O _ _ _ L _ _ v open_depthHalfPlane Subset.rfl hconv hpb ?_
  filter_upwards [hΛ] with n hn
  have hΛO : D12Complex.HolomorphicOn (O n) (Λ n) :=
    ⟨isOpen_interior, fun V hV => hn.1.2 V (hO n hV)⟩
  have hchain : EqOn (pullback (L n) (pullback (Λ n) μ))
      (pullback (Λ n) (pullback (f^[u n]) μ)) (O n) := by
    intro V hV
    have heq : EqOn (Λ n ∘ L n) (f^[u n] ∘ Λ n) (O n) :=
      fun _ hw => (interior_subset (s := A n) hw).2.2.2.symm
    exact (pullback_comp _ _ _ _ μ (hLhol n) hn.1
      (fun _ hw => (interior_subset (s := A n) hw).2.1) hV).symm.trans
      ((pullback_eqOn_of_eqOn isOpen_interior heq hV).trans
        (pullback_comp _ univ _ _ μ hΛO ⟨isOpen_univ, fun w _ => hf.iterate (u n) w⟩
          (mapsTo_univ _ _) hV))
  have hae := pullback_congr_ae (O n) univ (Λ n) _ μ hΛO
    (component_nonconstant isOpen_interior (fun V hV => hn.2 V (hO n hV)))
    MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _)
    (ae_restrict_of_ae (entire_invariant_iterate hf hμ (u n)))
  rw [inter_eq_left.mpr (hO n)]
  have heq : pullback (L n) (pullback (Λ n) μ)
      =ᵐ[planeArea.restrict (O n)] pullback (Λ n) (pullback (f^[u n]) μ) :=
    (ae_restrict_iff' isOpen_interior.measurableSet).2 (Eventually.of_forall fun _ hw => hchain hw)
  exact heq.trans hae

private theorem vertical_add_apply (s t : ℝ) (V : ℂ) :
    verticalTranslation t (verticalTranslation s V) = verticalTranslation (s + t) V := by
  simp [verticalTranslation, add_mul, add_assoc]

private def verticalPeriods (v : ℂ → ℂ) : AddSubgroup ℝ where
  carrier := {t | ∀ᵐ V ∂planeArea.restrict depthHalfPlane, v (verticalTranslation t V) = v V}
  zero_mem' := by
    change ∀ᵐ V ∂planeArea.restrict depthHalfPlane, v (verticalTranslation 0 V) = v V
    simp [verticalTranslation]
  add_mem' := by
    intro s t hs ht
    change ∀ᵐ V ∂planeArea.restrict depthHalfPlane,
      v (verticalTranslation (s + t) V) = v V
    have h := ae_precomp (holomorphic_translation s)
      (component_nonconstant open_depthHalfPlane (by simp))
      open_depthHalfPlane.measurableSet.nullMeasurableSet (translation_maps s) ht
    filter_upwards [h, hs] with V hV hVs
    exact (congrArg v (vertical_add_apply s t V).symm).trans (hV.trans hVs)
  neg_mem' := by
    intro t ht
    change ∀ᵐ V ∂planeArea.restrict depthHalfPlane, v (verticalTranslation (-t) V) = v V
    have h := ae_precomp (holomorphic_translation (-t))
      (component_nonconstant open_depthHalfPlane (by simp))
      open_depthHalfPlane.measurableSet.nullMeasurableSet (translation_maps (-t)) ht
    filter_upwards [h] with V hV
    simpa [vertical_add_apply, verticalTranslation] using hV.symm

private theorem mem_verticalPeriods {v : ℂ → ℂ} {t : ℝ} :
    t ∈ verticalPeriods v ↔
      pullback (verticalTranslation t) v =ᵐ[planeArea.restrict depthHalfPlane] v := by
  change (∀ᵐ V ∂planeArea.restrict depthHalfPlane, _ = _) ↔ _
  simp [Filter.EventuallyEq]

private theorem dense_periods_of_differences {v : ℂ → ℂ} {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hirr : Irrational (A / B)) (hc : c ≠ 0)
    (h : ∀ m j : ℕ, c * (m * A - j * B) ∈ verticalPeriods v) :
    Dense (verticalPeriods v : Set ℝ) := by
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  let S : Set ℝ := {x | ∃ m j : ℕ, 0 < m ∧ 0 < j ∧ x = (m : ℝ) * A - (j : ℝ) * B}
  have hS : Dense S := positiveDifferencesDense A B hA hB hirr
  obtain ⟨x, hx⟩ := hUne
  have hh : IsOpen ((fun y => c * y) ⁻¹' U) := hU.preimage (continuous_const.mul continuous_id)
  have hn : ((fun y => c * y) ⁻¹' U).Nonempty := ⟨x / c, by
    change c * (x / c) ∈ U
    rwa [mul_div_cancel₀ _ hc]⟩
  obtain ⟨y, hyU, hyS⟩ := hS.inter_open_nonempty _ hh hn
  obtain ⟨m, j, _, _, rfl⟩ := hyS
  exact ⟨_, hyU, h m j⟩

private theorem affine_after_cayley {ν : ℂ → ℂ} {G : AddSubgroup ℝ} (hG : Dense (G : Set ℝ))
    (hinv : ∀ t ∈ G, pullback (verticalTranslation t) (pullback depthCayley ν)
      =ᵐ[planeArea.restrict depthHalfPlane] pullback depthCayley ν)
    (Q : ℂ → ℂ) (ω : ℂ) (hQ : UnivalentOn 𝔻 Q) (hω : ‖ω‖ = 1)
    (heq : EqOn ν (fun w => ω * (starRingEnd ℂ (deriv Q w) / deriv Q w)) 𝔻) :
    ∃ A B : ℂ, EqOn (Q ∘ depthCayley) (fun V => A * V + B) depthHalfPlane := by
  let R := Q ∘ depthCayley
  let v := pullback depthCayley ν
  have hC := depth_cayley_spec
  have hR : UnivalentOn depthHalfPlane R :=
    ⟨⟨open_depthHalfPlane, fun V hV =>
      (hQ.1.2 _ (hC.2.2.1 hV)).comp V (hC.1.2 V hV)⟩,
      hQ.2.comp hC.2.2.2.2.1.injOn hC.2.2.1⟩
  let w (V : ℂ) := ω * (starRingEnd ℂ (deriv R V) / deriv R V)
  have hEq : EqOn v w depthHalfPlane := by
    intro V hV
    change pullback depthCayley ν V = ω * (starRingEnd ℂ (deriv R V) / deriv R V)
    rw [show deriv R V = deriv Q (depthCayley V) * deriv depthCayley V from
      deriv_comp V (hQ.1.2 _ (hC.2.2.1 hV)) (hC.1.2 V hV)]
    simp [Specs.YeChenExp.Field.pullback, heq (hC.2.2.1 hV), map_mul,
      mul_div_mul_comm, mul_assoc]
  have hh : ∀ t ∈ G, pullback (verticalTranslation t) w
      =ᵐ[planeArea.restrict depthHalfPlane] w := by
    intro t ht
    have hae := (ae_restrict_iff' open_depthHalfPlane.measurableSet).mp (hinv t ht)
    refine (ae_restrict_iff' open_depthHalfPlane.measurableSet).2 ?_
    filter_upwards [hae] with V hV hmem
    rw [pullback_translation, ← hEq hmem, ← hEq (translation_maps t hmem)]
    simpa using hV hmem
  obtain ⟨A, B, hAffine⟩ := affine_of_vertical_translation_invariance 1 (Or.inl rfl) R ω G
    (by simpa only [one_mul, depthHalfPlane, Specs.YeChenExp.CDepthDef.depthHalfPlane] using hR)
    hω hG (by
      intro t ht
      simp only [one_mul]
      change pullback (verticalTranslation t) w =ᵐ[planeArea.restrict depthHalfPlane] w
      exact hh t ht)
  exact ⟨A, B, fun V hV => hAffine (by
    change 0 < 1 * V.re
    change 0 < V.re at hV
    simpa only [one_mul] using hV)⟩

private theorem angular_precludes_limit {ν : ℂ → ℂ} {s ω v : ℂ}
    (hω : ‖ω‖ = 1)
    (hangle : Tendsto (fun ζ : ℂ => ν (s + ζ) - ω * (ζ / (‖ζ‖ : ℂ)))
      (𝓝[≠] 0) (𝓝 0))
    (hlim : Tendsto (fun ζ : ℂ => ν (s + ζ)) (𝓝[≠] 0) (𝓝 v)) : False := by
  have hneg : Tendsto (fun ζ : ℂ => -ζ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (continuousAt_neg (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds,
      Eventually.mono
        (self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({(0 : ℂ)} : Set ℂ)ᶜ))
        (fun ζ hζ => neg_ne_zero.mpr hζ)⟩
  let d (ζ : ℂ) := ω * (ζ / (‖ζ‖ : ℂ))
  have hodd (ζ : ℂ) : d (-ζ) = -d ζ := by simp [d, neg_div, mul_neg]
  have hp : Tendsto d (𝓝[≠] 0) (𝓝 v) := by
    have hh := hlim.sub hangle
    rw [sub_zero] at hh
    exact hh.congr (fun ζ => by dsimp [d]; ring)
  have hm : Tendsto d (𝓝[≠] 0) (𝓝 (-v)) := by
    have hh := (hp.comp hneg).neg
    exact hh.congr (fun ζ => by change -d (-ζ) = d ζ; rw [hodd, neg_neg])
  have hz : v = 0 := by
    have hh := tendsto_nhds_unique hp hm
    linear_combination hh / 2
  have hnorm : (fun ζ => ‖d ζ‖) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin (s := ({(0 : ℂ)} : Set ℂ)ᶜ)] with ζ hζ
    simp [d, hω, norm_ne_zero_iff.mpr (show ζ ≠ 0 from hζ)]
  have hzero : Tendsto (fun ζ => ‖d ζ‖) (𝓝[≠] 0) (𝓝 0) := by simpa [hz] using hp.norm
  exact zero_ne_one (tendsto_nhds_unique hzero
    ((tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℝ)) (𝓝[≠] 0) (𝓝 1)).congr' hnorm.symm))

private theorem regular_of_dense_vertical_periods {ν : ℂ → ℂ} {G : AddSubgroup ℝ}
    (hν : DepthAngularField ν) (hG : Dense (G : Set ℝ))
    (hinv : ∀ t ∈ G, pullback (verticalTranslation t) (pullback depthCayley ν)
      =ᵐ[planeArea.restrict depthHalfPlane] pullback depthCayley ν) :
    ContinuousOn ν 𝔻 ∧ ∀ w ∈ 𝔻, ‖ν w‖ = 1 := by
  let C := depthCayley
  let J (w : ℂ) := (1 + w) / (1 - w)
  let v := pullback C ν
  let P (V : ℂ) := starRingEnd ℂ (deriv C V) / deriv C V
  have hC : D12Complex.BiholomorphicPair depthHalfPlane 𝔻 C J := depth_cayley_spec
  have hCc : ContinuousOn C depthHalfPlane := fun V hV => (hC.1.2 V hV).continuousAt.continuousWithinAt
  obtain ⟨S, hSD, hdS, hreg, hsing⟩ := hν
  have hPc {V : ℂ} (hV : V ∈ depthHalfPlane) : ContinuousAt P V := by
    have hD : DifferentiableOn ℂ C depthHalfPlane :=
      fun W hW => (hC.1.2 W hW).differentiableWithinAt
    have ha := ((hD.analyticOnNhd open_depthHalfPlane).deriv V hV).continuousAt
    exact (Complex.continuous_conj.continuousAt.comp ha).div ha (chart_nonzero hC hV)
  have hvc {V : ℂ} (hV : V ∈ depthHalfPlane) (hVS : C V ∉ S) : ContinuousAt v V := by
    have hm := hC.2.2.1 hV
    have hc := ((hreg (C V) ⟨hm, hVS⟩).1.continuousAt (hC.2.1.1.mem_nhds hm)).comp
      (hC.1.2 V hV).continuousAt
    exact hc.mul (hPc hV)
  have hEmpty : S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    let V := J s
    have hV : V ∈ depthHalfPlane := hC.2.2.2.1 (hSD hs)
    have hCV : C V = s := hC.2.2.2.2.2 (hSD hs)
    obtain ⟨U, hU, heq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdS s hs
    have hsU : s ∈ U := by
      have h : s ∈ U ∩ S := heq.symm ▸ mem_singleton s
      exact h.1
    let W := depthHalfPlane ∩ C ⁻¹' U
    have hW : IsOpen W := hCc.isOpen_inter_preimage open_depthHalfPlane hU
    have hVW : V ∈ W := ⟨hV, by simpa only [mem_preimage, hCV] using hsU⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW V hVW
    obtain ⟨t, ht, htG⟩ := hG.inter_open_nonempty (Ioo 0 r) isOpen_Ioo (nonempty_Ioo.mpr hr)
    have hTV : verticalTranslation t V ∈ W \ {V} := by
      refine ⟨hball ?_, ?_⟩
      · simpa [verticalTranslation, mem_ball, dist_eq_norm, norm_mul, Complex.norm_real,
          abs_of_pos ht.1] using ht.2
      · intro hh
        have htzero : (t : ℂ) * Complex.I = 0 := by
          have h : V + (t : ℂ) * Complex.I = V + 0 := by simpa [verticalTranslation] using hh
          exact add_left_cancel h
        exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne') Complex.I_ne_zero) htzero
    let W' := W \ {V}
    have hW' : IsOpen W' := hW.sdiff isClosed_singleton
    have hregular {X : ℂ} (hX : X ∈ W') : C X ∉ S := by
      intro hXS
      have hmem : C X ∈ U ∩ S := ⟨hX.1.2, hXS⟩
      rw [heq, mem_singleton_iff, ← hCV] at hmem
      exact hX.2 (hC.2.2.2.2.1.injOn hX.1.1 hV hmem)
    have hTv : Continuous (verticalTranslation t) := continuous_id.add continuous_const
    let E := W' ∩ (verticalTranslation t) ⁻¹' W'
    have hE : IsOpen E := hW'.inter (hW'.preimage hTv)
    have hEH : E ⊆ depthHalfPlane := fun _ hX => hX.1.1.1
    have hEa : (v ∘ verticalTranslation t) =ᵐ[planeArea.restrict E] v := by
      apply ae_restrict_of_ae_restrict_of_subset hEH
      simpa only [Filter.EventuallyEq, Function.comp_apply, pullback_translation] using hinv t htG
    have hEeq : EqOn (v ∘ verticalTranslation t) v E :=
      Measure.eqOn_open_of_ae_eq hEa hE
        (fun X hX => ((hvc hX.2.1.1 (hregular hX.2)).comp hTv.continuousAt).continuousWithinAt)
        (fun X hX => (hvc hX.1.1.1 (hregular hX.1)).continuousWithinAt)
    have hEn : ∀ᶠ X in 𝓝[≠] V, X ∈ E := by
      have hN : (verticalTranslation t) ⁻¹' W' ∈ 𝓝 V :=
        ((hW'.preimage hTv).mem_nhds hTV)
      filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hVW),
        nhdsWithin_le_nhds hN, self_mem_nhdsWithin (s := ({V} : Set ℂ)ᶜ)] with X hx htx hne
      exact ⟨⟨hx, hne⟩, htx⟩
    have hvlim : Tendsto v (𝓝[≠] V) (𝓝 (v (verticalTranslation t V))) :=
      (((hvc hTV.1.1 (hregular hTV)).comp hTv.continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds).congr' (hEn.mono fun _ hX => hEeq hX)
    have hPn : P V ≠ 0 := by
      have hn := chart_nonzero hC hV
      exact div_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hn) hn
    have hlift : Tendsto (fun ζ : ℂ => J (s + ζ)) (𝓝[≠] 0) (𝓝[≠] V) := by
      have hadd := (hasDerivAt_id (0 : ℂ)).const_add s
      have hJd : HasDerivAt J (deriv J s) (s + (0 : ℂ)) := by
        simpa using (hC.2.1.2 s (hSD hs)).hasDerivAt
      have hd := hJd.comp (0 : ℂ) hadd
      have hJn : deriv J s ≠ 0 := chart_nonzero
        ⟨hC.2.1, hC.1, hC.2.2.2.1, hC.2.2.1, hC.2.2.2.2.2, hC.2.2.2.2.1⟩ (hSD hs)
      simpa [V, Function.comp_def] using hd.tendsto_nhdsNE (mul_ne_zero hJn one_ne_zero)
    have hlim := (hvlim.comp hlift).div
      ((hPc hV).tendsto.comp (hlift.mono_right nhdsWithin_le_nhds)) hPn
    have hlim' : Tendsto (fun ζ : ℂ => ν (s + ζ)) (𝓝[≠] 0)
        (𝓝 (v (verticalTranslation t V) / P V)) := by
      refine hlim.congr' ?_
      have hmem : ∀ᶠ ζ : ℂ in 𝓝[≠] 0, s + ζ ∈ 𝔻 := by
        have hadd : Tendsto (fun ζ : ℂ => s + ζ) (𝓝 0) (𝓝 (s + 0)) :=
          (continuous_const.add continuous_id).continuousAt.tendsto
        exact (hadd.mono_left nhdsWithin_le_nhds) (by simpa using hC.2.1.1.mem_nhds (hSD hs))
      have hne := (hlift.mono_right nhdsWithin_le_nhds)
        ((hPc hV).tendsto (isOpen_compl_singleton.mem_nhds hPn))
      filter_upwards [hmem, hne] with ζ hz hn
      change ν (C (J (s + ζ))) * P (J (s + ζ)) / P (J (s + ζ)) = ν (s + ζ)
      rw [hC.2.2.2.2.2 hz, mul_div_cancel_right₀ _ hn]
    obtain ⟨ω, hω, ha⟩ := hsing s hs
    exact angular_precludes_limit hω ha hlim'
  simp only [hEmpty, sdiff_empty] at hreg
  exact ⟨fun w hw => (hreg w hw).1, fun w hw => (hreg w hw).2⟩


theorem half_plane_limit : Specs.YeChenExp.CHalf.half_plane_limit_type := by
  intro l _ D φ inv H z f σ p q a b μ ν κ hD hz hκ hk hret hμ hν
  have hp : DepthReturnParameters l f σ p a ∧ ∃ b₀ > 0, DepthRotationAt l D φ H f σ p a b₀ := by
    rcases hret with ⟨_, hp, _⟩ | ⟨_, hp, he⟩
    · exact ⟨hp.1, 1, zero_lt_one, (hp.2.2 1 zero_lt_one).1⟩
    · exact ⟨hp, he⟩
  obtain ⟨hp, b₀, hb₀, hrot⟩ := hp
  have hρ := depthRadius_tendsto_one l D φ inv H z f σ p a μ ν b₀ hD hz hp hb₀ hrot hμ hν
  have hconv := log_chart_pullback_limit hD hz hρ hν
  let Λ n := depthLogChart (φ n) (inv n) (z n)
  let v := pullback depthCayley ν
  let G := verticalPeriods v
  have hz' : ∀ᶠ n in l, z n ∈ D n := Eventually.of_forall hz
  have hΛ : ∀ᶠ n in l, D12Complex.HolomorphicOn depthHalfPlane (Λ n) ∧
      ∀ V ∈ depthHalfPlane, deriv (Λ n) V ≠ 0 := by
    obtain ⟨_, hnorm⟩ := logarithmic_normalization hD hz' hρ
    filter_upwards [(hnorm isCompact_empty (empty_subset depthHalfPlane)).2,
      eventual_radius hD hz' hρ] with n hn hr
    exact ⟨hn.2, fun V hV => log_chart_regular (hD.1 n)
      (neg_pos.mpr (Real.log_neg hr.1 hr.2)) hV⟩
  have hperiod {u : ℕ → ℕ} {L : ℕ → ℂ → ℂ} {t : ℝ}
      (hL : LogLift l f u Λ L)
      (hLt : ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
        TendstoUniformlyOn L (verticalTranslation t) l K) : t ∈ G :=
    mem_verticalPeriods.mpr (translation_invariance_of_log_lifts hp.1 hμ hΛ hL hLt hconv)
  have hdense : Dense (G : Set ℝ) := by
    rcases hret with ⟨hkfin, hrot, A, B, hA, hB, ha, hb, hirr⟩ | ⟨rfl, _, _⟩
    · let c := (σ : ℝ) * (κ⁻¹).toReal
      have hc : c ≠ 0 := by
        have hs : (σ : ℝ) ≠ 0 := by rcases hp.2.1 with h | h <;> rw [h] <;> norm_num
        exact mul_ne_zero hs
          (ne_of_gt (ENNReal.toReal_pos (by simpa using hkfin) (by simpa using hκ.ne')))
      refine dense_periods_of_differences hA hB hirr hc fun m j => ?_
      have hpa : LogRotation l D φ H f σ p a κ := by
        simpa only [LogRotation, ite_eq_right hkfin] using fun d hd => (hrot.2.2 d hd).1
      have hqb : LogRotation l D φ H f σ q (fun n => -b n) κ := by
        simpa only [LogRotation, ite_eq_right hkfin] using fun d hd => (hrot.2.2 d hd).2
      obtain ⟨L, hL, ht⟩ := logarithmic_iterates hD hz' hρ hκ hk hp.1 ha hpa m j
        (fun _ => ⟨hb, hqb⟩)
      refine hperiod hL fun K hK hKH => ?_
      convert ht hK hKH using 1
      ext V
      simp only [verticalTranslation, c, Complex.ofReal_mul]
      ring
    · have hside (t : ℝ) (ht : 0 < t) : (σ : ℝ) * t ∈ G := by
        obtain ⟨L, hL, hLt⟩ := logarithmic_infinite_iterates hD hz' hρ hk hp
          ⟨b₀, hb₀, hrot⟩ t ht
        refine hperiod hL fun K hK hKH => ?_
        convert hLt hK hKH using 1
        ext V
        change V + ((↑σ * t : ℝ) : ℂ) * Complex.I =
          V + Complex.I * ((↑σ * t : ℝ) : ℂ)
        rw [mul_comm _ Complex.I]
      have hpos (t : ℝ) (ht : 0 < t) : t ∈ G := by
        rcases hp.2.1 with hσ | hσ
        · simpa [hσ] using hside t ht
        · have hn : -t ∈ G := by simpa [hσ] using hside t ht
          simpa using G.neg_mem hn
      have hall (t : ℝ) : t ∈ G := by
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · simpa using G.neg_mem (hpos (-t) (neg_pos.mpr ht))
        · exact G.zero_mem
        · exact hpos t ht
      rw [show (G : Set ℝ) = univ from eq_univ_of_forall hall]
      exact dense_univ
  have hinv (t : ℝ) (ht : t ∈ G) :
      pullback (verticalTranslation t) v =ᵐ[planeArea.restrict depthHalfPlane] v :=
    mem_verticalPeriods.mp ht
  exact ⟨hρ, hconv, ⟨G, hdense, hinv⟩, regular_of_dense_vertical_periods hν.2 hdense hinv,
    affine_after_cayley hdense hinv⟩

end YeChenExp
