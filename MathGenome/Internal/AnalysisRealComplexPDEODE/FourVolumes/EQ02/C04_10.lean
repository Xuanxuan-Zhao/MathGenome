import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Legendre
import MathGenome.Internal.ODEDynamics.D13Unified.Ch09.OrdinarySeries

namespace FourVolumes.EQ02
open D13Unified.Ch09.HolomorphicDiscLinearIVP D13Unified.Ch09.OrdinarySeries
open Filter Metric Set
open scoped ENNReal Topology Matrix.Norms.Elementwise

private noncomputable def augmented (p q g : ℂ → ℂ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; -q z, -p z, g z; 0, 0, 0]

private lemma action (p q g : ℂ → ℂ) (z : ℂ) (v : Fin 3 → ℂ) :
    (augmented p q g z).mulVec v =
      ![v 1, -q z * v 0 - p z * v 1 + g z * v 2, 0] := by
  ext i
  fin_cases i <;> simp [augmented, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    sub_eq_add_neg]

private theorem forcedIVP : forcedIVPStatement := by
  intro R hR p q g hp hq hg a b
  have hA : DifferentiableOn ℂ (augmented p q g) (disc R) := by
    apply differentiableOn_pi.mpr
    intro i
    apply differentiableOn_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    all_goals first | exact differentiableOn_const _ | exact hq.neg | exact hp.neg | exact hg
  obtain ⟨Y, ⟨hinit, _, hY⟩, hu⟩ :=
    holomorphic_disc_matrix_ivp 3 R hR _ hA ![a,b,1]
  simp only [action] at hY
  have hc (z : ℂ) (hz : z ∈ disc R) : HasDerivAt (fun w => Y w 2) 0 z :=
    hasDerivAt_pi.mp (hY z hz) 2
  have hone (z : ℂ) (hz : z ∈ disc R) : Y z 2 = 1 := by
    refine Eq.trans ?_ (show Y 0 2 = 1 from congrFun hinit 2)
    exact (disc_isOpen R).is_const_of_deriv_eq_zero (convex_eball _ _).isPreconnected
      (f := fun w => Y w 2) (𝕜 := ℂ)
      (fun w hw => (hc w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hc w hw).deriv) hz (zero_mem_disc hR)
  let y : ℂ → ℂ := fun z => Y z 0
  have hd (z : ℂ) (hz : z ∈ disc R) : HasDerivAt y (Y z 1) z :=
    hasDerivAt_pi.mp (hY z hz) 0
  have he : EqOn (deriv y) (fun z => Y z 1) (disc R) := fun z hz => (hd z hz).deriv
  have hy : DifferentiableOn ℂ y (disc R) :=
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  refine ⟨y, ⟨hy, congrFun hinit 0, (he (zero_mem_disc hR)).trans (congrFun hinit 1), ?_⟩,
    hasSeries_taylor hy, ?_⟩
  · intro z hz
    have h : HasDerivAt (fun w => Y w 1)
        (-q z * y z - p z * Y z 1 + g z * Y z 2) z := hasDerivAt_pi.mp (hY z hz) 1
    rw [(h.congr_of_eventuallyEq (he.eventuallyEq_of_mem ((disc_isOpen R).mem_nhds hz))).deriv,
      he hz, hone z hz]
    dsimp
    ring
  · rintro v ⟨hv, ha, hb, hvODE⟩ z hz
    let V := fun w => ![v w, deriv v w, (1 : ℂ)]
    have hV (w : ℂ) (hw : w ∈ disc R) :
        HasDerivAt V ((augmented p q g w).mulVec (V w)) w := by
      rw [action]
      apply hasDerivAt_pi.mpr
      intro i
      have hn := (disc_isOpen R).mem_nhds hw
      fin_cases i
      · exact (hv.differentiableAt hn).hasDerivAt
      · change HasDerivAt (deriv v) (-q w * v w - p w * deriv v w + g w * 1) w
        rw [show -q w * v w - p w * deriv v w + g w * 1 = deriv (deriv v) w by
          linear_combination -hvODE w hw]
        exact ((hv.deriv (disc_isOpen R)).differentiableAt hn).hasDerivAt
      · exact hasDerivAt_const w (1 : ℂ)
    exact congrFun (hu V (by simp [V, ha, hb]) hV hz) 0

private theorem ordinaryConverse : ordinaryConverseStatement := by
  intro u v hu hv hn
  let P := fun z => (deriv (deriv u) z * v z - deriv (deriv v) z * u z) / wr u v z
  let Q := fun z => (deriv u z * deriv (deriv v) z - deriv v z * deriv (deriv u) z) / wr u v z
  have hw : AnalyticAt ℂ (wr u v) 0 := (hu.mul hv.deriv).sub (hu.deriv.mul hv)
  have he := hw.continuousAt.eventually_ne hn
  refine ⟨P,Q, ((hu.deriv.deriv.mul hv).sub (hv.deriv.deriv.mul hu)).div hw hn,
    ((hu.deriv.mul hv.deriv.deriv).sub (hv.deriv.mul hu.deriv.deriv)).div hw hn, ?_, ?_⟩
  · filter_upwards [he] with z hz
    unfold homogeneousAt P Q
    constructor <;> field_simp <;> unfold wr <;> ring
  · intro p q h
    have he' := he.filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    apply eventually_and.mp
    filter_upwards [he', h] with z hz hsol
    obtain ⟨h₁,h₂⟩ := hsol
    unfold homogeneousAt at h₁ h₂
    constructor
    · apply (eq_div_iff hz).mpr
      unfold wr
      linear_combination u z * h₂ - v z * h₁
    · apply (eq_div_iff hz).mpr
      unfold wr
      linear_combination deriv v z * h₁ - deriv u z * h₂

private lemma atOrigin {f : ℂ → ℂ} {c : ℂ} (hf : ContinuousAt f 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = c) : f 0 = c :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds h

private theorem singularPair : singularPairStatement := by
  have h₁ : deriv (fun _ : ℂ => (1 : ℂ)) = fun _ => 0 :=
    funext fun z => (hasDerivAt_const z (1 : ℂ)).deriv
  have h₂ : deriv (fun z : ℂ => z^2) = fun z => 2*z := by
    funext z
    simpa using (hasDerivAt_pow 2 z).deriv
  have h₃ : deriv (fun z : ℂ => 2*z) = fun _ => 2 := by
    funext z
    simpa using ((hasDerivAt_id' z).const_mul (2 : ℂ)).deriv
  unfold singularPairStatement
  dsimp only
  refine ⟨differentiable_const _, differentiable_id.pow 2, ?_, ?_, ?_, ?_⟩
  · intro z
    simp [wr, h₁, h₂]
  · intro z hz
    simp only [homogeneousAt, h₁, h₂, h₃, deriv_const, Pi.zero_apply]
    constructor <;> field_simp <;> ring
  · intro a b h
    have ha := atOrigin (f := fun z => a*1 + b*z^2) (by fun_prop) h
    simp at ha
    obtain ⟨z, he, hz⟩ := (h.and (eventually_mem_nhdsWithin)).exists
    change z ≠ 0 at hz
    exact ⟨ha, by simpa [ha, hz] using he⟩
  · rintro ⟨P, hP, h⟩
    have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), P z * z = -1 := by
      filter_upwards [h, self_mem_nhdsWithin] with z he hz
      rw [he, div_mul_cancel₀ _ (show z ≠ 0 from hz)]
    have hbad := atOrigin (f := fun z => P z * z) (hP.mul continuousAt_id) he
    simp at hbad

theorem ordinaryAndLegendre : ordinaryAndLegendreStatement :=
  ⟨fun _ hr => ⟨ENNReal.ofReal_pos.mpr hr, Metric.eball_ofReal⟩,
    forcedIVP, ordinaryConverse, singularPair, legendrePolynomials⟩

end FourVolumes.EQ02
