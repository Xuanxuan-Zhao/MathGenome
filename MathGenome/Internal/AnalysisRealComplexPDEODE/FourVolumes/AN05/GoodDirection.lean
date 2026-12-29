import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GoodDirection
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Filter Topology Metric
namespace FourVolumes.AN05

variable {n : ℕ} {a x y : Cn n} {r : ℝ}

private lemma along {F : Cn n → ℂ} (hf : DifferentiableOn ℂ F (ball a r))
    (hx : x ∈ ball a r) (hy : y ∈ ball a r) (hn : F y ≠ 0) :
    AnalyticAt ℂ (fun t : ℂ => F (x + t • (y-x))) 0 ∧
    ¬ ∀ᶠ t : ℂ in 𝓝 0, F (x + t • (y-x)) = 0 := by
  let p := fun t : ℂ => x + t • (y-x)
  let U := p ⁻¹' ball a r
  have dp : Differentiable ℂ p := by unfold p; fun_prop
  have op : IsOpen U := isOpen_ball.preimage dp.continuous
  have cv : Convex ℝ U :=
    ((convex_ball a r).translate_preimage_right x).linear_preimage
      (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (y-x)).restrictScalars ℝ)
  have h0 : (0 : ℂ) ∈ U := by simpa [U,p] using hx
  have h1 : (1 : ℂ) ∈ U := by simpa [U,p] using hy
  have H : AnalyticOnNhd ℂ (F ∘ p) U :=
    (hf.comp dp.differentiableOn (Set.mapsTo_preimage _ _)).analyticOnNhd op
  refine ⟨H 0 h0, fun he => hn ?_⟩
  have h := H.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 0) (fun _ _ => analyticAt_const) cv.isPreconnected h0 he h1
  simpa [p] using h

private lemma common {ι : Type} (F : ι → Cn n → ℂ) (hr : 0 < r)
    (hd : ∀ i, DifferentiableOn ℂ (F i) (ball a r))
    (hn : ∀ i, ¬ ∀ᶠ z in 𝓝 a, F i z = 0) (s : Finset ι) :
    ∃ x ∈ ball a r, ∀ i ∈ s, F i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a, mem_ball_self hr, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,H⟩ := ih
    obtain ⟨y,hy,hi⟩ : ∃ y ∈ ball a r, F i y ≠ 0 := by
      by_contra! h
      apply hn i
      filter_upwards [ball_mem_nhds a hr] using h
    have he : ∀ᶠ z in 𝓝 x, z ∈ ball a r ∧ ∀ j ∈ s, F j z ≠ 0 := by
      have hb := isOpen_ball.mem_nhds hx
      refine Eventually.and hb (eventually_all_finset s |>.mpr ?_)
      intro j hj
      exact ((hd j).continuousOn.continuousAt hb).eventually_ne (H j hj)
    have ht : Tendsto (fun t : ℂ => x + t • (y-x)) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℂ => x + t • (y-x)) by fun_prop).tendsto 0
    by_contra! h
    apply (along (hd i) hx hy hi).2
    filter_upwards [ht.eventually he] with t ht'
    obtain ⟨j,hj,hz⟩ := h _ ht'.1
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hz
    · exact (ht'.2 j hj hz).elim

private lemma moveVector (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ L : Cn n ≃L[ℂ] Cn n, L x = y := by
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ _ x hx
  let f := LinearEquiv.toSpanNonzeroSingleton ℂ _ y hy
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (e.symm.trans f)
  refine ⟨g.toContinuousLinearEquiv, ?_⟩
  have h : (f 1).val = g (e 1) := by simpa using hg (e 1)
  change g x = y
  simpa [e,f] using h.symm

private lemma factorAxis {F : Cn (n+1) → ℂ} {g : Rn (n+1)}
    (hg : g.val = (F : Germ (𝓝 (0 : Cn (n+1))) ℂ))
    {v : ℂ → ℂ}
    (he : ∀ t : ℂ, F (Fin.snoc (0 : Cn n) t) = v t)
    (hv : AnalyticAt ℂ v 0) (hn : ¬ ∀ᶠ t in 𝓝 0, v t = 0) :
    ∃ d, RegularInLast g d := by
  obtain ⟨d,h,ha,h0,hf⟩ := hv.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  obtain ⟨U,hU,op,hu⟩ := _root_.mem_nhds_iff.mp ha.eventually_analyticAt
  let p := fun z : Cn 1 => z 0
  have dp : Differentiable ℂ p := by unfold p; fun_prop
  have dh : DifferentiableOn ℂ h U :=
    fun z hz => (show AnalyticAt ℂ h z from hU hz).differentiableAt.differentiableWithinAt
  let H : Rn 1 := ⟨(h ∘ p : Cn 1 → ℂ), h ∘ p, ⟨p ⁻¹' U, op.preimage dp.continuous, hu,
    (holomorphicIff (op.preimage dp.continuous)).2
      (dh.comp dp.differentiableOn (Set.mapsTo_preimage _ _))⟩, rfl⟩
  refine ⟨d,H,h0,?_⟩
  rw [hg, Germ.coe_compTendsto]
  change _ = (p : Germ (𝓝 (0 : Cn 1)) ℂ) ^ d * ((h ∘ p : Cn 1 → ℂ) : Germ (𝓝 (0 : Cn 1)) ℂ)
  rw [← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
  have tp : Tendsto p (𝓝 0) (𝓝 0) := dp.continuous.tendsto 0
  filter_upwards [tp.eventually hf] with z hz
  change F (Fin.snoc (0 : Cn n) (p z)) = p z ^ d * h (p z)
  rw [he]
  simpa using hz

private lemma nearby {ι : Type} [Finite ι] {b : Cn (n+1)}
    (F : ι → Cn (n+1) → ℂ) (hr : 0 < r)
    (hd : ∀ i, DifferentiableOn ℂ (F i) (ball b r))
    (hn : ∀ i, ¬ ∀ᶠ z in 𝓝 b, F i z = 0) :
    ∃ y ∈ ball b r, y ≠ b ∧ ∀ i, F i y ≠ 0 := by
  letI := Fintype.ofFinite ι
  obtain ⟨x,hx,H⟩ := common F hr hd hn Finset.univ
  have hb := isOpen_ball.mem_nhds hx
  have he : ∀ᶠ z in 𝓝 x, z ∈ ball b r ∧ ∀ i, F i z ≠ 0 :=
    Eventually.and hb (eventually_all.mpr fun i =>
      ((hd i).continuousOn.continuousAt hb).eventually_ne (H i (Finset.mem_univ i)))
  by_cases e : x = b
  · subst x
    obtain ⟨y,⟨hy,hy'⟩,hne⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] b, z ∈ ({b} : Set _)ᶜ)).exists
    exact ⟨y,hy,hne,hy'⟩
  exact ⟨x,hx,e,he.self_of_nhds.2⟩

theorem goodDirection :
  ∀ {n : ℕ} {ι : Type} [Finite ι] {a : Cn (n+1)}
    (f : ι → germRing a), (∀ i, f i ≠ 0) →
    ∃ L : Cn (n+1) ≃L[ℂ] Cn (n+1), ∀ i, ∃ g : Rn (n+1),
      g.val = (f i).val.compTendsto (fun z => a + L z)
        (by simpa only [Pi.add_apply, map_zero, add_zero] using! (continuous_const.add L.continuous :
          Continuous (fun z => a + L z)).tendsto 0) ∧
      ∃ d : ℕ, RegularInLast g d := by
  intro n ι inst a f hn
  have reps (i : ι) : ∃ (F : Cn (n+1) → ℂ) (U : Set (Cn (n+1))),
      IsOpen U ∧ a ∈ U ∧ DifferentiableOn ℂ F U ∧
      (F : Germ (𝓝 a) ℂ) = (f i).val := by
    obtain ⟨F,⟨U,o,h,H⟩,e⟩ := (f i).property
    exact ⟨F,U,o,h,(holomorphicIff o).1 H,e⟩
  choose F U op ha hd he using reps
  have hall : ∀ᶠ z in 𝓝 a, ∀ i, z ∈ U i :=
    eventually_all.mpr fun i => (op i).mem_nhds (ha i)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hall
  have D (i) := (hd i).mono (show ball a r ⊆ U i from fun z hz => hsub hz i)
  have N (i) : ¬ ∀ᶠ z in 𝓝 a, F i z = 0 := by
    intro hz
    apply hn i
    apply Subtype.ext
    rw [← he i]
    exact Germ.coe_eq.mpr (show F i =ᶠ[𝓝 a] (fun _ => 0) from hz)
  obtain ⟨y,hy,hne,H⟩ := nearby F hr D N
  let e : Cn (n+1) := Fin.snoc (0 : Cn n) (1 : ℂ)
  have en : e ≠ 0 := by
    intro h
    have := congrFun h (Fin.last n)
    simp [e] at this
  obtain ⟨L,hL⟩ := moveVector en (sub_ne_zero.mpr hne)
  let p := fun z => a + L z
  have dp : Differentiable ℂ p := by unfold p; fun_prop
  refine ⟨L,fun i => ?_⟩
  have o := (op i).preimage dp.continuous
  have hp : (0 : Cn (n+1)) ∈ p ⁻¹' U i := by simpa [p] using ha i
  let g : Rn (n+1) := ⟨(F i ∘ p : Cn (n+1) → ℂ), F i ∘ p,
    ⟨_,o,hp,(holomorphicIff o).2 ((hd i).comp dp.differentiableOn (Set.mapsTo_preimage _ _))⟩,rfl⟩
  refine ⟨g,by rw [← he i]; rfl,?_⟩
  obtain ⟨hv,hz⟩ := along (D i) (mem_ball_self hr) hy (H i)
  apply factorAxis (F := F i ∘ p) rfl _ hv hz
  intro t
  have eq : (Fin.snoc (0 : Cn n) t : Cn (n+1)) = t • e := by
    ext j
    induction j using Fin.lastCases <;> simp [e]
  simp only [Function.comp_apply,p,eq,map_smul,hL]

end FourVolumes.AN05
