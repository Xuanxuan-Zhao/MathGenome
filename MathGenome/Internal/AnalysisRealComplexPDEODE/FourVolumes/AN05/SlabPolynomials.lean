import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ParamCircle
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SlabPolynomials
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.ContinuousMap.Compact
open Set Metric Filter Topology Complex
namespace FourVolumes.AN05
noncomputable section
namespace Slab

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {U : Set ℂ}

/-- Evaluation commutes with the circle integral, so the scalar Cauchy formulas
assemble into one formula in the uniform norm. -/
lemma liftFamily (hU : IsOpen U) (g : ℂ → X → ℂ)
    (hc : Continuous (fun p : U × X => g p.1 p.2))
    (hd : ∀ x, DifferentiableOn ℂ (fun t => g t x) U) :
    ∃ F : ℂ → C(X, ℂ), DifferentiableOn ℂ F U ∧ ∀ t ∈ U, ∀ x, F t x = g t x := by
  classical
  let G : C(U × X, ℂ) := ⟨_, hc⟩
  let F : ℂ → C(X, ℂ) := fun t => if h : t ∈ U then G.curry ⟨t,h⟩ else 0
  have he (t) (ht : t ∈ U) (x) : F t x = g t x := by simp [F, ht, G]
  have hF : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact G.curry.continuous.congr fun t => by simp [F, t.property]
  refine ⟨F, ?_, he⟩
  intro t ht
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ht)
  have hi := ContinuousOn.circleIntegrable hr.le (hF.mono (sphere_subset_closedBall.trans hs))
  have hn (w) (hw : w ∈ ball t r) : w ∉ sphere t |r| := by
    rw [abs_of_pos hr, mem_sphere]
    exact (mem_ball.mp hw).ne
  apply DifferentiableAt.differentiableWithinAt
  apply ((hasDerivAt_circleIntegral_sub_inv_smul hi (hn t (mem_ball_self hr))).const_smul
    (2 * (Real.pi : ℂ) * I)⁻¹).differentiableAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds t hr] with w hw
  ext1 x
  let L := ContinuousMap.evalCLM ℂ (M := ℂ) x
  have hj : CircleIntegrable (fun z => (z - w)⁻¹ • F z) t r := by
    simpa using hi.sub_zpow_smul (-1) (hn w hw)
  change L (F w) = L ((2 * (Real.pi : ℂ) * I)⁻¹ • (∮ z in C(t, r), (z - w)⁻¹ • F z))
  rw [map_smul, circleIntegral, ← L.intervalIntegral_comp_comm hj.out]
  simp only [map_smul]
  have hx : DifferentiableOn ℂ (fun z => L (F z)) U :=
    (hd x).congr fun z hz => he z hz x
  exact (hx.diffContOnCl_ball hs
    |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw).symm

variable {T : Set ℂ} {F G : ℂ → C(X, ℂ)}

lemma jets (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k F) U := by
  induction k with
  | zero => simpa
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hU

lemma scaleJets (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hT : IsOpen T) (hG : DifferentiableOn ℂ G T)
    (x : X) (d : ℂ) (he : ∀ t ∈ U, d*t ∈ T → F t x = G (d*t) x) (k : ℕ) :
    ∀ t ∈ U, d*t ∈ T →
      iteratedDeriv k F t x = d^k * iteratedDeriv k G (d*t) x := by
  induction k with
  | zero => simpa using he
  | succ k ih =>
    intro t ht hd
    let L := ContinuousMap.evalCLM ℂ (M := ℂ) x
    have hf := L.hasFDerivAt.comp_hasDerivAt t
      (((jets hU hF k).differentiableAt (hU.mem_nhds ht)).hasDerivAt)
    have hg := L.hasFDerivAt.comp_hasDerivAt (d*t)
      (((jets hT hG k).differentiableAt (hT.mem_nhds hd)).hasDerivAt)
    have hh := (hg.comp t ((hasDerivAt_id' t).const_mul d)).const_mul (d^k)
    have heq : (L ∘ iteratedDeriv k F) =ᶠ[𝓝 t]
        (fun s => d^k * L (iteratedDeriv k G (d*s))) := by
      filter_upwards [hU.mem_nhds ht, (continuousAt_const.mul continuousAt_id).preimage_mem_nhds
        (hT.mem_nhds hd)] with s hs hs'
      exact ih s hs hs'
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    change L _ = _ * L _
    rw [hf.unique (hh.congr_of_eventuallyEq heq), pow_succ]
    ring

lemma killedJets {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hT : IsOpen T) (hG : DifferentiableOn ℂ G T) (L : C(X, ℂ) →L[ℂ] E)
    (he : ∀ t ∈ T, L (G t) = 0) (k : ℕ) :
    ∀ t ∈ T, L (iteratedDeriv k G t) = 0 := by
  induction k with
  | zero => simpa
  | succ k ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have h := L.hasFDerivAt.comp_hasDerivAt t
      (((jets hT hG k).differentiableAt (hT.mem_nhds ht)).hasDerivAt)
    apply h.unique
    apply (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq
    filter_upwards [hT.mem_nhds ht] with s hs using ih s hs

/-- Propagate membership in a closed subspace from the Taylor coefficients
at zero to the full dilation. -/
lemma propagate (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hs : segment ℝ (0 : ℂ) 1 ⊆ U) (S : Submodule ℂ C(X, ℂ))
    (hc : IsClosed (S : Set C(X, ℂ)))
    (hj : ∀ k, iteratedDeriv k F 0 ∈ S) : F 1 ∈ S := by
  let : IsClosed (S : Set C(X, ℂ)) := hc
  have h0 := hs (left_mem_segment ℝ 0 1)
  have hseg := (convex_segment (𝕜 := ℝ) (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ 0 1) hs
  have he : (S.mkQL ∘ F) =ᶠ[𝓝 0] (fun _ => 0) := by
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with t ht
    change Submodule.Quotient.mk (F t) = 0
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    apply hc.mem_of_tendsto (Complex.hasSum_taylorSeries_on_ball (hF.mono hb) ht)
    exact Eventually.of_forall fun s => S.sum_mem fun k _ =>
      S.smul_mem _ (S.smul_mem _ (hj k))
  have ha := (S.mkQL.differentiable.comp_differentiableOn hF).analyticOnNhd hU
  exact (Submodule.Quotient.mk_eq_zero S).mp
    ((ha.mono (connectedComponentIn_subset U 0)).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_connectedComponentIn
      (hseg (left_mem_segment ℝ 0 1)) he (hseg (right_mem_segment ℝ 0 1)))

/-- Compare the dilation F with a common translation G at zero. Each jet of F
is a power of the displacement times the corresponding jet of G. Applying the
quotient map before differentiating places these jets in the closed subspace. -/
lemma dilation (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hs : segment ℝ (0 : ℂ) 1 ⊆ U) (hT : IsOpen T) (h0 : (0 : ℂ) ∈ T)
    (hG : DifferentiableOn ℂ G T) (d : C(X, ℂ))
    (he : ∀ x t, t ∈ U → d x*t ∈ T → F t x = G (d x*t) x)
    (S : Submodule ℂ C(X, ℂ)) (hm : ∀ k : ℕ, ∀ t ∈ T, d^k * G t ∈ S) :
    F 1 ∈ S.topologicalClosure := by
  apply propagate hU hF hs _ S.isClosed_topologicalClosure
  intro k
  have heq : iteratedDeriv k F 0 = d^k * iteratedDeriv k G 0 := by
    ext1 x
    simpa using scaleJets hU hF hT hG x (d x) (he x) k 0 (hs (left_mem_segment ℝ 0 1))
      (by simpa)
  rw [heq]
  let := S.isClosed_topologicalClosure
  let L := S.topologicalClosure.mkQL.comp (ContinuousLinearMap.mul ℂ C(X, ℂ) (d^k))
  apply (Submodule.Quotient.mk_eq_zero S.topologicalClosure).mp
  apply killedJets hT hG L _ k 0 h0
  intro t ht
  exact (Submodule.Quotient.mk_eq_zero S.topologicalClosure).mpr
    (subset_closure (show d^k * G t ∈ (S : Set C(X, ℂ)) from hm k t ht))

variable {ι : Type} {n : ℕ} {P : Set (Cn n)} {K : Set ℂ}

/-- All sufficiently long partial sums represent the same polynomial. This
allows addition without imposing a degree bound in advance. -/
def polys [TopologicalSpace ι] (P : Set (Cn n)) (K : Set ℂ) (V : Set (Cn n)) (a : ℂ) :
    Submodule ℂ C(ι × P × K, ℂ) where
  carrier := {g | ∃ c : ℕ → ι → Cn n → ℂ, (∀ j i, DifferentiableOn ℂ (c j i) V) ∧
    ∀ᶠ N in atTop, ∀ p : ι × P × K,
      g p = ∑ j ∈ Finset.range N, c j p.1 p.2.1 * ((p.2.2 : ℂ) - a)^j}
  zero_mem' := ⟨fun _ _ _ => 0, fun _ _ => differentiableOn_const _, by simp⟩
  add_mem' := by
    rintro g h ⟨c,hc,hg⟩ ⟨b,hb,hh⟩
    refine ⟨fun j i x => c j i x + b j i x, fun j i => (hc j i).add (hb j i), ?_⟩
    filter_upwards [hg,hh] with N hn hm
    intro p
    simp only [ContinuousMap.add_apply, hn, hm, add_mul, Finset.sum_add_distrib]
  smul_mem' := by
    rintro r g ⟨c,hc,hg⟩
    refine ⟨fun j i x => r * c j i x, fun j i => (hc j i).const_mul r, ?_⟩
    filter_upwards [hg] with N hn
    intro p
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hn, Finset.mul_sum, mul_assoc]

lemma monomial [TopologicalSpace ι] {V : Set (Cn n)} {a : ℂ}
    (g : C(ι × P × K, ℂ)) (k : ℕ) (b : ι → Cn n → ℂ)
    (hb : ∀ i, DifferentiableOn ℂ (b i) V)
    (he : ∀ p, g p = ((p.2.2 : ℂ) - a)^k * b p.1 p.2.1) :
    g ∈ polys P K V a := by
  refine ⟨fun j i => if j = k then b i else fun _ => 0, fun j i => ?_, ?_⟩
  · dsimp only
    split
    · exact hb i
    · exact differentiableOn_const _
  filter_upwards [eventually_gt_atTop k] with N hN
  intro p
  rw [he, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hN)]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj]

lemma family [TopologicalSpace ι] [DiscreteTopology ι] [Fintype ι]
    [CompactSpace P] [CompactSpace K] {W : Set (Cn n × ℂ)} {f : ι → Cn n × ℂ → ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) W)
    (hU : IsOpen U) (a : ℂ) (e : C(K, ℂ))
    (hm : ∀ t ∈ U, ∀ x : P, ∀ z : K, (x.val, a + e z * t) ∈ W) :
    ∃ F : ℂ → C(ι × P × K, ℂ), DifferentiableOn ℂ F U ∧
      ∀ t ∈ U, ∀ p : ι × P × K, F t p = f p.1 (p.2.1, a + e p.2.2 * t) := by
  apply liftFamily hU
  · have hc : Continuous (fun q : ι × W => f q.1 q.2) :=
      continuous_prod_of_discrete_left.mpr fun i =>
        continuousOn_iff_continuous_domRestrict.mp (hf i).continuousOn
    let b : U × (ι × P × K) → W := fun q =>
      ⟨_, hm q.1 q.1.property q.2.2.1 q.2.2.2⟩
    have hb : Continuous b := by
      unfold b
      fun_prop
    exact hc.comp (continuous_snd.fst.prodMk hb)
  · intro p
    exact (hf p.1).comp (f := fun t => (p.2.1.val, a + e p.2.2 * t))
      (by fun_prop) (fun t ht => hm t ht _ _)

lemma dilatingDomain {B : Set ℂ} (hB : IsOpen B) (hK : IsCompact K)
    (hc : Convex ℝ K) (hs : K ⊆ B) {a : ℂ} (ha : a ∈ K) :
    ∃ U : Set ℂ, IsOpen U ∧ segment ℝ (0 : ℂ) 1 ⊆ U ∧
      ∀ t ∈ U, ∀ z ∈ K, a + (z-a)*t ∈ B := by
  have hseg : IsCompact (segment ℝ (0 : ℂ) 1) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have ho := hB.preimage (show Continuous (fun q : ℂ × ℂ => a + (q.2-a)*q.1) by fun_prop)
  have hsub : segment ℝ (0 : ℂ) 1 ×ˢ K ⊆ (fun q : ℂ × ℂ => a + (q.2-a)*q.1) ⁻¹' B := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change a + (z-a)*t ∈ B
    apply hs
    apply hc.segment_subset ha hz
    rw [segment_eq_image] at ht ⊢
    obtain ⟨r,hr,rfl⟩ := ht
    refine ⟨r,hr,?_⟩
    simp only [Complex.real_smul, ofReal_sub, ofReal_one]
    ring
  obtain ⟨U,_,hu,_,hs',hk,h⟩ := generalized_tube_lemma hseg hK ho hsub
  exact ⟨U,hu,hs',fun t ht z hz => h (show (t,z) ∈ _ from ⟨ht,hk hz⟩)⟩
end Slab
open Slab

theorem slabPolynomials :
  ∀ {n : ℕ} {ι : Type} [Fintype ι] {P : Set (Cn n)} {K : Set ℂ}
    {W : Set (Cn n × ℂ)} {f : ι → Cn n × ℂ → ℂ},
    IsCompact P → IsCompact K → Convex ℝ K → IsOpen W → P ×ˢ K ⊆ W →
    (∀ i, DifferentiableOn ℂ (f i) W) →
    ∃ V : Set (Cn n), IsOpen V ∧ P ⊆ V ∧ V ×ˢ K ⊆ W ∧
      ∀ ε : ℝ, 0 < ε → ∃ (a : ℂ) (N : ℕ) (c : Fin N → ι → Cn n → ℂ),
        (∀ j i, HolomorphicOn (c j i) V) ∧
        ∀ i x, x ∈ P → ∀ z ∈ K,
          ‖f i (x,z) - ∑ j : Fin N, c j i x * (z - a) ^ (j : ℕ)‖ < ε := by
  intro n ι _ P K W f hP hK hc hW hs hf
  obtain ⟨V,B,hV,hB,hPV,hKB,hsub⟩ := generalized_tube_lemma hP hK hW hs
  refine ⟨V,hV,hPV,(Set.prod_mono Subset.rfl hKB).trans hsub,?_⟩
  intro ε hε
  rcases K.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · exact ⟨0,0,fun _ _ _ => 0,fun j => Fin.elim0 j,by simp [h]⟩
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let := isCompact_iff_compactSpace.mp hP
  let := isCompact_iff_compactSpace.mp hK
  obtain ⟨U,hu,hseg,huB⟩ := dilatingDomain hB hK hc hKB ha
  let e : C(K, ℂ) := ⟨fun z => z.val - a, by fun_prop⟩
  let d : C(ι × P × K, ℂ) := ⟨fun p => e p.2.2, by fun_prop⟩
  let T := (fun t => a + t) ⁻¹' B
  have ht : IsOpen T := hB.preimage (by fun_prop)
  have h0 : (0 : ℂ) ∈ T := by simpa [T] using hKB ha
  obtain ⟨F,hF,hFe⟩ := family (P := P) hf hu a e
    (fun t h x z => hsub ⟨hPV x.property,huB t h z z.property⟩)
  obtain ⟨G,hG,hGe⟩ := family (P := P) (K := K) hf ht a 1
    (fun t h x _ => hsub ⟨hPV x.property, by simpa using (show a+t ∈ B from h)⟩)
  have hm : F 1 ∈ (polys P K V a (ι := ι)).topologicalClosure := by
    apply dilation hu hF hseg ht h0 hG d
    · intro p t h h'
      rw [hFe t h, hGe _ h']
      simp [d]
    · intro k t h
      apply monomial _ k (fun i x => f i (x,a+t))
      · intro i
        exact (hf i).comp (f := fun x => (x,a+t)) (by fun_prop)
          (fun _ hx => hsub ⟨hx,h⟩)
      · intro p
        simp [hGe t h, d, e]
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp
    (show F 1 ∈ closure (polys P K V a (ι := ι) : Set C(ι × P × K, ℂ)) from hm) ε hε
  obtain ⟨c,hc',he⟩ := hg
  obtain ⟨N,hN⟩ := he.exists
  refine ⟨a,N,fun j => c j.val,fun j i => (holomorphicIff hV).mpr (hc' _ i),?_⟩
  intro i x hx z hz
  let p : ι × P × K := (i,⟨x,hx⟩,⟨z,hz⟩)
  rw [dist_eq_norm] at hd
  have hb := lt_of_le_of_lt ((F 1 - g).norm_coe_le_norm p) hd
  rw [ContinuousMap.sub_apply, hFe 1 (hseg (right_mem_segment ℝ 0 1)), hN p] at hb
  rw [Fin.sum_univ_eq_sum_range (fun j => c j i x * (z-a)^j)]
  simpa [p,e] using hb

end
end FourVolumes.AN05
