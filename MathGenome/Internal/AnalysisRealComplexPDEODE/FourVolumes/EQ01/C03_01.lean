import MathGenome.Internal.LinearPDE.P201.Elliptic.Truncation
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C03_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Symbols

noncomputable section
open Set Filter P201Specs P201Specs.NormalTrace MeasureTheory
open scoped Topology
namespace FourVolumes.EQ01.C03_01
open Spec
set_option maxHeartbeats 800000

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {s : Set ℝ} {k : ℕ}

private lemma shift_comp (hs : 0 ∈ s) (hu : UniqueDiffOn ℝ s)
    (U : ℕ → ℝ → E) (W : ℕ → ℝ → B) (F : E → B)
    (hU : Tower s (k+1) U) (hW : Tower s (k+1) W)
    (hd : ContDiffAt ℝ (↑(k+1 : ℕ)) F (U 0 0))
    (he : W 0 =ᶠ[𝓝[s] 0] F ∘ U 0) :
    W 1 =ᶠ[𝓝[s] 0] fun t => fderiv ℝ F (U 0 t) (U 1 t) := by
  have ht := ((hU 0 (by omega)).self_of_nhdsWithin hs).continuousWithinAt
  have hd' := ht.tendsto.eventually (hd.eventually (by simp))
  filter_upwards [self_mem_nhdsWithin, hU 0 (by omega), hW 0 (by omega), hd',
    eventually_eventually_nhdsWithin.mpr he] with t hts h1 h2 h3 h4
  have h5 := (h3.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt t h1
  exact (h2.derivWithin (hu t hts)).symm.trans
    ((h5.congr_of_eventuallyEq_of_mem h4 hts).derivWithin (hu t hts))

private lemma chain (hs : 0 ∈ s) (hu : UniqueDiffOn ℝ s) (k : ℕ)
    (U V : ℕ → ℝ → E) (W Z : ℕ → ℝ → B) (F : E → B)
    (hU : Tower s k U) (hV : Tower s k V) (hW : Tower s k W) (hZ : Tower s k Z)
    (hd : ContDiffAt ℝ (↑k) F (U 0 0))
    (he : W 0 =ᶠ[𝓝[s] 0] F ∘ U 0) (hf : Z 0 =ᶠ[𝓝[s] 0] F ∘ V 0)
    (h : ∀ j ≤ k, U j 0 = V j 0) : W k 0 = Z k 0 := by
  induction k generalizing E W Z with
  | zero =>
    rw [he.eq_of_nhdsWithin hs, hf.eq_of_nhdsWithin hs, Function.comp_apply,
      Function.comp_apply, h 0 le_rfl]
  | succ k ih =>
    have hdv := hd
    rw [h 0 (by omega)] at hdv
    have pair (A : ℕ → ℝ → E) (ha : Tower s (k+1) A) :
        Tower s k (fun j t => (A j t, A (j+1) t)) := by
      intro j hj
      filter_upwards [ha j (by omega), ha (j+1) (by omega)] with t h₁ h₂
      exact h₁.prodMk h₂
    refine ih (fun j t => (U j t, U (j+1) t)) (fun j t => (V j t, V (j+1) t))
      (fun j => W (j+1)) (fun j => Z (j+1))
      (fun p => fderiv ℝ F p.1 p.2) (pair U hU) (pair V hV)
      (fun j hj => hW (j+1) (by omega)) (fun j hj => hZ (j+1) (by omega)) ?_
      (shift_comp hs hu U W F hU hW hd he) (shift_comp hs hu V Z F hV hZ hdv hf) ?_
    · have d : ContDiffAt ℝ (↑k) (fderiv ℝ F) (U 0 0) :=
        hd.fderiv_right (by simp)
      exact (d.comp (U 0 0, U 1 0) contDiffAt_fst).clm_apply contDiffAt_snd
    · intro j hj
      exact Prod.ext (h j hj.step) (h (j+1) (by omega))

private lemma partial_eq {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {Ω : Domain n} {u v : Space n → 𝕜}
    (h : EqOn u v Ω) (a : MultiIndex n) : EqOn (multiPartial u a) (multiPartial v a) Ω := by
  suffices ∀ l, EqOn (P102.U4.partialWord u l) (P102.U4.partialWord v l) Ω from
    this (a.sort (· ≤ ·))
  intro l
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro x hx
    have he := ih.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx)
    simp only [P102.U4.partialWord, he.fderiv_eq (𝕜 := ℝ)]

theorem determination : Spec.determination := by
  intro n N m K I inst s hs hu Ω r a c F u v hU hV h j hj
  have aux (q : ℕ) (hq : q ≤ K) : EqOn (u q 0) (v q 0) Ω := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases hq' : q < m
      · exact h q hq'
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hq')
      intro x hx
      obtain ⟨tu,eu,du⟩ := hU x hx
      obtain ⟨tv,ev,dv⟩ := hV x hx
      obtain ⟨au,df⟩ := du (by omega)
      have av := (dv (by omega)).1
      refine chain hs hu k (args r a c u x) (args r a c v x)
        (fun i t => u (m+i) t x) (fun i t => v (m+i) t x) (F x)
        (fun i hi => au i (by omega)) (fun i hi => av i (by omega))
        (fun i hi => tu (m+i) (by omega)) (fun i hi => tv (m+i) (by omega))
        (df.of_le (by exact_mod_cast (show k ≤ K-m by omega))) eu ev ?_
      intro i hi
      refine Prod.ext rfl ?_
      funext l
      have hl := (r l).isLt
      have e := ih ((r l).val+i) (by omega) (by omega)
      exact partial_eq (Ω := Ω) (u := fun y => u ((r l).val+i) 0 y (c l))
        (v := fun y => v ((r l).val+i) 0 y (c l))
        (fun y hy => congrFun (e hy) _) (a l) hx
  exact ⟨aux j hj, fun α l => partial_eq (fun y hy => congrFun (aux j hj hy) l) α⟩

theorem face : Spec.face := by
  constructor
  · intro n u ν x a b
    refine ⟨?_, rfl⟩
    simp [flux, Spec.neumann]
  · intro n A p
    rw [EuclideanSpace.inner_single_right]
    simp [flux, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem natural : Spec.natural := by
  intro m Ω h
  obtain ⟨ν,hν,H⟩ := C02_04.green.2.1 Ω h
  refine ⟨ν,hν,?_⟩
  intro D U A u P ho hc hp
  obtain ⟨F,d,hF,hd,divF,hg⟩ := H D U P ho hc hp
  obtain ⟨_,_,htau⟩ := C02_04.normalTrace.2 Ω h D
  obtain ⟨τ,ht,_⟩ := htau F d divF
  refine ⟨τ,?_,fun g => (hg τ ht g).2⟩
  intro v
  rw [ht v]
  apply integral_congr_ae
  filter_upwards [hF, hd] with x hx hy
  rw [hx, hy]

private lemma tower_eq {K : ℕ} {u v : ℕ → ℝ → E}
    (hu : Tower (Ici 0) K u) (hv : Tower (Ici 0) K v)
    (cu : ContinuousWithinAt (u 0) (Ici 0) 0) (cv : ContinuousWithinAt (v 0) (Ici 0) 0)
    (h : u 0 =ᶠ[𝓝[>] 0] v 0) (j : ℕ) (hj : j ≤ K) : u j 0 = v j 0 := by
  suffices u j =ᶠ[𝓝[≥] 0] v j from this.eq_of_nhdsWithin self_mem_Ici
  induction j with
  | zero =>
    have e := tendsto_nhds_unique_of_eventuallyEq
      (cu.mono Ioi_subset_Ici_self).tendsto (cv.mono Ioi_subset_Ici_self).tendsto h
    rw [← Ioi_insert, nhdsWithin_insert]
    exact eventually_sup.mpr ⟨eventually_pure.mpr e, h⟩
  | succ j ih =>
    filter_upwards [self_mem_nhdsWithin, hu j hj, hv j hj,
      eventually_eventually_nhdsWithin.mpr (ih (by omega))] with t ht h₁ h₂ he
    have ud := uniqueDiffOn_Ici (0 : ℝ) t ht
    exact ((h₁.congr_of_eventuallyEq_of_mem (EventuallyEq.symm he) ht).derivWithin ud).symm.trans
      (h₂.derivWithin ud)

theorem corner : Spec.corner := by
  intro n m K hm Ω a d U f b reg j hj
  obtain ⟨ini,tu,cu,lat,pde⟩ := reg
  have eq (q : ℕ) (hq : q ≤ K) : EqOn (U q 0) (initialJet m a d f q) Ω := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      rw [initialJet]
      split
      · rename_i he
        have prev := ih (q-m) (by omega) (by omega)
        intro x hx
        obtain ⟨tl,tf,cm,cl,cf,hp⟩ := pde (by omega) x hx
        have t1 : Tower (Ici 0) (K-m) (fun i t => U (m+i) t x) :=
          fun i hi => tu x (subset_closure hx) (m+i) (by omega)
        have t2 : Tower (Ici 0) (K-m) (fun i t => a * laplacian (U i t) x + f i t x) := by
          intro i hi
          filter_upwards [tl i hi, tf i hi] with t hl hf
          exact (hl.const_mul a).add hf
        have h := tower_eq t1 t2 cm ((continuousWithinAt_const.mul cl).add cf) hp
          (q-m) (by omega)
        change U (m+(q-m)) 0 x = a * laplacian (U (q-m) 0) x + f (q-m) 0 x at h
        rw [Nat.add_sub_of_le he.2] at h
        refine h.trans ?_
        congr 2
        exact Finset.sum_congr rfl (fun i _ => partial_eq prev {i,i} hx)
      · exact ini q (by omega) hq
  refine ⟨eq j hj, ?_⟩
  intro x hx
  obtain ⟨tb,c1,c2,hb⟩ := lat x hx
  have e := tower_eq (tu x hx.1) tb c1 c2 hb j hj
  refine ⟨e, ?_⟩
  rw [← e]
  apply ((cu j hj x hx.1).mono subset_closure).tendsto.congr'
  exact eventually_nhdsWithin_of_forall (fun y hy => eq j hj hy)

theorem heat : Spec.heat := by
  intro n K Ω κ φ U f b h x hx
  have t := corner (m := 1) (by decide) Ω κ _ U f b h
  constructor
  · simpa [initialJet] using ((t 0 (Nat.zero_le K)).2 x hx).2
  · intro hk
    simpa [initialJet] using ((t 1 hk).2 x hx).2

theorem wave : Spec.wave := by
  intro n K Ω c φ ψ U f b h x hx
  have t := corner (m := 2) (by decide) Ω (c^2) _ U f b h
  refine ⟨?_, ?_, ?_⟩
  · simpa [initialJet] using ((t 0 (Nat.zero_le K)).2 x hx).2
  · intro hk
    simpa [initialJet] using ((t 1 hk).2 x hx).2
  · intro hk
    simpa [initialJet] using ((t 2 hk).2 x hx).2

namespace Cplx
theorem corner : Spec.Cplx.corner := by
  intro n m K hm Ω a d U f b reg j hj
  obtain ⟨ini,tu,cu,lat,pde⟩ := reg
  have eq (q : ℕ) (hq : q ≤ K) : EqOn (U q 0) (Spec.Cplx.initialJet m a d f q) Ω := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      rw [Spec.Cplx.initialJet]
      split
      · rename_i he
        have prev := ih (q-m) (by omega) (by omega)
        intro x hx
        obtain ⟨tl,tf,cm,cl,cf,hp⟩ := pde (by omega) x hx
        have t1 : Tower (Ici 0) (K-m) (fun i t => U (m+i) t x) :=
          fun i hi => tu x (subset_closure hx) (m+i) (by omega)
        have t2 : Tower (Ici 0) (K-m) (fun i t => a * laplacian (U i t) x + f i t x) := by
          intro i hi
          filter_upwards [tl i hi, tf i hi] with t hl hf
          exact (hl.const_mul a).add hf
        have h := tower_eq t1 t2 cm ((continuousWithinAt_const.mul cl).add cf) hp
          (q-m) (by omega)
        change U (m+(q-m)) 0 x = a * laplacian (U (q-m) 0) x + f (q-m) 0 x at h
        rw [Nat.add_sub_of_le he.2] at h
        refine h.trans ?_
        congr 2
        exact Finset.sum_congr rfl (fun i _ => partial_eq prev {i,i} hx)
      · exact ini q (by omega) hq
  refine ⟨eq j hj, ?_⟩
  intro x hx
  obtain ⟨tb,c1,c2,hb⟩ := lat x hx
  have e := tower_eq (tu x hx.1) tb c1 c2 hb j hj
  refine ⟨e, ?_⟩
  rw [← e]
  apply ((cu j hj x hx.1).mono subset_closure).tendsto.congr'
  exact eventually_nhdsWithin_of_forall (fun y hy => eq j hj hy)

theorem heat : Spec.Cplx.heat := by
  intro n K Ω κ φ U f b h x hx
  have t := corner (m := 1) (by decide) Ω κ _ U f b h
  constructor
  · simpa [Spec.Cplx.initialJet] using ((t 0 (Nat.zero_le K)).2 x hx).2
  · intro hk
    simpa [Spec.Cplx.initialJet] using ((t 1 hk).2 x hx).2

theorem wave : Spec.Cplx.wave := by
  intro n K Ω c φ ψ U f b h x hx
  have t := corner (m := 2) (by decide) Ω (c^2) _ U f b h
  refine ⟨?_, ?_, ?_⟩
  · simpa [Spec.Cplx.initialJet] using ((t 0 (Nat.zero_le K)).2 x hx).2
  · intro hk
    simpa [Spec.Cplx.initialJet] using ((t 1 hk).2 x hx).2
  · intro hk
    simpa [Spec.Cplx.initialJet] using ((t 2 hk).2 x hx).2

end Cplx

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open P201.GreenConstruction

section
variable {m : ℕ} {Ω : Domain (m+1)} {h : IsBoundedLipschitzOpen Ω}
  (D : TraceData Ω h)

private lemma trace_mono (u v : H ℝ Ω 1)
    (hu : ∀ᵐ x ∂domainMeasure Ω, hUnderlying Ω 1 u x ≤ hUnderlying Ω 1 v x) :
    ∀ᵐ x ∂boundaryMeasure Ω,
      Trace.inclusion Ω h (D.trace u) x ≤ Trace.inclusion Ω h (D.trace v) x := by
  have hz : P201.Truncation.positivePart Ω (u - v) = 0 := by
    apply P201.hilbertUnderlyingInjective Ω 1
    rw [map_zero]
    apply MeasureTheory.Lp.ext
    have hp := (P201.Truncation.positivePart_formula Ω (u - v)).1
    rw [map_sub] at hp
    filter_upwards [hp, hu, MeasureTheory.Lp.coeFn_sub (hUnderlying Ω 1 u) (hUnderlying Ω 1 v),
      MeasureTheory.Lp.coeFn_zero ℝ 2 (domainMeasure Ω)] with x hx hy hs h0
    rw [hx, hs, h0]
    exact max_eq_right (sub_nonpos.mpr hy)
  have ht := P201.Truncation.trace_positivePart Ω h D.trace D.smooth (u - v)
  change P201Specs.Truncation.positivePart Ω (u - v) = 0 at hz
  rw [hz, map_zero, map_zero, map_sub, map_sub] at ht
  filter_upwards [ht, MeasureTheory.Lp.coeFn_sub (Trace.inclusion Ω h (D.trace u))
    (Trace.inclusion Ω h (D.trace v)), MeasureTheory.Lp.coeFn_zero ℝ 2 (boundaryMeasure Ω)]
    with x hx hs h0
  rw [hs, h0] at hx
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx.symm)

theorem physicalTrace (u : H ℝ Ω 1) (f : Space (m+1) → ℝ)
    (hf : ContinuousOn f (closure (Ω : Set _)))
    (hu : hUnderlying Ω 1 u =ᵐ[domainMeasure Ω] f) :
    Trace.inclusion Ω h (D.trace u) =ᵐ[boundaryMeasure Ω] f := by
  let K := closure (Ω : Set (Space (m+1)))
  let F : C(↥K, ℝ) := ⟨_, continuousOn_iff_continuous_restrict.mp hf⟩
  obtain ⟨G,hG⟩ := F.exists_restrict_eq isClosed_closure
  have hgf (x) (hx : x ∈ K) : G x = f x := DFunLike.congr_fun hG ⟨x,hx⟩
  have hb := (P201.SmoothFlux.compact_closure Ω h).isBounded.subset subset_closure
  have bound (q : ℚ) : ∀ᵐ x ∂boundaryMeasure Ω, 0 < (q : ℝ) →
      dist (Trace.inclusion Ω h (D.trace u) x) (f x) ≤ q := by
    by_cases hq : 0 < (q : ℝ)
    · let ε := (q : ℝ) / 2
      obtain ⟨g,hg,ha,_⟩ := G.continuous.exists_contDiff_approx ⊤
        (ε := fun _ => ε) continuous_const (fun _ => half_pos hq)
      have approx (x) (hx : x ∈ K) : -ε < g x - f x ∧ g x - f x < ε := by
        have e := ha x
        rw [Real.dist_eq, hgf x hx] at e
        exact abs_lt.mp e
      obtain ⟨l,hl⟩ := bounded_smooth_hilbert_realization Ω hb 1 _ (hg.sub (contDiff_const (c := ε)))
      obtain ⟨r,hr⟩ := bounded_smooth_hilbert_realization Ω hb 1 _ (hg.add (contDiff_const (c := ε)))
      have lo := trace_mono D l u (by
        filter_upwards [hl,hu,ae_restrict_mem Ω.isOpen.measurableSet] with x e a hx
        rw [e,a]
        change g x - ε ≤ f x
        linarith [(approx x (subset_closure hx)).2])
      have hi := trace_mono D u r (by
        filter_upwards [hr,hu,ae_restrict_mem Ω.isOpen.measurableSet] with x e a hx
        rw [e,a]
        change f x ≤ g x + ε
        linarith [(approx x (subset_closure hx)).1])
      filter_upwards [lo,hi,D.smooth l _ (hg.sub contDiff_const) hl,
        D.smooth r _ (hg.add contDiff_const) hr,
        P102.Trace.Ordinary.boundaryMeasure_ae_frontier Ω] with x a b c d hx
      rw [c] at a
      rw [d] at b
      change g x - ε ≤ _ at a
      change _ ≤ g x + ε at b
      have e := approx x hx.1
      intro _
      rw [Real.dist_eq, abs_le]
      dsimp [ε] at *
      constructor <;> linarith
    · exact Eventually.of_forall fun _ h' => (hq h').elim
  filter_upwards [ae_all_iff.mpr bound] with x hx
  by_contra hn
  obtain ⟨q,hq,hlt⟩ := exists_rat_btwn (dist_pos.mpr hn)
  exact (not_lt_of_ge (hx q hq)) hlt
end

theorem interiorFace : Spec.interiorFace := by
  intro 𝕜 inst
  refine ⟨?_, ?_, ?_⟩
  · intro n Ω u hu
    choose G hc he using fun i : Fin n => hu.2.2 {i} (by simp)
    exact ⟨fun x i => G i x, continuousOn_pi.mpr hc, fun x hx => funext fun i => he i hx⟩
  · intro n Ω u G A x ν a b hx hu hG hA
    have hg : Tendsto (grad u) (𝓝[(Ω : Set _)] x) (𝓝 (G x)) :=
      ((hG.1 x hx.1).mono subset_closure).tendsto.congr'
        (eventually_nhdsWithin_of_forall fun _ hy => hG.2 hy)
    have cn : Continuous (fun p : Fin n → 𝕜 => normalValue p ν) := by
      unfold normalValue
      fun_prop
    have cp : Continuous (fun p : Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) =>
        p.1.mulVec p.2) := continuous_fst.matrix_mulVec continuous_snd
    have hn := (cn.tendsto _).comp hg
    refine ⟨hu.tendsto, hn, (tendsto_const_nhds.mul hu.tendsto).add
      (tendsto_const_nhds.mul hn), (cn.tendsto _).comp
      ((cp.tendsto _).comp (hA.tendsto.prodMk_nhds hg)), ?_⟩
    simp [conormal]
  · intro n A p
    simp [conormal, normalValue, Fin.sum_univ_succ,
      Matrix.mulVec, dotProduct]

private lemma realization {m : ℕ} (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω)
    (p : Space (m+1) → ℝ) (hp : Admissible Ω p) :
    ∃ u : H ℝ Ω 1, hUnderlying Ω 1 u =ᵐ[domainMeasure Ω] p := by
  rcases hp with ⟨u,hu⟩ | hp
  · exact ⟨u,hu.symm⟩
  apply hilbert_representative_of_classical_memLp Ω 1 p hp.1
  intro α hα
  obtain ⟨g,hg,he⟩ := hp.2.2 α hα
  apply (P201.NormalTrace.continuousOn_closure_memLp Ω h g hg).ae_eq
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact he hx

theorem interiorNatural : Spec.interiorNatural := by
  intro m Ω h
  obtain ⟨ν,hν,Hg⟩ := C02_04.green.2.2.1 Ω h
  refine ⟨ν,hν,?_⟩
  intro 𝕜 inst D u G A L hG hc hp
  let P := fun x => (A x).mulVec (G x)
  let Q := fun x i => L (P x i)
  have hQ (i) : ContinuousOn (fun x => Q x i) (closure (Ω : Set _)) :=
    L.continuous.comp_continuousOn (continuousOn_pi.mp hc i)
  choose w hw using fun i => realization Ω h (fun x => Q x i) (hp i)
  let R := fun x => (WithLp.toLp 2 (Q x) : Space (m+1))
  have hr : ContinuousOn R (closure (Ω : Set _)) := by
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hQ)
  have hm := P201.NormalTrace.continuousOn_closure_memLp Ω h R hr
  let F : VectorL2 Ω := hm.toLp R
  have hf : (F : _ → _) =ᵐ[domainMeasure Ω] R := hm.coeFn_toLp
  obtain ⟨hd,ht⟩ := Hg D F w (by
    intro i
    filter_upwards [hw i,hf] with x hx he
    rw [he]
    exact hx)
  obtain ⟨τ,htau,_,hb⟩ := ht _ hd
  refine ⟨τ, ⟨F,_,?_,hd,htau⟩,?_⟩
  · filter_upwards [hf,ae_restrict_mem Ω.isOpen.measurableSet] with x he hx
    intro i
    rw [he, ← hG.2 hx]
  intro g
  have he : (fun x => Trace.inclusion Ω h g x *
      ∑ i, Trace.inclusion Ω h (D.trace (w i)) x * ν x i) =ᵐ[boundaryMeasure Ω]
      fun x => Trace.inclusion Ω h g x * L (conormal (A x) (G x) (ν x)) := by
    filter_upwards [ae_all_iff.mpr (fun i => physicalTrace D (w i) _ (hQ i) (hw i))]
      with x hx
    unfold conormal normalValue
    rw [map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hx i, map_smul, smul_eq_mul, mul_comm]
  exact ⟨(hb g).1.congr he, (hb g).2.trans (integral_congr_ae he)⟩

theorem complexPairing : Spec.complexPairing := by
  intro m Ω h D P z R I hR hI r s
  rw [(hR.2 r).2, (hI.2 s).2, (hI.2 r).2, (hR.2 s).2,
    ← integral_add (hR.2 r).1 (hI.2 s).1, ← integral_sub (hI.2 r).1 (hR.2 s).1,
    ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add ((hR.2 r).1.add (hI.2 s).1).ofReal
      (((hI.2 r).1.sub (hR.2 s).1).ofReal.mul_const _)]
  apply integral_congr_ae
  filter_upwards with x
  apply Complex.ext <;> simp [Complex.star_def] <;> ring

theorem projectFlux : Spec.projectFlux := by
  intro n 𝕜 inst Ω p L hp
  rcases hp with ⟨v,hv⟩ | hp
  · left
    refine ⟨P201.SobolevScalars.mapH L Ω 1 v, ?_⟩
    filter_upwards [hv, P201.SobolevScalars.mapH_underlying_ae L 1 v] with x hx he
    exact (congrArg L hx).trans he.symm
  right
  refine ⟨L.contDiff.comp_contDiffOn hp.1, L.continuous.comp_continuousOn hp.2.1, ?_⟩
  intro α hα
  obtain ⟨g,hg,he⟩ := hp.2.2 α hα
  refine ⟨L ∘ g,L.continuous.comp_continuousOn hg,?_⟩
  intro x hx
  rw [Function.comp_apply, he hx]
  rcases Nat.eq_zero_or_pos α.card with hz | hz
  · rw [Multiset.card_eq_zero.mp hz]
    simp [multiPartial, P102.U4.multiPartial, P102.U4.partialWord]
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (le_antisymm hα hz)
  have hd := (hp.1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  simp [multiPartial, P102.U4.multiPartial, P102.U4.partialWord,
    (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]

end FourVolumes.EQ01.C03_01
