import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalStationary
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FioLimits
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerCoreLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerCrossGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerProbeCritical
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerCrossGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerProbeCritical
noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Bolker.PrincipalDensity.CoreLimit
open Conversion
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- Cut a test function into two pieces at each union step. -/
theorem localize {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {K : Set W} (hk : IsCompact K)
    (p : (W → ℝ) → Prop) (hz : p 0)
    (ha : ∀ f g, p f → p g → p (f + g))
    (hl : ∀ x ∈ K, ∃ V ∈ 𝓝 x, ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ K →
      tsupport f ⊆ V → p f) :
    ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ K → p f := by
  let good := fun S : Set W => ∃ V : Set W, IsOpen V ∧ S ⊆ V ∧
    ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ K → tsupport f ⊆ V → p f
  suffices good K by
    obtain ⟨V,_,hV,h⟩ := this
    exact fun f hf hK => h f hf hK (hK.trans hV)
  apply hk.induction_on (p := good)
  · refine ⟨∅,isOpen_empty,Set.Subset.rfl,fun f _ _ hs => ?_⟩
    have : f = 0 := funext fun x => image_eq_zero_of_notMem_tsupport
      (fun h => hs h)
    rwa [this]
  · rintro s t h ⟨V,hV,ht,hp⟩
    exact ⟨V,hV,h.trans ht,hp⟩
  · rintro s t ⟨U,hu,hs,hp⟩ ⟨V,hv,ht,hq⟩
    refine ⟨_,hu.union hv,Set.union_subset_union hs ht,fun f hf hK hUV => ?_⟩
    have hc := (hk.of_isClosed_subset (isClosed_tsupport f) hK).diff hv
    have sub : tsupport f \ V ⊆ U := fun x hx => (hUV hx.1).resolve_right hx.2
    obtain ⟨A,hA,subA,hAU⟩ := hc.exists_isOpen_closure_subset (hu.mem_nhdsSet.mpr sub)
    obtain ⟨B,hB,hBf,hBA⟩ := hc.exists_isOpen_closure_subset (hA.mem_nhdsSet.mpr subA)
    obtain ⟨b,hb,_,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      hA isClosed_closure hBA
    have h : f = (fun x => f x * b x) + (fun x => f x * (1 - b x)) := by
      ext x
      simp only [Pi.add_apply]
      ring
    rw [h]
    refine ha _ _ (hp _ (hf.mul hb) (tsupport_mul_subset_left.trans hK)
      (tsupport_mul_subset_right.trans (by unfold tsupport; rwa [he])))
      (hq _ (hf.mul (contDiff_const.sub hb)) (tsupport_mul_subset_left.trans hK) ?_)
    intro x hx
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [hB.mem_nhds (hBf ⟨tsupport_mul_subset_left hx,hn⟩)] with y hy
    simp [(h1 y).mp (subset_closure hy)]
  · intro x hx
    obtain ⟨V,hV,h⟩ := hl x hx
    exact ⟨interior V,mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV)),_,isOpen_interior,
      Set.Subset.rfl,fun f hf hK hs => h f hf hK (hs.trans interior_subset)⟩

variable {l n r d : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
  {F : Family Y X r} {C : Set (Rel l n)} {z : E n × E n}
  {P : Piece l n} {i j : Fin r}

def branchSet (F : Family Y X r) (c : Rel l n) (i : Fin r) : Finset (Space l n (F.N i)) :=
  by classical exact if h : (branches F c i).Finite then h.toFinset else ∅

lemma branchSet_eq {A : SplitBase l n} {c : Rel l n} {s : ℂ} (h : Total F A c s)
    (i : Fin r) : (branchSet F c i : Set _) = branches F c i := by
  obtain ⟨b,_,hb⟩ := h
  obtain ⟨S,_,hs,_⟩ := hb i
  unfold branchSet
  rw [dite_eq_left (show (branches F c i).Finite by rw [← hs]; exact S.finite_toSet)]
  simp

lemma patchSum_eq {A : SplitBase l n} {c : Rel l n} {s : ℂ} (h : Total F A c s)
    (i : Fin r) : patchSum F A c i = ∑ q ∈ branchSet F c i, sheet F A i q := by
  have eq := branchSet_eq h i
  unfold patchSum
  rw [finsum_eq_sum_of_support_subset _ (s := branchSet F c i)
    (by rw [eq]; intro q hq; by_contra hn; exact hq (Set.indicator_of_notMem hn _))]
  exact Finset.sum_congr rfl fun q hq => Set.indicator_of_mem
    (eq ▸ (show q ∈ (branchSet F c i : Set _) from hq)) _

def join (z : E n × E n) {N M : ℕ} (q : Space l n N) (q' : Space l n M) :
    Cross l n N M := ((q.1.1,q.2),(z.1,q'.2))

lemma join_matches {c : Rel l n} (hc : c.2 = object z)
    {q q'} (hq : q ∈ branches F c i) (hq' : q' ∈ branches F c j) :
    Matches F i j z (join z q q') := by
  have ex : q.1.2 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hq.2).trans hc)
  have ex' : q'.1.2 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hq'.2).trans hc)
  have ey : q.1.1 = q'.1.1 := congrArg (fun a : Rel l n => a.1.1) (hq.2.trans hq'.2.symm)
  refine ⟨c,hc,?_,?_⟩
  · simpa only [firstArg,join,← ex] using hq
  · simpa only [secondArg,join,← ex',ey] using hq'

/-- A window is evaluated separately on each ordered pair, even within one patch. -/
def density (F : Family Y X r) (P : Piece l n) (z : E n × E n) (i j : Fin r)
    (b : Cross l n (F.N i) (F.N j) → ℝ) (t : E (l-n)) : ℂ :=
  scale l n (F.N i) (F.N j) * (↑(P.weight t * P.D t) *
    ∑ q ∈ branchSet F (P.point z t) i, ∑ q' ∈ branchSet F (P.point z t) j,
      ↑(b (join z q q')) * (star (sheet F P.A i q) * sheet F P.A j q'))

lemma density_window (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U)
    {b} (hb : Window F i j z b) :
    density F P z i j b t = scale l n (F.N i) (F.N j) *
      (↑(P.weight t * P.D t) * (star (patchSum F P.A (P.point z t) i) *
        patchSum F P.A (P.point z t) j)) := by
  have h := hp.total t ht
  have hc : (P.point z t).2 = object z := (hp.chart t ht).2.2.self_of_nhds.2.1
  rw [density,patchSum_eq h,patchSum_eq h,star_sum,Finset.sum_mul]
  congr 2
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' hq' => ?_
  have hm := join_matches hc
    (show q ∈ branches F _ i by rw [← branchSet_eq h i]; exact hq)
    (show q' ∈ branches F _ j by rw [← branchSet_eq h j]; exact hq')
  rw [(hb.2.2.2 _ hm).self_of_nhds,Complex.ofReal_one,one_mul]

lemma density_add (F : Family Y X r) (P : Piece l n) (z : E n × E n) (i j : Fin r)
    (b b' : Cross l n (F.N i) (F.N j) → ℝ) :
    density F P z i j (b+b') = density F P z i j b + density F P z i j b' := by
  ext t
  simp only [density,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib,mul_add]

def integrand (F : Family Y X r) (z : E n × E n) (u : TestSpace X) (i j : Fin r)
    (b : Cross l n (F.N i) (F.N j) → ℝ) (R : ℝ) (w : Cross l n (F.N i) (F.N j)) :=
  Complex.exp (Complex.I * ↑(R * crossPhase (F.P i) (F.P j) z w)) *
    (↑(b w) * u w.2.1 * star (rayAmplitude (F.P i) R (firstArg z.1 w)) *
      rayAmplitude (F.P j) R (secondArg w))

lemma integrand_int {b : Cross l n (F.N i) (F.N j) → ℝ}
    (hb : Continuous b) (hk : HasCompactSupport b)
    (hs : ∀ w ∈ tsupport b, firstArg z.1 w ∈ (F.P i).Ω ∧ secondArg w ∈ (F.P j).Ω)
    (u : TestSpace X) (R : ℝ) : Integrable (integrand F z u i j b R) := by
  have sub : tsupport (integrand F z u i j b R) ⊆ tsupport b := by
    apply closure_mono
    intro w hw he
    apply hw
    simp [integrand,show b w = 0 from he]
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr ?_)
    (hk.of_isClosed_subset (isClosed_tsupport _) sub)
  intro w
  by_cases h : w ∈ tsupport b
  · have hi := (hs w h).1
    have hj := (hs w h).2
    have ci : Continuous (fun v : Cross l n (F.N i) (F.N j) => firstArg z.1 v) := by
      unfold firstArg
      fun_prop
    have cj : Continuous (@secondArg l n (F.N i) (F.N j)) := by
      unfold secondArg
      fun_prop
    have ca : ∀ k : Fin r, ∀ q ∈ (F.P k).Ω, ContinuousAt (rayAmplitude (F.P k) R) q := by
      intro k q hq
      have ha := (F.P k).rep.2.2.2.1.1.1.continuousOn.continuousAt
        (x := (q.1,R • q.2)) ((rectangle Y X).isOpen.prod isOpen_univ |>.mem_nhds
          ⟨((F.P k).rep.1 hq).1,Set.mem_univ _⟩)
      exact (continuousAt_const (y := R ^ (-phaseOrder (l+n) (F.N k) (F.P k).order))).smul (ha.comp (f := fun p : Space l n (F.N k) => (p.1,R • p.2)) (continuousAt_fst.prodMk
        ((continuousAt_const (y := R)).smul continuousAt_snd)))
    have cp : ∀ k : Fin r, ∀ q ∈ (F.P k).Ω, ContinuousAt (F.P k).φ q := by
      intro k q hq
      have hh := (F.P k).rep.2.1.1
      exact hh.2.1.continuousOn.continuousAt (hh.1.1.mem_nhds hq)
    have ph : ContinuousAt (crossPhase (F.P i) (F.P j) z) w :=
      ((cp j _ hj |>.comp cj.continuousAt).sub
        (cp i _ hi |>.comp ci.continuousAt)).add
        ((object z).2.continuous.continuousAt.comp
          ((continuousAt_fst.comp continuousAt_snd).sub continuousAt_const))
    unfold integrand
    exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul ph))).cexp.mul
      ((((Complex.continuous_ofReal.continuousAt.comp hb.continuousAt).mul
        (u.continuous.continuousAt.comp (continuousAt_fst.comp continuousAt_snd))).mul
          ((ca i _ hi).comp ci.continuousAt).star).mul ((ca j _ hj).comp cj.continuousAt))
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp
      (mt (@sub w) h)).symm

variable {D : Fin d → Piece l n} {u : TestSpace X}

structure Contributes (F : Family Y X r) (D : Fin d → Piece l n) (z : E n × E n)
    (u : TestSpace X) (i j : Fin r) (b : Cross l n (F.N i) (F.N j) → ℝ) : Prop where
  int : ∀ k, IntegrableOn (density F (D k) z i j b) (D k).U
  limit : Tendsto (core (F.P i) (F.P j) z u b) atTop
    (𝓝 (∑ k, ∫ t in (D k).U, density F (D k) z i j b t))

lemma contributes_zero : Contributes F D z u i j 0 := by
  constructor
  · intro k
    unfold density
    simp [IntegrableOn]
  · unfold core
    simp [density]

lemma Contributes.add {b b' : Cross l n (F.N i) (F.N j) → ℝ}
    (h : Contributes F D z u i j b) (h' : Contributes F D z u i j b')
    (hi : ∀ R, Integrable (integrand F z u i j b R))
    (hi' : ∀ R, Integrable (integrand F z u i j b' R)) :
    Contributes F D z u i j (b + b') := by
  constructor
  · intro k
    rw [density_add]
    exact (h.int k).add (h'.int k)
  · have eq : core (F.P i) (F.P j) z u (b+b') =
        core (F.P i) (F.P j) z u b + core (F.P i) (F.P j) z u b' := by
      ext R
      simp only [core,Pi.add_apply,Complex.ofReal_add,add_mul,mul_add]
      rw [← mul_add]
      exact congrArg (_ * ·) (integral_add (hi R) (hi' R))
    have e k : (∫ t in (D k).U, density F (D k) z i j (b+b') t) =
        (∫ t in (D k).U, density F (D k) z i j b t) +
        (∫ t in (D k).U, density F (D k) z i j b' t) := by
      rw [density_add]
      exact integral_add (h.int k) (h'.int k)
    simp_rw [eq,e,Finset.sum_add_distrib]
    exact h.limit.add h'.limit

theorem contributes_of_local {b : Cross l n (F.N i) (F.N j) → ℝ}
    (hb : Window F i j z b)
    (hl : ∀ x ∈ tsupport b, ∃ V ∈ 𝓝 x, ∀ f, ContDiff ℝ ∞ f →
      tsupport f ⊆ tsupport b → tsupport f ⊆ V → Contributes F D z u i j f) :
    Contributes F D z u i j b := by
  let p := fun f => Contributes F D z u i j f ∧ ∀ R, Integrable (integrand F z u i j f R)
  have h : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ tsupport b → p f := by
    refine localize hb.2.1 p ⟨contributes_zero,?_⟩ ?_ ?_
    · intro R
      unfold integrand
      simp
    · rintro f g ⟨hf,hif⟩ ⟨hg,hig⟩
      refine ⟨hf.add hg hif hig,fun R => ?_⟩
      have eq : integrand F z u i j (f+g) R =
          integrand F z u i j f R + integrand F z u i j g R := by
        ext w
        simp only [integrand,Pi.add_apply,Complex.ofReal_add,add_mul,mul_add]
      rw [eq]
      exact (hif R).add (hig R)
    · intro x hx
      obtain ⟨V,hV,h⟩ := hl x hx
      exact ⟨V,hV,fun f hf hs hv => ⟨h f hf hs hv,integrand_int hf.continuous
        (hb.2.1.of_isClosed_subset (isClosed_tsupport _) hs)
        (fun w hw => hb.2.2.1 w (hs hw)) u⟩⟩
  exact (h b hb.1 Set.Subset.rfl).1

theorem assemble (hd : ∀ k, Piece.Valid F (D k) z C)
    {β : ∀ i j, Cross l n (F.N i) (F.N j) → ℝ} (hb : ∀ i j, Window F i j z (β i j))
    (hc : ∀ i j, Contributes F D z u i j (β i j)) :
    Tendsto (coreSum F z u β) atTop (𝓝 (∑ k, ∫ t in (D k).U, pairSum F (D k) z t)) := by
  have eq k : (∫ t in (D k).U, pairSum F (D k) z t) =
      ∑ i, ∑ j, ∫ t in (D k).U, density F (D k) z i j (β i j) t := by
    have hi i j := (hc i j).int k
    calc
      _ = ∫ t in (D k).U, ∑ i, ∑ j, density F (D k) z i j (β i j) t := by
        apply setIntegral_congr_fun (hd k).op.measurableSet
        intro t ht
        simp_rw [density_window (hd k) ht (hb _ _)]
        rfl
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)
  simp_rw [eq]
  rw [Finset.sum_comm]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [Finset.sum_comm]
  exact tendsto_finsetSum _ fun j _ => (hc i j).limit

open FioLimits

lemma ray_bound {N : ℕ} (A : Patch Y X N) {K : Set (Space l n N)}
    (hk : IsCompact K) (hs : K ⊆ A.Ω) (a : ℝ)
    (he : a = 0 ∨ ∀ p ∈ K, p ∉ phaseEssentialSupport A.a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∀ q ∈ K,
      R ^ a * ‖rayAmplitude A R q‖ ≤ B := by
  let μ := phaseOrder (l+n) N A.order
  have ha : phaseSymbol (rectangle Y X) μ A.a := by
    simpa [μ,E] using A.rep.2.2.2.1.1
  have sub : K ⊆ (rectangle Y X : Set _) ×ˢ {t | t ≠ 0} :=
    fun p hp => ⟨(A.rep.1 (hs hp)).1,(A.rep.2.1.1.1.2 p (hs hp)).1⟩
  have hh : phaseBounds (rays K) (μ-a) A.a := by
    rcases he with rfl|h
    · rw [sub_zero]
      exact symbolRays ha hk (hs.trans A.rep.1)
    exact rapidRays ha hk sub h _
  obtain ⟨B,hB,h⟩ := rescaledJets ha hk sub hh
    (r := fun R : Set.Ici (1:ℝ) => R.val) (fun R => R.property) 0 0 le_rfl
  refine ⟨B,hB,fun R hR q hq => ?_⟩
  have e := h ⟨R,hR⟩ q hq
  rw [norm_iteratedFDeriv_zero] at e
  change ‖(R ^ (-(μ-a)) : ℝ) • A.a (q.1,R • q.2)‖ ≤ B at e
  change R ^ a * ‖(R ^ (-μ) : ℝ) • A.a (q.1,R • q.2)‖ ≤ B
  have hr := zero_lt_one.trans_le hR
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),← mul_assoc,
    ← Real.rpow_add hr,show a + -μ = -(μ-a) by ring]
  rwa [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)] at e

lemma rapid_core {b : Cross l n (F.N i) (F.N j) → ℝ}
    (hb : Continuous b) (hk : HasCompactSupport b)
    (hs : ∀ w ∈ tsupport b, firstArg z.1 w ∈ (F.P i).Ω ∧ secondArg w ∈ (F.P j).Ω)
    (he : (∀ w ∈ tsupport b, firstArg z.1 w ∉ phaseEssentialSupport (F.P i).a) ∨
          (∀ w ∈ tsupport b, secondArg w ∉ phaseEssentialSupport (F.P j).a)) :
    Tendsto (core (F.P i) (F.P j) z u b) atTop (𝓝 0) := by
  let W := Cross l n (F.N i) (F.N j)
  let s := (((2*n+F.N i+F.N j : ℕ) : ℝ) / 2)
  have ex : ∃ a a' : ℝ, a + a' = s+1 ∧
      (a = 0 ∨ ∀ w ∈ tsupport b, firstArg z.1 w ∉ phaseEssentialSupport (F.P i).a) ∧
      (a' = 0 ∨ ∀ w ∈ tsupport b, secondArg w ∉ phaseEssentialSupport (F.P j).a) := by
    rcases he with h|h
    · exact ⟨s+1,0,add_zero _,.inr h,.inl rfl⟩
    exact ⟨0,s+1,zero_add _,.inl rfl,.inr h⟩
  obtain ⟨a,a',e,hi,hj⟩ := ex
  have ci : Continuous (fun v : W => firstArg z.1 v) := by unfold W firstArg; fun_prop
  have cj : Continuous (@secondArg l n (F.N i) (F.N j)) := by unfold secondArg; fun_prop
  obtain ⟨A,hA,h⟩ := ray_bound (F.P i) (hk.image ci)
    (Set.image_subset_iff.mpr fun w hw => (hs w hw).1) a
    (hi.imp_right (by rintro H _ ⟨w,hw,rfl⟩; exact H w hw))
  obtain ⟨B,hB,h'⟩ := ray_bound (F.P j) (hk.image cj)
    (Set.image_subset_iff.mpr fun w hw => (hs w hw).2) a'
    (hj.imp_right (by rintro H _ ⟨w,hw,rfl⟩; exact H w hw))
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    ((Complex.continuous_ofReal.comp hb).mul
      (u.continuous.comp (continuous_fst.comp continuous_snd))).continuousOn
  let c := star (phaseFactor (l+n) (F.N i)) * phaseFactor (l+n) (F.N j)
  have ht : Tendsto (fun R : ℝ => (‖c‖ * ((C*A*B) * volume.real (tsupport b))) / R)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hr
  have hr' := zero_lt_one.trans_le hr
  have pos : 0 < R ^ (s+1) := Real.rpow_pos_of_pos hr' _
  have bound : ‖∫ w, integrand F z u i j b R w‖ ≤
      (C*A*B / R^(s+1)) * volume.real (tsupport b) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport b)
      (by intro w hw; simp [integrand,image_eq_zero_of_notMem_tsupport hw])]
    apply norm_setIntegral_le_of_norm_le_const hk.measure_lt_top
    intro w hw
    have hi' := h R hr _ ⟨w,hw,rfl⟩
    have hj' := h' R hr _ ⟨w,hw,rfl⟩
    have hC' : ‖(b w : ℂ) * u w.2.1‖ ≤ C := hC w hw
    rw [le_div_iff₀ pos,← e,Real.rpow_add hr']
    unfold integrand
    rw [norm_mul,Complex.norm_exp,show (Complex.I * ↑(R * crossPhase (F.P i) (F.P j) z w)).re = 0
      by simp,Real.exp_zero,one_mul,norm_mul,norm_mul,norm_star]
    convert mul_le_mul (mul_le_mul hC' hi' (by positivity) ((norm_nonneg _).trans hC'))
      hj' (by positivity) (mul_nonneg ((norm_nonneg _).trans hC') hA) using 1
    ring
  change ‖c * ↑(R ^ s) * (∫ w, integrand F z u i j b R w)‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hr'.le _)]
  apply (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ ‖c‖ * R ^ s)).trans
  rw [Real.rpow_add hr',Real.rpow_one]
  exact le_of_eq (by field_simp)

open private jets jets.mul jets.common from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private compBounds from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalStationary

abbrev Radius := Set.Ici (1 : ℝ)

lemma ray_jets {N : ℕ} (A : Patch Y X N) {K : Set (Space l n N)}
    (hk : IsCompact K) (hs : K ⊆ A.Ω) :
    (∀ R : Radius, ContDiffOn ℝ ∞ (rayAmplitude A R) A.Ω) ∧
    ∀ m, jets K m (fun R : Radius => rayAmplitude A R) := by
  have ha : phaseSymbol (rectangle Y X) (phaseOrder (l+n) N A.order) A.a := by
    simpa [E] using A.rep.2.2.2.1.1
  constructor
  · intro R
    exact (contDiffOn_const (c := (R.val ^ (-phaseOrder (l+n) N A.order) : ℝ))).smul (ha.1.comp (f := ⇑(dil (E l × E n) N R)) (dil (E l × E n) N R).contDiff.contDiffOn
      (fun _ hp => ⟨(A.rep.1 hp).1,trivial⟩))
  exact fun m => rescaledJets ha hk
    (fun p hp => ⟨(A.rep.1 (hs hp)).1,(A.rep.2.1.1.1.2 p (hs hp)).1⟩)
    (symbolRays ha hk (hs.trans A.rep.1)) (r := fun R : Radius => R.val)
    (fun R => R.property) m

def amplitude (F : Family Y X r) (z : E n × E n) (u : TestSpace X) (i j : Fin r)
    (b : Cross l n (F.N i) (F.N j) → ℝ) (R : Radius)
    (w : Cross l n (F.N i) (F.N j)) :=
  ↑(b w) * u w.2.1 * star (rayAmplitude (F.P i) R (firstArg z.1 w)) *
    rayAmplitude (F.P j) R (secondArg w)

def region (F : Family Y X r) (z : E n × E n) (i j : Fin r) :=
  {w : Cross l n (F.N i) (F.N j) | firstArg z.1 w ∈ (F.P i).Ω ∧ secondArg w ∈ (F.P j).Ω}

lemma region_smooth (F : Family Y X r) (z : E n × E n) (i j : Fin r) :
    IsOpen (region F z i j) ∧
    ContDiffOn ℝ ∞ (crossPhase (F.P i) (F.P j) z) (region F z i j) := by
  have ci : ContDiff ℝ ∞ (fun v : Cross l n (F.N i) (F.N j) => firstArg z.1 v) := by
    unfold firstArg
    fun_prop
  have cj : ContDiff ℝ ∞ (@secondArg l n (F.N i) (F.N j)) := by unfold secondArg; fun_prop
  have hi := (F.P i).rep.2.1.1
  have hj := (F.P j).rep.2.1.1
  refine ⟨(hi.1.1.preimage ci.continuous).inter (hj.1.1.preimage cj.continuous),?_⟩
  exact ((hj.2.1.comp cj.contDiffOn (fun _ h => h.2)).sub
    (hi.2.1.comp ci.contDiffOn (fun _ h => h.1))).add
    ((object z).2.contDiff.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)).contDiffOn

theorem amplitude_jets {b : Cross l n (F.N i) (F.N j) → ℝ}
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hs : tsupport b ⊆ region F z i j)
    (u : TestSpace X) :
    (∀ R, tsupport (amplitude F z u i j b R) ⊆ tsupport b) ∧
    (∀ R, ContDiff ℝ ∞ (amplitude F z u i j b R)) ∧
    ∀ m, jets (tsupport b) m (amplitude F z u i j b) := by
  let W := Cross l n (F.N i) (F.N j)
  let O := region F z i j
  have ho := (region_smooth F z i j).1
  have ci : ContDiff ℝ ∞ (fun v : W => firstArg z.1 v) := by unfold firstArg W; fun_prop
  have cj : ContDiff ℝ ∞ (@secondArg l n (F.N i) (F.N j)) := by unfold secondArg; fun_prop
  have mi : Set.MapsTo (fun v : W => firstArg z.1 v) O (F.P i).Ω := fun _ h => h.1
  have mj : Set.MapsTo (@secondArg l n (F.N i) (F.N j)) O (F.P j).Ω := fun _ h => h.2
  obtain ⟨si,ji⟩ := ray_jets (F.P i) (hk.image ci.continuous) (mi.mono_left hs).image_subset
  obtain ⟨sj,jj⟩ := ray_jets (F.P j) (hk.image cj.continuous) (mj.mono_left hs).image_subset
  let L := fun R : Radius => rayAmplitude (F.P i) R ∘ (fun v : W => firstArg z.1 v)
  let T := fun R : Radius => rayAmplitude (F.P j) R ∘ (@secondArg l n (F.N i) (F.N j))
  let B := fun w : W => (b w : ℂ) * u w.2.1
  have hB : ContDiff ℝ ∞ B := (Complex.ofRealCLM.contDiff.comp hb).mul
    (u.contDiff.comp (contDiff_fst.comp contDiff_snd))
  have hL (R) : ContDiffOn ℝ ∞ (Complex.conjLIE ∘ L R) O :=
    Complex.conjCLE.contDiff.comp_contDiffOn ((si R).comp ci.contDiffOn mi)
  have hT (R) : ContDiffOn ℝ ∞ (T R) O := (sj R).comp cj.contDiffOn mj
  have sub R : tsupport (amplitude F z u i j b R) ⊆ tsupport b := by
    apply closure_mono
    intro w hw he
    apply hw
    simp [amplitude,show b w = 0 from he]
  refine ⟨sub,?_,?_⟩
  · intro R
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ tsupport b
    · exact ((hB.contDiffOn.mul (hL R)).mul (hT R)).contDiffAt (ho.mem_nhds (hs hw))
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@sub R w) hw))
  intro m
  have jl : jets (tsupport b) m L := compBounds hk ho hs (F.P i).rep.2.1.1.1.1
    ci.contDiffOn mi si m (ji m)
  have jt : jets (tsupport b) m T := compBounds hk ho hs (F.P j).rep.2.1.1.1.1
    cj.contDiffOn mj sj m (jj m)
  have jstar : jets (tsupport b) m (fun R => Complex.conjLIE ∘ L R) := by
    intro k h
    obtain ⟨C,hC,hc⟩ := jl k h
    exact ⟨C,hC,fun R w hw => by rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]; exact hc R w hw⟩
  exact jets.mul (jets.mul (fixedJets hk hB) jstar ho hs (fun _ => hB.contDiffOn) hL)
    jt ho hs (fun R => hB.contDiffOn.mul (hL R)) hT

theorem nonstationary_core {b : Cross l n (F.N i) (F.N j) → ℝ}
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hs : tsupport b ⊆ region F z i j)
    (hne : ∀ w ∈ tsupport b, fderiv ℝ (crossPhase (F.P i) (F.P j) z) w ≠ 0) :
    Tendsto (core (F.P i) (F.P j) z u b) atTop (𝓝 0) := by
  let φ := crossPhase (F.P i) (F.P j) z
  let s := (((2*n+F.N i+F.N j : ℕ) : ℝ) / 2)
  obtain ⟨M,hM⟩ := exists_nat_gt s
  obtain ⟨ho,hp⟩ := region_smooth F z i j
  obtain ⟨ht,hf,hj⟩ := amplitude_jets hb hk hs u
  obtain ⟨B,hB⟩ := jets.common (hj M)
  have dc : ContinuousOn (fderiv ℝ φ) (tsupport b) := fun w hw =>
    ((hp.contDiffAt (ho.mem_nhds (hs hw))).fderiv_right (m := ∞)
      (by simp)).continuousAt.continuousWithinAt
  obtain ⟨c,hc,hl⟩ := hk.exists_forall_le' dc.norm
    (fun w hw => norm_pos_iff.mpr (hne w hw))
  have hD (j : ℕ) : ContinuousOn (fun w => ‖iteratedFDeriv ℝ j φ w‖) (tsupport b) :=
    fun w hw => ((hp.contDiffAt (ho.mem_nhds (hs hw))).iteratedFDeriv_right
      (m := ∞) (by simp)).continuousAt.norm.continuousWithinAt
  obtain ⟨D,hD'⟩ := hk.exists_bound_of_continuousOn
    (continuousOn_finsetSum (Finset.range (M+2)) (fun j _ => hD j))
  obtain ⟨C,hC,hi⟩ := Shells.uniformIBP ((volume.prod volume).prod (volume.prod volume) : Measure (Cross l n (F.N i) (F.N j))) hk M c (max D B) hc
  let a := star (phaseFactor (l+n) (F.N i)) * phaseFactor (l+n) (F.N j)
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hM)).const_mul (‖a‖ * C)
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hr
  let r : Radius := ⟨R,hr⟩
  have e := hi φ _ _ ho hp (hf r) (ht r) (by
    intro w hw
    have hm := ht r hw
    refine ⟨hs hm,hl w hm,?_,fun j hj => (hB r w hm j hj).trans (le_max_right _ _)⟩
    intro j hj
    apply le_trans _ (le_max_left _ _)
    apply le_trans _ ((le_abs_self _).trans (hD' w hm))
    exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j φ w‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))) R hr
  have hr' := zero_lt_one.trans_le hr
  unfold core
  simp only [Complex.ofReal_mul,← mul_assoc Complex.I]
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hr'.le _)]
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ ‖a‖ * R ^ s)).trans
  change ‖a‖ * R ^ s * (C * (R ^ M)⁻¹) ≤ ‖a‖ * C * R ^ (-((M:ℝ) - s))
  rw [neg_sub,Real.rpow_sub hr',Real.rpow_natCast]
  exact le_of_eq (by ring)

lemma contributes_away (hd : ∀ k, Piece.Valid F (D k) z C)
    {b : Cross l n (F.N i) (F.N j) → ℝ}
    (hne : ∀ w ∈ tsupport b, ¬ Matches F i j z w)
    (h : Tendsto (core (F.P i) (F.P j) z u b) atTop (𝓝 0)) :
    Contributes F D z u i j b := by
  have eq k : Set.EqOn (density F (D k) z i j b) 0 (D k).U := by
    intro t ht
    have hp := hd k
    have hc : ((D k).point z t).2 = object z := (hp.chart t ht).2.2.self_of_nhds.2.1
    have htot := hp.total t ht
    unfold density
    rw [Finset.sum_eq_zero, mul_zero,mul_zero]
    · rfl
    intro q hq
    refine Finset.sum_eq_zero fun q' hq' => ?_
    have hm := join_matches hc
      (show q ∈ branches F _ i by rw [← branchSet_eq htot i]; exact hq)
      (show q' ∈ branches F _ j by rw [← branchSet_eq htot j]; exact hq')
    rw [image_eq_zero_of_notMem_tsupport (f := b) (fun hs => hne _ hs hm),
      Complex.ofReal_zero,zero_mul]
  constructor
  · intro k
    exact (integrableOn_zero).congr_fun (eq k).symm (hd k).op.measurableSet
  · have e k : (∫ t in (D k).U, density F (D k) z i j b t) = 0 := by
      rw [setIntegral_congr_fun (hd k).op.measurableSet (eq k)]
      simp
    simpa only [e,Finset.sum_const_zero] using h

lemma outside_essential {N : ℕ} (A : Patch Y X N) {p : Space l n N}
    (hp : p ∈ A.Ω) (he : p ∉ phaseEssentialSupport A.a) :
    ∀ᶠ q in 𝓝 p, q ∉ phaseEssentialSupport A.a := by
  by_contra hn
  apply he
  refine ⟨(A.rep.2.1.1.1.2 _ hp).1,?_⟩
  rintro ⟨V,hV,hpV,h⟩
  exact hn ((hV.1.eventually_mem hpV).mono fun q hq e => e.2 ⟨V,hV,hq,h⟩)

/-- It suffices to handle arbitrarily small cutoffs about actual supported matches. -/
theorem reduce_to_matches (stationary : ProbeCritical.Expected.stationary)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    (hd : ∀ k, Piece.Valid F (D k) z C)
    {β : ∀ i j, Cross l n (F.N i) (F.N j) → ℝ} (hb : ∀ i j, Window F i j z (β i j))
    (hm : ∀ i j w, Matches F i j z w → ∃ V ∈ 𝓝 w, ∀ f, ContDiff ℝ ∞ f →
      tsupport f ⊆ tsupport (β i j) → tsupport f ⊆ V → Contributes F D z u i j f) :
    Tendsto (coreSum F z u β) atTop (𝓝 (∑ k, ∫ t in (D k).U, pairSum F (D k) z t)) := by
  refine assemble hd hb fun i j => contributes_of_local (hb i j) ?_
  intro w hw
  by_cases h : Matches F i j z w
  · exact hm i j w h
  have sub : tsupport (β i j) ⊆ region F z i j := fun _ hv => (hb i j).2.2.1 _ hv
  have compact : ∀ f : Cross l n (F.N i) (F.N j) → ℝ,
      tsupport f ⊆ tsupport (β i j) → HasCompactSupport f :=
    fun f hs => (hb i j).2.1.of_isClosed_subset (isClosed_tsupport f) hs
  have st := stationary F C m hyp hl z hx hξ i j
  by_cases hi : firstArg z.1 w ∈ phaseEssentialSupport (F.P i).a
  · by_cases hj : secondArg w ∈ phaseEssentialSupport (F.P j).a
    · let φ := crossPhase (F.P i) (F.P j) z
      have hn : fderiv ℝ φ w ≠ 0 := mt ((st w).1 (sub hw).1 (sub hw).2 hi hj).mp h
      obtain ⟨ho,hp⟩ := region_smooth F z i j
      have hc : ContinuousAt (fderiv ℝ φ) w :=
        ((hp.contDiffAt (ho.mem_nhds (sub hw))).fderiv_right (m := ∞) (by simp)).continuousAt
      refine ⟨_,hc.eventually_ne hn,fun f hf hs hv => contributes_away hd ?_
        (nonstationary_core hf (compact f hs) (hs.trans sub) (fun _ h => hv h))⟩
      rintro v hfv hm'
      obtain ⟨c,hc',hq,hq'⟩ := hm'
      exact hv hfv (((st v).1 (sub (hs hfv)).1 (sub (hs hfv)).2 hq.1.2 hq'.1.2).mpr
        ⟨c,hc',hq,hq'⟩)
    · have cj : Continuous (@secondArg l n (F.N i) (F.N j)) := by unfold secondArg; fun_prop
      have ev := cj.continuousAt.eventually (outside_essential (F.P j) (sub hw).2 hj)
      refine ⟨_,ev,fun f hf hs hv => contributes_away hd ?_
        (rapid_core hf.continuous (compact f hs) (fun _ h => sub (hs h)) (.inr fun _ h => hv h))⟩
      rintro v hfv ⟨_,_,_,hq⟩
      exact hv hfv hq.1.2
  · have ci : Continuous (fun v : Cross l n (F.N i) (F.N j) => firstArg z.1 v) := by
      unfold firstArg
      fun_prop
    have ev := ci.continuousAt.eventually (outside_essential (F.P i) (sub hw).1 hi)
    refine ⟨_,ev,fun f hf hs hv => contributes_away hd ?_
      (rapid_core hf.continuous (compact f hs) (fun _ h => sub (hs h)) (.inl fun _ h => hv h))⟩
    rintro v hfv ⟨_,_,hq,_⟩
    exact hv hfv hq.1.2

section Quadratic
open Principal.Quadratic AN15
variable {e m : ℕ} {K : Set (E e × E m)} {f : Radius → E e × E m → ℂ}
    {H : Matrix (Fin m) (Fin m) ℝ} {a : E e → ℂ}

/-- Only convergence at the zero section is needed. The estimates of order
zero and one give domination and pointwise convergence independently. -/
theorem mean_limit (hf : Principal.Quadratic.Family K f)
    (hh : H.IsHermitian) (hd : H.det ≠ 0)
    (ha : ∀ t, Tendsto (fun R => f R (t,0)) atTop (𝓝 (a t))) :
    Tendsto (fun R : Radius => ∫ t, mean H R (f R) t) atTop (𝓝 (∫ t, a t)) := by
  have hr : ∀ R : Radius, 1 ≤ R.val := fun R => R.property
  have hR : Tendsto (fun R : Radius => R.val) atTop atTop :=
    tendsto_Ici_atTop.mp tendsto_id
  have hc := hf.compact.image continuous_fst
  obtain ⟨B,hB,b⟩ := hf.expansion H hr hh hd 0 0
  obtain ⟨C,hC,c⟩ := hf.expansion H hr hh hd 1 0
  have hm (R : Radius) : HasCompactSupport (f R) :=
    hf.compact.of_isClosed_subset (isClosed_tsupport _) (hf.supp R)
  refine tendsto_integral_filter_of_dominated_convergence
    ((Prod.fst '' K).indicator (fun _ => B)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun R =>
      (mean_smooth H (hf.smooth R) (hm R) R).continuous.aestronglyMeasurable
  · refine Eventually.of_forall fun R => Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ Prod.fst '' K
    · rw [Set.indicator_of_mem ht]
      simpa [Mixed.Localization.jetNorm,remainder,norm_iteratedFDeriv_zero] using b R t
    have hz (w : E m) : f R (t,w) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hw => ht ⟨(t,w),hf.supp R hw,rfl⟩
    simp [mean,hz,Set.indicator_of_notMem ht]
  · exact (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const hc.measure_lt_top.ne)
  · refine Eventually.of_forall fun t => ?_
    have h : Tendsto (fun R : Radius => mean H R (f R) t - f R (t,0)) atTop (𝓝 0) := by
      have hl := hR.inv_tendsto_atTop.const_mul C
      rw [mul_zero] at hl
      apply squeeze_zero_norm' _ hl
      exact Eventually.of_forall fun R => by
        simpa [Mixed.Localization.jetNorm,remainder,coeff,quadraticOpIterate,
          norm_iteratedFDeriv_zero] using c R t
    simpa using h.add (ha t)

theorem quadratic_limit (hf : Principal.Quadratic.Family K f)
    (hh : H.IsHermitian) (hd : H.det ≠ 0)
    (ha : ∀ t, Tendsto (fun R => f R (t,0)) atTop (𝓝 (a t))) :
    Tendsto (fun R : Radius => ↑(R.val ^ ((m:ℝ)/2)) *
      ∫ p : E e × E m, Complex.exp (Complex.I * R.val *
        ↑(dot p.2 (H.toEuclideanLin p.2)) / 2) * f R p) atTop
      (𝓝 (↑((2 * π : ℝ) ^ ((m:ℝ)/2)) *
        Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|) *
        ∫ t, a t)) := by
  apply Tendsto.congr' _ ((mean_limit hf hh hd ha).const_mul _)
  refine Eventually.of_forall fun R => ?_
  have hr : 0 < R.val := zero_lt_one.trans_le R.property
  let g := fun p : E e × E m => Complex.exp (Complex.I * R.val *
    ↑(dot p.2 (H.toEuclideanLin p.2)) / 2)
  have hg : Continuous g := by
    have h : Continuous H.toEuclideanLin := H.toEuclideanLin.continuous_of_finiteDimensional
    unfold g dot
    fun_prop
  have hi : Integrable (fun p => g p * f R p) (volume.prod volume) :=
    (hg.mul (hf.smooth R).continuous).integrable_of_hasCompactSupport
      (hf.compact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_mul_subset_right.trans (hf.supp R)))
  have eq : ↑((2 * π : ℝ) ^ ((m:ℝ)/2)) *
        Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|) =
      ↑(R.val ^ ((m:ℝ)/2)) * factor H R.val := by
    unfold Principal.Quadratic.factor
    rw [Real.div_rpow (by positivity) hr.le,Complex.ofReal_div]
    have ne : (↑(R.val ^ ((m:ℝ)/2)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [← mul_div_assoc,← mul_assoc,mul_div_cancel₀ _ ne]
  dsimp only
  rw [eq,mul_assoc,← integral_const_mul,Measure.volume_eq_prod,integral_prod _ hi]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t => mul_div_cancel₀ _ (factor_ne H hd hr)

end Quadratic


open AN15

lemma regular_center {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} {f : E m → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hc : fderiv ℝ f 0 = 0)
    (he : ∀ x y, dot x (H.toEuclideanLin y) = hess f 0 x y) (hd : H.det ≠ 0) :
    H.IsHermitian ∧ RegularCenter f := by
  have sym : ∀ x y, hess f 0 x y = hess f 0 y x := hf.isSymmSndFDerivAt (by simp)
  have hh : H.IsHermitian := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mp
    intro x y
    rw [real_inner_comm]
    exact (he y x).trans ((sym y x).trans (he x y).symm)
  have inj : Function.Injective (hess f 0).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change hess f 0 x = 0 at hx
    have hx' : H.toEuclideanLin x = 0 := by
      apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
      exact (he _ x).trans ((sym _ x).trans (by rw [hx]; rfl))
    have eq : H.mulVec x.ofLp = H.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      exact congrArg WithLp.ofLp hx'
    have hz := (Matrix.mulVec_injective_iff_isUnit.mpr
      (H.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))) eq
    exact WithLp.ofLp_injective _ hz
  have dim := (InnerProductSpace.toDual ℝ (E m)).toLinearEquiv.finrank_eq
  exact ⟨hh,hc,sym,(LinearEquiv.ofBijective _ ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv,rfl⟩

open private fixedFactor localInverse from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.NormalQuadratic

theorem normalize_phase {e m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ}
    {f : E e → E m → ℝ}
    (hs : ∀ᶠ p in 𝓝 (0,0), ContDiffAt ℝ ∞ (Function.uncurry f) p)
    (hc : ∀ᶠ t in 𝓝 0, fderiv ℝ (f t) 0 = 0) (hr : RegularCenter (f 0))
    (hz : ∀ᶠ t in 𝓝 0, f t 0 = 0)
    (he : ∀ x y, dot x (H.toEuclideanLin y) = hess (f 0) 0 x y) :
    ∃ G : E e × E m → E e × E m, G 0 = 0 ∧
      HasFDerivAt G (ContinuousLinearMap.id ℝ _) 0 ∧
      (∀ᶠ t in 𝓝 0, G (t,0) = (t,0)) ∧
      ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ G p ∧
        f (G p).1 (G p).2 = (1/2:ℝ) * dot p.2 (H.toEuclideanLin p.2) := by
  obtain ⟨B,hB,h⟩ := fixedFactor hs hc hr
  let T := fun p : E e × E m => (p.1,B p p.2)
  have hT : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ T p := h.mono fun _ hx =>
    contDiffAt_fst.prodMk (hx.1.clm_apply contDiffAt_snd)
  have dT : HasFDerivAt T (ContinuousLinearMap.id ℝ _) 0 := by
    have db := (h.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    apply (hasFDerivAt_fst.prodMk (db.clm_apply hasFDerivAt_snd)).congr_fderiv
    ext v <;> simp [hB]
  have tz (v : E e) : T (v,0) = (v,0) := Prod.ext rfl (map_zero _)
  obtain ⟨G,hL,hR⟩ := localInverse hT rfl fun v hv => by rw [dT.fderiv] at hv; exact hv
  have t0 : T 0 = 0 := tz 0
  rw [t0] at hR
  have g0 : G 0 = 0 := by simpa only [t0] using hL.self_of_nhds
  have dg := (hR.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have d : HasFDerivAt T (ContinuousLinearMap.id ℝ _) (G 0) := by rw [g0]; exact dT
  have eq : T ∘ G =ᶠ[𝓝 0] id := hR.mono fun _ hr => hr.2
  have tg : Tendsto G (𝓝 0) (𝓝 0) := by simpa only [g0] using dg.continuousAt.tendsto
  refine ⟨G,g0,dg.congr_fderiv ((d.comp _ dg).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq eq)),?_,?_⟩
  · have ins : ContinuousAt (fun t : E e => (t,(0:E m))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ins.eventually hL] with t ht
    exact (congrArg G (tz t)).symm.trans ht
  filter_upwards [hR,tg.eventually h,(continuousAt_fst.tendsto.comp tg).eventually hz] with p hp hb hzero
  change f (G p).1 0 = 0 at hzero
  have hy : B (G p) (G p).2 = p.2 := congrArg Prod.snd hp.2
  refine ⟨hp.1,?_⟩
  rw [← sub_zero (f _ _),← hzero,hb.2.1,← hb.2.2 (G p).2 (G p).2,hy,← he]

section Center
open CrossGeometry
variable {t : E (l-n)} {q : Space l n (F.N i)} {q' : Space l n (F.N j)}
  {g : OpenPartialHomeomorph (Coord l n (F.N i) (F.N j)) (Cross l n (F.N i) (F.N j))}
  {J : ℝ} {H : Matrix (Fin (2*n+F.N i+F.N j)) (Fin (2*n+F.N i+F.N j)) ℝ}

theorem chart_quadratic (h : Laws F C z P t i j q q' g J H)
    (h0 : g 0 ∈ region F z i j) :
    H.IsHermitian ∧ H.det ≠ 0 ∧
    ∃ G : Coord l n (F.N i) (F.N j) → Coord l n (F.N i) (F.N j),
      G 0 = 0 ∧ HasFDerivAt G (ContinuousLinearMap.id ℝ _) 0 ∧
      (∀ᶠ v in 𝓝 0, G (v,0) = (v,0)) ∧
      ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ G p ∧
        crossPhase (F.P i) (F.P j) z (g (G p)) = (1/2:ℝ) * dot p.2 (H.toEuclideanLin p.2) := by
  obtain ⟨hsrc,_,sg,_,crit,fib,_,_,_,_,_,he,hd,_⟩ := h
  let ψ := crossPhase (F.P i) (F.P j) z
  let f := fun v y => ψ (g (v,y))
  obtain ⟨ho,hp⟩ := region_smooth F z i j
  have ev : ∀ᶠ p in 𝓝 (0 : Coord l n (F.N i) (F.N j)),
      p ∈ g.source ∧ g p ∈ region F z i j :=
    (g.open_source.eventually_mem hsrc).and
      ((g.continuousAt hsrc).eventually (ho.eventually_mem h0))
  have smooth : ∀ᶠ p in 𝓝 (0,0), ContDiffAt ℝ ∞ (Function.uncurry f) p :=
    ev.mono fun p h => (hp.contDiffAt (ho.mem_nhds h.2)).comp p
      (sg.contDiffAt (g.open_source.mem_nhds h.1))
  have hc : ∀ᶠ v in 𝓝 0, fderiv ℝ (f v) 0 = 0 := by
    have ins : ContinuousAt (fun v : E (l-n) => (v, (0 : E (2*n+F.N i+F.N j)))) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ins.eventually ev] with v hv
    have dg := (sg.contDiffAt (g.open_source.mem_nhds hv.1)).differentiableAt (by simp)
    have dp := (hp.contDiffAt (ho.mem_nhds hv.2)).differentiableAt (by simp)
    have df := dp.hasFDerivAt.comp (0 : E (2*n+F.N i+F.N j))
      (dg.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right (𝕜 := ℝ) v 0))
    exact df.fderiv.trans (by rw [(crit (v,0) hv.1).mpr rfl]; rfl)
  have hf : ContDiffAt ℝ ∞ (f 0) 0 := smooth.self_of_nhds.comp 0
    (f := fun y => (0,y)) (by fun_prop)
  obtain ⟨hh,hr⟩ := regular_center hf hc.self_of_nhds he hd
  have ins : ContinuousAt (fun v : E (l-n) => (v,(0:E (2*n+F.N i+F.N j)))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  exact ⟨hh,hd,normalize_phase smooth hc hr
    ((ins.eventually ev).mono fun v hv => (fib v hv.1).1) he⟩

def lead {N : ℕ} (A : Patch Y X N) (q : Space l n N) :=
  limUnder atTop fun R => rayAmplitude A R q

lemma lead_limit {c : Rel l n} {A : SplitBase l n} {s : ℂ} (ht : Total F A c s)
    (hq : q ∈ branches F c i) :
    Tendsto (fun R => rayAmplitude (F.P i) R q) atTop (𝓝 (lead (F.P i) q)) := by
  obtain ⟨_,_,h⟩ := ht
  obtain ⟨S,_,hs,ha,_⟩ := h i
  have hq' : q ∈ S := by change q ∈ (S : Set _); rwa [hs]
  unfold lead rayAmplitude
  rw [(ha q hq').2.limUnder_eq]
  exact (ha q hq').2

theorem chart_coefficient (h : Laws F C z P t i j q q' g J H)
    (hp : Piece.Valid F P z C) (ht : t ∈ P.U)
    (hq : q ∈ branches F (P.point z t) i) (hq' : q' ∈ branches F (P.point z t) j)
    (hu : ∀ᶠ x in 𝓝 z.1, u x = 1) (b : Cross l n (F.N i) (F.N j) → ℝ) :
    Tendsto (fun R : Radius =>
      (↑(P.weight t) * scale l n (F.N i) (F.N j)) *
      (Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)) *
      (↑J * amplitude F z u i j b R (g 0))) atTop
      (𝓝 (scale l n (F.N i) (F.N j) * (↑(P.weight t * P.D t) *
        (↑(b (g 0)) * (star (sheet F P.A i q) * sheet F P.A j q'))))) := by
  obtain ⟨_,hg,_,_,_,_,_,_,_,_,_,_,_,coef⟩ := h
  have hc : (P.point z t).2 = object z := (hp.chart t ht).2.2.self_of_nhds.2.1
  have ex : q.1.2 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hq.2).trans hc)
  have ex' : q'.1.2 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hq'.2).trans hc)
  have ey : q.1.1 = q'.1.1 := congrArg (fun a : Rel l n => a.1.1) (hq.2.trans hq'.2.symm)
  have e1 : firstArg z.1 (g 0) = q := by rw [hg]; simp [firstArg,← ex]
  have e2 : secondArg (g 0) = q' := by rw [hg]; simp [secondArg,← ex',ey]
  have eu : u (g 0).2.1 = 1 := by rw [hg]; exact hu.self_of_nhds
  have hR : Tendsto (fun R : Radius => R.val) atTop atTop :=
    tendsto_Ici_atTop.mp tendsto_id
  have hi := (lead_limit (hp.total t ht) hq).comp hR
  have hj := (lead_limit (hp.total t ht) hq').comp hR
  have eq := coef (lead (F.P i) q) (lead (F.P j) q')
  change _ = ↑(P.D t) * star (sheet F P.A i q) * sheet F P.A j q' at eq
  simp only [amplitude,eu,e1,e2,mul_one]
  have lim := ((((hi.star.const_mul (b (g 0) : ℂ)).mul hj).const_mul (J:ℂ)).const_mul
    ((↑(P.weight t) * scale l n (F.N i) (F.N j)) *
      (Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|))))
  convert lim using 2 <;> try rfl
  rw [Complex.ofReal_mul]
  linear_combination -scale l n (F.N i) (F.N j) * (P.weight t : ℂ) * (b (g 0) : ℂ) * eq

end Center

lemma chart_at_match (chart : CrossGeometry.Expected.chart)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    (hd : ∀ k, Piece.Valid F (D k) z C)
    (part : ∀ c ∈ relevant F, c.2 = object z → ∑ k, (D k).share z c = 1)
    {w} (hm : Matches F i j z w) :
    ∃ k t, t ∈ (D k).U ∧ (D k).weight t ≠ 0 ∧
      firstArg z.1 w ∈ branches F ((D k).point z t) i ∧
      secondArg w ∈ branches F ((D k).point z t) j ∧
      ∃ g J H, CrossGeometry.Laws F C z (D k) t i j (firstArg z.1 w) (secondArg w) g J H ∧
        g 0 = w := by
  classical
  obtain ⟨c,hc,hq,hq'⟩ := hm
  have hr : c ∈ relevant F := Set.mem_iUnion.mpr ⟨i,_,hq.1,hq.2⟩
  have hne : (∑ k, (D k).share z c) ≠ 0 := by rw [part c hr hc]; exact one_ne_zero
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  unfold Piece.share at hk
  split at hk
  next he =>
    have hi : firstArg z.1 w ∈ branches F ((D k).point z ((D k).inv c)) i := he.2.symm ▸ hq
    have hj : secondArg w ∈ branches F ((D k).point z ((D k).inv c)) j := he.2.symm ▸ hq'
    obtain ⟨g,J,H,hg⟩ := chart hyp hl hx hξ (hd k) he.1 hi hj
    refine ⟨k,_,he.1,hk,hi,hj,g,J,H,hg,?_⟩
    have ex : w.2.1 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hq'.2).trans hc)
    rw [hg.2.1]
    exact Prod.ext rfl (Prod.ext ex.symm rfl)
  next => exact (hk rfl).elim

open private leadLimit from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalStationary

theorem lead_data {N : ℕ} (A : Patch Y X N) :
    ContDiffOn ℝ ∞ (lead A) A.Ω ∧
    ∀ q ∈ A.Ω, Tendsto (fun R => rayAmplitude A R q) atTop (𝓝 (lead A q)) := by
  have hc := A.rep.2.2.2.1
  rw [show Module.finrank ℝ (E l × E n) = l+n by simp [E]] at hc
  obtain ⟨c,he⟩ := Principal.inputExpansion hc
  have sub : A.Ω ⊆ (rectangle Y X : Set _) ×ˢ {t : E N | t ≠ 0} :=
    fun q h => ⟨(A.rep.1 h).1,(A.rep.2.1.1.1.2 q h).1⟩
  have h q (hq : q ∈ A.Ω) :
      Tendsto (fun R => rayAmplitude A R q) atTop (𝓝 (c 0 q)) :=
    leadLimit (he _ (Set.singleton_subset_iff.mpr (sub hq)) isCompact_singleton)
  have eq : Set.EqOn (lead A) (c 0) A.Ω := fun q hq => (h q hq).limUnder_eq
  refine ⟨ContDiffOn.congr ?_ eq,fun q hq => by rw [eq hq]; exact h q hq⟩
  intro q hq
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (A.rep.2.1.1.1.1.mem_nhds hq)
  exact ((he _ (hs.trans sub) (isCompact_closedBall _ _)).1 0 |>.contDiffAt
    (Metric.closedBall_mem_nhds _ hr)).contDiffWithinAt

lemma lead_zero {N : ℕ} (A : Patch Y X N) {p : Space l n N}
    (hp : p ∈ A.Ω) (hne : p ∉ phaseEssentialSupport A.a) : lead A p = 0 := by
  obtain ⟨B,_,hb⟩ := ray_bound A isCompact_singleton (Set.singleton_subset_iff.mpr hp)
    1 (.inr (by simpa using hne))
  apply tendsto_nhds_unique ((lead_data A).2 p hp)
  have ht : Tendsto (fun R : ℝ => B/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hr
  rw [le_div_iff₀ (zero_lt_one.trans_le hr),mul_comm]
  simpa using hb R hr p rfl

def leadingAmplitude (F : Family Y X r) (z : E n × E n) (u : TestSpace X) (i j : Fin r)
    (b : Cross l n (F.N i) (F.N j) → ℝ) (w : Cross l n (F.N i) (F.N j)) :=
  ↑(b w) * u w.2.1 * star (lead (F.P i) (firstArg z.1 w)) *
    lead (F.P j) (secondArg w)

theorem amplitude_limit {b : Cross l n (F.N i) (F.N j) → ℝ} (hs : tsupport b ⊆ region F z i j)
    (w : Cross l n (F.N i) (F.N j)) :
    Tendsto (fun R => amplitude F z u i j b R w) atTop (𝓝 (leadingAmplitude F z u i j b w)) := by
  by_cases hw : w ∈ tsupport b
  · have hR : Tendsto (fun R : Radius => R.val) atTop atTop :=
      tendsto_Ici_atTop.mp tendsto_id
    exact (tendsto_const_nhds.mul (((lead_data (F.P i)).2 _ (hs hw).1).comp hR).star).mul
      (((lead_data (F.P j)).2 _ (hs hw).2).comp hR)
  simp [amplitude,leadingAmplitude,image_eq_zero_of_notMem_tsupport hw]

theorem leading_supported (stationary : ProbeCritical.Expected.stationary)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    {b : Cross l n (F.N i) (F.N j) → ℝ}
    {w} (hv : w ∈ region F z i j) (hw : fderiv ℝ (crossPhase (F.P i) (F.P j) z) w = 0)
    (hne : leadingAmplitude F z u i j b w ≠ 0) : Matches F i j z w := by
  have hi : firstArg z.1 w ∈ phaseEssentialSupport (F.P i).a := by
    by_contra h
    exact hne (by simp [leadingAmplitude,lead_zero _ hv.1 h])
  have hj : secondArg w ∈ phaseEssentialSupport (F.P j).a := by
    by_contra h
    exact hne (by simp [leadingAmplitude,lead_zero _ hv.2 h])
  exact ((stationary F C m hyp hl z hx hξ i j w).1 hv.1 hv.2 hi hj).mp hw

def parameter (F : Family Y X r) (z : E n × E n) (P : Piece l n) (i j : Fin r)
    (w : Cross l n (F.N i) (F.N j)) :=
  P.inv (lift (F.P i) (firstArg z.1 w))

lemma join_args {c : Rel l n} (hc : c.2 = object z)
    {q q'} (hq : q ∈ branches F c i) (hq' : q' ∈ branches F c j) :
    firstArg z.1 (join z q q') = q ∧ secondArg (join z q q') = q' := by
  have ex : q.1.2 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hq.2).trans hc)
  have ex' : q'.1.2 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hq'.2).trans hc)
  have ey : q.1.1 = q'.1.1 := congrArg (fun a : Rel l n => a.1.1) (hq.2.trans hq'.2.symm)
  exact ⟨Prod.ext (Prod.ext rfl ex.symm) rfl,Prod.ext (Prod.ext ey ex'.symm) rfl⟩

lemma join_parameter (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U)
    {q q'} (hq : q ∈ branches F (P.point z t) i) (hq' : q' ∈ branches F (P.point z t) j) :
    parameter F z P i j (join z q q') = t := by
  have h := (hp.chart t ht).2.2.self_of_nhds
  rw [parameter,(join_args (z := z) h.2.1 hq hq').1,hq.2]
  exact h.2.2

/-- The chart parameter separates the nearby matches. It need only have an
invertible derivative at the center to provide this local uniqueness. -/
lemma isolate (stationary : ProbeCritical.Expected.stationary)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    {t q q' g J H} (hg : CrossGeometry.Laws F C z P t i j q q' g J H) :
    ∃ V ∈ 𝓝 (g 0), Set.InjOn (parameter F z P i j) (V ∩ {w | Matches F i j z w}) := by
  obtain ⟨h0,_,_,_,crit,_,_,hder,_⟩ := hg
  let L := fun v => parameter F z P i j (g (v,0))
  have hL : HasStrictFDerivAt L
      (ContinuousLinearEquiv.refl ℝ (E (l-n))).toContinuousLinearMap 0 := hder
  let e := hL.toOpenPartialHomeomorph L
  have he : (0 : E (l-n)) ∈ e.source := hL.mem_toOpenPartialHomeomorph_source
  let V := g.target ∩ {w | (g.symm w).1 ∈ e.source}
  have hv : V ∈ 𝓝 (g 0) := inter_mem (g.open_target.mem_nhds (g.map_source h0))
    ((g.symm.continuousAt (g.map_source h0)).fst
      (e.open_source.mem_nhds (by dsimp only; rw [g.left_inv h0]; exact he)))
  have eq (w) (hw : w ∈ V ∩ {w | Matches F i j z w}) :
      g ((g.symm w).1,0) = w := by
    obtain ⟨⟨ht,_⟩,hm⟩ := hw
    have hm' : Matches F i j z w := hm
    obtain ⟨_,_,hi,hj⟩ := hm'
    have hd := ((stationary F C m hyp hl z hx hξ i j w).1 hi.1.1.1 hj.1.1.1
      hi.1.2 hj.1.2).mpr hm
    have hz := (crit _ (g.map_target ht)).mp (by rwa [g.right_inv ht])
    rw [← hz,Prod.mk.eta,g.right_inv ht]
  refine ⟨V,hv,fun x hx y hy h => ?_⟩
  have hxy : (g.symm x).1 = (g.symm y).1 := by
    apply e.injOn hx.1.2 hy.1.2
    change parameter F z P i j (g ((g.symm x).1,0)) =
      parameter F z P i j (g ((g.symm y).1,0))
    rwa [eq x hx,eq y hy]
  exact (eq x hx).symm.trans ((congrArg (fun v => g (v,0)) hxy).trans (eq y hy))

lemma density_single (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U)
    {b : Cross l n (F.N i) (F.N j) → ℝ}
    (hinj : Set.InjOn (parameter F z P i j) (tsupport b ∩ {w | Matches F i j z w}))
    {q q'} (hq : q ∈ branches F (P.point z t) i) (hq' : q' ∈ branches F (P.point z t) j)
    (hb : join z q q' ∈ tsupport b) :
    density F P z i j b t = scale l n (F.N i) (F.N j) * (↑(P.weight t * P.D t) *
      (↑(b (join z q q')) * (star (sheet F P.A i q) * sheet F P.A j q'))) := by
  have hc : (P.point z t).2 = object z := (hp.chart t ht).2.2.self_of_nhds.2.1
  have hi (p) : p ∈ branchSet F (P.point z t) i ↔ p ∈ branches F (P.point z t) i :=
    Set.ext_iff.mp (branchSet_eq (hp.total t ht) i) p
  have hj (p) : p ∈ branchSet F (P.point z t) j ↔ p ∈ branches F (P.point z t) j :=
    Set.ext_iff.mp (branchSet_eq (hp.total t ht) j) p
  have uniq (p p') (h : p ∈ branchSet F (P.point z t) i)
      (h' : p' ∈ branchSet F (P.point z t) j) (h0 : b (join z p p') ≠ 0) :
      p = q ∧ p' = q' := by
    have a := (hi _).mp h
    have a' := (hj _).mp h'
    have eq := hinj ⟨subset_tsupport _ h0,join_matches hc a a'⟩
      ⟨hb,join_matches hc hq hq'⟩
      ((join_parameter hp ht a a').trans (join_parameter hp ht hq hq').symm)
    have ep := join_args hc a a'
    rw [eq] at ep
    exact ⟨ep.1.symm.trans (join_args hc hq hq').1,ep.2.symm.trans (join_args hc hq hq').2⟩
  unfold density
  rw [Finset.sum_eq_single_of_mem q ((hi _).mpr hq)]
  · rw [Finset.sum_eq_single_of_mem q' ((hj _).mpr hq')]
    intro p' h' hn
    have hz : b (join z q p') = 0 := by
      by_contra h0
      exact hn (uniq q p' ((hi _).mpr hq) h' h0).2
    simp [hz]
  intro p h hn
  refine Finset.sum_eq_zero fun p' h' => ?_
  have hz : b (join z p p') = 0 := by
    by_contra h0
    exact hn (uniq p p' h h' h0).1
  simp [hz]

section Change
open Principal.Quadratic
open private family_of_jets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalStationary

theorem pull_amplitude {b : Cross l n (F.N i) (F.N j) → ℝ}
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hs : tsupport b ⊆ region F z i j)
    (u : TestSpace X) {e m : ℕ} {O : Set (E e × E m)} (ho : IsOpen O)
    {g : E e × E m → Cross l n (F.N i) (F.N j)} (hg : ContDiffOn ℝ ∞ g O)
    {w : E e × E m → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hwO : tsupport w ⊆ O) :
    Principal.Quadratic.Family (tsupport w)
      (fun R p => w p * amplitude F z u i j b R (g p)) := by
  obtain ⟨ht,hf,hj⟩ := amplitude_jets hb hk hs u
  have hm : Set.MapsTo g O Set.univ := fun _ _ => trivial
  apply family_of_jets (K := tsupport w) hc
  · exact fun R => weighted_smooth ho hw hwO hg hm (hf R).contDiffOn
  · exact fun R => tsupport_mul_subset_left
  intro k
  have J : jets (g '' tsupport w) k (amplitude F z u i j b) := by
    intro a _
    obtain ⟨B,hB,h⟩ := hj a a le_rfl
    refine ⟨B,hB,fun R x _ => ?_⟩
    by_cases hx : x ∈ tsupport b
    · exact h R x hx
    rw [image_eq_zero_of_notMem_tsupport (fun he => hx (ht R (tsupport_iteratedFDeriv_subset _ he))),norm_zero]
    exact hB
  exact jets.mul (fixedJets hc hw)
    (compBounds hc ho hwO isOpen_univ hg hm (fun R => (hf R).contDiffOn) k J)
    ho hwO (fun _ => hw.contDiffOn) (fun R => (hf R).comp_contDiffOn hg)

/-- Analytic limit after a local quadratic change of variables, with the
cutoff Jacobian included in w. -/
theorem transformed_limit {b : Cross l n (F.N i) (F.N j) → ℝ}
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hs : tsupport b ⊆ region F z i j)
    (u : TestSpace X)
    {O : Set (CrossGeometry.Coord l n (F.N i) (F.N j))} (ho : IsOpen O)
    {g : CrossGeometry.Coord l n (F.N i) (F.N j) → Cross l n (F.N i) (F.N j)}
    (hg : ContDiffOn ℝ ∞ g O)
    {w : CrossGeometry.Coord l n (F.N i) (F.N j) → ℂ}
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) (hwO : tsupport w ⊆ O)
    {H : Matrix (Fin (2*n+F.N i+F.N j)) (Fin (2*n+F.N i+F.N j)) ℝ}
    (hh : H.IsHermitian) (hd : H.det ≠ 0)
    (hp : ∀ p ∈ O, crossPhase (F.P i) (F.P j) z (g p) =
      (1/2:ℝ) * dot p.2 (H.toEuclideanLin p.2))
    (change : ∀ R : Radius, (∫ x, integrand F z u i j b R x) =
      ∫ p, w p * integrand F z u i j b R (g p)) :
    Tendsto (core (F.P i) (F.P j) z u b) atTop
      (𝓝 (scale l n (F.N i) (F.N j) *
        (Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)) *
        ∫ t, w (t,0) * leadingAmplitude F z u i j b (g (t,0)))) := by
  have h := quadratic_limit (pull_amplitude hb hk hs u ho hg hw hc hwO) hh hd
    (a := fun t => w (t,0) * leadingAmplitude F z u i j b (g (t,0)))
    (fun t => (amplitude_limit hs _).const_mul _)
  let c := star (phaseFactor (l+n) (F.N i)) * phaseFactor (l+n) (F.N j)
  have lim := h.const_mul c
  unfold scale
  simp only [c,div_eq_mul_inv,mul_assoc] at lim ⊢
  apply (tendsto_comp_val_Ici_atTop (a := (1:ℝ))).mp
  apply Tendsto.congr' _ lim
  refine Eventually.of_forall fun R => ?_
  dsimp only
  unfold core
  rw [mul_assoc (star _ * _) _ _,mul_assoc (star _) _ _]
  simp only [← div_eq_mul_inv]
  have ch := change R
  unfold integrand at ch
  rw [ch]
  congr 3
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  by_cases h0 : p ∈ tsupport w
  · have e : Complex.I * (↑R.val : ℂ) * ↑(dot p.2 (H.toEuclideanLin p.2)) * (2:ℂ)⁻¹ =
        Complex.I * ↑(R.val * crossPhase (F.P i) (F.P j) z (g p)) := by
      rw [hp p (hwO h0)]
      push_cast
      ring
    simp only [amplitude,← e]
    ring_nf
  simp [image_eq_zero_of_notMem_tsupport h0]

end Change

section Transfer
open private smallCut smoothDet from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalStationary
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasureSpace A] [MeasureSpace B] [BorelSpace A] [BorelSpace B]
  [Measure.IsAddHaarMeasure (volume : Measure A)]

omit [FiniteDimensional ℝ B] in
lemma transfer_integral (L : A ≃L[ℝ] B) {J : ℝ} (hJ : 0 < J)
    (hm : Measure.map L volume = ENNReal.ofReal J⁻¹ • volume)
    {g : A → B} {O : Set A} (ho : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    (hinj : Set.InjOn g O) (f : B → ℂ) :
    (∫ y in g '' O, f y) =
      ∫ x in O, (J * |(fderiv ℝ (L.symm ∘ g) x).det|) • f (g x) := by
  have eq : Measure.map L.symm volume = ENNReal.ofReal J • volume := by
    have h := Measure.map_map L.symm.continuous.measurable L.continuous.measurable
      (μ := volume)
    rw [hm,Measure.map_smul _ L.symm.continuous.measurable.aemeasurable,
      show L.symm ∘ L = id from funext L.symm_apply_apply,Measure.map_id] at h
    conv_rhs => rw [← h,smul_smul,← ENNReal.ofReal_mul hJ.le,mul_inv_cancel₀ hJ.ne',
      ENNReal.ofReal_one,one_smul]
  have emb := L.symm.toHomeomorph.measurableEmbedding
  have e := emb.setIntegral_map (μ := volume) (fun x => f (L x)) (L.symm '' (g '' O))
  change (∫ x in L.symm '' (g '' O), f (L x) ∂Measure.map L.symm volume) =
    ∫ y in L.symm ⁻¹' (L.symm '' (g '' O)), f (L (L.symm y)) at e
  simp only [Set.preimage_image_eq _ L.symm.injective,L.apply_symm_apply] at e
  have d (x) (hx : x ∈ O) : HasFDerivWithinAt (L.symm ∘ g)
      (fderiv ℝ (L.symm ∘ g) x) O x :=
    ((L.symm.contDiff.comp_contDiffOn hg).contDiffAt
      (ho.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt.hasFDerivWithinAt
  have inj : Set.InjOn (L.symm ∘ g) O :=
    fun _ hx _ hy h => hinj hx hy (L.symm.injective h)
  rw [← e,eq,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hJ.le,
    ← Set.image_comp,integral_image_eq_integral_abs_det_fderiv_smul volume ho.measurableSet d inj,
    ← integral_smul]
  simp only [Function.comp_apply,L.apply_symm_apply,smul_smul]

omit [FiniteDimensional ℝ B] in
theorem transfer (L : A ≃L[ℝ] B) {J : ℝ} (hJ : 0 < J)
    (hm : Measure.map L volume = ENNReal.ofReal J⁻¹ • volume)
    {g : A → B} (hg : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x)
    (dg : HasFDerivAt g L.toContinuousLinearMap 0) {S : Set A} (hs : S ∈ 𝓝 0) :
    ∃ O : Set A, IsOpen O ∧ 0 ∈ O ∧ O ⊆ S ∧ Set.InjOn g O ∧ ContDiffOn ℝ ∞ g O ∧
    ∃ w : A → ℂ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ O ∧ w 0 = ↑J ∧
      ∃ V ∈ 𝓝 (g 0), ∀ f : B → ℂ, Function.support f ⊆ V →
        (∫ y, f y) = ∫ x, w x * f (g x) := by
  let e := hg.self_of_nhds.toOpenPartialHomeomorph g dg (by simp)
  have he : 0 ∈ e.source := hg.self_of_nhds.mem_toOpenPartialHomeomorph_source dg _
  let D := fun x => (fderiv ℝ (L.symm ∘ g) x).det
  have d0 : D 0 = 1 := by
    have h : HasFDerivAt (L.symm ∘ g) (ContinuousLinearMap.id ℝ A) 0 :=
      (L.symm.hasFDerivAt.comp 0 dg).congr_fderiv
        (ContinuousLinearMap.ext fun x => L.symm_apply_apply x)
    unfold D
    rw [h.fderiv]
    change LinearMap.det (LinearMap.id : Module.End ℝ A) = 1
    simp
  have hd : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ D x := hg.mono fun x h =>
    smoothDet.contDiffAt.comp x
      ((L.symm.contDiff.contDiffAt.comp x h).fderiv_right (m := ∞) (by simp))
  have pos : ∀ᶠ x in 𝓝 0, 0 < D x :=
    hd.self_of_nhds.continuousAt.eventually (lt_mem_nhds (by rw [d0]; exact one_pos))
  obtain ⟨O,sub,ho,h0⟩ := mem_nhds_iff.mp
    (inter_mem hs ((e.open_source.eventually_mem he).and (hg.and (hd.and pos))))
  obtain ⟨χ,hχ,hc,ht,h1⟩ := smallCut (ho.mem_nhds h0)
  let w := fun x => χ x * ↑(J * D x)
  have hw : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ O
    · exact hχ.contDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((contDiffAt_const (c := J)).mul (sub hx).2.2.2.1))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@ht x) hx)] with y hy
    simp [w,show χ y = 0 from hy]
  have hw' : tsupport w ⊆ tsupport χ := tsupport_mul_subset_left
  have inj : Set.InjOn g O := e.injOn.mono fun _ hx => (sub hx).2.1
  have smooth : ContDiffOn ℝ ∞ g O := fun _ hx => (sub hx).2.2.1.contDiffWithinAt
  refine ⟨O,ho,h0,fun _ h => (sub h).1,inj,smooth,w,hw,
    hc.of_isClosed_subset (isClosed_tsupport _) hw',hw'.trans ht,by simp [w,h1.self_of_nhds,d0],
    g '' (O ∩ {x | χ x = 1}),e.image_mem_nhds he (inter_mem (ho.mem_nhds h0) h1),?_⟩
  intro f hf
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := g '' O)
    (fun y hy => by by_contra hn; exact hy (Set.image_mono Set.inter_subset_left (hf hn))),
    transfer_integral L hJ hm ho smooth inj,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O)
      (f := fun x => w x * f (g x)) (by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (f := w) (fun h => hx (ht (hw' h))),zero_mul])]
  apply setIntegral_congr_fun ho.measurableSet
  intro x hx
  by_cases hn : f (g x) = 0
  · simp [hn]
  obtain ⟨y,⟨hy,hy'⟩,ey⟩ := hf hn
  have hχx : χ x = 1 := inj hy hx ey ▸ (show χ y = 1 from hy')
  change (J * |D x|) • f (g x) = _
  rw [abs_of_pos (sub hx).2.2.2.2,Complex.real_smul]
  simp [w,hχx]
end Transfer

theorem local_chart_limit
    {t q q' g J H} (h : CrossGeometry.Laws F C z P t i j q q' g J H)
    (h0 : g 0 ∈ region F z i j) (u : TestSpace X)
    {S : Set (E (l-n))} (hs : S ∈ 𝓝 0) :
    ∃ (W : E (l-n) → ℂ) (V : Set (Cross l n (F.N i) (F.N j))),
      V ∈ 𝓝 (g 0) ∧ ContDiff ℝ ∞ W ∧ W 0 = ↑J ∧
      (∀ v, W v ≠ 0 → v ∈ S ∧ (v,0) ∈ g.source) ∧
      ∀ b, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ region F z i j →
        tsupport b ⊆ V → Tendsto (core (F.P i) (F.P j) z u b) atTop
          (𝓝 (scale l n (F.N i) (F.N j) *
            (Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)) *
            ∫ v, W v * leadingAmplitude F z u i j b (g (v,0)))) := by
  obtain ⟨hh,hd,G,g0,dG,fixed,near⟩ := chart_quadratic h h0
  obtain ⟨src,_,sg,si,_,_,_,_,_,hJ,hm,_⟩ := h
  let A := CrossGeometry.Coord l n (F.N i) (F.N j)
  let B := Cross l n (F.N i) (F.N j)
  have dg := ((sg.contDiffAt (g.open_source.mem_nhds src)).differentiableAt (by simp)).hasFDerivAt
  have di := ((si.contDiffAt (g.open_target.mem_nhds (g.map_source src))).differentiableAt
    (by simp)).hasFDerivAt
  have inv : Function.LeftInverse (fderiv ℝ g.symm (g 0)) (fderiv ℝ g 0) :=
    fun v => DFunLike.congr_fun ((di.comp 0 dg).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (g.eventually_left_inverse src))) v
  have dg' : HasFDerivAt g (fderiv ℝ g 0) (g.symm (g 0)) := by rwa [g.left_inv src]
  have rev : Function.RightInverse (fderiv ℝ g.symm (g 0)) (fderiv ℝ g 0) :=
    fun v => DFunLike.congr_fun ((dg'.comp _ di).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (g.eventually_right_inverse (g.map_source src)))) v
  let L : A ≃L[ℝ] B := (LinearEquiv.ofBijective (fderiv ℝ g 0).toLinearMap
    ⟨inv.injective,rev.surjective⟩).toContinuousLinearEquiv
  have dgG : HasFDerivAt (g ∘ G) L.toContinuousLinearMap 0 := by
    have d : HasFDerivAt g (fderiv ℝ g 0) (G 0) := by rwa [g0]
    exact d.comp _ dG
  have tg : Tendsto G (𝓝 0) (𝓝 0) := by simpa only [g0] using dG.continuousAt.tendsto
  have sm : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ (g ∘ G) p := by
    filter_upwards [near,tg.eventually (g.open_source.eventually_mem src)] with p h1 h2
    exact (sg.contDiffAt (g.open_source.mem_nhds h2)).comp p h1.1
  have ins : ContinuousAt (fun v : E (l-n) => (v,(0:E (2*n+F.N i+F.N j)))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have ev := (ins.eventually (g.open_source.eventually_mem src)).and
    (fixed.and (show ∀ᶠ v in 𝓝 0, v ∈ S from hs))
  let : Measure.IsAddHaarMeasure (volume : Measure A) :=
    inferInstanceAs (Measure.IsAddHaarMeasure
      ((volume.prod volume) : Measure (E (l-n) × E (2*n+F.N i+F.N j))))
  obtain ⟨O,ho,_,sub,_,hg,w,hw,hc,hwO,w0,V,hV,change⟩ :=
    transfer L hJ hm sm dgG (near.and (continuousAt_fst.eventually ev))
  change V ∈ 𝓝 (g (G 0)) at hV
  rw [g0] at hV
  refine ⟨fun v => w (v,0),V,hV,hw.comp (contDiff_id.prodMk contDiff_const),w0,?_,?_⟩
  · intro v hv
    have a := (sub (hwO (subset_tsupport w hv))).2
    exact ⟨a.2.2,a.1⟩
  intro b hb hk hbO hbV
  have ch (R : Radius) := change (integrand F z u i j b R) (by
    intro y hy
    apply hbV
    apply subset_tsupport
    by_contra hn
    exact hy (by simp [integrand,show b y = 0 from not_not.mp hn]))
  have ht := transformed_limit hb hk hbO u ho hg hw hc hwO hh hd (fun _ h => (sub h).1.2) ch
  have eq : (fun v => w (v,0) * leadingAmplitude F z u i j b ((g ∘ G) (v,0))) =
      fun v => w (v,0) * leadingAmplitude F z u i j b (g (v,0)) := by
    funext v
    by_cases hv : w (v,0) = 0
    · simp [hv]
    have ef : G (v,0) = (v,0) := (sub (hwO (subset_tsupport w hv))).2.2.1
    rw [Function.comp_apply,ef]
  rw [eq] at ht
  exact ht

/-- The normalized expression read by a single matching ordered pair. -/
def entry (F : Family Y X r) (P : Piece l n) (z : E n × E n) (i j : Fin r)
    (b : Cross l n (F.N i) (F.N j) → ℝ) (w : Cross l n (F.N i) (F.N j)) (t : E (l-n)) :=
  scale l n (F.N i) (F.N j) * (↑(P.D t) *
    (↑(b w) * (star (sheet F P.A i (firstArg z.1 w)) * sheet F P.A j (secondArg w))))

lemma chart_entry {t w g J H}
    (h : CrossGeometry.Laws F C z P t i j (firstArg z.1 w) (secondArg w) g J H)
    (h0 : g 0 = w) (hx : w.2.1 = z.1)
    (hu : ∀ᶠ x in 𝓝 z.1, u x = 1) (b : Cross l n (F.N i) (F.N j) → ℝ) :
    scale l n (F.N i) (F.N j) *
      (Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)) *
      (↑J * leadingAmplitude F z u i j b (g 0)) = entry F P z i j b w t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,coef⟩ := h
  have eq := coef (lead (F.P i) (firstArg z.1 w)) (lead (F.P j) (secondArg w))
  change _ = ↑(P.D t) * star (sheet F P.A i (firstArg z.1 w)) *
    sheet F P.A j (secondArg w) at eq
  rw [h0,leadingAmplitude,hx,hu.self_of_nhds,entry]
  linear_combination scale l n (F.N i) (F.N j) * (b w : ℂ) * eq

lemma density_eq_zero_of_no_pair (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U)
    {b : Cross l n (F.N i) (F.N j) → ℝ}
    (h : ∀ q ∈ branches F (P.point z t) i, ∀ q' ∈ branches F (P.point z t) j,
      join z q q' ∉ tsupport b) : density F P z i j b t = 0 := by
  have e := branchSet_eq (hp.total t ht)
  rw [density,Finset.sum_eq_zero,mul_zero,mul_zero]
  intro q hq
  refine Finset.sum_eq_zero fun q' hq' => ?_
  rw [image_eq_zero_of_notMem_tsupport
    (h q (by rw [← e i]; exact hq) q' (by rw [← e j]; exact hq')),
    Complex.ofReal_zero,zero_mul]

open Classical in
lemma isolated_density (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U)
    {w : Cross l n (F.N i) (F.N j)} {b : Cross l n (F.N i) (F.N j) → ℝ}
    (hm : Matches F i j z w) (iso : ∀ v ∈ tsupport b, Matches F i j z v → v = w) :
    density F P z i j b t =
      if P.point z t = lift (F.P i) (firstArg z.1 w) then
        ↑(P.weight t) * entry F P z i j b w t else 0 := by
  classical
  have hc : (P.point z t).2 = object z := (hp.chart t ht).2.2.self_of_nhds.2.1
  by_cases hv : ∃ q ∈ branches F (P.point z t) i, ∃ q' ∈ branches F (P.point z t) j,
      join z q q' ∈ tsupport b
  · obtain ⟨q,hq,q',hq',hb⟩ := hv
    have he := iso _ hb (join_matches hc hq hq')
    have hi : Set.InjOn (parameter F z P i j) (tsupport b ∩ {v | Matches F i j z v}) :=
      fun x hx y hy _ => (iso x hx.1 hx.2).trans (iso y hy.1 hy.2).symm
    rw [density_single hp ht hi hq hq' hb,← he,entry,(join_args hc hq hq').1,
      (join_args hc hq hq').2,hq.2,ite_eq_left rfl,Complex.ofReal_mul]
    ring
  push Not at hv
  rw [density_eq_zero_of_no_pair hp ht hv]
  split
  next he =>
    by_cases hw : w ∈ tsupport b
    · obtain ⟨c,hc',hi,hj⟩ := hm
      rw [hi.2] at he
      rw [he] at hv
      have ex : w.2.1 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hj.2).trans hc')
      have ew : join z (firstArg z.1 w) (secondArg w) = w :=
        Prod.ext rfl (Prod.ext ex.symm rfl)
      exact (hv _ hi _ hj (ew.symm ▸ hw)).elim
    simp [entry,image_eq_zero_of_notMem_tsupport hw]
  rfl

section Zero
variable [Subsingleton (E (l-n))]

lemma isolated_limit {t w g J H}
    (h : CrossGeometry.Laws F C z P t i j (firstArg z.1 w) (secondArg w) g J H)
    (h0 : g 0 = w) (hx : w.2.1 = z.1) (hw : w ∈ region F z i j)
    (hu : ∀ᶠ x in 𝓝 z.1, u x = 1) :
    ∃ V ∈ 𝓝 w, ∀ b, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ region F z i j →
      tsupport b ⊆ V → Tendsto (core (F.P i) (F.P j) z u b) atTop
        (𝓝 (∫ _ : E (l-n), entry F P z i j b w t)) := by
  obtain ⟨W,V,hV,_,hw0,_,lim⟩ := local_chart_limit h (h0.symm ▸ hw) u Filter.univ_mem
  refine ⟨V,h0 ▸ hV,fun b hb hk hs hv => ?_⟩
  have eq (v : E (l-n)) : W v * leadingAmplitude F z u i j b (g (v,0)) =
      (J:ℂ) * leadingAmplitude F z u i j b (g 0) := by
    rw [Subsingleton.elim v 0,hw0]
    rfl
  have hlim := lim b hb hk hs hv
  simp_rw [eq,← integral_const_mul,chart_entry h h0 hx hu b] at hlim
  exact hlim

lemma isolated_piece (chart : CrossGeometry.Expected.chart)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    (hp : Piece.Valid F P z C) (hu : ∀ᶠ x in 𝓝 z.1, u x = 1)
    {w : Cross l n (F.N i) (F.N j)} (hm : Matches F i j z w)
    (hw : w ∈ region F z i j) :
    ∃ V ∈ 𝓝 w, ∀ b, ContDiff ℝ ∞ b → HasCompactSupport b → tsupport b ⊆ region F z i j →
      tsupport b ⊆ V → (∀ v ∈ tsupport b, Matches F i j z v → v = w) →
      Tendsto (fun R => (P.share z (lift (F.P i) (firstArg z.1 w)) : ℂ) *
        core (F.P i) (F.P j) z u b R) atTop (𝓝 (∫ t in P.U, density F P z i j b t)) := by
  classical
  let c := lift (F.P i) (firstArg z.1 w)
  by_cases h : P.inv c ∈ P.U ∧ P.point z (P.inv c) = c
  · obtain ⟨c',hc',hi,hj⟩ := hm
    have he : c = c' := hi.2
    subst c'
    have ex : w.2.1 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hj.2).trans hc')
    obtain ⟨g,J,H,hg⟩ := chart hyp hl hx hξ hp h.1
      (show firstArg z.1 w ∈ branches F (P.point z (P.inv c)) i by rwa [h.2])
      (show secondArg w ∈ branches F (P.point z (P.inv c)) j by rwa [h.2])
    have hg0 : g 0 = w := hg.2.1.trans (Prod.ext rfl (Prod.ext ex.symm rfl))
    obtain ⟨V,hV,lim⟩ := isolated_limit hg hg0 ex hw hu
    refine ⟨V,hV,fun b hb hk hs hv iso => ?_⟩
    have hU : P.U = Set.univ := Set.eq_univ_of_forall fun t => Subsingleton.elim (P.inv c) t ▸ h.1
    have eq : density F P z i j b = fun _ =>
        (P.share z c : ℂ) * entry F P z i j b w (P.inv c) := by
      funext t
      rw [Subsingleton.elim t (P.inv c),isolated_density hp h.1 ⟨c,hc',hi,hj⟩ iso,
        ite_eq_left h.2,Piece.share,ite_eq_left h]
    rw [hU,setIntegral_univ,eq,integral_const_mul]
    exact (lim b hb hk hs hv).const_mul _
  refine ⟨_,Filter.univ_mem,fun b _ _ _ _ iso => ?_⟩
  have eq : ∀ t ∈ P.U, density F P z i j b t = 0 := by
    intro t ht
    rw [isolated_density hp ht hm iso,ite_eq_right]
    intro hc
    exact h (by rw [Subsingleton.elim (P.inv c) t]; exact ⟨ht,hc⟩)
  have he : P.share z c = 0 := by unfold Piece.share; rw [ite_eq_right h]
  rw [setIntegral_congr_fun hp.op.measurableSet (show Set.EqOn _ (fun _ => (0:ℂ)) _ from eq)]
  change Tendsto (fun R => (P.share z c : ℂ) * _) _ _
  simp [he]

theorem zero_excess (chart : CrossGeometry.Expected.chart)
    (stationary : ProbeCritical.Expected.stationary)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    (hd : ∀ k, Piece.Valid F (D k) z C)
    (part : ∀ c ∈ relevant F, c.2 = object z → ∑ k, (D k).share z c = 1)
    {β : ∀ i j, Cross l n (F.N i) (F.N j) → ℝ} (hb : ∀ i j, Window F i j z (β i j))
    (hu : ∀ᶠ x in 𝓝 z.1, u x = 1) :
    Tendsto (coreSum F z u β) atTop (𝓝 (∑ k, ∫ t in (D k).U, pairSum F (D k) z t)) := by
  apply reduce_to_matches stationary hyp hl hx hξ hd hb
  intro i j w hm
  obtain ⟨k,t,ht,_,_,_,g,J,H,hg,hg0⟩ := chart_at_match chart hyp hl hx hξ hd part hm
  have hw : w ∈ region F z i j := by
    obtain ⟨_,_,a,b⟩ := hm
    exact ⟨a.1.1.1,b.1.1.1⟩
  choose V hv lim using fun a => isolated_piece chart hyp hl hx hξ (hd a) hu hm hw
  have hv' : (⋂ a, V a) ∈ 𝓝 w := iInter_mem.mpr hv
  have ht' := g.open_target.mem_nhds (g.map_source hg.1)
  rw [hg0] at ht'
  refine ⟨_,inter_mem ht' hv',fun b sb hs hV => ?_⟩
  have iso : ∀ v ∈ tsupport b, Matches F i j z v → v = w := by
    intro v h hm'
    have hv := (hV h).1
    obtain ⟨c,hc,a,a'⟩ := hm'
    have df := ((stationary F C m hyp hl z hx hξ i j v).1 a.1.1.1 a'.1.1.1
      a.1.2 a'.1.2).mpr ⟨c,hc,a,a'⟩
    have e := (hg.2.2.2.2.1 _ (g.map_target hv)).mp (by rwa [g.right_inv hv])
    have eq : g.symm v = 0 := Prod.ext (Subsingleton.elim _ _) e
    exact (g.right_inv hv).symm.trans ((congrArg g eq).trans hg0)
  constructor
  · intro a
    have hk : IsCompact (Set.univ : Set (E (l-n))) := by
      rw [show (Set.univ : Set (E (l-n))) = {0} from Set.eq_singleton_iff_unique_mem.mpr
        ⟨trivial,fun _ _ => Subsingleton.elim _ _⟩]
      exact isCompact_singleton
    let f := density F (D a) z i j b
    have cf : Continuous f := by
      have eq : f = fun _ => f 0 := funext fun v => congrArg f (Subsingleton.elim v 0)
      rw [eq]
      exact continuous_const
    exact (cf.integrable_of_hasCompactSupport
      (hk.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))).integrableOn
  have h := tendsto_finsetSum Finset.univ fun a _ => lim a b sb
    ((hb i j).2.1.of_isClosed_subset (isClosed_tsupport _) hs)
    (fun _ hv => (hb i j).2.2.1 _ (hs hv))
    (fun _ hv => Set.mem_iInter.mp (hV hv).2 a) iso
  apply Tendsto.congr' _ h
  refine Eventually.of_forall fun R => ?_
  obtain ⟨c,hc,hq,_⟩ := hm
  have hr : c ∈ relevant F := Set.mem_iUnion.mpr ⟨i,_,hq.1,hq.2⟩
  dsimp only
  rw [hq.2,← Finset.sum_mul,← Complex.ofReal_sum,part c hr hc,Complex.ofReal_one,one_mul]

end Zero

theorem empty_matches (stationary : ProbeCritical.Expected.stationary)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    (hd : ∀ k, Piece.Valid F (D k) z C)
    {β : ∀ i j, Cross l n (F.N i) (F.N j) → ℝ} (hb : ∀ i j, Window F i j z (β i j))
    (hempty : ∀ c ∈ relevant F, c.2 ≠ object z) :
    Tendsto (coreSum F z u β) atTop (𝓝 (∑ k, ∫ t in (D k).U, pairSum F (D k) z t)) := by
  apply reduce_to_matches stationary hyp hl hx hξ hd hb
  rintro i j w ⟨c,hc,hq,_⟩
  exact (hempty c (Set.mem_iUnion.mpr ⟨i,_,hq.1,hq.2⟩) hc).elim

section Compare
open private smallCut smoothDet from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalStationary
variable {e : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {M : E e → Z} {a a' : E e → ℂ} {x : E e}
    {I : (Z → ℝ) → ℝ → ℂ}

/-- Arbitrarily small compact parameter restrictions still compute the limit for
tests sufficiently localized at the specified ambient point. -/
def Reads (I : (Z → ℝ) → ℝ → ℂ) (M : E e → Z) (a : E e → ℂ) (x : E e) :=
  ∃ U ∈ 𝓝 x, ContinuousOn M U ∧ ContinuousOn a U ∧
    ∀ K ⊆ U, IsCompact K → K ∈ 𝓝 x →
      ∃ V ∈ 𝓝 (M x), ∀ b : Z → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
        tsupport b ⊆ V → Tendsto (I b) atTop (𝓝 (∫ y in K, ↑(b (M y)) * a y))

lemma Reads.unique (h : Reads I M a x) (h' : Reads I M a' x) : a x = a' x := by
  obtain ⟨U,hU,hm,ha,lim⟩ := h
  obtain ⟨U',hU',_,ha',lim'⟩ := h'
  by_contra hn
  let c := star (a x - a' x)
  let f := fun y => (c * (a y - a' y)).re
  have hpos : 0 < f x := by
    unfold f c
    rw [Complex.star_def,Complex.conj_mul']
    simpa only [← Complex.ofReal_pow,Complex.ofReal_re] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
  have cf : ContinuousAt f x := Complex.continuous_re.continuousAt.comp
    ((continuousAt_const (y := c)).mul ((ha.continuousAt hU).sub (ha'.continuousAt hU')))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem hU hU') (cf.eventually (lt_mem_nhds hpos)))
  let K := Metric.closedBall x r
  have hk : IsCompact K := isCompact_closedBall _ _
  have hkx : K ∈ 𝓝 x := Metric.closedBall_mem_nhds _ hr
  have sub : K ⊆ U := fun _ h => (hs h).1.1
  have sub' : K ⊆ U' := fun _ h => (hs h).1.2
  obtain ⟨V,hV,l⟩ := lim K sub hk hkx
  obtain ⟨V',hV',l'⟩ := lim' K sub' hk hkx
  obtain ⟨χ,hχ,hc,ht,h1⟩ := smallCut (inter_mem hV hV')
  let b := fun z => (χ z).re ^ 2
  have hb : ContDiff ℝ ∞ b := (Complex.reCLM.contDiff.comp hχ).pow 2
  have sb : tsupport b ⊆ tsupport χ := closure_mono fun z hz he =>
    hz (by simp [b,show χ z = 0 from he])
  have cb : HasCompactSupport b := hc.of_isClosed_subset (isClosed_tsupport _) sb
  have eq := tendsto_nhds_unique (l b hb cb fun _ h => (ht (sb h)).1)
    (l' b hb cb fun _ h => (ht (sb h)).2)
  have cm : ContinuousOn (fun y => (b (M y) : ℂ)) K :=
    (Complex.continuous_ofReal.comp hb.continuous).comp_continuousOn (hm.mono sub)
  let F := fun y => c * (↑(b (M y)) * a y - ↑(b (M y)) * a' y)
  have h1' : IntegrableOn (fun y => (b (M y) : ℂ) * a y) K := (cm.mul (ha.mono sub)).integrableOn_compact (μ := volume) hk
  have h2' : IntegrableOn (fun y => (b (M y) : ℂ) * a' y) K := (cm.mul (ha'.mono sub')).integrableOn_compact (μ := volume) hk
  have hF : IntegrableOn F K := (h1'.sub h2').const_mul c
  have zero : (∫ y in K, (F y).re) = 0 := by
    rw [show (∫ y in K, (F y).re) = (∫ y in K, F y).re from integral_re hF]
    unfold F
    rw [integral_const_mul,integral_sub h1' h2',eq,sub_self,mul_zero,Complex.zero_re]
  have ef y : (F y).re = b (M y) * f y := by
    unfold F f
    rw [← mul_sub,mul_left_comm,Complex.re_ofReal_mul]
  have pos : 0 < ∫ y in K, (F y).re := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ hF.re).mpr ?_
    · filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
      change 0 ≤ (F y).re
      rw [ef]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (hs hy).2)
    · rw [Measure.restrict_apply' hk.measurableSet]
      refine Measure.measure_pos_of_mem_nhds volume (x := x) ?_
      refine inter_mem ?_ hkx
      filter_upwards [hkx,(hm.continuousAt hU).eventually h1] with y hy he
      change (F y).re ≠ 0
      rw [ef,show b (M y) = 1 by simp [b,he],one_mul]
      exact ne_of_gt (hs hy).2
  exact pos.ne' zero

omit [FiniteDimensional ℝ Z] in
lemma Reads.pull {N : E e → Z} {T R : E e → E e}
    (h : Reads I N a (T x))
    (ht : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ T y)
    (he : ∀ᶠ y in 𝓝 x, N (T y) = M y)
    (hl : ∀ᶠ y in 𝓝 x, R (T y) = y)
    (hr : ∀ᶠ y in 𝓝 (T x), T (R y) = y)
    (hc : ContinuousAt R (T x)) :
    Reads I M (fun y => |(fderiv ℝ T y).det| • a (T y)) x := by
  obtain ⟨U,hU,hn,ha,lim⟩ := h
  let D := fun y => (fderiv ℝ T y).det
  have hD (y) (hy : ContDiffAt ℝ ∞ T y) : ContinuousAt D y :=
    (smoothDet.contDiffAt.comp y (hy.fderiv_right (m := ∞) (by simp))).continuousAt
  let W := {y | ContDiffAt ℝ ∞ T y ∧ N (T y) = M y ∧ R (T y) = y ∧ T y ∈ U}
  have hW : W ∈ 𝓝 x := ht.and (he.and (hl.and (ht.self_of_nhds.continuousAt hU)))
  have ct : ContinuousOn T W := fun _ h => h.1.continuousAt.continuousWithinAt
  have mt : Set.MapsTo T W U := fun _ h => h.2.2.2
  have inj : Set.InjOn T W := (show Set.LeftInvOn R T W from fun _ h => h.2.2.1).injOn
  have cd : ContinuousOn D W := fun y h => (hD y h.1).continuousWithinAt
  refine ⟨W,hW,(hn.comp ct mt).congr (fun y hy => hy.2.1.symm),
    cd.abs.smul (ha.comp ct mt),?_⟩
  intro K hK hk hx
  have nh : T '' K ∈ 𝓝 (T x) := by
    have h' := hc.tendsto
    rw [hl.self_of_nhds] at h'
    filter_upwards [hr,h' hx] with y hy hy'
    exact ⟨R y,hy',hy⟩
  obtain ⟨V,hV,l⟩ := lim (T '' K) (mt.mono_left hK).image_subset
    (hk.image_of_continuousOn (ct.mono hK)) nh
  rw [he.self_of_nhds] at hV
  refine ⟨V,hV,fun b hb hk' hs => ?_⟩
  have d (y) (hy : y ∈ K) : HasFDerivWithinAt T (fderiv ℝ T y) K y :=
    ((hK hy).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have L := l b hb hk' hs
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hk.measurableSet d
    (inj.mono hK)] at L
  have eq : (∫ y in K, |(fderiv ℝ T y).det| • (↑(b (N (T y))) * a (T y))) =
      ∫ y in K, ↑(b (M y)) * (|(fderiv ℝ T y).det| • a (T y)) := by
    apply setIntegral_congr_fun hk.measurableSet
    intro y hy
    dsimp only
    rw [(hK hy).2.1,mul_smul_comm]
  rwa [eq] at L

end Compare

abbrev Atlas (F : Family Y X r) (i j : Fin r) :=
  OpenPartialHomeomorph (CrossGeometry.Coord l n (F.N i) (F.N j))
    (Cross l n (F.N i) (F.N j))

def axis {N M : ℕ} (g : OpenPartialHomeomorph (CrossGeometry.Coord l n N M)
    (Cross l n N M)) (v : E (l-n)) := g (v,0)

def back {N M : ℕ} (g : OpenPartialHomeomorph (CrossGeometry.Coord l n N M)
    (Cross l n N M)) (w : Cross l n N M) := (g.symm w).1

def validAxis (F : Family Y X r) (z : E n × E n) (i j : Fin r)
    (g : Atlas F i j) := {v : E (l-n) | (v,0) ∈ g.source ∧ axis g v ∈ region F z i j}

lemma axis_open (g : Atlas F i j) (z : E n × E n) : IsOpen (validAxis F z i j g) := by
  have ins : Continuous (fun v : E (l-n) => (v,(0:E (2*n+F.N i+F.N j)))) :=
    continuous_id.prodMk continuous_const
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  exact inter_mem (ins.continuousAt (g.open_source.mem_nhds hv.1))
    (((g.continuousAt hv.1).comp (f := fun v : E (l-n) => (v,(0:E (2*n+F.N i+F.N j)))) ins.continuousAt)
      ((region_smooth F z i j).1.mem_nhds hv.2))

lemma lead_cont (F : Family Y X r) (z : E n × E n) (i j : Fin r) (u : TestSpace X) :
    ContinuousOn (leadingAmplitude F z u i j 1) (region F z i j) := by
  have ci : Continuous (fun v : Cross l n (F.N i) (F.N j) => firstArg z.1 v) := by
    unfold firstArg
    fun_prop
  have cj : Continuous (@secondArg l n (F.N i) (F.N j)) := by unfold secondArg; fun_prop
  have li := (lead_data (F.P i)).1.continuousOn.comp ci.continuousOn
    (show Set.MapsTo _ (region F z i j) _ from fun _ h => h.1)
  have lj := (lead_data (F.P j)).1.continuousOn.comp cj.continuousOn
    (show Set.MapsTo _ (region F z i j) _ from fun _ h => h.2)
  have cu : Continuous (fun w : Cross l n (F.N i) (F.N j) => u w.2.1) :=
    u.continuous.comp (continuous_fst.comp continuous_snd)
  unfold leadingAmplitude
  simp only [Pi.one_apply,Complex.ofReal_one,one_mul]
  exact (cu.continuousOn.mul li.star).mul lj

lemma chart_reads {t q q' g J H} (h : CrossGeometry.Laws F C z P t i j q q' g J H)
    (h0 : g 0 ∈ region F z i j) (u : TestSpace X) :
    ∃ a : E (l-n) → ℂ,
      a 0 = scale l n (F.N i) (F.N j) *
        (Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)) *
          (↑J * leadingAmplitude F z u i j 1 (g 0)) ∧
      (∀ v, leadingAmplitude F z u i j 1 (axis g v) = 0 → a v = 0) ∧
      ∀ᶠ v in 𝓝 0, v ∈ validAxis F z i j g ∧
        Reads (core (F.P i) (F.P j) z u) (axis g) a v := by
  let U := validAxis F z i j g
  have ho := axis_open g z
  have hU : U ∈ 𝓝 0 := ho.mem_nhds ⟨h.1,h0⟩
  obtain ⟨W,V,hV,hw,hw0,supp,lim⟩ := local_chart_limit h h0 u hU
  let c := scale l n (F.N i) (F.N j) *
    (Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|))
  let a := fun v => c * (W v * leadingAmplitude F z u i j 1 (axis g v))
  have cm : ContinuousOn (axis g) U := g.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hv => hv.1)
  have ca : ContinuousOn a U := continuousOn_const.mul
    (hw.continuous.continuousOn.mul ((lead_cont F z i j u).comp cm (fun _ hv => hv.2)))
  refine ⟨a,by unfold a; rw [hw0]; rfl,fun v hv => by simp [a,hv],?_⟩
  have nh : ∀ᶠ v in 𝓝 0, V ∈ 𝓝 (axis g v) :=
    (cm.continuousAt hU).eventually (eventually_eventually_nhds.mpr hV)
  filter_upwards [hU,nh] with v hv hv'
  refine ⟨hv,U,ho.mem_nhds hv,cm,ca,fun K _ _ hK => ?_⟩
  have hinv : ContinuousAt (back g) (axis g v) := (g.symm.continuousAt (g.map_source hv.1)).fst
  have eq : back g (axis g v) = v := congrArg Prod.fst (g.left_inv hv.1)
  have pre : (back g) ⁻¹' K ∈ 𝓝 (axis g v) := hinv (by rwa [eq])
  refine ⟨_,inter_mem (inter_mem hv' ((region_smooth F z i j).1.mem_nhds hv.2)) pre,
    fun b hb hk hs => ?_⟩
  have ht := lim b hb hk (fun _ h => (hs h).1.2) (fun _ h => (hs h).1.1)
  have e : (∫ y in K, (b (axis g y) : ℂ) * a y) =
      c * ∫ y, W y * leadingAmplitude F z u i j b (g (y,0)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,← integral_const_mul]
    · apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      simp only [a,leadingAmplitude,Pi.one_apply,Complex.ofReal_one,axis]
      ring
    intro y hy
    by_cases hh : W y = 0
    · simp [a,hh]
    have ez : b (axis g y) = 0 := by
      by_contra hn
      have hm : back g (axis g y) ∈ K := (hs (subset_tsupport b hn)).2
      exact hy ((show back g (axis g y) = y from congrArg Prod.fst
        (g.left_inv (supp y hh).2)) ▸ hm)
    simp [ez]
  rw [e]
  exact ht

lemma axis_transition {g g' : Atlas F i j} {x : E (l-n)}
    {t q q' J H} (h : CrossGeometry.Laws F C z P t i j q q' g J H)
    {P' t' p p' J' H'} (h' : CrossGeometry.Laws F C z P' t' i j p p' g' J' H')
    (hx : (x,0) ∈ g.source) (hy : axis g x ∈ g'.target) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (back g' ∘ axis g) y ∧
      axis g' (back g' (axis g y)) = axis g y ∧ back g (axis g y) = y := by
  have sm (v) (hv : (v,0) ∈ g.source) : ContDiffAt ℝ ∞ (axis g) v :=
    (h.2.2.1.contDiffAt (g.open_source.mem_nhds hv)).comp v
      (contDiffAt_id.prodMk contDiffAt_const)
  have nh : ∀ᶠ y in 𝓝 x, (y,0) ∈ g.source :=
    (continuousAt_id.prodMk continuousAt_const).eventually (g.open_source.eventually_mem hx)
  filter_upwards [nh,(sm x hx).continuousAt.eventually (g'.open_target.eventually_mem hy)]
    with y hs ht
  refine ⟨((h'.2.2.2.1.contDiffAt (g'.open_target.mem_nhds ht)).fst).comp _ (sm y hs),
    ?_,congrArg Prod.fst (g.left_inv hs)⟩
  have hc : fderiv ℝ (crossPhase (F.P i) (F.P j) z) (axis g y) = 0 :=
    (h.2.2.2.2.1 _ hs).mpr rfl
  have hz := (h'.2.2.2.2.1 _ (g'.map_target ht)).mp (by rwa [g'.right_inv ht])
  change g' ((g'.symm (axis g y)).1,0) = _
  rw [← hz,Prod.mk.eta,g'.right_inv ht]

lemma parameter_derivative {g g' : Atlas F i j} {x : E (l-n)}
    {t q q' J H} (h : CrossGeometry.Laws F C z P t i j q q' g J H)
    {P' t' p p' J' H'} (h' : CrossGeometry.Laws F C z P' t' i j p p' g' J' H')
    (hx : (x,0) ∈ g.source) (hy : g' 0 = axis g x)
    {a a' : E (l-n) → ℂ}
    (ha : Reads (core (F.P i) (F.P j) z u) (axis g) a x)
    (ha' : Reads (core (F.P i) (F.P j) z u) (axis g') a' 0) :
    a x = |(fderiv ℝ (parameter F z P' i j ∘ axis g) x).det| • a' 0 := by
  let T := back g' ∘ axis g
  let R := back g ∘ axis g'
  have ht : T x = 0 := by
    change (g'.symm (axis g x)).1 = _
    rw [← hy,g'.left_inv h'.1]; rfl
  have h1 := axis_transition h h' hx (hy ▸ g'.map_source h'.1)
  have h2 := axis_transition h' h h'.1
    (show axis g' 0 ∈ g.target by change g' 0 ∈ _; rw [hy]; exact g.map_source hx)
  have he : ∀ᶠ y in 𝓝 x, axis g' (T y) = axis g y := h1.mono fun _ h => h.2.1
  have hl : ∀ᶠ y in 𝓝 x, R (T y) = y := h1.mono fun y h =>
    (congrArg (back g) h.2.1).trans h.2.2
  have hr : ∀ᶠ y in 𝓝 (T x), T (R y) = y := by
    rw [ht]; exact h2.mono fun y h => (congrArg (back g') h.2.1).trans h.2.2
  have hc : ContinuousAt R (T x) := by rw [ht]; exact h2.self_of_nhds.1.continuousAt
  have hread := ha.unique (Reads.pull (ht.symm ▸ ha')
    (h1.mono fun _ h => h.1) he hl hr hc)
  have dp : HasFDerivAt (parameter F z P' i j ∘ axis g')
      (ContinuousLinearMap.id ℝ _) (T x) := by
    rw [ht]
    exact h'.2.2.2.2.2.2.2.1.hasFDerivAt
  have dt := (h1.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have eq : HasFDerivAt (parameter F z P' i j ∘ axis g) (fderiv ℝ T x) x :=
    (dp.comp x dt).congr_of_eventuallyEq (he.mono fun _ h =>
      (congrArg (parameter F z P' i j) h).symm)
  rw [eq.fderiv]
  change a x = |(fderiv ℝ T x).det| • a' (T x) at hread
  rwa [ht] at hread

def pointLift (F : Family Y X r) (z : E n × E n) (i j : Fin r)
    (w : Cross l n (F.N i) (F.N j)) := lift (F.P i) (firstArg z.1 w)

lemma pointLift_smooth {w : Cross l n (F.N i) (F.N j)} (hw : w ∈ region F z i j) :
    ContDiffAt ℝ ∞ (pointLift F z i j) w := by
  let p := firstArg z.1 w
  have sm := (F.P i).rep.2.1.1.2.1.contDiffAt ((F.P i).rep.2.1.1.1.1.mem_nhds hw.1)
  have h : ContDiffAt ℝ ∞ (lift (F.P i)) p := by
    unfold lift
    refine (contDiffAt_fst.fst.prodMk ?_).prodMk (contDiffAt_fst.snd.prodMk (ContDiffAt.neg ?_))
    · apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_fst.fst (by simp)
      exact sm.comp (p,p.1.1) ((contDiffAt_snd.prodMk contDiffAt_fst.fst.snd).prodMk
        contDiffAt_fst.snd)
    · apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_fst.snd (by simp)
      exact sm.comp (p,p.1.2) ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk
        contDiffAt_fst.snd)
  exact h.comp w (f := fun w : Cross l n (F.N i) (F.N j) => firstArg z.1 w)
    (by unfold firstArg; fun_prop)

lemma match_chart (chart : CrossGeometry.Expected.chart)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U)
    {w : Cross l n (F.N i) (F.N j)} (hw : Matches F i j z w)
    (he : P.point z t = pointLift F z i j w) :
    ∃ g J H, CrossGeometry.Laws F C z P t i j (firstArg z.1 w) (secondArg w) g J H ∧
      g 0 = w := by
  obtain ⟨c,hc,hi,hj⟩ := hw
  have eq := he.trans hi.2
  obtain ⟨g,J,H,h⟩ := chart hyp hl hx hξ hp ht
    (show firstArg z.1 w ∈ branches F (P.point z t) i by rwa [eq])
    (show secondArg w ∈ branches F (P.point z t) j by rwa [eq])
  have ex : w.2.1 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hj.2).trans hc)
  exact ⟨g,J,H,h,h.2.1.trans (Prod.ext rfl (Prod.ext ex.symm rfl))⟩

lemma compare_entry (chart : CrossGeometry.Expected.chart)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    {P₀ t₀ q q' g J H} (h : CrossGeometry.Laws F C z P₀ t₀ i j q q' g J H)
    (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U)
    {x} (hv : x ∈ validAxis F z i j g)
    (hw : Matches F i j z (axis g x)) (he : P.point z t = pointLift F z i j (axis g x))
    (hu : ∀ᶠ y in 𝓝 z.1, u y = 1)
    {a} (ha : Reads (core (F.P i) (F.P j) z u) (axis g) a x) :
    a x = |(fderiv ℝ (parameter F z P i j ∘ axis g) x).det| •
      entry F P z i j 1 (axis g x) t := by
  obtain ⟨g',J',H',h',hy⟩ := match_chart chart hyp hl hx hξ hp ht hw he
  obtain ⟨a',eq,_,hr⟩ := chart_reads h' (by rw [hy]; exact hv.2) u
  have ex : (axis g x).2.1 = z.1 := by
    obtain ⟨_,hc,_,hj⟩ := hw
    exact congrArg Prod.fst ((congrArg Prod.snd hj.2).trans hc)
  rw [parameter_derivative h h' hv.1 hy ha hr.self_of_nhds.2,eq,chart_entry h' hy ex hu 1]

lemma parameter_domain (chart : CrossGeometry.Expected.chart)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    {P₀ t₀ q q' g J H} (h : CrossGeometry.Laws F C z P₀ t₀ i j q q' g J H)
    (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U)
    (hw : Matches F i j z (g 0)) (he : P.point z t = pointLift F z i j (g 0)) :
    let L := parameter F z P i j ∘ axis g
    ∃ U ∈ 𝓝 (0:E (l-n)), Set.InjOn L U ∧
      ∀ v ∈ U, L v ∈ P.U ∧ P.point z (L v) = pointLift F z i j (axis g v) ∧
        DifferentiableAt ℝ L v := by
  intro L
  obtain ⟨g',J',H',h',hy⟩ := match_chart chart hyp hl hx hξ hp ht hw he
  let T := back g' ∘ axis g
  let L' := parameter F z P i j ∘ axis g'
  have ht0 : T 0 = 0 := by
    change (g'.symm (g 0)).1 = _
    rw [← hy,g'.left_inv h'.1]; rfl
  have h1 := axis_transition h h' h.1 (by
    change g 0 ∈ g'.target
    rw [← hy]; exact g'.map_source h'.1)
  have ct : Tendsto T (𝓝 0) (𝓝 0) := by
    have hs : ContinuousAt T 0 := h1.self_of_nhds.1.continuousAt
    simpa only [ht0] using hs.tendsto
  have hg : HasStrictFDerivAt L'
      (ContinuousLinearEquiv.refl ℝ (E (l-n))).toContinuousLinearMap 0 :=
    h'.2.2.2.2.2.2.2.1
  let e := hg.toOpenPartialHomeomorph L'
  have he0 : 0 ∈ e.source := hg.mem_toOpenPartialHomeomorph_source
  have h2 : ∀ᶠ v in 𝓝 0, T v ∈ e.source ∧ L' (T v) ∈ P.U ∧
      P.point z (L' (T v)) = pointLift F z i j (axis g' (T v)) :=
    ct.eventually ((e.open_source.eventually_mem he0).and h'.2.2.2.2.2.2.2.2.1)
  have valid : (0 : E (l-n)) ∈ validAxis F z i j g := by
    obtain ⟨_,_,a,b⟩ := hw
    exact ⟨h.1,a.1.1.1,b.1.1.1⟩
  refine ⟨_,(h1.and h2).and ((axis_open g z).eventually_mem valid),?_,?_⟩
  · intro x hx y hy heq
    have eq : T x = T y := by
      apply e.injOn hx.1.2.1 hy.1.2.1
      change parameter F z P i j (axis g' (T x)) = parameter F z P i j (axis g' (T y))
      rw [show axis g' (T x) = axis g x from hx.1.1.2.1,
        show axis g' (T y) = axis g y from hy.1.1.2.1]
      exact heq
    exact hx.1.1.2.2.symm.trans ((congrArg (back g)
      (hx.1.1.2.1.symm.trans ((congrArg (axis g') eq).trans hy.1.1.2.1))).trans hy.1.1.2.2)
  intro v hv
  have E : L v ∈ P.U ∧ P.point z (L v) = pointLift F z i j (axis g v) := by
    have d := hv.1.2.2
    unfold L' at d
    simp only [Function.comp_apply] at d
    rw [show axis g' (T v) = axis g v from hv.1.1.2.1] at d
    exact d
  refine ⟨E.1,E.2,?_⟩
  have inv := (hp.chart _ E.1).2.1
  rw [E.2] at inv
  have sm : ContDiffAt ℝ ∞ (axis g) v :=
    (h.2.2.1.contDiffAt (g.open_source.mem_nhds hv.2.1)).comp v
      (contDiffAt_id.prodMk contDiffAt_const)
  exact (inv.comp v ((pointLift_smooth hv.2.2).comp v sm)).differentiableAt (by simp)

lemma density_axis (chart : CrossGeometry.Expected.chart)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    {P₀ t₀ q q' g J H} (h : CrossGeometry.Laws F C z P₀ t₀ i j q q' g J H)
    (hp : Piece.Valid F P z C) {K : Set (E (l-n))}
    (hinj : Set.InjOn (parameter F z P i j ∘ axis g) K)
    {x} (hK : x ∈ K) (hv : x ∈ validAxis F z i j g)
    {t} (ht : t ∈ P.U) (he : P.point z t = pointLift F z i j (axis g x))
    (hu : ∀ᶠ y in 𝓝 z.1, u y = 1)
    {a} (ha : Reads (core (F.P i) (F.P j) z u) (axis g) a x)
    (hs : a x ≠ 0 → Matches F i j z (axis g x))
    {b : Cross l n (F.N i) (F.N j) → ℝ}
    (loc : ∀ w ∈ tsupport b, Matches F i j z w → w ∈ axis g '' K) :
    |(fderiv ℝ (parameter F z P i j ∘ axis g) x).det| • density F P z i j b t =
      ↑(b (axis g x)) * a x * ↑(P.share z (pointLift F z i j (axis g x))) := by
  classical
  have inv : P.inv (P.point z t) = t := (hp.chart t ht).2.2.self_of_nhds.2.2
  have sh : P.share z (pointLift F z i j (axis g x)) = P.weight t := by
    rw [← he,Piece.share,inv,ite_eq_left ⟨ht,rfl⟩]
  have inj : Set.InjOn (parameter F z P i j) (axis g '' K) := by
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ e
    exact congrArg (axis g) (hinj hv hw e)
  have hc : (P.point z t).2 = object z := (hp.chart t ht).2.2.self_of_nhds.2.1
  by_cases hpair : ∃ p ∈ branches F (P.point z t) i, ∃ p' ∈ branches F (P.point z t) j,
      join z p p' ∈ tsupport b
  · obtain ⟨p,hp₁,p',hp₂,hb⟩ := hpair
    have hm := join_matches hc hp₁ hp₂
    have eq : join z p p' = axis g x := by
      apply inj (loc _ hb hm) ⟨x,hK,rfl⟩
      rw [join_parameter hp ht hp₁ hp₂]
      change t = P.inv (pointLift F z i j (axis g x))
      rw [← he,inv]
    have hi := inj.mono (show tsupport b ∩ {w | Matches F i j z w} ⊆ axis g '' K from
      fun w hw => loc w hw.1 hw.2)
    have cmp := compare_entry chart hyp hl hx hξ h hp ht hv (eq ▸ hm) he hu ha
    rw [density_single hp ht hi hp₁ hp₂ hb,cmp,sh,entry,← eq,(join_args hc hp₁ hp₂).1,
      (join_args hc hp₁ hp₂).2,Pi.one_apply,Complex.ofReal_one,Complex.ofReal_mul,
      Complex.real_smul,Complex.real_smul]
    ring
  push Not at hpair
  rw [density_eq_zero_of_no_pair hp ht hpair,smul_zero]
  by_cases hn : a x = 0
  · simp [hn]
  obtain ⟨c,hc',hi,hj⟩ := hs hn
  have ex : (axis g x).2.1 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hj.2).trans hc')
  have eq : join z (firstArg z.1 (axis g x)) (secondArg (axis g x)) = axis g x :=
    Prod.ext rfl (Prod.ext ex.symm rfl)
  rw [he.trans hi.2] at hpair
  have hz := hpair _ hi _ hj
  rw [eq] at hz
  simp [image_eq_zero_of_notMem_tsupport hz]

lemma nonzero_density (hp : Piece.Valid F P z C) {t} (ht : t ∈ P.U)
    {b : Cross l n (F.N i) (F.N j) → ℝ} (hn : density F P z i j b t ≠ 0) :
    t ∈ tsupport P.weight ∧ ∃ w ∈ tsupport b, Matches F i j z w ∧
      P.point z t = pointLift F z i j w ∧ parameter F z P i j w = t := by
  refine ⟨subset_tsupport _ (show P.weight t ≠ 0 from fun hz => hn (by simp [density,hz])),?_⟩
  have hc : (P.point z t).2 = object z := (hp.chart t ht).2.2.self_of_nhds.2.1
  by_contra h
  refine hn (density_eq_zero_of_no_pair hp ht fun p a p' a' hb => ?_)
  apply h
  refine ⟨_,hb,join_matches hc a a',?_,join_parameter hp ht a a'⟩
  rw [pointLift,(join_args hc a a').1,a.2]

def shareAt (F : Family Y X r) (z : E n × E n) (i j : Fin r) (g : Atlas F i j)
    (P : Piece l n) (v : E (l-n)) := P.share z (pointLift F z i j (axis g v))

lemma piece_integral (chart : CrossGeometry.Expected.chart)
    {m : ℝ} (hyp : Hyp F C m) (hl : n ≤ l) (hx : z.1 ∈ X) (hξ : z.2 ≠ 0)
    {P₀ t₀ q q' g J H} (h : CrossGeometry.Laws F C z P₀ t₀ i j q q' g J H)
    (hp : Piece.Valid F P z C) (hw : Matches F i j z (g 0))
    (hu : ∀ᶠ y in 𝓝 z.1, u y = 1) (a : E (l-n) → ℂ) :
    ∃ U ∈ 𝓝 (0:E (l-n)), ContinuousOn (shareAt F z i j g P) U ∧
      ∀ K ⊆ U, IsCompact K → ContinuousOn a K →
      (∀ x ∈ K, x ∈ validAxis F z i j g ∧
        Reads (core (F.P i) (F.P j) z u) (axis g) a x ∧
        (a x ≠ 0 → Matches F i j z (axis g x))) →
      ∀ b : Cross l n (F.N i) (F.N j) → ℝ, Continuous b →
      (∀ w ∈ tsupport b, Matches F i j z w → w ∈ axis g '' K) →
      IntegrableOn (density F P z i j b) P.U ∧
      (∫ t in P.U, density F P z i j b t) =
        ∫ v in K, ↑(b (axis g v)) * a v * ↑(shareAt F z i j g P v) := by
  classical
  let S := P.point z '' tsupport P.weight
  by_cases h0 : pointLift F z i j (g 0) ∈ S
  · obtain ⟨t,ht,eq⟩ := h0
    let L := parameter F z P i j ∘ axis g
    obtain ⟨U,hU,hinj,dom⟩ := parameter_domain chart hyp hl hx hξ h hp (hp.inside ht) hw eq
    have sh : ContinuousOn (shareAt F z i j g P) U := by
      have cl : ContinuousOn L U := fun v hv => (dom v hv).2.2.continuousAt.continuousWithinAt
      apply (hp.smooth.continuous.comp_continuousOn cl).congr
      intro v hv
      unfold shareAt Piece.share
      rw [ite_eq_left ⟨(dom v hv).1,(dom v hv).2.1⟩]
      rfl
    refine ⟨U,hU,sh,fun K hK hk ha good b hb loc => ?_⟩
    have sub : L '' K ⊆ P.U := Set.image_subset_iff.mpr fun _ hv => (dom _ (hK hv)).1
    have hz : ∀ t ∈ P.U \ (L '' K), density F P z i j b t = 0 := by
      intro t ht
      by_contra hn
      obtain ⟨_,w,hw,hm,_,he⟩ := nonzero_density hp ht.1 hn
      obtain ⟨v,hv,rfl⟩ := loc w hw hm
      exact ht.2 ⟨v,hv,he⟩
    have d (v) (hv : v ∈ K) : HasFDerivWithinAt L (fderiv ℝ L v) K v :=
      (dom v (hK hv)).2.2.hasFDerivAt.hasFDerivWithinAt
    have eq' : Set.EqOn
        (fun v => |(fderiv ℝ L v).det| • density F P z i j b (L v))
        (fun v => ↑(b (axis g v)) * a v * ↑(shareAt F z i j g P v)) K := by
      intro v hv
      have hv' := dom v (hK hv)
      obtain ⟨val,read,hs⟩ := good v hv
      exact density_axis chart hyp hl hx hξ h hp (hinj.mono hK) hv val hv'.1 hv'.2.1 hu read hs loc
    constructor
    · apply IntegrableOn.of_forall_sdiff_eq_zero _ hp.op.measurableSet hz
      rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        hk.measurableSet d (hinj.mono hK),integrableOn_congr_fun eq' hk.measurableSet]
      have cm : ContinuousOn (axis g) K := g.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hv => (good _ hv).1.1)
      exact ((((Complex.continuous_ofReal.comp hb).comp_continuousOn cm).mul ha).mul
        (Complex.continuous_ofReal.comp_continuousOn (sh.mono hK))).integrableOn_compact hk
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hp.op.measurableSet sub hz,
      integral_image_eq_integral_abs_det_fderiv_smul volume hk.measurableSet d (hinj.mono hK)]
    exact setIntegral_congr_fun hk.measurableSet eq'
  have hc : IsCompact S := hp.supp.image_of_continuousOn (by
    intro v hv
    have sm := (hp.chart v (hp.inside hv)).1.continuousAt
    exact (sm.comp (f := fun t => (z,t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
  have hv : g 0 ∈ region F z i j := by
    obtain ⟨_,_,hi,hj⟩ := hw
    exact ⟨hi.1.1.1,hj.1.1.1⟩
  have cm : ContinuousAt (axis g) 0 := (g.continuousAt h.1).comp
    (f := fun v => (v,0)) (continuousAt_id.prodMk continuousAt_const)
  have cl : ContinuousAt (pointLift F z i j ∘ axis g) 0 :=
    (pointLift_smooth hv).continuousAt.comp (f := axis g) cm
  let U := (pointLift F z i j ∘ axis g) ⁻¹' Sᶜ
  have sh : ∀ v ∈ U, shareAt F z i j g P v = 0 := by
    intro v hv
    unfold shareAt Piece.share
    split
    next he =>
      exact image_eq_zero_of_notMem_tsupport fun h => hv ⟨_,h,he.2⟩
    rfl
  refine ⟨U,cl (hc.isClosed.isOpen_compl.mem_nhds h0),continuousOn_const.congr sh,
    fun K hK hk _ _ b _ loc => ?_⟩
  have eq : Set.EqOn (density F P z i j b) 0 P.U := by
    intro t ht
    by_contra hn
    obtain ⟨hs,w,hw',hm,he,_⟩ := nonzero_density hp ht hn
    obtain ⟨v,hv,rfl⟩ := loc w hw' hm
    exact hK hv ⟨t,hs,he⟩
  refine ⟨integrableOn_zero.congr_fun eq.symm hp.op.measurableSet,?_⟩
  rw [setIntegral_congr_fun hp.op.measurableSet eq]
  rw [show (∫ x in P.U, (0 : E (l-n) → ℂ) x) = ∫ _ in K, (0:ℂ) by simp]
  apply setIntegral_congr_fun hk.measurableSet
  intro v hv
  simp [sh v (hK hv)]

theorem integrate_conditional (chart : CrossGeometry.Expected.chart)
    (stationary : ProbeCritical.Expected.stationary) : Expected.integrate := by
  intro l n r X Y F C m hyp hl z hx hξ d D hd part β hb u hu
  apply reduce_to_matches stationary hyp hl hx hξ hd hb
  intro i j w hm
  obtain ⟨k,t,ht,_,_,_,g,J,H,h,hg⟩ := chart_at_match chart hyp hl hx hξ hd part hm
  subst w
  have hw : g 0 ∈ region F z i j := by
    obtain ⟨_,_,hi,hj⟩ := hm
    exact ⟨hi.1.1.1,hj.1.1.1⟩
  obtain ⟨a,_,hz,near⟩ := chart_reads h hw u
  choose U hU hsh he using fun k => piece_integral chart hyp hl hx hξ h (hd k) hm hu a
  obtain ⟨S,hS,cm,ca,read⟩ := near.self_of_nhds.2
  have nU : (⋂ k, U k) ∈ 𝓝 (0:E (l-n)) := iInter_mem.mpr hU
  obtain ⟨δ,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (inter_mem nU hS) near)
  let K := Metric.closedBall (0:E (l-n)) δ
  have hk : IsCompact K := isCompact_closedBall _ _
  have hK : K ∈ 𝓝 (0:E (l-n)) := Metric.closedBall_mem_nhds _ hr
  have subS : K ⊆ S := fun _ hv => (sub hv).1.2
  have subU (k) : K ⊆ U k := fun _ hv => Set.mem_iInter.mp (sub hv).1.1 k
  have match_at (v) (hv : v ∈ K) (hn : a v ≠ 0) : Matches F i j z (axis g v) := by
    have valid := (sub hv).2.1
    exact leading_supported stationary hyp hl hx hξ valid.2
      ((h.2.2.2.2.1 (v,0) valid.1).mpr rfl) (mt (hz v) hn)
  obtain ⟨V,hV,lim⟩ := read K subS hk hK
  have back0 : back g (g 0) = 0 := congrArg Prod.fst (g.left_inv h.1)
  have pre : back g ⁻¹' K ∈ 𝓝 (g 0) :=
    (g.symm.continuousAt (g.map_source h.1)).fst (by change K ∈ 𝓝 (back g (g 0)); rwa [back0])
  refine ⟨_,inter_mem hV (inter_mem (g.open_target.mem_nhds (g.map_source h.1)) pre),
    fun b sb hs hv => ?_⟩
  have loc : ∀ y ∈ tsupport b, Matches F i j z y → y ∈ axis g '' K := by
    intro y hy hy'
    obtain ⟨_,ht,hK'⟩ := hv hy
    obtain ⟨c,hc,hi,hj⟩ := hy'
    have crit := ((stationary F C m hyp hl z hx hξ i j y).1 hi.1.1.1 hj.1.1.1 hi.1.2 hj.1.2).mpr
      ⟨c,hc,hi,hj⟩
    have eq := (h.2.2.2.2.1 _ (g.map_target ht)).mp (by rwa [g.right_inv ht])
    refine ⟨back g y,hK',?_⟩
    rw [axis,back,← eq,Prod.mk.eta,g.right_inv ht]
  have hi k := he k K (subU k) hk (ca.mono subS)
    (fun v hv => ⟨(sub hv).2.1,(sub hv).2.2,match_at v hv⟩) b sb.continuous loc
  refine ⟨fun k => (hi k).1,?_⟩
  let f := fun k v => (b (axis g v) : ℂ) * a v * ↑(shareAt F z i j g (D k) v)
  have int (k) : IntegrableOn (f k) K :=
    ((((Complex.continuous_ofReal.comp sb.continuous).comp_continuousOn
      (cm.mono subS)).mul (ca.mono subS)).mul
      (Complex.continuous_ofReal.comp_continuousOn ((hsh k).mono (subU k)))).integrableOn_compact hk
  have eq : (∑ k, ∫ t in (D k).U, density F (D k) z i j b t) =
      ∫ v in K, ↑(b (axis g v)) * a v := by
    calc
      _ = ∑ k, ∫ v in K, f k v := Finset.sum_congr rfl fun k _ => (hi k).2
      _ = _ := by
        rw [← integral_finsetSum _ (fun k _ => int k)]
        apply setIntegral_congr_fun hk.measurableSet
        intro v hv
        by_cases hn : a v = 0
        · simp [f,hn]
        obtain ⟨c,hc,hq,_⟩ := match_at v hv hn
        have hr : c ∈ relevant F := Set.mem_iUnion.mpr ⟨i,_,hq.1,hq.2⟩
        have ec : pointLift F z i j (axis g v) = c := hq.2
        simp only [f,shareAt,ec,← Finset.mul_sum,← Complex.ofReal_sum,part c hr hc,
          Complex.ofReal_one,mul_one]
  rw [eq]
  exact lim b sb ((hb i j).2.1.of_isClosed_subset (isClosed_tsupport _) hs)
    (fun _ hy => (hv hy).1)

end JointExpansions.AN19.Bolker.PrincipalDensity.CoreLimit

theorem _root_.«JointExpansions».«AN19».«Bolker».«PrincipalDensity».«CoreLimit».«integrate» : _root_.«JointExpansions».«AN19».«Bolker».«PrincipalDensity».«CoreLimit».«Expected».«integrate» :=
  @_root_.«JointExpansions».«AN19».«Bolker».«PrincipalDensity».«CoreLimit».«integrate_conditional» (@_root_.«JointExpansions».«AN19».«Bolker».«PrincipalDensity».«CrossGeometry».«chart») (@_root_.«JointExpansions».«AN19».«Bolker».«PrincipalDensity».«ProbeCritical».«stationary»)
