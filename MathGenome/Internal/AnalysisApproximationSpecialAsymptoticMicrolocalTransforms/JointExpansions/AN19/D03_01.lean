import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D03_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FormCounting
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CubeEmbedding
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open MeasureTheory Filter Module
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace JointExpansions.AN19.Spectral
namespace Bracketing
open TorusEmbedding CubeEmbedding
variable {n : ℕ} {p : FormData n}
set_option maxHeartbeats 800000

/-- Jets of compact smooth tests, before taking the Dirichlet closure. -/
def tests (p : FormData n) : Submodule ℂ (Jet p) where
  carrier := {z | ∃ φ, interiorTest p φ ∧
    (∀ᵐ x ∂cellMeasure p, z.1 x = φ x) ∧
    ∀ j, ∀ᵐ x ∂cellMeasure p, z.2 j x = partialDeriv j φ x}
  zero_mem' := by
    have hz : ∀ᵐ x ∂cellMeasure p, (0 : Space p) x = 0 := Lp.coeFn_zero ..
    refine ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, hz, fun j => ?_⟩
    simpa [partialDeriv] using hz
  add_mem' := by
    rintro z w ⟨φ,⟨hf,hs,ht⟩,hz,hg⟩ ⟨ψ,⟨hf',hs',ht'⟩,hw,hr⟩
    refine ⟨φ + ψ, ⟨hf.add hf', hs.add hs', (tsupport_add φ ψ).trans (Set.union_subset ht ht')⟩, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add z.1 w.1, hz, hw] with x hx he he'
      exact hx.trans (by simp [he, he'])
    intro j
    filter_upwards [Lp.coeFn_add (z.2 j) (w.2 j), hg j, hr j] with x hx he he'
    refine hx.trans ?_
    simp [he, he', partialDeriv, fderiv_add (hf.differentiable (by simp) x)
      (hf'.differentiable (by simp) x)]
  smul_mem' := by
    rintro a z ⟨φ,⟨hf,hs,ht⟩,hz,hg⟩
    refine ⟨fun x => a * φ x, ⟨contDiff_const.mul hf, hs.mul_left,
      tsupport_mul_subset_right.trans ht⟩, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul a z.1, hz] with x hx he
      exact hx.trans (by simp [he])
    intro j
    filter_upwards [Lp.coeFn_smul a (z.2 j), hg j] with x hx he
    refine hx.trans ?_
    simp [he, partialDeriv, fderiv_const_mul (hf.differentiable (by simp) x)]

def interior (p : FormData n) : Submodule ℂ (Jet p) where
  carrier := interiorGraph p
  zero_mem' := by
    intro φ hf j
    obtain ⟨v,hv⟩ := compactTest_inner p hf.1.continuous hf.2.1
    obtain ⟨w,hw⟩ := compactTest_inner p (partial_cont hf.1 j) (hf.2.1.fderiv_apply ℝ _)
    rw [← hv, ← hw]; change inner ℂ v (0 : Space p) = -inner ℂ w (0 : Space p); simp
  add_mem' := by
    intro z w hz hw φ hf j
    obtain ⟨v,hv⟩ := compactTest_inner p hf.1.continuous hf.2.1
    obtain ⟨r,hr⟩ := compactTest_inner p (partial_cont hf.1 j) (hf.2.1.fderiv_apply ℝ _)
    simp only [Prod.snd_add, Pi.add_apply, Prod.fst_add, ← hv, ← hr, inner_add_right]
    rw [hv, hv, hr, hr, hz φ hf j, hw φ hf j, neg_add]
  smul_mem' := by
    intro a z hz φ hf j
    obtain ⟨v,hv⟩ := compactTest_inner p hf.1.continuous hf.2.1
    obtain ⟨r,hr⟩ := compactTest_inner p (partial_cont hf.1 j) (hf.2.1.fderiv_apply ℝ _)
    rw [← hv, ← hr]; change inner ℂ v (a • z.2 j) = -inner ℂ r (a • z.1); rw [inner_smul_right,inner_smul_right]
    rw [hv, hr, hz φ hf j, mul_neg]

/-- Distributional uniqueness inside the open cell with its restricted measure. -/
lemma separate (ho : IsOpen p.region) (u : Space p)
    (hu : ∀ φ, interiorTest p φ → (∫ x, u x * φ x ∂cellMeasure p) = 0) : u = 0 := by
  let : IsLocallyFiniteMeasure (cellMeasure p) := by
    unfold cellMeasure euclideanVolume
    infer_instance
  have h := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn p.region)
  apply Lp.ext
  have hz : ∀ᵐ x ∂cellMeasure p, x ∈ p.region → u x = 0 := by
    apply h
    intro f hf hs ht
    have hf' : interiorTest p (fun x => (f x : ℂ)) :=
      ⟨Complex.ofRealCLM.contDiff.comp hf, hs.comp_left (g := Complex.ofReal) (by simp),
       (tsupport_comp_subset (g := Complex.ofReal) (by simp) f).trans ht⟩
    simpa [Complex.real_smul, mul_comm] using hu _ hf'
  filter_upwards [hz, ae_restrict_mem (μ := euclideanVolume n) ho.measurableSet,
    (Lp.coeFn_zero ℂ 2 (cellMeasure p))] with x hx hm he
  exact (hx hm).trans he.symm

lemma cubeGraph (ho : IsOpen p.region) (hb : p.bc = .dirichlet ∨ p.bc = .neumann) :
    (∃ G : Submodule ℂ (Jet p), (G : Set _) = graph p) ∧ Dense (formDomain p) ∧
    ∀ u g r, formJet p u g → formJet p u r → g = r := by
  have he (z : Jet p) : z ∈ graph p ↔ z ∈ interior p ∧
      (p.bc = .dirichlet → z ∈ (tests p).topologicalClosure) := by
    change (weakGradient p z.1 z.2 ∧ _) ↔ _
    unfold weakGradient
    rcases hb with h|h <;> rw [h] <;> rfl
  refine ⟨?_,?_,?_⟩
  · classical
    refine ⟨interior p ⊓ (if p.bc = .dirichlet then (tests p).topologicalClosure else ⊤), ?_⟩
    ext z
    by_cases h : p.bc = .dirichlet <;> simp [he,h]; intro; rfl
  · let S := (tests p).map (LinearMap.fst ℂ (Space p) (Grad p))
    have hd : Dense (↑S : Set (Space p)) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
      apply eq_bot_iff.mpr
      intro u hu
      apply separate ho u
      intro φ hf
      have hv := ((show Continuous (fun x => conj (φ x)) from
        continuous_star.comp hf.1.continuous).memLp_of_hasCompactSupport (μ := volume)
          (hf.2.1.comp_left (g := conj) (map_zero _)) (p := 2)).restrict p.region
      let ψ := fun x => conj (φ x)
      have hs : interiorTest p ψ :=
        ⟨Complex.conjCLE.contDiff.comp hf.1, hf.2.1.comp_left (g := conj) (map_zero _),
          (tsupport_comp_subset (g := conj) (map_zero _) φ).trans hf.2.2⟩
      have hg (j : Fin n) := ((partial_cont hs.1 j).memLp_of_hasCompactSupport (μ := volume)
        (hs.2.1.fderiv_apply ℝ _) (p := 2)).restrict p.region
      have hm : hv.toLp _ ∈ S := ⟨(hv.toLp _,fun j => (hg j).toLp _),
        ⟨ψ,hs,hv.coeFn_toLp,fun j => (hg j).coeFn_toLp⟩,rfl⟩
      have h := (Submodule.mem_orthogonal _ _).mp hu _ (S.le_topologicalClosure hm)
      change inner ℂ (show Space p from hv.toLp _) u = 0 at h
      rw [L2.inner_def] at h
      refine Eq.trans (integral_congr_ae ?_) h
      filter_upwards [hv.coeFn_toLp] with x hx
      erw [hx]; simp [RCLike.inner_apply]
    apply hd.mono
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨z.2, (he z).mpr ⟨?_, fun _ => (tests p).le_topologicalClosure hz⟩⟩
    obtain ⟨φ,hf,hu,hg⟩ := hz
    intro ψ hψ j
    refine Eq.trans (integral_congr_ae ((hg j).mono fun x hx => congrArg (· * ψ x) hx))
      ((parts hf.1 hψ.1 (Or.inl hf) j).trans (congrArg Neg.neg
        (integral_congr_ae (hu.mono fun x hx => congrArg (· * partialDeriv j ψ x) hx.symm))))
  · intro u g r hg hr
    have hz := (interior p).sub_mem ((he (u,g)).mp hg).1 ((he (u,r)).mp hr).1
    funext j
    apply sub_eq_zero.mp
    apply separate ho
    intro φ hf
    have h := hz φ hf j
    change _ = -(∫ x, (u - u) x * partialDeriv j φ x ∂cellMeasure p) at h
    rw [sub_self, integral_eq_zero_of_ae ((Lp.coeFn_zero ..).mono
      fun x hx => mul_eq_zero_of_left hx (partialDeriv j φ x)), neg_zero] at h
    exact h

def BoundedV (p : FormData n) := Continuous p.potential ∧ MeasurableSet p.region ∧
  ∃ B : ℝ, ∀ x ∈ p.region, |p.potential x| ≤ B

lemma potInt (hb : BoundedV p) (x y : Space p) :
    Integrable (fun t => (p.potential t : ℂ) * inner ℂ (x t) (y t)) (cellMeasure p) := by
  obtain ⟨hc,hm,B,hB⟩ := hb
  apply (L2.integrable_inner (𝕜 := ℂ) x y).bdd_mul
    (c := B) (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := euclideanVolume n) hm] with t ht
  simpa using hB t ht

def ip (p : FormData n) (c : ℝ) (x y : Jet p) :=
  pairing p y.1 y.2 x.1 x.2 + (c : ℂ) * inner ℂ x.1 y.1

lemma ip_re (c : ℝ) (x : Jet p) : (ip p c x x).re = shifted p c x := by
  simp [ip, shifted, energy, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

@[instance_reducible] def core (hb : BoundedV p) (c A : ℝ) (ha : 0 < A)
    (hA : ∀ z : Jet p, A * ‖z‖^2 ≤ shifted p c z) (G : Submodule ℂ (Jet p)) :
    InnerProductSpace.Core ℂ G where
  inner x y := ip p c x y
  re_inner_nonneg x := by
    change 0 ≤ (ip p c x x).re
    rw [ip_re]
    exact (mul_nonneg ha.le (sq_nonneg _)).trans (hA x)
  definite x hx := by
    have h := hA x
    rw [← ip_re, hx, Complex.zero_re] at h
    apply Subtype.ext
    exact norm_eq_zero.mp (by by_contra hn; exact (not_lt.mpr h) (mul_pos ha (sq_pos_of_ne_zero hn)))
  conj_inner_symm x y := by
    unfold ip
    rw [pairing_eq _ _ _ _ (potInt hb _ _), pairing_eq _ _ _ _ (potInt hb _ _)]
    simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, map_sum, inner_conj_symm,
      ← integral_conj]
  add_left x y z := by
    change ip p c (x.val + y.val) z.val = _
    unfold ip
    rw [pairing_eq _ _ _ _ (potInt hb _ _), pairing_eq _ _ _ _ (potInt hb _ _),
      pairing_eq _ _ _ _ (potInt hb _ _)]
    have e := Lp.coeFn_add x.val.1 y.val.1
    have h := integral_add (potInt hb x.val.1 z.val.1) (potInt hb y.val.1 z.val.1)
    have he : (∫ t, (p.potential t : ℂ) * inner ℂ ((x.val.1 + y.val.1) t) (z.val.1 t)
        ∂cellMeasure p) = _ := Eq.trans (integral_congr_ae (e.mono fun t ht => by
      dsimp only; erw [ht, Pi.add_apply, inner_add_left, mul_add])) h
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left, Finset.sum_add_distrib, he]
    ring
  smul_left x y a := by
    change ip p c (a • x.val) y.val = _
    unfold ip
    rw [pairing_eq _ _ _ _ (potInt hb _ _), pairing_eq _ _ _ _ (potInt hb _ _)]
    have he : (∫ t, (p.potential t : ℂ) * inner ℂ ((a • x.val.1) t) (y.val.1 t)
        ∂cellMeasure p) = conj a * ∫ t, (p.potential t : ℂ) * inner ℂ (x.val.1 t) (y.val.1 t)
        ∂cellMeasure p := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul a x.val.1] with t ht
      simp [ht, mul_left_comm]
    change (p.h : ℂ)^2 * (∑ j, inner ℂ (a • x.val.2 j) (y.val.2 j)) + (∫ t, (p.potential t : ℂ) * inner ℂ ((a • x.val.1) t) (y.val.1 t) ∂cellMeasure p) + (c : ℂ) * inner ℂ (a • x.val.1) y.val.1 = _
    simp only [inner_smul_left, ← Finset.mul_sum, he]
    ring

def SpectralInfo (p : FormData n) := ∃ c, Resolvent p c ∧ Expansion p c ∧
  ∀ a, RayleighMax p (· < ·) a (countBelow p a) ∧ RayleighMax p (· ≤ ·) a (countThrough p a)

/-- The two norm estimates give a uniform equivalence to the complete graph.
The projection to the function component then gives the compact inclusion. -/
lemma present (G : Submodule ℂ (Jet p)) (hG : (G : Set _) = graph p)
    (hc : IsComplete (graph p)) (hd : Dense (formDomain p))
    (hu : ∀ u g r, formJet p u g → formJet p u r → g = r)
    (hk : ∀ B : ℝ, IsCompact (closure (Prod.fst '' {z ∈ graph p | ‖z‖ ≤ B})))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : H ≃ₗ[ℂ] G) (c A D : ℝ) (ha : 0 < A) (hd' : 0 < D)
    (he : ∀ x y, inner ℂ x y = ip p c (e x) (e y))
    (hb : ∀ x : H, A * ‖(e x).val‖^2 ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ D * ‖(e x).val‖^2) :
    SpectralInfo p := by
  have ha' := Real.sqrt_pos.mpr ha
  have h1 (x : H) : ‖e x‖ ≤ (Real.sqrt A)⁻¹ * ‖x‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ ha']
    have h := Real.sqrt_le_sqrt (hb x).1
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm] at h
    exact h
  have h2 (x : G) : ‖e.symm x‖ ≤ Real.sqrt D * ‖x‖ := by
    have h := Real.sqrt_le_sqrt (hb (e.symm x)).2
    rw [e.apply_symm_apply, Real.sqrt_mul hd'.le, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  let U : H ≃ᵤ G := { e.toEquiv with
    uniformContinuous_toFun := (e.toLinearMap.mkContinuous _ h1).uniformContinuous
    uniformContinuous_invFun := (e.symm.toLinearMap.mkContinuous _ h2).uniformContinuous }
  have : CompleteSpace H := U.completeSpace_iff.mpr
    (completeSpace_coe_iff_isComplete.mpr (by rw [hG]; exact hc))
  let F := (LinearMap.fst ℂ (Space p) (Grad p)).comp (G.subtype.comp e.toLinearMap)
  let J := F.mkContinuous (Real.sqrt A)⁻¹ fun x => (norm_fst_le (e x).val).trans (h1 x)
  have hj (x : H) : formJet p (J x) (e x).val.2 := by
    change (e x).val ∈ graph p
    rw [← hG]
    exact (e x).property
  have hr : Set.range J = formDomain p := by
    ext u
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,hj x⟩
    · rintro ⟨g,hg⟩
      have hz : (u,g) ∈ G := by change (u,g) ∈ (G : Set _); rw [hG]; exact hg
      refine ⟨e.symm ⟨_,hz⟩, ?_⟩
      change (e (e.symm _)).val.1 = _
      rw [e.apply_symm_apply]
  refine ⟨c, formCounting p c J ⟨?_,by unfold DenseRange; rw [hr]; exact hd,?_,hr,?_⟩⟩
  · intro x y h
    have ht := hj x
    rw [h] at ht
    exact e.injective (Subtype.ext (Prod.ext h (hu _ _ _ ht (hj y))))
  · apply (isCompactOperator_iff_image_closedBall_subset_compact J.toLinearMap zero_lt_one).mpr
    refine ⟨_,hk (Real.sqrt A)⁻¹,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    apply subset_closure
    refine ⟨(e x).val,⟨hj x, (h1 x).trans ?_⟩,rfl⟩
    simpa using mul_le_mul_of_nonneg_left (show ‖x‖ ≤ 1 by simpa using hx)
      (inv_nonneg.mpr ha'.le)
  · intro x y g r hg hr'
    rw [hu _ _ _ hg (hj x), hu _ _ _ hr' (hj y)]
    exact (he y x).symm

lemma spectral (hv : BoundedV p) (hh : 0 < p.h)
    (hg : ∃ G : Submodule ℂ (Jet p), (G : Set _) = graph p)
    (hc : IsComplete (graph p)) (hd : Dense (formDomain p))
    (hu : ∀ u g r, formJet p u g → formJet p u r → g = r)
    (hk : ∀ B : ℝ, IsCompact (closure (Prod.fst '' {z ∈ graph p | ‖z‖ ≤ B}))) :
    SpectralInfo p := by
  obtain ⟨G,hG⟩ := hg
  obtain ⟨B,hB⟩ := hv.2.2
  let c := B+2
  obtain ⟨A,D,ha,hd',h⟩ := comparison hv.1 hv.2.1 hh hB (show B+1 < c by unfold c; linarith)
  let C := core hv c A ha (fun z => (h z).1) G
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := G)
  let := InnerProductSpace.ofCore C.toCore
  refine present G hG hc hd hu hk (H := G) (LinearEquiv.refl ℂ G) c A D ha hd'
    (fun _ _ => rfl) ?_
  intro x
  have he : ‖x‖^2 = shifted p c x.val := by
    rw [← ip_re]
    change Real.sqrt (ip p c x.val x.val).re ^ 2 = _
    exact Real.sq_sqrt (C.re_inner_nonneg x)
  rw [he]
  exact h x.val

lemma rectOpen (a b : Fin n → ℝ) : IsOpen (rect a b) := by
  unfold rect
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
    (show Continuous (fun x : E n => x i) by fun_prop)

variable (hn : 1 ≤ n) (L h : ℝ) (hL : 0 < L) (hh : 0 < h)
    (V : E n → ℝ) (hc : Continuous V) (hp : periodicLift L V)
    (M : ℕ) (hM : 0 < M)

lemma cubeInfo (k : Fin n → Fin M) (d : Bool) (v : ℝ) :
    SpectralInfo (cube hn L h hL hh M hM k d v) := by
  let Q := cube hn L h hL hh M hM k d v
  have ho : IsOpen Q.region := rectOpen (fun i => (k i).val * (L/M))
    (fun i => ((k i).val + 1 : ℝ) * (L/M))
  obtain ⟨hg,hd,hu⟩ := cubeGraph (p := Q) ho (by cases d <;> simp [Q,cube])
  exact spectral ⟨continuous_const,ho.measurableSet,|v|,fun _ _ => le_rfl⟩ hh hg
    (CubeEmbedding.complete hn L h hL hh M hM k d v) hd hu
    (CubeEmbedding.compact hn L h hL hh M hM k d v)

lemma torusBound : BoundedV (torus hn L h hL hh V hc hp) := by
  obtain ⟨B,hB⟩ := (rect_compact (n := n) 0 (fun _ => L)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨hc, measurable_cell, B, fun x hx => hB x (subset_closure hx)⟩

lemma torusInfo : SpectralInfo (torus hn L h hL hh V hc hp) := by
  let P := torus hn L h hL hh V hc hp
  obtain ⟨b,hb,hd,hk,_⟩ := embedding hn L h hL hh V hc hp
  apply spectral (torusBound hn L h hL hh V hc hp) hh _ hd.1 hd.2.1 hd.2.2.1 hk.2
  refine ⟨{ carrier := graph P
            zero_mem' := zero_jet P
            add_mem' := ?_
            smul_mem' := ?_ },rfl⟩
  · intro x y hx hy
    apply (hb.2 _).mpr
    intro j k
    simp only [Prod.snd_add, Pi.add_apply, Prod.fst_add, inner_add_right,
      (hb.2 x).mp hx, (hb.2 y).mp hy, mul_add]
  · intro a x hx
    apply (hb.2 _).mpr
    intro j k
    change inner ℂ (b k) (a • x.2 j) = _ * inner ℂ (b k) (a • x.1)
    rw [inner_smul_right, inner_smul_right, (hb.2 x).mp hx, mul_left_comm]

lemma energyEq (hv : BoundedV p) (u : Space p) (g : Grad p) :
    energy p u g = p.h^2 * ∑ j, ‖g j‖^2 + ∫ x, p.potential x * ‖u x‖^2 ∂cellMeasure p := by
  unfold energy
  rw [pairing_eq _ _ _ _ (potInt hv _ _)]
  have eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) : inner ℂ x x = ((‖x‖^2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  simp only [eq, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, integral_complex_ofReal]

lemma potReal (hv : BoundedV p) (u : Space p) :
    Integrable (fun x => p.potential x * ‖u x‖^2) (cellMeasure p) := by
  have eq (x : ℂ) : inner ℂ x x = ((‖x‖^2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  have h := (potInt hv u u).re
  change Integrable (fun x => ((p.potential x : ℂ) * inner ℂ (u x) (u x)).re) _ at h
  simpa only [eq, ← Complex.ofReal_mul, Complex.ofReal_re] using h


def rel (b : Bool) (x y : ℝ) := if b then x ≤ y else x < y
def num (b : Bool) (p : FormData n) (a : ℝ) := if b then countThrough p a else countBelow p a

lemma ray (h : SpectralInfo p) (b : Bool) (a : ℝ) :
    RayleighMax p (rel b) a (num b p a) := by
  obtain ⟨_,_,_,h⟩ := h
  cases b
  · exact (h a).1
  · exact (h a).2

/-- Low spectral coordinates. Their common kernel satisfies the complementary
Rayleigh bound, with the strictness reversed. -/
lemma coordinates (h : SpectralInfo p) (b : Bool) (a : ℝ) :
    ∃ F : Space p →ₗ[ℂ] (Fin (num b p a) → ℂ), ∀ u g, formJet p u g →
      u ≠ 0 → F u = 0 → rel (!b) (a * ‖u‖^2) (energy p u g) := by
  classical
  obtain ⟨c,hr,⟨I,B,t,he,hf,hs⟩,_⟩ := h
  have fin : Set.Finite {i | rel b (t i) a} := (hf a).subset fun i hi => by
    change rel b (t i) a at hi
    cases b
    · exact (show t i < a from hi).le
    · exact hi
  let s := fin.toFinset
  have hm : ∀ i, i ∈ s ↔ rel b (t i) a := fun i => fin.mem_toFinset
  have hc : num b p a = s.card := by
    cases b
    · exact count_eq hr he (fun z => z < a) s hm
    · exact count_eq hr he (fun z => z ≤ a) s hm
  let e : s ≃ Fin (num b p a) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hc])
  refine ⟨{ toFun := fun u j => inner ℂ (B (e.symm j)) u
            map_add' := by intros; ext; simp [inner_add_right]
            map_smul' := by intros; ext; simp [inner_smul_right] }, ?_⟩
  intro u g hg hu hz
  have hl : ∀ i, inner ℂ (B i) u ≠ 0 → ¬rel b (t i) a := by
    intro i hi h
    let j : s := ⟨i,(hm i).mpr h⟩
    have hj : inner ℂ (B (e.symm (e j))) u = 0 := congrFun hz (e j)
    rw [e.symm_apply_apply] at hj
    exact hi hj
  have cmp := compareEnergy B u hu (fun _ => a+c) (fun i => t i+c)
    ((Spectral.parseval B u).mul_left (a+c)) (hs u g hg)
  cases b
  · have hw := cmp.1 fun i hi => add_le_add_left (le_of_not_gt (hl i hi)) c
    change a * ‖u‖^2 ≤ _
    linarith
  · have hw := cmp.2 fun i hi => add_lt_add_left (lt_of_not_ge (hl i hi)) c
    change a * ‖u‖^2 < _
    linarith

variable {ι : Type} [Fintype ι] {Q : ι → FormData n}

lemma sumRel (b : Bool) (u : ∀ k, Space (Q k)) (hu : u ≠ 0) (f g : ι → ℝ)
    (hz : ∀ k, u k = 0 → f k = g k)
    (h : ∀ k, u k ≠ 0 → rel b (f k) (g k)) :
    rel b (∑ k, f k) (∑ k, g k) := by
  have le (k) (_ : k ∈ Finset.univ) : f k ≤ g k := by
    by_cases he : u k = 0
    · exact (hz k he).le
    cases b
    · exact (show f k < g k from h k he).le
    · exact h k he
  cases b
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp hu
    exact Finset.sum_lt_sum le ⟨k,Finset.mem_univ _,h k hk⟩
  · exact Finset.sum_le_sum le

lemma zeroEnergy (h : SpectralInfo p) (u : Space p) (g : Grad p)
    (hg : formJet p u g) (hu : u = 0) (a : ℝ) :
    energy p u g = a * ‖u‖^2 := by
  obtain ⟨c,_,⟨I,B,t,_,_,hs⟩,_⟩ := h
  subst u
  have hh := hs 0 g hg
  simp only [hermitian, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero] at hh ⊢
  exact hh.unique hasSum_zero

variable (R : Space p ≃ₗ[ℂ] (∀ k, Space (Q k)))
    (hnorm : ∀ u, ‖u‖^2 = ∑ k, ‖R u k‖^2)
    (sp : SpectralInfo p) (sq : ∀ k, SpectralInfo (Q k))

include hnorm sp sq in
/-- Paste the product of maximizing Dirichlet subspaces by zero extension. -/
lemma lower (b : Bool) (a : ℝ)
    (hu : ∀ u g r, formJet p u g → formJet p u r → g = r)
    (hpaste : ∀ (u : ∀ k, Space (Q k)) (g : ∀ k, Grad (Q k)),
        (∀ k, formJet (Q k) (u k) (g k)) →
        formJet p (R.symm u) (fun j => R.symm (fun k => g k j)))
    (he : ∀ u g, energy p u g ≤ ∑ k, energy (Q k) (R u k) (fun j => R (g j) k)) :
    ∑ k, num b (Q k) a ≤ num b p a := by
  classical
  choose S hs using fun k => (ray (sq k) b a).1
  have : ∀ k, FiniteDimensional ℂ (S k) := fun k => (hs k).2.1
  let T : (∀ k, S k) →ₗ[ℂ] (∀ k, Space (Q k)) :=
    { toFun := fun x k => (x k).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let F := R.symm.toLinearMap.comp T
  have hi : Function.Injective F := by
    intro x y h
    have ht : T x = T y := R.symm.injective h
    exact funext fun k => Subtype.ext (congrFun ht k)
  have jets (x : ∀ k, S k) : ∃ g : ∀ k, Grad (Q k),
      (∀ k, formJet (Q k) (T x k) (g k)) ∧
      formJet p (F x) (fun j => R.symm (fun k => g k j)) := by
    choose g hg using fun k => (hs k).1.1 (x k).property
    exact ⟨g,hg,hpaste _ _ hg⟩
  have dim : finrank ℂ (LinearMap.range F) = ∑ k, num b (Q k) a := by
    rw [← (LinearEquiv.ofInjective F hi).finrank_eq, finrank_pi_fintype]
    exact Finset.sum_congr rfl fun k _ => (hs k).2.2
  rw [← dim]
  refine ((ray sp b a).2 _ ⟨?_,?_⟩).2
  · rintro _ ⟨x,rfl⟩
    obtain ⟨g,_,hg⟩ := jets x
    exact ⟨_,hg⟩
  · rintro _ ⟨x,rfl⟩ hx r hr
    obtain ⟨g,hg,hg'⟩ := jets x
    rw [hu _ _ _ hr hg']
    have ht : T x ≠ 0 := fun hz => hx (show R.symm (T x) = 0 by rw [hz,map_zero])
    have cmp := sumRel (Q := Q) b (T x) ht (fun k => energy (Q k) (T x k) (g k))
      (fun k => a * ‖T x k‖^2) (fun k hk => zeroEnergy (sq k) _ _ (hg k) hk a)
      (fun k hk => (hs k).1.2 _ (x k).property hk _ (hg k))
    have hR : R (F x) = T x := R.apply_symm_apply _
    have H := he (F x) (fun j => R.symm (fun k => g k j))
    simp only [hR, R.apply_symm_apply] at H
    rw [hnorm, hR, Finset.mul_sum]
    cases b
    · exact lt_of_le_of_lt H cmp
    · exact le_trans H cmp

include hnorm sp sq in
/-- Restriction followed by low Neumann coordinates is injective on the
maximizing periodic subspace. -/
lemma upper (b : Bool) (a : ℝ)
    (hres : ∀ u g, formJet p u g →
        ∀ k, formJet (Q k) (R u k) (fun j => R (g j) k))
    (he : ∀ u g, (∑ k, energy (Q k) (R u k) (fun j => R (g j) k)) ≤ energy p u g) :
    num b p a ≤ ∑ k, num b (Q k) a := by
  classical
  obtain ⟨S,hs,_,hd⟩ := (ray sp b a).1
  choose F hF using fun k => coordinates (sq k) b a
  let T : S →ₗ[ℂ] (∀ k, Fin (num b (Q k) a) → ℂ) :=
    { toFun := fun x k => F k (R x.val k)
      map_add' := by intros; funext k; simp [map_add]
      map_smul' := by intros; funext k; simp }
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn'
    have hn : x.val ≠ 0 := by simpa using hn'
    obtain ⟨g,hg⟩ := hs.1 x.property
    have hq := hs.2 _ x.property hn g hg
    have hr := hres _ _ hg
    have hne : R x.val ≠ 0 := (map_ne_zero_iff R R.injective).mpr hn
    have cmp := sumRel (Q := Q) (!b) _ hne (fun k => a * ‖R x.val k‖^2)
      (fun k => energy (Q k) (R x.val k) (fun j => R (g j) k))
      (fun k hk => (zeroEnergy (sq k) _ _ (hr k) hk a).symm)
      (fun k hk => hF k _ _ (hr k) hk (congrFun hx k))
    rw [hnorm, Finset.mul_sum] at hq
    have H := he x.val g
    cases b
    · exact (not_lt.mpr (le_trans cmp H)) hq
    · exact (not_lt.mpr hq) (lt_of_lt_of_le cmp H)
  rw [← hd]
  simpa only [finrank_pi_fintype,finrank_pi,Fintype.card_fin,finrank_self,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
    LinearMap.finrank_le_finrank_of_injective hi

include hnorm in
/-- Split the kinetic term exactly and compare potential integrals cell by cell. -/
lemma compare (hv : BoundedV p) (hw : ∀ k, BoundedV (Q k))
    (hr : ∀ u k, ∀ᵐ x ∂cellMeasure (Q k), R u k x = u x)
    (hm : cellMeasure p = ∑ k, cellMeasure (Q k)) (hh : ∀ k, (Q k).h = p.h)
    (u : Space p) (g : Grad p) :
    let total := ∑ k, energy (Q k) (R u k) (fun j => R (g j) k)
    ((∀ k, ∀ x ∈ (Q k).region, p.potential x ≤ (Q k).potential x) → energy p u g ≤ total) ∧
    ((∀ k, ∀ x ∈ (Q k).region, (Q k).potential x ≤ p.potential x) → total ≤ energy p u g) := by
  let f := fun x => p.potential x * ‖u x‖^2
  have hf : Integrable f (∑ k, cellMeasure (Q k)) := hm ▸ potReal hv u
  have hi := integrable_finsetSum_measure.mp hf
  have he : energy p u g = ∑ k, ((Q k).h^2 * ∑ j, ‖R (g j) k‖^2 +
      ∫ x, f x ∂cellMeasure (Q k)) := by
    rw [energyEq hv, Finset.sum_add_distrib]
    have hv' : (∫ x, f x ∂cellMeasure p) = ∑ k, ∫ x, f x ∂cellMeasure (Q k) := by
      rw [hm]
      exact integral_finsetSum_measure hi
    refine congrArg₂ (· + ·) ?_ hv'
    simp only [hh, ← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k j => ‖R (g j) k‖^2)]
    exact congrArg (p.h^2 * ·) (Finset.sum_congr rfl fun j _ => hnorm _)
  dsimp only
  rw [he]
  constructor
  · intro h
    apply Finset.sum_le_sum
    intro k hk
    rw [energyEq (hw k)]
    apply add_le_add_right
    apply integral_mono_ae (hi k hk) (potReal (hw k) _)
    filter_upwards [hr u k, ae_restrict_mem (μ := euclideanVolume n) (hw k).2.1] with x hx hmem
    dsimp [f]
    rw [hx]
    exact mul_le_mul_of_nonneg_right (h k x hmem) (sq_nonneg _)
  · intro h
    apply Finset.sum_le_sum
    intro k hk
    rw [energyEq (hw k)]
    apply add_le_add_right
    apply integral_mono_ae (potReal (hw k) _) (hi k hk)
    filter_upwards [hr u k, ae_restrict_mem (μ := euclideanVolume n) (hw k).2.1] with x hx hmem
    dsimp [f]
    rw [hx]
    exact mul_le_mul_of_nonneg_right (h k x hmem) (sq_nonneg _)

end Bracketing

open Bracketing TorusEmbedding CubeEmbedding

set_option maxHeartbeats 1600000 in
theorem bracketing : Expected.bracketing := by
  intro n hn L h hL hh V hc hp P
  have sp := torusInfo hn L h hL hh V hc hp
  refine ⟨?_, ⟨sp.choose,sp.choose_spec.1⟩, ?_⟩
  · ext u
    exact ⟨fun ⟨g,hg⟩ => ⟨g,hg.1⟩, fun ⟨g,hg⟩ => ⟨g,hg,fun e => by cases e⟩⟩
  intro M hM Q values D N a
  let t := L / (M : ℝ)
  let l := fun (k : Fin n → Fin M) (i : Fin n) => (k i).val * t
  let r := fun (k : Fin n → Fin M) (i : Fin n) => ((k i).val + 1 : ℝ) * t
  have compactV (k) : IsCompact (values k) := (rect_compact (l k) (r k)).image hc
  have hv := torusBound hn L h hL hh V hc hp
  have hw (k d v) : BoundedV (Q k d v) :=
    ⟨continuous_const,(rectOpen (l k) (r k)).measurableSet, |v|, fun _ _ => le_rfl⟩
  have hD (k) (x) (hx : x ∈ (D k).region) : P.potential x ≤ (D k).potential x :=
    le_csSup (compactV k).bddAbove ⟨x,subset_closure hx,rfl⟩
  have hN (k) (x) (hx : x ∈ (N k).region) : (N k).potential x ≤ P.potential x :=
    csInf_le (compactV k).bddBelow ⟨x,subset_closure hx,rfl⟩
  obtain ⟨_,_,hd,_⟩ := embedding hn L h hL hh V hc hp
  obtain ⟨RD,rd,nd,_,pasteD⟩ := CubeEmbedding.partition hn L h hL hh V hc hp M hM true
    (fun k => sSup (values k))
  obtain ⟨RN,rn,nn,resN,_⟩ := CubeEmbedding.partition hn L h hL hh V hc hp M hM false
    (fun k => sInf (values k))
  have both (b : Bool) : (∑ k, num b (D k) a) ≤ num b P a ∧
      num b P a ≤ ∑ k, num b (N k) a := by
    constructor
    · apply lower (Q := D) RD nd sp (fun k => cubeInfo hn L h hL hh M hM k true _)
        b a hd.2.2.1 (pasteD rfl)
      intro u g
      exact (Bracketing.compare (Q := D) RD nd hv (fun k => hw k true _) rd
        (grid hL hM) (fun _ => rfl) u g).1 hD
    · apply upper (Q := N) RN nn sp (fun k => cubeInfo hn L h hL hh M hM k false _)
        b a (resN rfl)
      intro u g
      exact (Bracketing.compare (Q := N) RN nn hv (fun k => hw k false _) rn
        (grid hL hM) (fun _ => rfl) u g).2 hN
  exact ⟨both false,both true⟩

end JointExpansions.AN19.Spectral
