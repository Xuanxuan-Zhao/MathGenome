import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTSeparatedTests
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open scoped ContDiff Convolution
open MeasureTheory Metric Set Filter Topology
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
namespace A056.Separated
variable {n : ℕ}

private theorem finiteApprox {Z V : Type} [TopologicalSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (S : Submodule ℝ (Z → V)) (K : Set Z) (hK : IsCompact K)
    (F : ℝ → Z → V) (hc : Continuous (Function.uncurry F))
    (hS : ∀ s, F s ∈ S) (hz : ∀ s z, z ∉ K → F s z = 0)
    (L : Set ℝ) (hL : IsCompact L) (hl : ∀ s, s ∉ L → F s = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ J ∈ S, ∀ z, dist (J z) (∫ s, F s z) < ε := by
  classical
  let := isCompact_iff_compactSpace.mp hK
  let ext : C(K,V) →ₗ[ℝ] (Z → V) :=
    { toFun := fun g z => if h : z ∈ K then g ⟨z,h⟩ else 0
      map_add' := by intro a b; ext z; by_cases h : z ∈ K <;> simp [h]
      map_smul' := by intro a b; ext z; by_cases h : z ∈ K <;> simp [h] }
  let P := S.comap ext
  let G : C(ℝ, C(K,V)) := ContinuousMap.curry
    (⟨fun p => F p.1 p.2.val, hc.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩ : C(ℝ × K,V))
  have gi : Integrable G := G.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hL (by
      intro s hs
      by_contra h
      apply hs
      ext z
      change F s z.val = 0
      rw [hl s h]; rfl))
  have gp (s : ℝ) : G s ∈ P := by
    change ext (G s) ∈ S
    have eq : ext (G s) = F s := by
      funext z
      change (if h : z ∈ K then F s (⟨z,h⟩ : K).val else 0) = _
      split
      · rfl
      · exact (hz _ _ ‹_›).symm
    rw [eq]; exact hS s
  let Q := P.topologicalClosure
  let : IsClosed (Q : Set C(K,V)) := P.isClosed_topologicalClosure
  have mem : (∫ s, G s) ∈ Q := by
    apply (Submodule.Quotient.mk_eq_zero Q).mp
    change Q.mkQL (∫ s, G s) = 0
    rw [← ContinuousLinearMap.integral_comp_comm Q.mkQL gi]
    have eq (s : ℝ) : Q.mkQL (G s) = 0 :=
      (Submodule.Quotient.mk_eq_zero Q).mpr (P.le_topologicalClosure (gp s))
    simp_rw [eq, integral_zero]
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp
    (show (∫ s, G s) ∈ closure (P : Set C(K,V)) from mem) ε he
  refine ⟨ext g,hg,fun z => ?_⟩
  by_cases h : z ∈ K
  · have d := (ContinuousMap.dist_apply_le_dist (f := g) (g := ∫ s, G s)
      ⟨z,h⟩).trans_lt (by rw [dist_comm]; exact hd)
    rw [ContinuousMap.integral_apply gi] at d
    change dist (if h : z ∈ K then g ⟨z,h⟩ else 0) _ < _
    rw [dite_eq_left h]; exact d
  · change dist (if h : z ∈ K then g ⟨z,h⟩ else 0) _ < _
    simp [h, fun s => hz s z h, he]

private lemma spatial {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × E n → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : ℝ × E n => fderiv ℝ (fun y => f (z.1,y)) z.2) :=
  ContDiff.fderiv (f := fun z : ℝ × E n => fun y => f (z.1,y))
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)

variable {f : ℝ × E n → ℝ}
private lemma jetCont (hf : ContDiff ℝ ∞ f) : Continuous (jet f) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × E n => fderiv ℝ (fun s => f (s,z.2)) z.1) :=
    ContDiff.fderiv (f := fun z : ℝ × E n => fun s => f (s,z.2))
      (hf.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst (by simp)
  exact hf.continuous.prodMk ((h.continuous.clm_apply continuous_const).prodMk
    ((spatial hf).continuous.prodMk (spatial (spatial hf)).continuous))

private lemma zeroSpatial {g : E n → ℝ} {x : E n} (hx : x ∉ tsupport g) :
    g x = 0 ∧ fderiv ℝ g x = 0 ∧ fderiv ℝ (fderiv ℝ g) x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport hx,
    image_eq_zero_of_notMem_tsupport (mt (fun h => tsupport_fderiv_subset ℝ h) hx),
    image_eq_zero_of_notMem_tsupport
      (mt (fun h => tsupport_fderiv_subset ℝ h) (mt (fun h => tsupport_fderiv_subset ℝ h) hx))⟩

private lemma jetZero {s : ℝ} {x : E n} (h : (s,x) ∉ tsupport f) :
    jet f (s,x) = 0 := by
  have hx : x ∉ tsupport (fun y => f (s,y)) :=
    fun hh => h (tsupport_comp_subset_preimage f (f := fun y => (s,y)) (continuous_const.prodMk continuous_id) hh)
  have ht : s ∉ tsupport (fun t => f (t,x)) :=
    fun hh => h (tsupport_comp_subset_preimage f (f := fun t => (t,x)) (continuous_id.prodMk continuous_const) hh)
  obtain ⟨a,b,c⟩ := zeroSpatial hx
  have d : deriv (fun t => f (t,x)) s = 0 := image_eq_zero_of_notMem_tsupport (fun hh => ht (tsupport_deriv_subset hh))
  simp only [jet, a,b,c,d, Prod.mk_zero_zero]

private def term (k : ℝ → ℝ) (f : ℝ × E n → ℝ) (s : ℝ) :=
  productJet (fun t => k (t-s)) (fun x => f (s,x))

variable {k : ℝ → ℝ}
private lemma termEq (hk : ContDiff ℝ ∞ k) (s t : ℝ) (x : E n) :
    term k f s (t,x) = (k (t-s) * f (s,x), deriv k (t-s) * f (s,x),
      k (t-s) • (jet f (s,x)).2.2) := by
  have d := ((hk.differentiable (by simp)) (t-s)).hasDerivAt.comp_sub_const t s
  simp only [term,productJet,d.deriv,jet]; rfl

private lemma ibp (hk : ContDiff ℝ ∞ k) (ck : HasCompactSupport k)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    (∫ s, deriv k (t-s) * g s) = ∫ s, k (t-s) * deriv g s := by
  have aux {a b : ℝ → ℝ} (ha : Continuous a) (ca : HasCompactSupport a)
      (hb : Continuous b) : Integrable ((fun s => a (t-s)) * b) := by
    apply ((ha.comp (continuous_const.sub continuous_id)).mul hb).integrable_of_hasCompactSupport
    apply HasCompactSupport.mul_right
    exact HasCompactSupport.of_support_subset_isCompact
      (ca.isCompact.image (continuous_const.sub continuous_id : Continuous (fun s => t-s)))
      (fun s hs => ⟨t-s, subset_tsupport _ hs, sub_sub_cancel _ _⟩)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun s => k (t-s)) (v := g) (u' := fun s => -deriv k (t-s)) (v' := deriv g)
    (fun s _ => ((hk.differentiable (by simp)) (t-s)).hasDerivAt.comp_const_sub t s)
    (fun s _ => ((hg.differentiable (by simp)) s).hasDerivAt)
    (aux hk.continuous ck (hg.continuous_deriv (by simp)))
    (aux (hk.continuous_deriv (by simp)).neg ck.deriv.neg hg.continuous)
    (aux hk.continuous ck hg.continuous)
  simpa only [neg_mul, integral_neg, neg_neg] using h.symm

private lemma termCont (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f) :
    Continuous (Function.uncurry (term k f)) := by
  have a : Continuous (fun p : ℝ × ℝ × E n => p.2.1 - p.1) :=
    continuous_snd.fst.sub continuous_fst
  have b : Continuous (fun p : ℝ × ℝ × E n => (p.1,p.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd
  have eq : Function.uncurry (term k f) = fun p : ℝ × ℝ × E n =>
      (k (p.2.1-p.1) * f (p.1,p.2.2), deriv k (p.2.1-p.1) * f (p.1,p.2.2),
       k (p.2.1-p.1) • (jet f (p.1,p.2.2)).2.2) := by
    funext p; exact termEq hk _ _ _
  rw [eq]
  exact ((hk.continuous.comp a).mul (hf.continuous.comp b)).prodMk
    ((((hk.continuous_deriv (by simp)).comp a).mul (hf.continuous.comp b)).prodMk
      ((hk.continuous.comp a).smul ((jetCont hf).comp b).snd.snd))

private lemma scalarZero (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (a : ℝ) :
    a • (0 : V) = 0 := smul_zero _

private lemma termZero (hk : ContDiff ℝ ∞ k) {s t : ℝ} {x : E n}
    (h : (s,x) ∉ tsupport f) : term k f s (t,x) = 0 := by
  rw [termEq hk, jetZero h]
  simp [image_eq_zero_of_notMem_tsupport h]

  exact scalarZero ((E n →L[ℝ] ℝ) × (E n →L[ℝ] E n →L[ℝ] ℝ)) _

private lemma exchange {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (a b c : ℝ → ℝ) (d : ℝ → V)
    (h : Continuous (fun s => (a s,b s,d s)))
    (hc : HasCompactSupport (fun s => (a s,b s,d s)))
    (i : Continuous (fun s => (a s,c s,d s)))
    (ic : HasCompactSupport (fun s => (a s,c s,d s)))
    (e : (∫ s, b s) = ∫ s, c s) :
    (∫ s, (a s,b s,d s)) = ∫ s, (a s,c s,d s) := by
  have h := h.integrable_of_hasCompactSupport (μ := volume) hc
  have i := i.integrable_of_hasCompactSupport (μ := volume) ic
  rw [integral_pair h.fst h.snd, integral_pair i.fst i.snd,
    integral_pair h.snd.fst h.snd.snd, integral_pair i.snd.fst i.snd.snd]
  simp only [e]

private lemma convEq (hk : ContDiff ℝ ∞ k) (ck : HasCompactSupport k)
    (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (t : ℝ) (x : E n) :
    (∫ s, term k f s (t,x)) =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun s => jet f (s,x))) t := by
  have hi : Continuous (fun s => term k f s (t,x)) :=
    ((termCont hk hf).comp (continuous_id.prodMk (continuous_const (y := (t,x)))))
  have ci : HasCompactSupport (fun s => term k f s (t,x)) :=
      (HasCompactSupport.of_support_subset_isCompact (cf.isCompact.image continuous_fst)
        (fun s hs => ⟨(s,x),by by_contra h; exact hs (termZero (t := t) hk h),rfl⟩))
  have hj : Continuous (fun s => k (t-s) • jet f (s,x)) :=
    ((hk.continuous.comp (continuous_const.sub continuous_id)).smul
      ((jetCont hf).comp (continuous_id.prodMk continuous_const)))
  have cj : HasCompactSupport (fun s => k (t-s) • jet f (s,x)) :=
      (HasCompactSupport.of_support_subset_isCompact (cf.isCompact.image continuous_fst)
        (fun s hs => ⟨(s,x),by
          by_contra h
          apply hs
          change k (t-s) • jet f (s,x) = 0
          rw [jetZero h, scalarZero (Jet n)],rfl⟩))
  rw [convolution_eq_swap]
  simp_rw [termEq hk] at hi ci ⊢
  exact exchange (fun s => k (t-s) * f (s,x)) (fun s => deriv k (t-s) * f (s,x))
    (fun s => k (t-s) * deriv (fun r => f (r,x)) s)
    (fun s => k (t-s) • (jet f (s,x)).2.2) hi ci hj cj
    (ibp hk ck (hf.comp (contDiff_id.prodMk contDiff_const)) t)

theorem approximate : Spec := by
  intro n U hU f hf cf hu
  let L := Prod.fst '' tsupport f
  let X := Prod.snd '' tsupport f
  have cl : IsCompact L := cf.isCompact.image continuous_fst
  have cx : IsCompact X := cf.isCompact.image continuous_snd
  obtain ⟨r,hr,hs⟩ := cl.exists_cthickening_subset_open hU
    (image_subset_iff.mpr (fun z hz => (hu hz).1))
  let T := cthickening r L
  have ct : IsCompact T := cl.cthickening
  refine ⟨T,X,ct,hs,cx,fun z hz => ⟨mem_cthickening_of_dist_le _ z.1 _ _
    (mem_image_of_mem _ hz) (by simpa using hr.le),mem_image_of_mem _ hz⟩,?_⟩
  intro ε he
  have cj : HasCompactSupport (jet f) :=
    HasCompactSupport.of_support_subset_isCompact cf.isCompact
      (fun z hz => by by_contra h; exact hz (jetZero h))
  obtain ⟨δ,hd,hu⟩ := (Metric.uniformContinuous_iff (f := jet f)).mp
    (cj.uniformContinuous_of_continuous (jetCont hf)) (ε/2) (half_pos he)
  let ρ := min r δ
  have hp : 0 < ρ := lt_min hr hd
  let φ : ContDiffBump (0 : ℝ) := ⟨ρ/2,ρ,half_pos hp,half_lt_self hp⟩
  let k := φ.normed volume
  have hk : ContDiff ℝ ∞ k := φ.contDiff_normed
  have tk (s : ℝ) (hl : s ∈ L) : tsupport (fun t => k (t-s)) ⊆ T := by
    apply closure_minimal _ ct.isClosed
    intro t ht
    have hm : t-s ∈ Function.support (φ.normed volume) := ht
    rw [φ.support_normed_eq, mem_ball, dist_zero_right, ← dist_eq_norm] at hm
    exact mem_cthickening_of_dist_le _ _ _ _ hl (hm.le.trans (min_le_left _ _))
  have zero (s : ℝ) (hl : s ∉ L) : term k f s = 0 := by
    funext z
    exact termZero hk (fun h => hl ⟨(s,z.2),h,rfl⟩)
  have out (s : ℝ) (z : ℝ × E n) (h : z ∉ T ×ˢ X) : term k f s z = 0 := by
    by_cases hl : s ∈ L
    · by_cases hx : z.2 ∈ X
      · have ht : z.1 ∉ tsupport (fun t => k (t-s)) := fun ht => h ⟨tk s hl ht,hx⟩
        have d : deriv (fun t => k (t-s)) z.1 = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hh => ht (tsupport_deriv_subset hh))
        have a : k (z.1-s) = 0 := image_eq_zero_of_notMem_tsupport (f := fun t => k (t-s)) ht
        simp only [term, productJet,d,a,zero_mul,zero_smul,Prod.mk_zero_zero]
      · exact termZero hk (fun hh => hx ⟨(s,z.2),hh,rfl⟩)
    · rw [zero s hl]; rfl
  let S := Submodule.span ℝ {j : ℝ × E n → Jet n |
        ∃ (a : ℝ → ℝ) (g : E n → ℝ), ContDiff ℝ ∞ a ∧ tsupport a ⊆ T ∧
          ContDiff ℝ ∞ g ∧ tsupport g ⊆ X ∧ j = productJet a g}
  have mem (s : ℝ) : term k f s ∈ S := by
    by_cases hl : s ∈ L
    · apply Submodule.subset_span
      refine ⟨fun t => k (t-s),fun x => f (s,x),hk.comp (contDiff_id.sub contDiff_const),
        tk s hl,hf.comp (contDiff_const.prodMk contDiff_id),?_,rfl⟩
      intro x hx
      exact ⟨(s,x),tsupport_comp_subset_preimage f (f := fun y => (s,y))
        (continuous_const.prodMk continuous_id) hx,rfl⟩
    · rw [zero s hl]; exact S.zero_mem
  obtain ⟨J,hJ,herr⟩ := finiteApprox (V := Jet n) S _ (ct.prod cx) (term k f) (termCont hk hf) mem out L cl zero
    (half_pos he)
  refine ⟨J,hJ,?_⟩
  rintro ⟨t,x⟩
  apply lt_of_le_of_lt (dist_triangle _ (∫ s, term k f s (t,x)) _)
  rw [← add_halves ε]
  apply add_lt_add_of_lt_of_le (herr _)
  rw [convEq hk φ.hasCompactSupport_normed hf cf]
  apply φ.dist_normed_convolution_le
    ((jetCont hf).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  intro s h
  apply le_of_lt
  apply hu
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  exact (mem_ball.mp h).trans_le (min_le_right _ _)

private lemma scaleSpace {g : E n → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    fderiv ℝ (fun y => c * g y) = (fun y => c • fderiv ℝ g y) ∧
    fderiv ℝ (fun y => c • fderiv ℝ g y) = (fun y => c • fderiv ℝ (fderiv ℝ g) y) := by
  have e : fderiv ℝ (fun y => c * g y) = (fun y => c • fderiv ℝ g y) :=
    funext fun y => fderiv_fun_const_smul (hg.differentiable (by simp) y) c
  refine ⟨e,?_⟩
  exact funext fun y => fderiv_fun_const_smul
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y) c

/-- The first component of any admissible combination realizes all four components. -/
theorem realize {T : Set ℝ} {X : Set (E n)} {J : ℝ × E n → Jet n}
    (h : J ∈ Submodule.span ℝ {j : ℝ × E n → Jet n |
        ∃ (a : ℝ → ℝ) (g : E n → ℝ), ContDiff ℝ ∞ a ∧ tsupport a ⊆ T ∧
          ContDiff ℝ ∞ g ∧ tsupport g ⊆ X ∧ j = productJet a g}) :
    ContDiff ℝ ∞ (fun z => (J z).1) ∧ jet (fun z => (J z).1) = J := by
  induction h using Submodule.span_induction with
  | mem j hj =>
    obtain ⟨a,g,ha,_,hg,_,rfl⟩ := hj
    refine ⟨(ha.comp contDiff_fst).mul (hg.comp contDiff_snd),?_⟩
    funext z
    simp only [productJet,jet,deriv_mul_const_field,(scaleSpace hg (a z.1)).2,
      (scaleSpace hg (a z.1)).1]
  | zero =>
    refine ⟨contDiff_const,?_⟩
    funext z
    simp [jet]
  | add j l _ _ hj hl =>
    refine ⟨hj.1.add hl.1,?_⟩
    funext z
    have a : ContDiff ℝ ∞ (fun y => (j (z.1,y)).1) := hj.1.comp (contDiff_const.prodMk contDiff_id)
    have b : ContDiff ℝ ∞ (fun y => (l (z.1,y)).1) := hl.1.comp (contDiff_const.prodMk contDiff_id)
    have c : ContDiff ℝ ∞ (fun t => (j (t,z.2)).1) := hj.1.comp (contDiff_id.prodMk contDiff_const)
    have d : ContDiff ℝ ∞ (fun t => (l (t,z.2)).1) := hl.1.comp (contDiff_id.prodMk contDiff_const)
    have e := funext fun y => fderiv_fun_add (a.differentiable (by simp) y) (b.differentiable (by simp) y)
    refine Eq.trans ?_ (congrFun (congrArg₂ (· + ·) hj.2 hl.2) z)
    simp only [jet, Pi.add_apply, Prod.fst_add, e, deriv_fun_add
      (c.differentiable (by simp) z.1) (d.differentiable (by simp) z.1),
      fderiv_fun_add ((a.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z.2)
        ((b.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z.2)]
    rfl
  | smul r j _ hj =>
    refine ⟨contDiff_const.mul hj.1,?_⟩
    funext z
    have a : ContDiff ℝ ∞ (fun y => (j (z.1,y)).1) := hj.1.comp (contDiff_const.prodMk contDiff_id)
    refine Eq.trans ?_ (congrFun (congrArg (fun u => r • u) hj.2) z)
    simp only [jet,Pi.smul_apply,Prod.smul_fst,smul_eq_mul,deriv_const_mul_field,
      (scaleSpace a r).2,(scaleSpace a r).1]
    rfl

end A056.Separated
