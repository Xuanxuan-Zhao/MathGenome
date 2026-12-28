import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Constructions.UnitInterval
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.BoxPrimitive
import MathGenome.Internal.MultivariableAnalysis.D04.C05.MorseCoefficients
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace FourVolumeAnalysis.AN17
open D04 MeasureTheory Set
open scoped ContDiff Topology
namespace Box

private abbrev T := Icc (0 : ℝ) 1
private def intMap : C(T, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, f t
      map_add' := by
        intro f g
        exact integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := by
        intro c f
        exact integral_smul c (fun t => f t) }
    ((volume : Measure T).real univ) (by
      intro f
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall f.norm_coe_le_norm))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem smoothInt (F : X × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, F (x,t)) := by
  refine contDiff_infty.mpr fun r => contDiffOn_univ.mp ?_
  have h := (intMap.contDiff (n := (r : ℕ∞ω))).comp_contDiffOn
    (MorseParameter.contDiffOn_curry r univ isOpen_univ F
      ((contDiff_infty.mp hF r).contDiffOn) univ isOpen_univ (by simp))
  apply h.congr
  intro x _
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc, Function.comp_apply,
    ContinuousMap.mkD_of_continuous (show Continuous (fun t : T => F (x,t)) from
      hF.continuous.comp (by fun_prop))]
  rfl

private theorem smoothPrim (F : ℝ × X → ℝ) (hF : ContDiff ℝ ∞ F) (l : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × X => ∫ t in l..p.1, F (t,p.2)) := by
  have h := smoothInt (fun q : (ℝ × X) × ℝ => F ((q.1.1-l)*q.2+l,q.1.2))
    (hF.comp (by fun_prop))
  convert (contDiff_fst.sub (contDiff_const (c := l))).mul h using 1
  ext p
  simpa [smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun t => F (t,p.2)) (p.1-l) l).symm


structure Good (U : Set X) (f : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  bound : ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ ∀ x, f x ≠ 0 → x ∈ K

lemma Good.compact {U : Set X} {f : X → ℝ} (h : Good U f) : HasCompactSupport f := by
  obtain ⟨K,hK,_,h⟩ := h.bound
  exact HasCompactSupport.of_support_subset_isCompact hK (fun {x} hx => h x hx)

lemma Good.subset {U : Set X} {f : X → ℝ} (h : Good U f) : tsupport f ⊆ U := by
  obtain ⟨K,hK,hU,h⟩ := h.bound
  exact (closure_minimal (show Function.support f ⊆ K from fun {x} hx => h x hx)
    hK.isClosed).trans hU

lemma Good.zero (U : Set X) : Good U (fun _ => 0) :=
  ⟨contDiff_const, ∅, isCompact_empty, empty_subset _, by simp⟩

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma Good.transport {U : Set X} {V : Set Y} {f : X → ℝ} (h : Good U f)
    (e : Y → X) (d : X → Y) (he : ContDiff ℝ ∞ e) (hd : Continuous d)
    (hi : Function.LeftInverse d e) (hm : MapsTo d U V) : Good V (f ∘ e) := by
  obtain ⟨K,hK,hU,hb⟩ := h.bound
  exact ⟨h.smooth.comp he, d '' K, hK.image hd, image_subset_iff.mpr (hU.trans hm),
    fun y hy => ⟨e y, hb _ hy, hi y⟩⟩

lemma Good.tensor {U : Set X} {V : Set Y} {f : X → ℝ} {g : Y → ℝ}
    (h : Good U f) (k : Good V g) :
    Good (U ×ˢ V) (fun p : X × Y => f p.1 * g p.2) := by
  obtain ⟨K,hK,hU,hb⟩ := h.bound
  obtain ⟨L,hL,hV,hc⟩ := k.bound
  exact ⟨(h.smooth.comp contDiff_fst).mul (k.smooth.comp contDiff_snd),
    K ×ˢ L, hK.prod hL, prod_mono hU hV, fun p hp =>
    ⟨hb _ (left_ne_zero_of_mul hp), hc _ (right_ne_zero_of_mul hp)⟩⟩

private lemma full {g : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (h : ∀ t, g t ≠ 0 → t ∈ Icc l r) :
    (∫ t in l..r, g t) = ∫ t, g t := by
  rw [intervalIntegral.integral_of_le hlr, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by_contra fun hn => ht (h t hn)

private lemma primitive {U : Set X} {J : Set ℝ} (hJ : Convex ℝ J)
    {F : ℝ × X → ℝ} (h : Good (J ×ˢ U) F)
    (hz : ∀ x, (∫ t, F (t,x)) = 0) :
    ∃ A : ℝ × X → ℝ, Good (J ×ˢ U) A ∧
      ∀ t x, HasDerivAt (fun u => A (u,x)) (F (t,x)) t := by
  obtain ⟨K,hK,hU,hb⟩ := h.bound
  by_cases ne : K.Nonempty
  · have hc := hK.image continuous_fst
    obtain ⟨l,hl⟩ := hc.exists_isLeast (ne.image _)
    obtain ⟨r,hr⟩ := hc.exists_isGreatest (ne.image _)
    have hj : Prod.fst '' K ⊆ J := image_subset_iff.mpr fun _ hp => (hU hp).1
    have bd (t : ℝ) (x : X) (ht : F (t,x) ≠ 0) : t ∈ Icc l r :=
      ⟨hl.2 ⟨_,hb _ ht,rfl⟩, hr.2 ⟨_,hb _ ht,rfl⟩⟩
    refine ⟨fun p => ∫ t in l..p.1, F (t,p.2), ⟨smoothPrim F h.smooth l,
      Icc l r ×ˢ (Prod.snd '' K), isCompact_Icc.prod (hK.image continuous_snd),
      prod_mono (hJ.ordConnected.out (hj hl.1) (hj hr.1))
        (image_subset_iff.mpr fun _ hp => (hU hp).2), ?_⟩, ?_⟩
    · rintro ⟨u,x⟩ hu
      change (∫ t in l..u, F (t,x)) ≠ 0 at hu
      have ex : ∃ t ∈ uIcc l u, F (t,x) ≠ 0 := by
        by_contra! hn
        apply hu
        rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun t ht => hn t ht)]
        simp
      obtain ⟨t,ht,ht'⟩ := ex
      refine ⟨⟨?_,?_⟩, ⟨(t,x),hb _ ht',rfl⟩⟩
      · by_contra! hn
        change u < l at hn
        apply hu
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hn.le]
        have eq : (∫ s in Ioc u l, F (s,x)) = 0 := by
          rw [← restrict_Ioo_eq_restrict_Ioc]
          apply setIntegral_eq_zero_of_forall_eq_zero
          intro s hs
          exact by_contra fun hne => hs.2.not_ge (bd s x hne).1
        simp [eq]
      · by_contra! hn
        change r < u at hn
        apply hu
        rw [full ((hl.2 hr.1).trans hn.le) (fun s hs =>
          ⟨(bd s x hs).1, (bd s x hs).2.trans hn.le⟩), hz]
    · intro t x
      have c : Continuous (fun s => F (s,x)) := h.smooth.continuous.comp (by fun_prop)
      exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
        c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  · refine ⟨_, Good.zero _, fun t x => ?_⟩
    rw [show F (t,x) = 0 from by_contra fun hn => ne ⟨_,hb _ hn⟩]
    exact hasDerivAt_const _ _


private lemma marginal {U : Set X} {J : Set ℝ} {F : ℝ × X → ℝ}
    (h : Good (J ×ˢ U) F) :
    Good U (fun x => ∫ t, F (t,x)) ∧ ∀ x, Integrable (fun t => F (t,x)) := by
  obtain ⟨K,hK,hU,hb⟩ := h.bound
  have hc := hK.image continuous_fst
  have hs (x : X) : Function.support (fun t => F (t,x)) ⊆ Prod.fst '' K :=
    fun {t} ht => ⟨(t,x), hb _ ht, rfl⟩
  refine ⟨⟨?_,Prod.snd '' K,hK.image continuous_snd,
    image_subset_iff.mpr fun _ hp => (hU hp).2, ?_⟩, fun x =>
      (show Continuous (fun t => F (t,x)) from h.smooth.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hc (hs x))⟩
  · by_cases ne : K.Nonempty
    · obtain ⟨l,hl⟩ := hc.exists_isLeast (ne.image _)
      obtain ⟨r,hr⟩ := hc.exists_isGreatest (ne.image _)
      have eq : (fun x => ∫ t, F (t,x)) = fun x => ∫ t in l..r, F (t,x) :=
        funext fun x => (full (hl.2 hr.1) (fun t ht =>
          ⟨hl.2 (hs x ht), hr.2 (hs x ht)⟩)).symm
      rw [eq]
      exact (smoothPrim F h.smooth l).comp (show ContDiff ℝ ∞ (fun x : X => (r,x)) by fun_prop)
    · have he : ∀ p, F p = 0 := fun p => by_contra fun hn => ne ⟨_,hb p hn⟩
      simp only [he, integral_zero]
      exact contDiff_const
  · intro x hx
    by_contra hn
    have he : ∀ t, F (t,x) = 0 := fun t => by_contra fun ht => hn ⟨_,hb _ ht,rfl⟩
    simp [he] at hx

private lemma subtractBump {U : Set X} {J : Set ℝ} (ho : IsOpen J)
    (hc : Convex ℝ J) (ne : J.Nonempty) {F : ℝ × X → ℝ} (h : Good (J ×ˢ U) F) :
    ∃ (χ : ℝ → ℝ) (A : ℝ × X → ℝ), Good J χ ∧ Good (J ×ˢ U) A ∧
      ∀ t x, HasDerivAt (fun u => A (u,x)) (F (t,x) - χ t * ∫ s, F (s,x)) t := by
  obtain ⟨c,hc'⟩ := ne
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hc')
  let φ : ContDiffBump c := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let χ := φ.normed volume
  have hg : Good J χ := by
    refine ⟨φ.contDiff_normed,tsupport χ,φ.hasCompactSupport_normed,?_,fun _ hx => subset_tsupport χ hx⟩
    unfold χ
    rw [φ.tsupport_normed_eq]
    exact hr'
  obtain ⟨hm,hi⟩ := marginal h
  let G : ℝ × X → ℝ := fun p => χ p.1 * ∫ s, F (s,p.2)
  have hg' : Good (J ×ˢ U) G := hg.tensor hm
  have hs : Good (J ×ˢ U) (F - G) := by
    obtain ⟨K,hK,hU,hb⟩ := h.bound
    obtain ⟨L,hL,hV,hd⟩ := hg'.bound
    refine ⟨h.smooth.sub hg'.smooth, K ∪ L,hK.union hL,union_subset hU hV,fun p hp => ?_⟩
    by_cases e : F p = 0
    · exact Or.inr (hd p fun e' => hp (by simp [e,e']))
    exact Or.inl (hb p e)
  refine ⟨χ, ?_⟩
  have hz (x : X) : (∫ t, (F-G) (t,x)) = 0 := by
    simp only [Pi.sub_apply,G]
    rw [integral_sub (hi x) (φ.integrable_normed.mul_const _), integral_mul_const,
      show (∫ t, χ t) = 1 from φ.integral_normed, one_mul, sub_self]
  obtain ⟨A,hA,hd⟩ := primitive hc hs hz
  exact ⟨A,hg,hA,hd⟩


abbrev P (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def cut (x : P (n+1)) : ℝ × P n := (x 0, fun i => x i.succ)
def join (p : ℝ × P n) : P (n+1) := Fin.cons p.1 p.2
def domain (I : Fin n → Set ℝ) : Set (P n) := {x | ∀ i, x i ∈ I i}

@[simp] lemma join_cut (x : P (n+1)) : join (cut x) = x := Fin.cons_self_tail x
@[simp] lemma cut_join (p : ℝ × P n) : cut (join p) = p := by
  ext i <;> simp [cut,join]

lemma smoothCut : ContDiff ℝ ∞ (@cut n) :=
  (contDiff_apply ℝ (fun _ => ℝ) 0).prodMk
    (contDiff_pi.mpr fun i => contDiff_apply ℝ _ i.succ)

lemma smoothJoin : ContDiff ℝ ∞ (@join n) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa only [join,Fin.cons_zero] using
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × P n → ℝ))
  | succ i =>
    simp only [join,Fin.cons_succ]
    exact (contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd

lemma join_maps (I : Fin (n+1) → Set ℝ) :
    MapsTo join (I 0 ×ˢ domain (I ∘ Fin.succ)) (domain I) := by
  intro p hp i
  cases i using Fin.cases with
  | zero => simpa [join] using hp.1
  | succ i => simpa [join] using hp.2 i

lemma cut_maps (I : Fin (n+1) → Set ℝ) :
    MapsTo cut (domain I) (I 0 ×ˢ domain (I ∘ Fin.succ)) :=
  fun _ hx => ⟨hx 0, fun i => hx i.succ⟩

lemma integral_join (f : P (n+1) → ℝ) : (∫ p, f (join p)) = ∫ x, f x := by
  have eq : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)) = cut := by
    funext x
    change (x 0, fun j : Fin n => x ((0 : Fin (n+1)).succAbove j)) = cut x
    rw [Fin.succAbove_zero]
    rfl
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).integral_comp'
    (fun p => f (join p))
  rw [eq] at h
  simpa using h.symm

def axis (i : Fin n) : P n := Pi.single i 1
lemma cut_first (x : P (n+1)) (s : ℝ) :
    cut (x + s • axis 0) = (x 0 + s, (cut x).2) := by
  ext i <;> simp [cut,axis]

lemma cut_later (x : P (n+1)) (s : ℝ) (i : Fin n) :
    cut (x + s • axis i.succ) = (x 0, (cut x).2 + s • axis i) := by
  ext j <;> simp [cut,axis,Pi.single_apply]


/-- Induct from the singleton in dimension zero. Its only zero-mean function
is zero, so the first successor step gives the ordinary one-variable primitive. -/
theorem solve (I : Fin n → Set ℝ) (ho : ∀ i, IsOpen (I i)) (hc : ∀ i, Convex ℝ (I i))
    (f : P n → ℝ) (hf : Good (domain I) f) (hz : (∫ x, f x) = 0) :
    ∃ V : Fin n → P n → ℝ, (∀ i, Good (domain I) (V i)) ∧
      ∀ x, ∃ d : Fin n → ℝ, (∑ i, d i) = f x ∧
        ∀ i, HasDerivAt (fun s : ℝ => V i (x + s • axis i)) (d i) 0 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun x => ⟨0, ?_, fun i => i.elim0⟩⟩
    rw [Measure.volume_pi_eq_dirac x, integral_dirac] at hz
    simp [hz]
  | succ n ih =>
    by_cases ne : (I 0).Nonempty
    · let F := f ∘ join
      have hF : Good (I 0 ×ˢ domain (I ∘ Fin.succ)) F :=
        hf.transport join cut smoothJoin smoothCut.continuous cut_join (cut_maps I)
      have hm := (marginal hF).1
      have h0 : (∫ x, ∫ t, F (t,x)) = 0 := by
        rw [← integral_prod_symm F (hF.smooth.continuous.integrable_of_hasCompactSupport hF.compact)]
        exact (integral_join f).trans hz
      obtain ⟨W,hW,hd⟩ := ih (I ∘ Fin.succ) (fun i => ho i.succ) (fun i => hc i.succ)
        _ hm h0
      obtain ⟨χ,A,hχ,hA,hD⟩ := subtractBump (ho 0) (hc 0) ne hF
      let V : Fin (n+1) → P (n+1) → ℝ :=
        Fin.cons (A ∘ cut) (fun i x => χ (x 0) * W i (cut x).2)
      refine ⟨V, ?_, fun x => ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero =>
          simp only [V, Fin.cons_zero]
          exact hA.transport cut join smoothCut smoothJoin.continuous join_cut (join_maps I)
        | succ i =>
          simp only [V, Fin.cons_succ]
          exact (hχ.tensor (hW i)).transport cut join smoothCut smoothJoin.continuous
            join_cut (join_maps I)
      · obtain ⟨d,hs,hd'⟩ := hd (cut x).2
        let a := F (x 0,(cut x).2) - χ (x 0) * ∫ t, F (t,(cut x).2)
        refine ⟨Fin.cons a (fun i => χ (x 0) * d i), ?_, ?_⟩
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum,hs,a,sub_add_cancel]
          change f (join (cut x)) = _
          rw [join_cut]
        · intro i
          cases i using Fin.cases with
          | zero =>
            simp only [V,Fin.cons_zero,Function.comp_apply,cut_first]
            simpa only [Function.comp_def,mul_one] using
              (hD (x 0) (cut x).2).comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add (x 0))
                (add_zero _).symm
          | succ i =>
            simp only [V,Fin.cons_succ,cut_later]
            simpa [axis] using (hd' i).const_mul (χ (x 0))
    · refine ⟨fun _ _ => 0, fun i => Good.zero _, fun x => ⟨0, ?_,fun i => hasDerivAt_const _ _⟩⟩
      have he : f x = 0 := by_contra fun hn =>
        ne ⟨_, hf.subset (subset_tsupport f (show x ∈ Function.support f from hn)) 0⟩
      simp [he]


end Box

open Box

theorem boxPrimitive {n : ℕ} (_hn : 1 ≤ n) (I : Fin n → Set ℝ)
    (ho : ∀ i, IsOpen (I i)) (hc : ∀ i, Convex ℝ (I i))
    (a : E n → ℝ) (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (hu : tsupport a ⊆ {x | ∀ i, x i ∈ I i}) (hz : (∫ x, a x) = 0) :
    ∃ V : Fin n → E n → ℝ,
      (∀ i, ContDiff ℝ ∞ (V i)) ∧ (∀ i, HasCompactSupport (V i)) ∧
      (∀ i, tsupport (V i) ⊆ {x | ∀ j, x j ∈ I j}) ∧
      ∀ x, ∑ i, fderiv ℝ (V i) x (standardBasis n i) = a x := by
  let e : E n ≃L[ℝ] P n := PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)
  let U : Set (E n) := {x | ∀ i, x i ∈ I i}
  have ga : Good U a := ⟨ha,tsupport a,hk,hu,fun _ h => subset_tsupport a h⟩
  have gf : Good (domain I) (a ∘ e.symm) :=
    ga.transport e.symm e e.symm.contDiff e.continuous e.apply_symm_apply (fun _ h => h)
  have h0 : (∫ x : P n, a (e.symm x)) = 0 :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm.integral_comp' a).trans hz
  obtain ⟨W,hW,hw⟩ := solve I ho hc _ gf h0
  let V : Fin n → E n → ℝ := fun i => W i ∘ e
  have g (i) : Good U (V i) :=
    (hW i).transport e e.symm e.contDiff e.symm.continuous e.symm_apply_apply (fun _ h => h)
  refine ⟨V,fun i => (g i).smooth,fun i => (g i).compact,fun i => (g i).subset,fun x => ?_⟩
  obtain ⟨d,hs,hd⟩ := hw (e x)
  rw [Function.comp_apply,e.symm_apply_apply] at hs
  rw [← hs]
  apply Finset.sum_congr rfl
  intro i _
  have he : e (standardBasis n i) = axis i := by
    ext j
    rw [standardBasis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact (PiLp.single_apply 2 ℝ i 1 j).trans (Pi.single_apply i (1 : ℝ) j).symm
  have path : HasDerivAt (fun s : ℝ => x + s • standardBasis n i) (standardBasis n i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (standardBasis n i)).const_add x
  have H := (((g i).smooth.differentiable (by simp)) (x + (0 : ℝ) • standardBasis n i)).hasFDerivAt
  have hh := H.comp_hasDerivAt 0 path
  simp only [zero_smul,add_zero] at hh
  apply hh.unique
  simpa only [V,Function.comp_def,map_add,map_smul,he] using hd i

end FourVolumeAnalysis.AN17

