import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SobolevScaleIntegers
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeakSobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactTransform
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_06

noncomputable section
open Set MeasureTheory Filter P102.Specs.U3.TemperedFourier
open scoped ENNReal ContDiff LineDeriv Topology
namespace IndexGeometry.GEO12.Sobolev.Scale
open JointExpansions.AN19 SobolevCore WeakSobolev
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : IndexGeometry.GEO12.PositiveDensity M} {P : Partition E univ}
  {u : Distn E d} {j : Fin P.count} {i : Fin E.rank} {n : ℕ}

private def dir (l : Fin M.dim) (f : X M → K) (y : X M) :=
  fderiv ℝ f y (Pi.single l 1)

private lemma smooth_dir {f : X M → K} (hf : ContDiff ℝ ∞ f) (l : Fin M.dim) :
    ContDiff ℝ ∞ (dir l f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma snocD (w : Word M n) (l : Fin M.dim) {f : X M → K}
    (hf : ContDiff ℝ ∞ f) :
    partialD (M := M) (Fin.snoc w l) f = partialD w (dir l f) := by
  funext y
  unfold partialD dir
  rw [iteratedFDeriv_succ_apply_right, ← iteratedFDeriv_clm_apply_const_apply
    (hf.fderiv_right (m := ∞) (by simp)) (by simp)]
  simp
  congr 1
  funext j
  simp [Fin.init]

private lemma smooth_word (w : Word M n) {f : X M → K} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialD w f) := by
  induction n generalizing f with
  | zero => rwa [show partialD w f = f by funext y; simp [partialD]]
  | succ n ih =>
    rw [← Fin.snoc_init_self w, snocD _ _ hf]
    exact ih _ (smooth_dir hf _)

private def lifted (P : Partition E univ) (d : IndexGeometry.GEO12.PositiveDensity M)
    (j : Fin P.count) (i : Fin E.rank) (f : X M → K) :=
  liftTest E d (P.center j) i (P.cut j) f

private lemma lift_smooth (hM : Closed M) {f : X M → K} (hf : ContDiff ℝ ∞ f) :
    Test E univ (lifted P d j i f) := by
  let T : ℂ →L[ℝ] K := RCLike.ofRealCLM.comp Complex.reCLM
  let χ := readPart T (localCut hM P j)
  obtain ⟨h1,h2,h3⟩ := readPart_test hM (P.center j) T (localCut hM P j)
  have he : lifted P d j i f = liftTest E d (P.center j) i (fun _ => 1) (χ * f) := by
    funext x
    by_cases hx : x ∈ Sobolev.patch E (P.center j)
    · have hc : χ (chart (P.center j) x) = (P.cut j x : K) := by
        change ((localCut hM P j (WithLp.toLp 2 (chart (P.center j) x))).re : K) = _
        rw [localCut_apply hM P j x hx,Complex.ofReal_re]
      simp only [lifted,liftTest,ite_eq_left hx,Pi.mul_apply,hc]
      simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
    · simp [lifted,liftTest,hx]
  rw [he]
  exact lift_is_test E hM d _ _ _ ⟨h1.mul hf,h2.mul_right,
    tsupport_mul_subset_left.trans (h3.trans ((image_mono
      (localCut hM P j).tsupport_subset).trans (coord_subset hM _)))⟩

/-- The tempered derivative acts by transposition on any pair of smooth functions
whose complex combination agrees with the Schwartz test near the nonzero cutoff.
The neighborhood condition lets us differentiate this agreement at every step. -/
private def Link (u : Distn E d) (P : Partition E univ) (j : Fin P.count) (i : Fin E.rank)
    (w : Word M n) (T : Tempered M.dim) : Prop :=
  ∀ (ψ : SchwartzTests M.dim) (f g : X M → K), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    (∀ x : M, P.cut j x ≠ 0 → ∀ᶠ y in 𝓝 (chart (P.center j) x),
      ψ (WithLp.toLp 2 y) = scalarHom K (f y) + Complex.I * scalarHom K (g y)) →
    T ψ = (-1 : ℂ)^n * (scalarHom K (u.act (lifted P d j i (partialD w f))) +
      Complex.I * scalarHom K (u.act (lifted P d j i (partialD w g))))

private lemma Link.next {w : Word M n} {T : Tempered M.dim}
    (h : Link u P j i w T) (l : Fin M.dim) :
    Link u P j i (Fin.snoc w l) (step (some l) T) := by
  intro ψ f g hf hg he
  let v := P102.U3.coordinateVector l
  change T (-(∂_{v} ψ)) = _
  rw [map_neg, snocD _ _ hf, snocD _ _ hg, h _ _ _ (smooth_dir hf l) (smooth_dir hg l),
    pow_succ]
  · ring
  intro x hx
  filter_upwards [eventually_eventually_nhds.mpr (he x hx)] with y hy
  let L := (piEquiv M).symm.toContinuousLinearMap
  let C := complexifyCLM K
  have e : (⇑ψ ∘ L) =ᶠ[𝓝 y] ((C ∘ f) + Complex.I • (C ∘ g)) := hy
  have e1 := (ψ.differentiableAt (x := L y)).hasFDerivAt.comp y L.hasFDerivAt
  have e2 := (C.hasFDerivAt.comp y ((hf.differentiable (by simp)) y).hasFDerivAt).add
    ((C.hasFDerivAt.comp y ((hg.differentiable (by simp)) y).hasFDerivAt).const_smul Complex.I)
  have eq := (e1.congr_of_eventuallyEq e.symm).unique e2
  have hv : L (Pi.single l (1 : ℝ)) = v := by
    simp [L,v,P102.U3.coordinateVector,EuclideanSpace.basisFun_apply,piEquiv]
  rw [SchwartzMap.lineDerivOp_apply, (ψ.differentiableAt).lineDeriv_eq_fderiv]
  have ev := DFunLike.congr_fun eq (Pi.single l (1 : ℝ))
  rw [ContinuousLinearMap.comp_apply,hv] at ev
  exact ev

private lemma startLink (hM : Closed M) (u : Distn E d) (P : Partition E univ)
    (j : Fin P.count) (i : Fin E.rank) :
    ∃ T : Tempered M.dim, Link u P j i (n := 0) Fin.elim0 T ∧
      Induces (fourierDual T) (localizedFourier (chartDistribution hM u (P.center j) i)
        (localCut hM P j)) := by
  obtain ⟨_,_,T,ht,hF,_⟩ := CompactTransform.localized
    (chartDistribution hM u (P.center j) i) (localCut hM P j)
  refine ⟨T,?_,hF⟩
  intro ψ f g hf hg he
  let φ := P102.U4.coefficientTestProduct ⟨ψ, ψ.smooth'.contDiffOn⟩ (localCut hM P j)
  rw [ht,chartDistribution_apply,pow_zero,one_mul]
  have h0 (f : X M → K) : partialD (M := M) (n := 0) Fin.elim0 f = f := by
    funext y; simp [partialD]
  rw [h0,h0]
  refine compare_actions hM u
    (part_test hM _ i (RCLike.ofRealCLM.comp Complex.reCLM) φ)
    (part_test hM _ i (RCLike.ofRealCLM.comp Complex.imCLM) φ)
    (lift_smooth hM hf) (lift_smooth hM hg) ?_
  intro x v
  by_cases hx : x ∈ Sobolev.patch E (P.center j)
  · have ep : φ (WithLp.toLp 2 (chart (P.center j) x)) =
        (scalarHom K (f (chart (P.center j) x)) + Complex.I *
        scalarHom K (g (chart (P.center j) x))) * P.cut j x := by
      change ψ _ * localCut hM P j _ = _
      rw [localCut_apply hM P j x hx]
      by_cases hz : P.cut j x = 0
      · simp [hz]
      rw [(he x hz).self_of_nhds]
    simp only [lifted,liftTest,ite_eq_left hx,LinearMap.smul_apply,smul_eq_mul,map_mul,scalar_real,
      Complex.ofReal_div,Complex.ofReal_one]
    have re := Complex.re_add_im (φ (WithLp.toLp 2 (chart (P.center j) x)))
    replace re := re.trans ep
    linear_combination (1 / (rho d (P.center j) x : ℂ)) *
      scalarHom K (((LinearMap.proj i).comp (E.coord (P.center j) x).toLinearMap) v) * re
  · simp [lifted,liftTest,hx]

private lemma interior_eq (hM : Closed M) : M.model.interior M = univ := by
  have hi := M.model.interior_union_boundary_eq_univ (M := M.carrier)
  rwa [hM.2, union_empty] at hi

private lemma open_domain (hM : Closed M) (a : M) : IsOpen (domain E a univ) := by
  have he : domain E a univ = (piEquiv M).symm ⁻¹' (coordOpen E hM a : Set (Eucl M)) := by
    ext y
    exact ⟨fun hy => domain_to_coord hM a ⟨y,hy,rfl⟩,fun hy =>
      coord_subset hM a ⟨_,hy,(piEquiv M).apply_symm_apply y⟩⟩
  rw [he]
  exact (coordOpen E hM a).isOpen.preimage (piEquiv M).symm.continuous

/-- Project a whole-space representative back to the scalar field and restrict
to the open chart. Compactly supported chart tests push forward to Schwartz tests. -/
private lemma cost_le (hM : Closed M) {w : Word M n} {F : Hilbert M.dim}
    (h : Link u P j i w (regularLp_value F)) :
    weakCost d P 2 u.act j i w ≤ ENNReal.ofReal ‖scalarProjection K‖ * ENNReal.ofReal ‖F‖ := by
  let D := domain E (P.center j) univ
  let G := (⇑F) ∘ WithLp.toLp 2
  let R := scalarProjection K
  have hg : MemLp G 2 volume := (Lp.memLp F).comp_measurePreserving
    (PiLp.volume_preserving_toLp _)
  have hr := R.comp_memLp' hg
  unfold weakCost
  rw [interior_eq hM,inter_univ]
  refine iInf_le_of_le (R ∘ G) (iInf_le_of_le ⟨hr.restrict D,?_⟩ ?_)
  swap
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [ofReal_norm F,Lp.enorm_def,← eLpNorm_comp_measurePreserving
      (Lp.memLp F).aestronglyMeasurable (PiLp.volume_preserving_toLp _)]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hr.aestronglyMeasurable
      (Eventually.of_forall fun x => R.le_opNorm (G x)) _
  intro f hf
  let φ := pushTest hM (P.center j) f hf
  let ψ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hz : u.act (lifted P d j i (partialD w (fun _ => 0))) = 0 := by
    have ht := lift_smooth (d := d) (P := P) (j := j) (i := i) hM
      (smooth_word w (contDiff_const (c := (0 : K))))
    have ez : lifted P d j i (partialD w (fun _ => (0 : K))) = 0 := by
      funext x
      simp [lifted,liftTest,partialD]
    rw [ez] at ht ⊢
    simpa using u.linear 0 0 ht
  have ht := h ψ f (fun _ => 0) hf.1 contDiff_const (fun x _ =>
    Eventually.of_forall fun y => by simp only [map_zero,mul_zero,add_zero]; rfl)
  rw [hz,map_zero,mul_zero,add_zero,← show scalarHom K (-1) = -1 by simp,← map_pow,← map_mul] at ht
  have hp := congrArg R ht
  change R (Lp.toTemperedDistribution F ψ) = projectScalar K (scalarHom K _) at hp
  rw [Lp.toTemperedDistribution_apply,← (PiLp.volume_preserving_toLp (Fin M.dim)).integral_comp
    (piEquiv M).symm.toHomeomorph.measurableEmbedding] at hp
  have hi : Integrable (fun x => ψ (WithLp.toLp 2 x) • G x) := by
    exact ((ψ.memLp 2 volume).comp_measurePreserving (PiLp.volume_preserving_toLp _)).integrable_mul hg
  erw [← R.integral_comp_comm hi] at hp
  refine Eq.trans ?_ (hp.trans (RCLike.re_add_im _))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => mul_eq_zero_of_right _
    (image_eq_zero_of_notMem_tsupport (mt (@hf.2.2 x) hx)))]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (mul_comm _ _).trans (project_mul (f x) (G x)).symm

private lemma cutoff (hM : Closed M) (P : Partition E univ) (j : Fin P.count) :
    ∃ b : X M → ℝ, TestOn (domain E (P.center j) univ) b ∧
      (∀ y, b y ∈ Icc (0 : ℝ) 1) ∧ ∀ x : M, P.cut j x ≠ 0 →
        ∀ᶠ y in 𝓝 (chart (P.center j) x), b y = 1 := by
  have := hM.1
  have hc := (isClosed_tsupport (P.cut j)).isCompact.image_of_continuousOn
    ((continuousOn_extChartAt (P.center j)).mono
      (fun x hx => (P.subordinate j hx).1))
  obtain ⟨L,hL,h1,h2⟩ := exists_compact_between hc (open_domain (E := E) hM (P.center j))
    (image_mono (fun x hx => ⟨P.subordinate j hx,mem_univ _⟩))
  obtain ⟨S,hS,h3,h4⟩ := exists_compact_between hL (open_domain hM _) h2
  obtain ⟨b,hb,hr,hz,ho⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    isOpen_interior.isClosed_compl hL.isClosed (disjoint_compl_left.mono_right h3)
  have hs : tsupport b ⊆ S := closure_minimal (fun y hy =>
    interior_subset (by by_contra hh; exact hy ((hz y).mp hh))) hS.isClosed
  exact ⟨b,⟨hb,hS.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans h4⟩,
    fun y => hr ⟨y,rfl⟩,fun x hx =>
      (isOpen_interior.eventually_mem (h1 ⟨x,subset_tsupport _ hx,rfl⟩)).mono
        fun y hy => (ho y).mp (interior_subset hy)⟩

private lemma cutoff_part {D : Set (X M)} {b : X M → ℝ} (hb : TestOn D b)
    (ψ : SchwartzTests M.dim) (L : ℂ →L[ℝ] ℝ) :
    TestOn D (fun x => ((b x * L (ψ (WithLp.toLp 2 x)) : ℝ) : K)) := by
  have hs : tsupport (fun x => ((b x * L (ψ (WithLp.toLp 2 x)) : ℝ) : K)) ⊆ tsupport b :=
    closure_mono fun x hx h => hx (by simp [h])
  exact ⟨(RCLike.ofRealCLM : ℝ →L[ℝ] K).contDiff.comp (hb.1.mul (L.contDiff.comp
    (ψ.smooth'.comp (piEquiv M).symm.contDiff))),
    hb.2.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hb.2.2⟩

/-- Multiply an arbitrary weak representative by a second cutoff equal to one
near the localization, and extend by zero. This keeps its L² norm from increasing. -/
private lemma extend_word (hM : Closed M) {w : Word M n} {T : Tempered M.dim}
    (h : Link u P j i w T) (g : X M → K)
    (hg : MemLp g 2 (volume.restrict (domain E (P.center j) univ)))
    (he : ∀ f : X M → K, TestOn (domain E (P.center j) univ) f →
      (∫ y in domain E (P.center j) univ, g y * f y) =
        (-1 : K)^n * u.act (lifted P d j i (partialD w f))) :
    ∃ F : Hilbert M.dim, T = regularLp_value F ∧
      ENNReal.ofReal ‖F‖ ≤ eLpNorm g 2 (volume.restrict (domain E (P.center j) univ)) := by
  obtain ⟨b,hb,hr,ho⟩ := cutoff hM P j
  let D := domain E (P.center j) univ
  let G := D.indicator g
  have hm := (open_domain (E := E) hM (P.center j)).measurableSet
  have hG : MemLp G 2 volume := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr hg
  let a := fun x => scalarHom K (G x) * (b x : ℂ)
  have ha : ∀ x, ‖a x‖ ≤ ‖G x‖ := by
    intro x
    rw [show a x = scalarHom K (G x) * (b x : ℂ) from rfl, norm_mul,norm_scalarHom,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (hr x).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hr x).2
  have ma : MemLp a 2 volume := hG.of_le
    (((complexifyCLM K).comp_memLp' hG).aestronglyMeasurable.mul
      (Complex.ofRealCLM.continuous.comp hb.1.continuous).aestronglyMeasurable)
    (Eventually.of_forall ha)
  have mF := ma.comp_measurePreserving (PiLp.volume_preserving_ofLp _)
  let F := mF.toLp _
  refine ⟨F,?_,?_⟩
  · ext ψ
    let p := fun (L : ℂ →L[ℝ] ℝ) x => ((b x * L (ψ (WithLp.toLp 2 x)) : ℝ) : K)
    have hp (L) : TestOn D (p L) := cutoff_part hb ψ L
    have hpoint (x : X M) : scalarHom K (p Complex.reCLM x) +
        Complex.I * scalarHom K (p Complex.imCLM x) = (b x : ℂ) * ψ (WithLp.toLp 2 x) := by
      simp only [p,scalar_real,Complex.ofReal_mul,Complex.reCLM_apply,Complex.imCLM_apply]
      linear_combination (b x : ℂ) * Complex.re_add_im (ψ (WithLp.toLp 2 x))
    rw [h ψ _ _ (hp Complex.reCLM).1 (hp Complex.imCLM).1 (by
      intro x hx
      filter_upwards [ho x hx] with y hy
      rw [hpoint,hy,Complex.ofReal_one,one_mul])]
    have hi (L) : Integrable (fun y => G y * p L y) :=
      hG.integrable_mul ((hp L).1.continuous.memLp_of_hasCompactSupport (p := 2) (hp L).2.1)
    have eq (L) : (-1 : ℂ)^n * scalarHom K (u.act (lifted P d j i (partialD w (p L)))) =
        ∫ y, scalarHom K (G y * p L y) := by
      have e := congrArg (scalarHom K) (he _ (hp L))
      rw [map_mul,map_pow,map_neg,map_one,← integral_indicator hm] at e
      simp only [Set.indicator_mul_left] at e
      exact e.symm.trans ((complexifyCLM K).integral_comp_comm (hi L)).symm
    have hint (L) : Integrable (fun y => scalarHom K (G y * p L y)) :=
      (complexifyCLM K).integrable_comp (hi L)
    rw [mul_add,mul_left_comm _ Complex.I,eq,eq,← integral_const_mul,
      ← integral_add (hint Complex.reCLM) ((hint Complex.imCLM).const_mul Complex.I)]
    change _ = Lp.toTemperedDistribution F ψ
    rw [Lp.toTemperedDistribution_apply]
    trans ∫ y, ψ y * a (WithLp.ofLp y)
    · rw [← (PiLp.volume_preserving_toLp (Fin M.dim)).integral_comp
        (piEquiv M).symm.toHomeomorph.measurableEmbedding]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      simp only [map_mul,a]
      linear_combination scalarHom K (G y) * hpoint y
    · apply integral_congr_ae
      filter_upwards [mF.coeFn_toLp] with x hx
      exact congrArg (ψ x * ·) hx.symm
  · rw [ofReal_norm,Lp.enorm_def,eLpNorm_congr_ae mF.coeFn_toLp,
      eLpNorm_comp_measurePreserving ma.aestronglyMeasurable (PiLp.volume_preserving_ofLp _),
      ← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
    exact eLpNorm_mono ma.aestronglyMeasurable ha

/-- Uniqueness in the whole-space L² embedding gives a bound by the infimum,
without requiring a minimizing representative on the chart. -/
private lemma word_of_cost (hM : Closed M) {w : Word M n} {T : Tempered M.dim}
    (h : Link u P j i w T) (hc : weakCost d P 2 u.act j i w < ⊤) :
    ∃ F : Hilbert M.dim, T = regularLp_value F ∧
      ENNReal.ofReal ‖F‖ ≤ weakCost d P 2 u.act j i w := by
  unfold weakCost at hc ⊢
  rw [interior_eq hM,inter_univ] at hc ⊢
  obtain ⟨g,hg⟩ := iInf_lt_iff.mp hc
  obtain ⟨⟨hm,he⟩,_⟩ := iInf_lt_iff.mp hg
  obtain ⟨F,hF,_⟩ := extend_word hM h g hm he
  refine ⟨F,hF,le_iInf fun g => le_iInf fun hg => ?_⟩
  obtain ⟨G,hG,hb⟩ := extend_word hM h g hg.1 hg.2
  have hin : Function.Injective (Lp.toTemperedDistributionCLM ℂ
      (volume : Measure (Eucl M)) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  rwa [show F = G from hin (hF.symm.trans hG)]

private lemma weak_nonneg {m k : ℕ} {T : Tempered m} {r : ℝ}
    (h : weakSum k T r) : 0 ≤ r := by
  induction k generalizing T r with
  | zero =>
    rw [weakSum] at h
    obtain ⟨F,_,rfl⟩ := h
    exact norm_nonneg _
  | succ k ih =>
    rw [weakSum] at h
    obtain ⟨a,ha,rfl⟩ := h
    exact Finset.sum_nonneg fun l _ => ih (ha l)

private lemma weak_step {m k : ℕ} {T : Tempered m} {r : ℝ}
    (h : weakSum (k+1) T r) (l : Option (Fin m)) :
    ∃ t, weakSum k (step l T) t ∧ t ≤ r := by
  rw [weakSum] at h
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a l,ha l,Finset.single_le_sum (f := a) (fun x _ => weak_nonneg (ha x))
    (Finset.mem_univ l)⟩

private lemma follow_word {T : Tempered M.dim} {r : ℝ}
    (h : Link u P j i (n := 0) Fin.elim0 T) (k : ℕ)
    (hs : weakSum (k+n) T r) (w : Word M n) :
    ∃ S t, Link u P j i w S ∧ weakSum k S t ∧ t ≤ r := by
  induction n generalizing k with
  | zero =>
    rw [show w = Fin.elim0 from Subsingleton.elim _ _]
    exact ⟨T,r,h,hs,le_rfl⟩
  | succ n ih =>
    rw [show k + (n+1) = k+1+n by omega] at hs
    obtain ⟨S,t,hl,ht,hb⟩ := ih (k+1) hs (Fin.init w)
    obtain ⟨z,hz,hle⟩ := weak_step ht (some (w (Fin.last n)))
    exact ⟨_,z,by simpa only [Fin.snoc_init_self] using hl.next (w (Fin.last n)),hz,hle.trans hb⟩

/-- Each level of the AN19 recursion has one identity and M.dim derivatives.
Bound every leaf by the full weak norm, allowing for repeated words. -/
private lemma weak_of_W (hM : Closed M) {k : ℕ} (hu : u ∈ W P k 2)
    {T : Tempered M.dim} {w : Word M n} (h : Link u P j i w T)
    (l : ℕ) (hl : n + l ≤ k) :
    ∃ r, weakSum l T r ∧ ENNReal.ofReal r ≤
      ENNReal.ofReal ((M.dim + 1 : ℝ)^l) * wNorm d P k 2 u.act := by
  induction l generalizing n T with
  | zero =>
    have hc : weakCost d P 2 u.act j i w ≤ wNorm d P k 2 u.act := by
      unfold wNorm
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le)
        (Finset.mem_range.mpr (show n < k+1 by omega)))
      exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ w)
    obtain ⟨F,hF,hb⟩ := word_of_cost hM h (hc.trans_lt hu.2.2)
    rw [pow_zero,ENNReal.ofReal_one,one_mul]
    exact ⟨‖F‖,by rw [weakSum]; exact ⟨F,hF,rfl⟩,hb.trans hc⟩
  | succ l ih =>
    have aux (x : Option (Fin M.dim)) : ∃ r, weakSum l (step x T) r ∧ ENNReal.ofReal r ≤
        ENNReal.ofReal ((M.dim + 1 : ℝ)^l) * wNorm d P k 2 u.act := by
      cases x with
      | none => exact ih h (by omega)
      | some x => exact ih (h.next x) (by omega)
    choose a ha hb using aux
    refine ⟨∑ x, a x,by rw [weakSum]; exact ⟨a,ha,rfl⟩,?_⟩
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => weak_nonneg (ha x))]
    refine (Finset.sum_le_sum (fun x _ => hb x)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,pow_succ',ENNReal.ofReal_mul (by positivity)]
    simp [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,mul_assoc]

private lemma cost_of_weak (hM : Closed M) {T : Tempered M.dim} {r : ℝ} {k : ℕ}
    (h : Link u P j i (n := 0) Fin.elim0 T) (hs : weakSum k T r)
    (w : Word M n) (hn : n ≤ k) :
    weakCost d P 2 u.act j i w ≤ ENNReal.ofReal ‖scalarProjection K‖ * ENNReal.ofReal r := by
  obtain ⟨S,t,hl,ht,hb⟩ := follow_word h (k-n) (by rwa [Nat.sub_add_cancel hn]) w
  suffices ∀ l : ℕ, ∀ t, weakSum l S t →
      weakCost d P 2 u.act j i w ≤ ENNReal.ofReal ‖scalarProjection K‖ * ENNReal.ofReal t from
    (this _ _ ht).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hb) _)
  intro l
  induction l with
  | zero =>
    intro t ht
    rw [weakSum] at ht
    obtain ⟨F,rfl,rfl⟩ := ht
    exact cost_le hM hl
  | succ l ih =>
    intro t ht
    obtain ⟨z,hz,he⟩ := weak_step ht none
    exact (ih z hz).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal he) _)

/-- The AN19 norm includes a Fourier normalization factor, whereas the GEO12
norm uses the unnormalized angular-frequency integral. -/
private lemma component_norm (hM : Closed M) {k : ℕ} {T : Tempered M.dim}
    (hF : Induces (fourierDual T) (localizedFourier (chartDistribution hM u (P.center j) i)
        (localCut hM P j))) (ht : memSobolev k T) :
    MemLp (weighted P k u j i) 2 volume ∧
      sobolevNorm (s := k) ⟨T,ht⟩ = factor M.dim *
        (eLpNorm (weighted P k u j i) 2 volume).toReal := by
  obtain ⟨hm,he⟩ := Change.norm_of_induces (s := k) ⟨T,ht⟩ hF
  have eq : sobolevWeight k (localizedFourier (chartDistribution hM u (P.center j) i)
      (localCut hM P j)) = weighted P k u j i ∘ WithLp.ofLp :=
    weighted_match (comparisonData hM P) u _ (matched hM u P) j i k
  rw [eq] at hm
  have hw : MemLp (weighted P k u j i) 2 volume :=
    hm.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin M.dim))
  refine ⟨hw,he.trans ?_⟩
  unfold sobolevFourierNorm lpNorm euclideanVolume
  rw [eq,eLpNorm_comp_measurePreserving hw.aestronglyMeasurable (PiLp.volume_preserving_ofLp _)]
  rfl

private lemma local_bounds (hM : Closed M) (P : Partition E univ)
    (d : IndexGeometry.GEO12.PositiveDensity M) (k : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    (∀ u : Distn E d, u ∈ H P k → ∀ j i n, n ≤ k → ∀ w : Word M n,
      weakCost d P 2 u.act j i w ≤ ENNReal.ofReal A * hNorm P k u) ∧
    (∀ u : Distn E d, u ∈ W P k 2 → ∀ j i,
      MemLp (weighted P k u j i) 2 volume ∧
      eLpNorm (weighted P k u j i) 2 volume ≤ ENNReal.ofReal B * wNorm d P k 2 u.act) := by
  obtain ⟨a,b,ha,hb,H⟩ := WeakSobolev.equivalence M.dim k
  have hf : 0 < factor M.dim := by unfold factor; positivity
  refine ⟨‖scalarProjection K‖ * (b * factor M.dim),
    (a / factor M.dim) * (M.dim + 1 : ℝ)^k,by positivity,by positivity,?_,?_⟩
  · intro u hu j i n hn w
    obtain ⟨T,hl,hF⟩ := startLink hM u P j i
    have ht : memSobolev k T := by
      refine ⟨_,?_,hF⟩
      erw [weighted_match (comparisonData hM P) u _ (matched hM u P) j i k]
      exact (hu.2.2.2 j i).comp_measurePreserving (PiLp.volume_preserving_ofLp _)
    obtain ⟨r,hr⟩ := (H T).1.mp ht
    have hb' := (H T).2 ht r hr |>.2
    rw [(component_norm hM hF ht).2,← mul_assoc] at hb'
    have he := ENNReal.ofReal_le_ofReal hb'
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (hu.2.2.2 j i).eLpNorm_ne_top] at he
    rw [ENNReal.ofReal_mul (norm_nonneg _),mul_assoc]
    exact (cost_of_weak hM hl hr w hn).trans
      (mul_le_mul_right (he.trans (mul_le_mul_right (hNorm_component u j i) _)) _)
  · intro u hu j i
    obtain ⟨T,hl,hF⟩ := startLink hM u P j i
    obtain ⟨r,hr,hr'⟩ := weak_of_W hM hu hl k (by simp)
    have ht := (H T).1.mpr ⟨r,hr⟩
    obtain ⟨hm,he⟩ := component_norm hM hF ht
    refine ⟨hm,?_⟩
    have ha' := (H T).2 ht r hr |>.1
    rw [he,mul_comm] at ha'
    have hle := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hf).mpr ha')
    rw [ENNReal.ofReal_toReal hm.eLpNorm_ne_top,mul_div_right_comm,
      ENNReal.ofReal_mul (by positivity)] at hle
    rw [ENNReal.ofReal_mul (by positivity),mul_assoc]
    exact hle.trans (mul_le_mul_right hr' _)

private lemma sum_squares {ι : Type} [Fintype ι] (f : ι → ℝ≥0∞) :
    ∑ i, f i ^ 2 ≤ (∑ i, f i)^2 := by
  simp only [sq,Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_right
    (Finset.single_le_sum (f := f) (fun _ _ => bot_le) hi) _

private lemma h_le_sum (P : Partition E univ) (s : ℝ) (u : Distn E d) :
    hNorm P s u ≤ ∑ j, ∑ i, eLpNorm (weighted P s u j i) 2 volume := by
  let f := fun j i => eLpNorm (weighted P s u j i) 2 volume
  have hs := (Finset.sum_le_sum (s := Finset.univ) fun j _ => sum_squares (f j)).trans
    (sum_squares (fun j => ∑ i, f j i))
  have he := ENNReal.rpow_le_rpow hs (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_natCast_mul, Nat.cast_ofNat, show (2 : ℝ) * (1/2) = 1 by norm_num,
    ENNReal.rpow_one] at he
  exact he

theorem provedIntegers : Specs.IndexGeometry.GEO12.SobolevScaleIntegers.integers := by
  intro M hM K _ E d P k
  have := hM.1
  obtain ⟨A,B,_,_,ha,hb⟩ := local_bounds hM P d k
  let C := ∑ _j : Fin P.count, ∑ _i : Fin E.rank, ∑ n ∈ Finset.range (k+1),
    ∑ _w : Word M n, ENNReal.ofReal A
  let D := ∑ _j : Fin P.count, ∑ _i : Fin E.rank, ENNReal.ofReal B
  have hc : C ≠ ⊤ := by
    unfold C
    repeat' first | exact ENNReal.ofReal_ne_top | refine ENNReal.sum_ne_top.mpr fun _ _ => ?_
  have hd : D ≠ ⊤ := by
    unfold D
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  have fw (u : Distn E d) (hu : u ∈ H P k) :
      wNorm d P k 2 u.act ≤ C * hNorm P k u := by
    simp only [wNorm,C,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun w _ =>
        ha u hu j i n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) w
  have bw (u : Distn E d) (hu : u ∈ W P k 2) :
      hNorm P k u ≤ D * wNorm d P k 2 u.act := by
    refine (h_le_sum P k u).trans ?_
    simp only [D,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => (hb u hu j i).2
  have sub (u : Distn E d) (hu : u ∈ H P k) : u ∈ W P k 2 :=
    ⟨isOpen_univ,by norm_num,(fw u hu).trans_lt
      (ENNReal.mul_lt_top hc.lt_top (hNorm_finite (P := P) (s := k) ⟨u,hu⟩).lt_top)⟩
  refine ⟨Set.ext fun u => ⟨sub u,fun hu =>
    ⟨isOpen_univ,isCompact_univ,(interior_eq hM).ge,fun j i => (hb u hu j i).1⟩⟩,
    C.toReal + D.toReal + 1,by positivity,?_⟩
  intro u hu
  have hC : C ≤ ENNReal.ofReal (C.toReal + D.toReal + 1) := by
    exact (ENNReal.ofReal_toReal hc).symm.le.trans
      (ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := D)]))
  have hD : D ≤ ENNReal.ofReal (C.toReal + D.toReal + 1) := by
    exact (ENNReal.ofReal_toReal hd).symm.le.trans
      (ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := C)]))
  exact ⟨(bw u (sub u hu)).trans (mul_le_mul_left hD _),
    (fw u hu).trans (mul_le_mul_left hC _)⟩

end IndexGeometry.GEO12.Sobolev.Scale

