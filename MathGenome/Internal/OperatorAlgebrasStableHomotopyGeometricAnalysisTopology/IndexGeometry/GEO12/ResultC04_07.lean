import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC04_07
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DiskLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DiskUniformization
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff Real RealInnerProductSpace ComplexConjugate
namespace IndexGeometry.GEO12.Plateau
open DiskDirichlet DiskUniformization DiskMinimization
variable {m : ℕ}


private lemma period_of_lift (h : Circle → Circle) (hi : Function.Injective h)
    (θ : ℝ → ℝ) (hc : Continuous θ) (hm : StrictMono θ)
    (he : ∀ t, Circle.exp (θ t) = h (Circle.exp t)) (x : ℝ) :
    θ (x+2*π) = θ x + 2*π := by
  have hp := Real.two_pi_pos
  have lt := hm (show x < x+2*π by linarith)
  have e : Circle.exp (θ (x+2*π)) = Circle.exp (θ x) := by rw [he,he,Circle.periodic_exp]
  apply le_antisymm
  · by_contra! hh
    obtain ⟨t,ht,et⟩ := intermediate_value_Icc (show x ≤ x+2*π by linarith) hc.continuousOn
      (show θ x + 2*π ∈ Icc (θ x) (θ (x+2*π)) from ⟨by linarith,hh.le⟩)
    have eq : Circle.exp t = Circle.exp x := hi (by rw [← he,← he,et,Circle.periodic_exp])
    have tx := Circle.exp_injOn_Ico (a := x) (b := x+2*π) (by linarith)
      ⟨ht.1,hm.lt_iff_lt.mp (by linarith)⟩ ⟨le_rfl,by linarith⟩ eq
    subst t
    linarith
  · by_contra! hh
    exact lt.ne (Circle.exp_injOn_Ico (a := θ x) (b := θ x+2*π) (by linarith)
      ⟨le_rfl,by linarith⟩ ⟨lt.le,hh⟩ e.symm)

abbrev E : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

/-- Lift both circle maps so injectivity holds on the real line. Reflect the source if the lift decreases. -/
private lemma choose_orientation (h k : Circle → Circle) (ch : Continuous h)
    (ck : Continuous k) (hk : Function.LeftInverse k h) :
    ∃ (B : ℂ ≃ₗᵢ[ℝ] Plane) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
      (∀ x, θ (x+2*π) = θ x + 2*π) ∧
      ∀ t, ∃ z : Circle, B (Circle.exp t) = E z ∧ h z = Circle.exp (θ t) := by
  obtain ⟨b,hb⟩ := Circle.exp_surjective (h (Circle.exp 0))
  obtain ⟨θ,⟨h0,he⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨h ∘ Circle.exp, ch.comp Circle.exp.continuous⟩ 0 b hb
  have eq (x : ℝ) : Circle.exp (θ x) = h (Circle.exp x) := congrFun he x
  obtain ⟨ψ,⟨p0,pe⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨k ∘ Circle.exp, ck.comp Circle.exp.continuous⟩ b 0
    (show Circle.exp 0 = k (Circle.exp b) by rw [hb,hk _])
  have hi : Function.LeftInverse ψ θ := by
    have e : (ψ ∘ θ) = id := Circle.isCoveringMap_exp.eq_of_comp_eq
      (ψ.continuous.comp θ.continuous) continuous_id (by
        funext x
        change Circle.exp (ψ (θ x)) = Circle.exp x
        exact (congrFun pe (θ x)).trans (show k (Circle.exp (θ x)) = Circle.exp x by rw [eq,hk _]))
      0 (by simp [h0,p0])
    exact fun x => congrFun e x
  rcases θ.continuous.strictMono_of_inj hi.injective with hm|hm
  · exact ⟨E,θ,θ.continuous,hm.monotone,period_of_lift h hk.injective θ θ.continuous hm eq,
      fun t => ⟨_,rfl,(eq t).symm⟩⟩
  · have ha : StrictMono (fun t : ℝ => θ (-t)) := fun _ _ ht => hm (neg_lt_neg ht)
    refine ⟨Complex.conjLIE.trans E,_,θ.continuous.comp continuous_neg,ha.monotone,
      period_of_lift (fun z => h z⁻¹) (hk.injective.comp inv_injective) _
        (θ.continuous.comp continuous_neg) ha (fun t => by simp [eq]),?_⟩
    intro t
    refine ⟨Circle.exp (-t),?_,(eq (-t)).symm⟩
    change E (conj (Circle.exp t : ℂ)) = _
    rw [Circle.exp_neg,Circle.coe_inv_eq_conj]


private lemma toD (B : ℂ ≃ₗᵢ[ℝ] Plane) : MapsTo B closedDisk D := by
  intro x hx
  simpa [D,mem_closedBall] using hx
private lemma fromD (B : ℂ ≃ₗᵢ[ℝ] Plane) : MapsTo B.symm D closedDisk := by
  intro x hx
  simpa [D,mem_closedBall] using hx

private def G (u : ℂ → Target m) (x : Plane) :=
  Matrix.gram ℝ ((fderivWithin ℝ u closedDisk (E.symm x)) ∘ Complex.basisOneI)

/-- Uniformization takes the dual metric, hence the inverse Gram matrix. -/
private lemma induced (u : ℂ → Target m) (hs : ContDiffOn ℝ ∞ u closedDisk)
    (hi : ∀ z ∈ closedDisk, Function.Injective (fderivWithin ℝ u closedDisk z)) :
    ∃ g : MetricData, ∀ x ∈ D, (g.a x)⁻¹ = G u x := by
  have hp (x) (hx : x ∈ D) : (G u x).PosDef :=
    Matrix.posDef_gram_of_linearIndependent (Complex.basisOneI.linearIndependent.map'
      (fderivWithin ℝ u closedDisk (E.symm x)).toLinearMap
      (LinearMap.ker_eq_bot.mpr (hi _ (fromD E hx))))
  have hu : UniqueDiffOn ℝ closedDisk := uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (by norm_num))⟩
  have hd (i : Fin 2) : ContDiffOn ℝ ∞ (fun x : Plane =>
      fderivWithin ℝ u closedDisk (E.symm x) (Complex.basisOneI i)) D :=
    ((hs.fderivWithin hu (by simp)).comp E.symm.contDiff.contDiffOn (fromD E)).clm_apply
      contDiffOn_const
  have hg (i j) : ContDiffOn ℝ ∞ (fun x => G u x i j) D := (hd i).inner ℝ (hd j)
  have det : ContDiffOn ℝ ∞ (fun x => (G u x).det) D := by
    simp only [Matrix.det_fin_two]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  refine ⟨⟨fun x => (G u x)⁻¹,fun x hx => (hp x hx).inv,?_⟩,fun x hx =>
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hp x hx).det_pos.ne')⟩
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  apply (det.inv (fun x hx => (hp x hx).det_pos.ne')).mul
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;>
    first | exact hg _ _ | exact (hg _ _).neg

private lemma expand_inner (L : ℂ →L[ℝ] Target m) (v w : ℂ) :
    ⟪L v,L w⟫ = v.re*w.re*⟪L 1,L 1⟫ + v.re*w.im*⟪L 1,L Complex.I⟫ +
      v.im*w.re*⟪L Complex.I,L 1⟫ + v.im*w.im*⟪L Complex.I,L Complex.I⟫ := by
  have h (z : ℂ) : L z = z.re • L 1 + z.im • L Complex.I := by
    rw [← map_smul,← map_smul,← map_add]; simp
  conv_lhs => rw [h v,h w]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

private lemma G_form (u : ℂ → Target m) (x : Plane) (v w : ℂ) :
    (∑ i, ∑ j, G u x i j * E v i * E w j) =
      ⟪fderivWithin ℝ u closedDisk (E.symm x) v, fderivWithin ℝ u closedDisk (E.symm x) w⟫ := by
  rw [expand_inner]
  simp [G,E,Fin.sum_univ_two,Complex.orthonormalBasisOneI_repr_apply]
  ring

private def area (L : ℂ →L[ℝ] Target m) :=
  Real.sqrt (‖L 1‖^2 * ‖L Complex.I‖^2 - ⟪L 1,L Complex.I⟫^2)

private lemma area_comp (L : ℂ →L[ℝ] Target m) (A : ℂ →L[ℝ] ℂ) :
    area (L.comp A) = |A.det| * area L := by
  unfold area
  rw [← Real.sqrt_sq_eq_abs A.det,← Real.sqrt_mul (sq_nonneg _),DiskLimit.jac_det]
  congr 1
  simp only [ContinuousLinearMap.comp_apply,← real_inner_self_eq_norm_sq,DiskLimit.jac]
  rw [expand_inner L (A 1) (A 1),expand_inner L (A Complex.I) (A Complex.I),
    expand_inner L (A 1) (A Complex.I),real_inner_comm (L Complex.I) (L 1)]
  ring


private lemma inside_of_inverse {f g : ℂ → ℂ} (hf : MapsTo f closedDisk closedDisk)
    (hg : MapsTo g (sphere 0 1) (sphere 0 1)) (hi : LeftInvOn g f closedDisk) :
    MapsTo f interiorDisk interiorDisk := by
  intro z hz
  have h := ball_subset_closedBall hz
  apply mem_ball.mpr
  refine lt_of_le_of_ne (mem_closedBall.mp (hf h)) fun e => ?_
  have q := mem_sphere.mp (hg (mem_sphere.mpr e))
  rw [hi h] at q
  exact (mem_ball.mp hz).ne q

private lemma circle_map (A B : ℂ ≃ₗᵢ[ℝ] Plane) {P : Plane → Plane}
    (hp : MapsTo P (sphere 0 1) (sphere 0 1)) :
    MapsTo (A.symm ∘ P ∘ B) (sphere 0 1) (sphere 0 1) := by
  intro z hz
  have h : B z ∈ sphere 0 1 := by simpa [mem_sphere] using hz
  simpa [mem_sphere] using hp h

private lemma circle_cont {f : ℂ → ℂ} (hf : ContinuousOn f closedDisk)
    (hm : MapsTo f (sphere 0 1) (sphere 0 1)) :
    Continuous (fun z : Circle => (⟨f z, hm z.property⟩ : Circle)) :=
  (hf.comp_continuous continuous_subtype_val
    (fun z : Circle => sphere_subset_closedBall z.property)).subtype_mk _

private lemma parameters {Γ : JordanCurve m} (U : ℂ → Target m) (hu : admissibleTrace Γ (fun z : Circle => U z))
    {g : MetricData} {F P r} (hp : Parametrization g F P r) :
    ∃ (f : ℂ → ℂ) (B : ℂ ≃ₗᵢ[ℝ] Plane), ContDiffOn ℝ ∞ f closedDisk ∧
      MapsTo f closedDisk closedDisk ∧ BijOn f interiorDisk interiorDisk ∧
      EqOn (F ∘ E ∘ f) B closedDisk ∧ admissibleTrace Γ (fun z : Circle => U (f z)) := by
  obtain ⟨sF,sP,mF,mP,inv,cF,cP,_⟩ := hp
  have smooth (A B : ℂ ≃ₗᵢ[ℝ] Plane) {Q : Plane → Plane} (s : ContDiffOn ℝ ∞ Q D) :
      ContDiffOn ℝ ∞ (A.symm ∘ Q ∘ B) closedDisk :=
    A.symm.contDiff.comp_contDiffOn (s.comp B.contDiff.contDiffOn (toD B))
  obtain ⟨B,θ,hc,hm,ht,he⟩ := choose_orientation _ _
    (circle_cont (smooth E E sP).continuousOn (circle_map E E cP))
    (circle_cont (smooth E E sF).continuousOn (circle_map E E cF))
    (by
      intro z
      apply Subtype.ext
      change E.symm (F (E (E.symm (P (E z))))) = (z : ℂ)
      rw [E.apply_symm_apply,inv.1 (toD E (sphere_subset_closedBall z.property)),E.symm_apply_apply])
  let f := E.symm ∘ P ∘ B
  let k := B.symm ∘ F ∘ E
  have mf : MapsTo f closedDisk closedDisk := (fromD E).comp (mP.comp (toD B))
  have mk : MapsTo k closedDisk closedDisk := (fromD B).comp (mF.comp (toD E))
  have e : EqOn (F ∘ E ∘ f) B closedDisk := by
    intro x hx
    simp only [f,Function.comp_apply,E.apply_symm_apply,inv.1 (toD B hx)]
  have l : LeftInvOn k f closedDisk := by
    intro x hx
    exact (congrArg B.symm (e hx)).trans (B.symm_apply_apply x)
  have j : LeftInvOn f k closedDisk := by
    intro x hx
    simp only [k,f,Function.comp_apply,B.apply_symm_apply,inv.2 (toD E hx),E.symm_apply_apply]
  have im := inside_of_inverse mf (circle_map B E cF) l
  have ik := inside_of_inverse mk (circle_map E B cP) j
  refine ⟨f,B,smooth E B sP,mf,⟨im,l.injOn.mono ball_subset_closedBall,
    fun x hx => ⟨k x,ik hx,j (ball_subset_closedBall hx)⟩⟩,e,?_⟩
  obtain ⟨a,ca,ma,pa,ea⟩ := hu
  refine ⟨a ∘ θ,ca.comp hc,ma.comp hm,fun t => by simp [ht,pa],?_⟩
  intro t
  obtain ⟨z,hz,ez⟩ := he t
  have hh : f (Circle.exp t) = (Circle.exp (θ t) : ℂ) := by
    change E.symm (P (B (Circle.exp t))) = _
    rw [hz]
    exact congrArg (fun w : Circle => (w : ℂ)) ez
  exact (congrArg U hh).trans (ea _)

/-- Differentiate F ∘ E ∘ f = B to transport the metric identity to the parametrized disk. -/
private lemma pullback {g : MetricData} {F P r} (hp : Parametrization g F P r)
    {u : ℂ → Target m} (eg : ∀ x ∈ D, (g.a x)⁻¹ = G u x)
    {f : ℂ → ℂ} {B : ℂ ≃ₗᵢ[ℝ] Plane} (sf : ContDiffOn ℝ ∞ f closedDisk)
    (mf : MapsTo f closedDisk closedDisk) (im : MapsTo f interiorDisk interiorDisk)
    (e : EqOn (F ∘ E ∘ f) B closedDisk) {z : ℂ} (hz : z ∈ interiorDisk) (v w : ℂ) :
    let L := (fderiv ℝ u (f z)).comp (fderiv ℝ f z)
    ⟪L v,L w⟫ = r (E (f z)) * ⟪v,w⟫ := by
  obtain ⟨sF,_,_,_,_,_,_,_,met⟩ := hp
  have h := ball_subset_closedBall hz
  have hn := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hx := toD E (mf h)
  have hd := ((sf.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
  have hdF := (sF.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hf := hdF.comp z (E.toContinuousLinearEquiv.hasFDerivAt.comp z hd).hasFDerivWithinAt
    ((toD E).comp mf)
  have he := ((hf.congr' e.symm h).hasFDerivAt hn).unique B.toContinuousLinearEquiv.hasFDerivAt
  have eq (a : ℂ) : fderivWithin ℝ F D (E (f z)) (E (fderiv ℝ f z a)) = B a :=
    DFunLike.congr_fun he a
  have q := (met _ hx).2.2 (E (fderiv ℝ f z v)) (E (fderiv ℝ f z w))
  dsimp only at q
  rw [eg _ hx,G_form,E.symm_apply_apply,fderivWithin_of_mem_nhds
    (mem_of_superset (isOpen_ball.mem_nhds (im hz)) ball_subset_closedBall),eq,eq] at q
  refine q.trans ?_
  rw [← B.inner_map_map v w,PiLp.inner_apply]
  simp [mul_comm]


private lemma area_eq_half {X Y : Target m} (h : ‖X‖^2 = ‖Y‖^2) (e : ⟪X,Y⟫ = 0) :
    Real.sqrt (‖X‖^2 * ‖Y‖^2 - ⟪X,Y⟫^2) = (‖X‖^2 + ‖Y‖^2)/2 := by
  rw [h,e,zero_pow (by decide : 2 ≠ 0),sub_zero,← sq,Real.sqrt_sq (sq_nonneg _)]
  ring

lemma area_eq_energy {U : Disk m} (h : weaklyConformal U) : parametricArea U = energy U := by
  apply lintegral_congr_ae
  filter_upwards [h] with z hz
  exact congrArg ENNReal.ofReal (area_eq_half (congrArg (· ^ 2) hz.1) hz.2)

private lemma smooth_disk {u : ℂ → Target m} (hs : ContDiffOn ℝ ∞ u closedDisk) :
    ∃ W : Disk m, W.u = u ∧ energy W = classicalEnergy u := by
  apply disk_of_finite_energy hs.continuousOn (hs.mono ball_subset_closedBall)
  have hu : UniqueDiffOn ℝ closedDisk := uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (by norm_num))⟩
  have hc (a : ℂ) : ContinuousOn (fun z => ‖fderivWithin ℝ u closedDisk z a‖^2) closedDisk :=
    (((hs.fderivWithin hu (by simp : ∞ + 1 ≤ ∞)).continuousOn.clm_apply continuousOn_const).norm.pow 2)
  have h := ((((hc 1).add (hc Complex.I)).div_const 2).integrableOn_compact
    (μ := volume) (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hi : IntegrableOn (fun z => (‖fderiv ℝ u z 1‖^2 + ‖fderiv ℝ u z Complex.I‖^2)/2)
      interiorDisk := by
    refine h.congr_fun ?_ isOpen_ball.measurableSet
    intro z hz
    simp only [Pi.add_apply]
    rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)]
  unfold classicalEnergy
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => by positivity)]
  exact ENNReal.ofReal_lt_top

/-- The change of variables formula uses the absolute determinant for either orientation. -/
private lemma immersed_energy {Γ : JordanCurve m} (V : ℂ → Target m)
    (hv : admissibleTrace Γ (fun z : Circle => V z))
    (hs : ContDiffOn ℝ ∞ V closedDisk)
    (hi : ∀ z ∈ closedDisk, Function.Injective (fderivWithin ℝ V closedDisk z)) :
    ∃ W, admissible Γ W ∧ energy W = ∫⁻ z in interiorDisk, ENNReal.ofReal (area (fderiv ℝ V z)) := by
  obtain ⟨g,eg⟩ := induced V hs hi
  obtain ⟨F,P,r,hp⟩ := uniformization g
  obtain ⟨f,B,sf,mf,bf,e,ha⟩ := parameters V hv hp
  have hd (z) (hz : z ∈ interiorDisk) :=
    (((sf.mono ball_subset_closedBall).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have eq : classicalEnergy (V ∘ f) = ∫⁻ z in interiorDisk, ENNReal.ofReal (area (fderiv ℝ V z)) := by
    have jac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume isOpen_ball.measurableSet
      (f' := fderiv ℝ f) (fun z hz => (hd z hz).hasFDerivWithinAt) bf.injOn
      (fun z => ENNReal.ofReal (area (fderiv ℝ V z)))
    rw [bf.image_eq] at jac
    rw [jac]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have du := ((hs.mono ball_subset_closedBall).contDiffAt
      (isOpen_ball.mem_nhds (bf.mapsTo hz))).differentiableAt (by simp)
    rw [← ENNReal.ofReal_mul (abs_nonneg _),← area_comp,fderiv_comp z du (hd z hz).differentiableAt]
    apply congrArg ENNReal.ofReal
    symm
    apply area_eq_half
    · rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
        pullback hp eg sf mf bf.mapsTo e hz,pullback hp eg sf mf bf.mapsTo e hz]
      simp
    · rw [pullback hp eg sf mf bf.mapsTo e hz]
      simp
  obtain ⟨W,hw,ew⟩ := smooth_disk (hs.comp sf mf)
  refine ⟨W,?_,ew.trans eq⟩
  unfold admissible
  rw [hw]
  exact ha

theorem parametricPlateau : Specs.IndexGeometry.GEO12.parametricPlateau := by
  intro m Γ
  obtain ⟨U,h⟩ := DiskLimit.attainment Γ
  have hc := DiskLimit.conformality Γ U h
  refine ⟨U,h.1,h.2.1,hc,?_,?_⟩
  · rintro V ⟨W,_,ha,hw,eq,_⟩
    rw [area_eq_energy hc,← eq,area_eq_energy hw]
    exact h.2.2 W ha
  · intro V hv hs hi
    obtain ⟨W,ha,eq⟩ := immersed_energy V hv hs hi
    exact (area_eq_energy hc).le.trans ((h.2.2 W ha).trans eq.le)

end IndexGeometry.GEO12.Plateau

