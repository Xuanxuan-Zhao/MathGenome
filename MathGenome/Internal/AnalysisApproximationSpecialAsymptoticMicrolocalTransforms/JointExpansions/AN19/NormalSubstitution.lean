import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.NormalSubstitution
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open Filter Topology MeasureTheory Module Matrix
open scoped ContDiff
namespace JointExpansions.AN19.NormalSubstitution
open JointExpansions.AN19.Normal AN15
variable {n : ℕ}
set_option maxHeartbeats 1000000

private lemma wss (s x : Rn n) :
    QuadraticMap.weightedSumSquares ℝ s x = x ⬝ᵥ (diagonal s *ᵥ x) := by
  simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intros
  ring

private lemma sig {A : Matrix (Fin n) (Fin n) ℝ} {s : Rn n}
    (h : A.charpoly.roots = Finset.univ.val.map s) :
    hessianSignature A = (sigPos (QuadraticMap.weightedSumSquares ℝ s) : ℤ) -
      sigNeg (QuadraticMap.weightedSumSquares ℝ s) := by
  simp only [hessianSignature,h,Multiset.countP_map,QuadraticForm.sigPos_weightedSumSquares,
    QuadraticForm.sigNeg_weightedSumSquares]
  rw [Set.ncard_eq_toFinset_card, Set.ncard_eq_toFinset_card]
  simp
  rfl

theorem signature_congr (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.det ≠ 0) (s : Rn n) :
    hessianSignature (Aᵀ * diagonal s * A) = hessianSignature (diagonal s) := by
  let B := Aᵀ * diagonal s * A
  have hb : B.IsHermitian := by
    unfold B IsHermitian
    simp [Matrix.mul_assoc]
  let U := hb.eigenvectorUnitary
  let T := A * U.val
  have ht : IsUnit T := (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha)).mul
    ⟨⟨U.val,star U.val,U.property.2,U.property.1⟩,rfl⟩
  have he : Tᵀ * diagonal s * T = diagonal hb.eigenvalues := by
    have e := hb.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at e
    simpa [T,U,B,Matrix.mul_assoc,Matrix.star_eq_conjTranspose] using e
  have eq : QuadraticMap.Equivalent (QuadraticMap.weightedSumSquares ℝ hb.eigenvalues)
      (QuadraticMap.weightedSumSquares ℝ s) := by
    refine ⟨⟨T.toLinearEquiv' ht.invertible, fun x => ?_⟩⟩
    change QuadraticMap.weightedSumSquares ℝ s (T *ᵥ x) = _
    rw [wss,wss,← he,← mulVec_mulVec x (Tᵀ * diagonal s) T,← mulVec_mulVec (T *ᵥ x) Tᵀ (diagonal s),dotProduct_mulVec x,vecMul_transpose]
  have hr : B.charpoly.roots = Finset.univ.val.map hb.eigenvalues := by
    simpa using hb.roots_charpoly_eq_eigenvalues
  have hd : (diagonal s).charpoly.roots = Finset.univ.val.map s := by
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [sig hr,sig hd,eq.sigPos_eq,eq.sigNeg_eq]

theorem linearHess {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : E n ≃L[ℝ] W) {f : W → ℝ} (hf : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ f w)
    (u v : E n) : hess (f ∘ b) 0 u v = hess f 0 (b u) (b v) := by
  let j : (W →L[ℝ] ℝ) →L[ℝ] (E n →L[ℝ] ℝ) := b.toContinuousLinearMap.precomp ℝ
  have hb : Tendsto b (𝓝 0) (𝓝 0) := by simpa using b.continuous.continuousAt (x := 0) |>.tendsto
  have eq : fderiv ℝ (f ∘ b) =ᶠ[𝓝 0] j ∘ (fderiv ℝ f ∘ b) := by
    filter_upwards [hb.eventually hf] with w hw
    exact ((hw.differentiableAt (by simp)).hasFDerivAt.comp w b.hasFDerivAt).fderiv
  have h0 : ContDiffAt ℝ ∞ f (b 0) := by simpa using hf.self_of_nhds
  have dh := ((h0.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have d := (j.hasFDerivAt.comp 0 (dh.comp 0 b.hasFDerivAt)).congr_of_eventuallyEq eq
  unfold hess
  rw [d.fderiv,map_zero]; rfl

variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private lemma smoothJ {X : P × E n → E n} {z : P × E n}
    (h : ContDiffAt ℝ ∞ X z) (hp : 0 < J X z) : ContDiffAt ℝ ∞ (J X) z := by
  let D := fun x : P × E n => fderiv ℝ (fun y => X (x.1,y)) x.2
  have hd : ContDiffAt ℝ ∞ D z := by
    apply ContDiffAt.fderiv (f := fun (x : P × E n) y => X (x.1,y)) (g := Prod.snd)
    · exact h.comp (z,z.2) (f := fun x : (P × E n) × E n => (x.1.1,x.2)) (by fun_prop)
    · fun_prop
    · simp
  have ht : ContDiffAt ℝ ∞ (fun x => (D x).det) z := by
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    change ContDiffAt ℝ ∞ (fun x => LinearMap.det (D x).toLinearMap) z
    simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply',LinearMap.toMatrix_apply]
    apply ContDiffAt.sum
    intro σ _
    apply contDiffAt_const.mul
    apply contDiffAt_prod
    intro i _
    exact (b.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt.comp z
      (hd.clm_apply (contDiffAt_const (c := b i)))
  change 0 < |(D z).det| at hp
  rcases (abs_pos.mp hp).lt_or_gt with hn | hn
  · apply ht.neg.congr_of_eventuallyEq
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hn)] with x hx
    exact abs_of_neg hx
  · apply ht.congr_of_eventuallyEq
    filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hn)] with x hx
    exact abs_of_pos hx

private lemma sliceSmooth {X : P × E n → E n} {p : P} {y : E n}
    (h : ContDiffAt ℝ ∞ X (p,y)) :
    DifferentiableAt ℝ (fun v => X (p,v)) y :=
  (h.comp y (f := fun v => (p,v)) (by fun_prop)).differentiableAt (by simp)

private lemma detInv {X Y : P × E n → E n} {p : P} {y : E n}
    (hx : ContDiffAt ℝ ∞ X (p,y)) (hy : ContDiffAt ℝ ∞ Y (p,X (p,y)))
    (hi : ∀ᶠ v in 𝓝 y, Y (p,X (p,v)) = v) :
    J Y (p,X (p,y)) * J X (p,y) = 1 := by
  have h := ((sliceSmooth hy).hasFDerivAt.comp y (sliceSmooth hx).hasFDerivAt).congr_of_eventuallyEq (show id =ᶠ[𝓝 y] (fun v => Y (p,v)) ∘ (fun v => X (p,v)) from hi.mono fun _ e => e.symm)
  have e := congrArg ContinuousLinearMap.det h.fderiv
  rw [fderiv_id] at e
  unfold J
  rw [← abs_mul]
  change |LinearMap.det _ * LinearMap.det _| = _
  rw [← LinearMap.det_comp]
  refine (congrArg abs e.symm).trans ?_
  change |LinearMap.det (LinearMap.id : E n →ₗ[ℝ] E n)| = _
  simp

private lemma integralSlice {U V : Set (P × E n)} {X Y : P × E n → E n}
    (hv : IsOpen V)
    (hu : ∀ z ∈ U, (z.1,Y z) ∈ V ∧ X (z.1,Y z) = z.2)
    (hi : ∀ z ∈ V, ContDiffAt ℝ ∞ X z ∧ Y (z.1,X z) = z.2)
    (p : P) (a : E n → ℂ) (ha : tsupport a ⊆ {v | (p,v) ∈ U}) :
    (∫ v, a v) = ∫ y in {y | (p,y) ∈ V}, J X (p,y) • a (X (p,y)) := by
  let g := fun y => X (p,y)
  let S := {y | (p,y) ∈ V}
  have hm : MeasurableSet S := (hv.preimage (continuous_const.prodMk continuous_id')).measurableSet
  have inj : Set.InjOn g S := by
    intro y hy z hz he
    exact (hi (p,y) hy).2.symm.trans ((congrArg (fun v => Y (p,v)) he).trans (hi (p,z) hz).2)
  refine Eq.trans ?_ (integral_image_eq_integral_abs_det_fderiv_smul
    (f' := fderiv ℝ g) volume hm
    (fun y hy => (sliceSmooth (hi (p,y) hy).1).hasFDerivAt.hasFDerivWithinAt) inj a)
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv'
  by_contra hn
  exact hv' ⟨Y (p,v),hu (p,v) (ha (subset_tsupport a hn))⟩

private lemma central {s : Rn n} (hs : Density s) (g : E n → ℝ)
    (D : E n ≃L[ℝ] E n)
    (hd : ∀ u v, hess g 0 u v = ∑ k, s k * D u k * D v k) :
    (H g).det ≠ 0 ∧ (∀ ρ : ℝ, |D.toContinuousLinearMap.det| * ρ = 1 →
      ρ = 1 / Real.sqrt |(H g).det|) ∧
      hessianSignature (H g) = hessianSignature (diagonal s) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let A := LinearMap.toMatrix b b D.toLinearEquiv.toLinearMap
  have ha : A.det = D.toContinuousLinearMap.det := LinearMap.det_toMatrix _ _
  have hne : A.det ≠ 0 := by
    exact (D.toLinearEquiv.isUnit_det b b).ne_zero
  have eq : H g = Aᵀ * diagonal s * A := by
    ext i j
    unfold H
    rw [hd,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply,mul_comm (A k i)]
    simp [A,b,LinearMap.toMatrix_apply]
  rw [eq]
  obtain ⟨h1,h2⟩ := hs A hne
  refine ⟨h1,fun ρ hr => ?_,signature_congr A hne s⟩
  have e := h2 ρ
  rw [ha,mul_comm ρ,hr] at e
  exact e.symm

private lemma assemble (p₀ : P) (F : P → E n → ℝ) (s : Rn n)
    (X Y : P × E n → E n) (hs : ∀ i, s i = -1 ∨ s i = 1) (hd : Density s)
    (hc : ∀ᶠ p in 𝓝 p₀, Y (p,0) = 0 ∧
      ∃ D : E n ≃L[ℝ] E n, fderiv ℝ (fun v => Y (p,v)) 0 = D.toContinuousLinearMap ∧
        ∀ u v, hess (F p) 0 u v = ∑ k, s k * D u k * D v k)
    (hy : ∀ᶠ z in 𝓝 (p₀,(0 : E n)), ContDiffAt ℝ ∞ Y z ∧ X (z.1,Y z) = z.2 ∧
      F z.1 z.2 - F z.1 0 = dot (Y z) ((diagonal s).toEuclideanLin (Y z)) / 2)
    (hx : ∀ᶠ z in 𝓝 (p₀,(0 : E n)), ContDiffAt ℝ ∞ X z ∧ Y (z.1,X z) = z.2) :
    Coordinates F p₀ := by
  obtain ⟨A,hA,oa,ma⟩ := mem_nhds_iff.mp hy
  obtain ⟨B,hB,ob,mb⟩ := mem_nhds_iff.mp hx
  let U := A ∩ (fun z => (z.1,Y z)) ⁻¹' B
  let V := B ∩ (fun z => (z.1,X z)) ⁻¹' A
  have ou : IsOpen U :=
    (continuousOn_fst.prodMk (show ContinuousOn Y A from
      fun _ h => (hA h).1.continuousAt.continuousWithinAt)).isOpen_inter_preimage oa ob
  have ov : IsOpen V :=
    (continuousOn_fst.prodMk (show ContinuousOn X B from
      fun _ h => (hB h).1.continuousAt.continuousWithinAt)).isOpen_inter_preimage ob oa
  have y0 := hc.self_of_nhds.1
  have x0 : X (p₀,0) = 0 := by
    conv_lhs => rw [← y0]
    exact (hA ma).2.1
  have mu : (p₀,0) ∈ U := ⟨ma,by change (p₀,Y (p₀,0)) ∈ B; rwa [y0]⟩
  have mv : (p₀,0) ∈ V := ⟨mb,by change (p₀,X (p₀,0)) ∈ A; rwa [x0]⟩
  have old : ∀ z ∈ U, (z.1,Y z) ∈ V ∧ X (z.1,Y z) = z.2 := by
    intro z hz
    refine ⟨⟨hz.2,?_⟩,(hA hz.1).2.1⟩
    change (z.1,X (z.1,Y z)) ∈ A
    rw [(hA hz.1).2.1]
    exact hz.1
  have inv : ∀ z ∈ V, J Y (z.1,X z) * J X z = 1 := by
    rintro ⟨p,y⟩ hz
    apply detInv (hB hz.1).1 (hA hz.2).1
    have ho : IsOpen {v | (p,v) ∈ B} := ob.preimage (continuous_const.prodMk continuous_id')
    exact (ho.eventually_mem hz.1).mono fun _ h => (hB h).2
  refine ⟨s,U,V,Y,X,hs,ou,mu,ov,mv,fun z hz => ⟨(hA hz.1).1,old z hz⟩,?_,?_,?_⟩
  · intro z hz
    have e := (hB hz.1).2
    have hp : 0 < J X z := lt_of_le_of_ne (abs_nonneg _) (by
      intro h
      have hh := inv z hz
      rw [← h,mul_zero] at hh
      exact zero_ne_one hh)
    refine ⟨(hB hz.1).1,⟨hz.2,?_⟩,e,smoothJ (hB hz.1).1 hp,hp,?_⟩
    · change (z.1,Y (z.1,X z)) ∈ B
      rw [e]
      exact hz.1
    · have he := (hA hz.2).2.2
      change F z.1 (X z) - F z.1 0 =
        dot (Y (z.1,X z)) ((diagonal s).toEuclideanLin (Y (z.1,X z))) / 2 at he
      rwa [e] at he
  · have ht : Tendsto (fun p : P => (p,(0 : E n))) (𝓝 p₀) (𝓝 (p₀,0)) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [hc,ht.eventually (ou.eventually_mem mu),ht.eventually (ov.eventually_mem mv)]
      with p h hu hv
    obtain ⟨ey,D,d,dh⟩ := h
    have ex : X (p,0) = 0 := by
      conv_lhs => rw [← ey]
      exact (old _ hu).2
    obtain ⟨hne,hj,hsg⟩ := central hd _ D dh
    refine ⟨ey,ex,hne,hj _ ?_,hsg⟩
    have eq := inv (p,0) hv
    change J Y (p,X (p,0)) * J X (p,0) = 1 at eq
    rw [ex] at eq
    change |(fderiv ℝ (fun v => Y (p,v)) 0).det| * _ = _ at eq
    rwa [d] at eq
  · exact fun p a _ _ ha => integralSlice ov old (fun _ hz => hB hz.1) p a ha

private lemma diagDot (s : Rn n) (v : E n) :
    dot v ((diagonal s).toEuclideanLin v) =
      QuadraticMap.weightedSumSquares ℝ s v.ofLp := by
  rw [dot,EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, wss]
  rfl

theorem substitution : Expected := by
  intro P W _ _ _ _ _ _ n p₀ f b hf hr
  have hn : n = finrank ℝ W := by simpa using b.toLinearEquiv.finrank_eq
  subst n
  let m := finrank ℝ W
  let e : E m ≃L[ℝ] Rn m := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
  obtain ⟨s,Y,X,hs,hd,hc,hy,hx⟩ := hr
  let L := fun z : P × E m => (z.1,b z.2)
  let R := fun z : P × E m => (z.1,e z.2)
  have l : ContDiff ℝ ∞ L := contDiff_fst.prodMk (b.contDiff.comp contDiff_snd)
  have r : ContDiff ℝ ∞ R := contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
  have tl : Tendsto L (𝓝 (p₀,0)) (𝓝 (p₀,0)) := by
    simpa [L] using (l.continuous.tendsto (p₀,0))
  have tr : Tendsto R (𝓝 (p₀,0)) (𝓝 (p₀,0)) := by
    simpa [R] using (r.continuous.tendsto (p₀,0))
  refine assemble p₀ _ s (b.symm ∘ X ∘ R) (e.symm ∘ Y ∘ L) hs hd ?_ ?_ ?_
  · have hfp : ∀ᶠ p in 𝓝 p₀, ∀ᶠ w in 𝓝 (0 : W), ContDiffAt ℝ ∞ (f p) w := by
      have ht₀ : Tendsto (fun a : P => (a,(0 : W))) (𝓝 p₀) (𝓝 (p₀,0)) :=
        continuousAt_id.prodMk_nhds continuousAt_const
      filter_upwards [ht₀.eventually hf.eventually_nhds] with p hp
      have ht : Tendsto (fun w : W => (p,w)) (𝓝 0) (𝓝 (p,0)) :=
        continuousAt_const.prodMk_nhds continuousAt_id
      filter_upwards [ht.eventually hp] with w hw
      exact hw.comp w (f := fun v => (p,v)) (by fun_prop)
    have ht : Tendsto (fun a : P => (a,(0 : W))) (𝓝 p₀) (𝓝 (p₀,0)) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [hc,hfp,ht.eventually hy] with p hp h hY
    obtain ⟨hz,D,d,he⟩ := hp
    refine ⟨by simp [L,hz],(b.trans D).trans e.symm,?_,?_⟩
    · have dy : HasFDerivAt (fun w => Y (p,w)) D.toContinuousLinearMap (b 0) := by
        rw [map_zero,← d]
        exact ((hY.1.comp (0 : W) (f := fun w => (p,w)) (by fun_prop)).differentiableAt
          (by simp)).hasFDerivAt
      exact (e.symm.hasFDerivAt.comp 0 (dy.comp 0 b.hasFDerivAt)).fderiv
    · intro u v
      exact (linearHess b h u v).trans (he _ _)
  · filter_upwards [tl.eventually hy] with z hz
    refine ⟨e.symm.contDiff.contDiffAt.comp z (hz.1.comp z l.contDiffAt),?_,?_⟩
    · change b.symm (X (z.1,e (e.symm (Y (L z))))) = z.2
      rw [e.apply_symm_apply]
      change b.symm (X ((L z).1,Y (L z))) = z.2
      rw [hz.2.1]
      exact b.symm_apply_apply _
    · rw [diagDot]
      have eq := hz.2.2
      change f z.1 (b z.2) - f z.1 (b 0) =
        QuadraticMap.weightedSumSquares ℝ s (e (e.symm (Y (L z)))) / 2
      rw [map_zero,e.apply_symm_apply,div_eq_inv_mul,← one_div]
      exact eq
  · filter_upwards [tr.eventually hx] with z hz
    refine ⟨b.symm.contDiff.contDiffAt.comp z (hz.1.comp z r.contDiffAt),?_⟩
    change e.symm (Y (z.1,b (b.symm (X (R z))))) = z.2
    rw [b.apply_symm_apply]
    change e.symm (Y ((R z).1,X (R z))) = z.2
    rw [hz.2]
    exact e.symm_apply_apply _
end JointExpansions.AN19.NormalSubstitution
