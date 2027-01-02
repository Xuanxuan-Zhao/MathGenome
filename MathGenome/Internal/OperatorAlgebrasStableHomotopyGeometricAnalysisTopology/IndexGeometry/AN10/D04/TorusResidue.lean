import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.TorusResidue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FourierResidue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D04.Torus

noncomputable section
namespace IndexGeometry.AN10.TorusResidue
open Torus StarRegion FourierResidue DiagonalResidue LogIdeal.Spec MeasureTheory UnitAddTorus
open ExpandedFA.SpectralMeasure FourVolumeAnalysis.AN09 FlatDirac DiracSummability
open private shifts from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DiracRegular
set_option maxHeartbeats 1000000

theorem existsTrace : Specs.existsTrace := by
  intro X _ _ _ om h
  obtain ⟨F,a,s,p,b,c,v,_⟩ := (Dixmier.dixmier.2 X).2.2.2.2 om h
  exact ⟨F,⟨h,a,s,c,fun A m hp => (p A m hp).2.2⟩,b,v⟩

theorem symbolFormula : Specs.symbolFormula := by
  intro d _ V _ _ _ _ a h j
  obtain ⟨Q,e,m,t⟩ := FourierResidue.residue V a h j
  refine ⟨Q,e,m,fun om F w => ⟨t om F w.1 w.2.1,fun R => ?_⟩⟩
  obtain ⟨n,z⟩ := w.2.2 R
  refine ⟨(Dixmier.dixmier.2 _).2.1 _ _ m n,?_⟩
  rw [w.1.2.1 _ _ m n,z,add_zero,t om F w.1 w.2.1]

-- For u = 1+w² and r = √u/w, the correction coefficient is u(r^d-1).
private lemma ratio (d : ℕ) (w : ℝ) (hw : 1 ≤ w) :
    ∃ b : ℝ, |b| ≤ 4^d ∧
      (w^d)⁻¹ = (1+w^2)^(-(d : ℝ)/2) + b * (1+w^2)^(-((d : ℝ)+2)/2) := by
  let u := 1+w^2
  let r := Real.sqrt u / w
  have wp : 0 < w := by linarith
  have up : 0 < u := by unfold u; positivity
  have h : 1 ≤ r := by
    rw [show r = Real.sqrt u / w from rfl, le_div_iff₀ wp,one_mul]
    exact Real.le_sqrt_of_sq_le (by unfold u; linarith)
  have sq : r^2 = u / w^2 := by rw [show r = Real.sqrt u / w from rfl,div_pow,Real.sq_sqrt up.le]
  have aux : (r^2-1) * w^2 = 1 := by rw [sq]; unfold u; field_simp; ring
  have le : (r-1)*u ≤ 2 := by
    calc
      _ ≤ (r^2-1)*(2*w^2) := by
        apply mul_le_mul _ _ up.le _ <;> dsimp only [u] at * <;> nlinarith
      _ = 2 := by linarith
  have hr : r ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ w^2 by nlinarith) (show 0 ≤ r^2-1 by nlinarith)]
  refine ⟨(r^d-1)*u,?_,?_⟩
  · rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ h)) up.le)]
    induction d with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,pow_succ]
      nlinarith [mul_le_mul ih hr (by linarith) (by positivity),
        one_le_pow₀ (n := n) (show (1:ℝ) ≤ 4 by norm_num)]
  · change _ = u^_ + _ * u^_
    rw [show -((d : ℝ)+2)/2 = -(d : ℝ)/2 + (-1) by ring,
      Real.rpow_add up,Real.rpow_neg_one,show -(d : ℝ)/2 = -(1/2*(d : ℝ)) by ring,
      Real.rpow_neg up.le,Real.rpow_mul up.le,← Real.sqrt_eq_rpow,Real.rpow_natCast]
    have sp := Real.sqrt_pos.2 up
    unfold r
    rw [div_pow]
    field_simp
    ring

variable {d : ℕ} [NeZero d] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]

omit [NeZero d] in
-- The zero mode contributes -1 to the correction, since the model vanishes there.
private lemma coefficient (k : Freq d) :
    ∃ b : ℝ, |b| ≤ 4^d ∧
      DiagonalResidue.weight k = Complex.ofReal ((1+FlatDirac.weight k^2)^(-(d : ℝ)/2)) +
        (b : ℂ) * Complex.ofReal ((1+FlatDirac.weight k^2)^(-((d : ℝ)+2)/2)) := by
  by_cases h : point k = 0
  · have hz : k = 0 := by
      funext i
      simpa [point] using congrArg (fun x : E d => x i) h
    subst k
    refine ⟨-1,by simpa using one_le_pow₀ (n := d) (show (1:ℝ) ≤ 4 by norm_num),?_⟩
    simp [DiagonalResidue.weight,StarRegion.diagonal,symbol,h,FlatDirac.weight,lengthK]
  have hw : 1 ≤ FlatDirac.weight k := by
    apply le_trans _ (length_ge k)
    have hn : k ≠ 0 := by rintro rfl; exact h (by ext; simp [point])
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    apply le_trans _ (norm_le_pi_norm k i)
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hi
  obtain ⟨b,hb,e⟩ := ratio d _ hw
  refine ⟨b,hb,?_⟩
  have hn : ‖point k‖ = lengthK k := by
    simp [EuclideanSpace.norm_eq,point,lengthK,Real.norm_eq_abs]
  simp only [DiagonalResidue.weight,StarRegion.diagonal,symbol,dite_eq_right h,
    ContinuousMap.one_apply,one_div,hn,← Complex.ofReal_mul,← Complex.ofReal_add]
  exact congrArg Complex.ofReal e

open ExpandedFA.TraceIdeals.TraceClassDefinitions

-- Factor the radial model minus the critical power through the summable power.
private lemma comparePower {c : Fin d → V →L[ℂ] V} (hc : Clifford c)
    {P : ProjectionValuedMeasure ℝ (H d V)}
    (hp : Acts (PVMSpec.pvmIntegralValue P Complex.ofReal) (FlatDirac.block c))
    (A : H d V →L[ℂ] H d V)
    (ha : ∀ x k, A x k = DiagonalResidue.weight k • x k) :
    ∃ R : TraceClass.S₁ (H d V), A = power P d + TraceClass.op R := by
  choose b hb he using fun k : Freq d => coefficient k
  let B := fun k => (b k : ℂ) • ContinuousLinearMap.id ℂ V
  have bd (k) : ‖B k‖ ≤ 4^d := by
    simpa [B,norm_smul,ContinuousLinearMap.norm_id] using hb k
  let U := LinearIsometryEquiv.refl ℂ (H d V)
  let L := liftBlocks U B (by positivity) bd
  have hL (x k) : L x k = (b k : ℂ) • x k := lift_apply U B _ bd x k
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have ht := (summability d (Nat.pos_of_ne_zero (NeZero.ne d)) V c hc P hp).1
    (d+2) (by linarith)
  refine ⟨⟨L * power P (d+2), (TraceClass.estimates _ ⟨_,ht⟩ L 1).2.2.1⟩,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  change A x k = power P d x k + L (power P (d+2) x) k
  rw [ha,he,add_smul,hL,power_eval hc hp hd,power_eval hc hp (show 0 < (d:ℝ)+2 by positivity),
    smul_smul]

-- The ideal estimate extends the character calculation to the uniform closure.
private lemma averageTrace
    (M : C(T d,ℂ) →⋆ₐ[ℂ] (H d V →L[ℂ] H d V))
    (sh : ∀ m x k, M (mFourier m) x k = x (k-m))
    (A : H d V →L[ℂ] H d V) (ma : MemLogIdeal A)
    (ha : ∀ x k, A x k = DiagonalResidue.block
      (ContinuousMap.const (S d) (ContinuousLinearMap.id ℂ V)) k (x k))
    {om F} (w : IsTrace om F) (f : C(T d,ℂ)) :
    F (M f * A) = F A * ∫ t, f t ∂haar d := by
  have : Nontrivial (H d V) := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    refine ⟨lp.single 2 0 v,0,?_⟩
    apply norm_pos_iff.mp
    rw [lp.norm_single (by norm_num)]
    exact norm_pos_iff.mpr hv
  have m (g) := (Dixmier.mulMem ma (M g)).2
  let L : C(T d,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => F (M g * A)
      map_add' := fun g h => by rw [map_add,add_mul,w.1.2.1 _ _ (m g) (m h)]
      map_smul' := fun z g => by
        simp only [map_smul,smul_mul_assoc,w.1.2.2.1 _ _ (m g),RingHom.id_apply,smul_eq_mul] }
  have bd (g) : ‖L g‖ ≤ 4 * |logNorm A| * ‖g‖ := by
    refine (w.2.1 _ (m g)).trans ?_
    rw [mul_assoc,mul_comm |logNorm A|]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (normProduct A (M g) ma).trans
      (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le M g) (le_abs_self _) (by
        have h := (norm_nonneg _).trans (w.2.1 A ma)
        linarith) (norm_nonneg _))
  let J : C(T d,ℂ) →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : Freq d => ℂ) 2 0).comp
    (mFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousMap.toLp 2 (haar d) ℂ))
  have eq : L.mkContinuous _ bd = F A • J := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (Torus.density d))
    rintro _ ⟨k,rfl⟩
    change F (M (mFourier k) * A) = F A * mFourierBasis.repr (mFourierLp 2 k) 0
    have e := mFourierBasis.repr_self k
    rw [coe_mFourierBasis] at e
    rw [e,lp.single_apply]
    by_cases hk : k = 0
    · subst k
      simp [mFourier_zero]
    rw [Pi.single_eq_of_ne (Ne.symm hk),mul_zero]
    apply kill (LinearIsometryEquiv.refl ℂ (H d V)) k hk
      (ContinuousMap.const (S d) (ContinuousLinearMap.id ℂ V)) _ (m _) _ w.1
    intro x j
    change M (mFourier k) (A x) j = _
    rw [sh,ha]
    rfl
  have h := DFunLike.congr_fun eq f
  change F (M f * A) = F A * mFourierBasis.repr (f.toLp 2 (haar d) ℂ) 0 at h
  rw [mFourierBasis_repr] at h
  have h := h.trans (congrArg (fun z : ℂ => F A * z) (mFourierCoeff_toLp f 0))
  simpa only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul] using! h

theorem scalarFormula : Specs.scalarFormula := by
  intro d _ V _ _ _ _
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  intro c hc P hp U M hu hm f
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have mp := (summability d hd V c hc P hp).2.1
  have mf := (Dixmier.mulMem mp (M f)).2
  refine ⟨mf,?_⟩
  intro om F w
  let W := LinearIsometryEquiv.refl ℂ (H d V)
  obtain ⟨_,_,diag⟩ := DiagonalResidue.matrix V (H d V) W
  obtain ⟨_,A,ha,ma,_,ta⟩ := diag (ContinuousMap.const _ (ContinuousLinearMap.id ℂ V))
  have radial (x k) : A x k = DiagonalResidue.weight k • x k := by
    change W (A x) k = _
    rw [ha,block_apply]
    unfold angular
    split
    · rename_i h
      simp [DiagonalResidue.weight,StarRegion.diagonal,symbol,h]
    · rfl
  obtain ⟨R,e⟩ := comparePower hc hp A radial
  let T' : TraceClass.S₁ (H d V) :=
    ⟨M f * TraceClass.op R,(TraceClass.estimates _ R (M f) 1).2.2.1⟩
  have eq : F (M f * A) = F (M f * power P d) := by
    rw [e,mul_add]
    obtain ⟨mr,z⟩ := w.2.2 T'
    change F (_ + TraceClass.op T') = _
    rw [w.1.2.1 _ _ mf mr,z,add_zero]
  rw [← eq,averageTrace M (shifts U M hu hm) A ma ha w f,ta om F w.1]
  congr 1
  change (∫ _ : S d, LinearMap.trace ℂ V LinearMap.id ∂area d) / _ = _
  rw [LinearMap.trace_id,integral_const,Measure.toSphere_real_apply_univ]
  simp only [E,finrank_euclideanSpace, Fintype.card_fin,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_natCast]
  have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp

end IndexGeometry.AN10.TorusResidue
