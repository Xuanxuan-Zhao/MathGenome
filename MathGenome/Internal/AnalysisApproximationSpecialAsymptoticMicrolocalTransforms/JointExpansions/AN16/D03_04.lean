import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D03_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.WeightedAmplitude
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_02

noncomputable section
open JointExpansions.AN19 TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN16.WeightedHyperplanes
open WeightedAmplitude CompactSymbolTransform AmplitudeReduction
variable {n : ℕ}

private lemma diagonal (w : RadonWeight n) (x ξ : E n) (h : ξ ≠ 0) :
    amp w (x,x,ξ) = (coefficient w x ξ h : ℂ) := by
  simp [amp, h, factor, coefficient, Complex.conj_mul']

private lemma highCut {χ} (hc : EvenCut χ) :
    SymbolCutoff (fun ξ : E n => 1 - radial χ ξ) := by
  obtain ⟨hs,hk,he⟩ := cutoff.2 (n := n) hc
  refine ⟨contDiff_const.sub hs, he.mono fun ξ h => sub_eq_zero.mpr h.symm, ?_⟩
  obtain ⟨R,hR⟩ := hk.isCompact.isBounded.subset_closedBall 0
  refine ⟨R,fun ξ hξ => sub_eq_self.mpr ?_⟩
  by_contra hn
  exact hξ.not_ge (by simpa using hR (subset_tsupport _ hn))

private lemma zeroAmp (m : ℝ) : IsAmplitude Set.univ m (0 : Amplitude n) := by
  refine ⟨isOpen_univ,contDiffOn_const,?_⟩
  have hz (l : List (E n × E n × E n)) : partials l (0 : Amplitude n) = 0 := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      funext z
      change fderiv ℝ (partials l (0 : Amplitude n)) z v = 0
      rw [ih]
      simp
  intro K _ _ L _ _ α γ β
  exact ⟨0,le_rfl,fun x _ y _ ξ => by simp [hz]⟩

private lemma highClassical (w : RadonWeight n) {χ} (hc : EvenCut χ) :
    ClassicalAmplitude Set.univ (1 - (n : ℝ)) (high w χ) := by
  refine ⟨estimates w hc,_,fun j => if j = 0 then amp w else 0,highCut hc,?_,?_⟩
  · intro j
    by_cases hj : j = 0
    · simp only [hj,ite_true,Nat.cast_zero,sub_zero]
      exact ⟨(leading w).1.mono (fun _ h => h.2.2),
        fun x _ y _ => (leading w).2.1 x y⟩
    · simp only [hj, ↓reduceIte]
      exact ⟨contDiffOn_const,by intros; simp⟩
  · intro N hN
    convert zeroAmp (n := n) (1 - (n : ℝ) - N) using 1
    funext z
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)]
    · simp [high]
    · intro j _ hj
      simp [hj]

private lemma principalHigh (w : RadonWeight n) {χ} (hc : EvenCut χ)
    {X : Set (E n)} (hx : IsCompact X)
    (hp : Supported X X (1 - (n : ℝ)) (high w χ))
    {K : Kernel (whole n)}
    (hl : HasLocalLeftSymbol (whole n) (1 - (n : ℝ)) K (symbol (high w χ))) :
    PrincipalHomogeneous Set.univ (1 - (n : ℝ)) (symbol (high w χ))
      (fun z => amp w (z.1,z.1,z.2)) := by
  obtain ⟨ψ,b,hb⟩ := AmplitudeReduction.classical hx hx hp (highClassical w hc)
  refine ⟨ψ,b,hb,?_⟩
  intro x hu ξ hξ
  have ha : Change.PrincipalAt K (1 - (n : ℝ)) x ξ (b 0 (x,ξ)) :=
    ⟨whole n,_,b 0,hu,hl,⟨ψ,b,hb,fun _ _ _ _ => rfl⟩,rfl⟩
  apply tendsto_nhds_unique _ (Change.ray_principal hl hu hξ ha)
  have hr := AmplitudeReduction.expansion hx hx hp 1 Nat.one_pos
  rw [Change.first_remainder,Nat.cast_one] at hr
  have ht := (Change.ray_small (U := whole n) hr hu hξ).add
    (tendsto_const_nhds (x := amp w (x,x,ξ)))
  rw [zero_add] at ht
  obtain ⟨R,hR⟩ := (highCut (n := n) hc).2.2
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_gt_atTop (R/‖ξ‖)] with r hr hl'
  have he := hR (r • ξ) (by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hξ)).mp hl')
  simp only [Change.ray, Pi.sub_apply, high, he, one_mul, (leading w).2.1 x x ξ hξ r hr,
    smul_sub, inv_smul_smul₀ (Real.rpow_pos_of_pos hr _).ne',sub_add_cancel]
private def atlas (n : ℕ) : SmoothAtlas n where
  Base := E n
  Index := Unit
  chart _ := OpenPartialHomeomorph.refl _
  cover _ := ⟨(),Set.mem_univ _⟩
  smooth _ _ := contDiffOn_id

private def line (n : ℕ) : FrameBundle (atlas n) 1 where
  S _ _ _ := 1
  smooth _ _ _ _ := contDiffOn_const
  unit _ _ _ := rfl
  cocycle _ _ _ _ _ _ := one_mul _

private lemma transId (i j : (atlas n).Index) :
    transition (atlas n) i j = id := rfl

private lemma overlapAll (i j : (atlas n).Index) :
    overlap (atlas n) i j = Set.univ := Set.inter_univ _

private def liftKernel (K : Kernel (whole n)) : BundleKernel (line n) (line n) where
  val _ _ _ _ := K
  glue i j k l a b φ _ := by
    refine ⟨fun _ _ => φ,?_,by simp; rfl⟩
    intro c d
    have e (i j : (atlas n).Index) (x : E n) (a b : Fin 1) :
        (line n).S i j x a b = 1 := by
      change (1 : Matrix (Fin 1) (Fin 1) ℂ) a b = 1
      simp [Matrix.one_apply,Subsingleton.elim a b]
    simp [overlapAll,transId,e,absJacobian]
    rfl

private lemma supportLift (K : Kernel (whole n)) :
    bundleKernelSupport (liftKernel K) = kernelSupport K := by
  ext z
  constructor
  · intro h
    refine ⟨⟨Set.mem_univ _,Set.mem_univ _⟩,?_⟩
    rintro ⟨W,⟨ho,hw,he⟩,hz⟩
    exact h ⟨(),(),W,Set.mem_univ _,Set.mem_univ _,ho,hz,hw,fun _ _ => he⟩
  · rintro ⟨_,h⟩ ⟨i,j,W,_,_,ho,hz,hw,he⟩
    exact h ⟨W,⟨ho,hw,he 0 0⟩,hz⟩

private def point (x ξ : E n) (h : ξ ≠ 0) : PuncturedCotangent (atlas n) :=
  ⟨⟨x,⟨fun _ _ => ξ,by intros; simp [cotangentTransition,transId,ContinuousLinearMap.adjoint_id]⟩⟩,fun _ _ => h⟩

private lemma inverse (hinv : MicrolocalInverse.Expected.twoSided)
    {K : Kernel (whole n)} (hp : IsProperPsi (1 - (n : ℝ)) K)
    {x ξ : E n} (hne : ξ ≠ 0) (he : KernelEllipticAt (1 - (n : ℝ)) K (x,ξ)) :
    Incidence.Parametrix K (x,ξ) := by
  have hb : BundleCalculus.Proper (1 - (n : ℝ)) (liftKernel K) := by
    refine ⟨?_,fun _ _ _ _ => hp.1.1,fun _ _ _ => hp.1⟩
    unfold BundleProperlySupported
    rw [supportLift]
    exact ⟨fun C hc => (hp.2 C (Set.subset_univ _) hc).1,
      fun C hc => (hp.2 C (Set.subset_univ _) hc).2⟩
  obtain ⟨V,a,hl,ha⟩ := he
  have he' : BundleEllipticAt (1 - (n : ℝ)) (liftKernel K) (point x ξ hne) :=
    ⟨(),Set.mem_univ _,V,(fun z _ _ => a z),le_top,fun _ _ => hl,Conic.scalar.mp ha⟩
  obtain ⟨G,hG,hz,B,hB,_,L,R,hL,hR,hr,_⟩ := hinv hb he'
  rw [neg_sub] at hB
  exact ⟨atlas n,(),fun _ => rfl,rfl,line n,liftKernel K,B,fun _ _ _ _ => rfl,
    HEq.rfl,hB,G,hG,⟨point x ξ hne,hz,Set.mem_univ _,rfl⟩,L,R,hL,hR,hr⟩

private lemma properNormal (w : RadonWeight n)
    {T : WeightedAdjoint.Obj n →L[ℂ] WeightedAdjoint.Data n} (ht : WeightedAdjoint.normal w T)
    {K : Kernel (whole n)} (hk : ∀ φ, K φ = normalPair w φ) : ProperlySupported K := by
  obtain ⟨D,M,L,hD,_,he,hb,_⟩ := ht
  have hs : kernelSupport K ⊆ D ×ˢ D := by
    intro z hz
    by_contra hn
    refine hz.2 ⟨(D ×ˢ D)ᶜ,⟨(hD.prod hD).isClosed.isOpen_compl,
      fun _ _ => ⟨Set.mem_univ _,Set.mem_univ _⟩,?_⟩,hn⟩
    intro φ hφ
    let f : C(E n × E n,ℂ) := ⟨φ,φ.continuous⟩
    have h := hb f 0 le_rfl (by
      intro x hx y hy
      have h0 : φ (x,y) = 0 := by
        by_contra ha
        exact hφ (subset_tsupport φ ha) ⟨hx,hy⟩
      change ‖φ (x,y)‖ ≤ 0
      simp [h0])
    rw [hk,show normalPair w φ = L f from (he f).2.symm]
    simpa using h
  have hc : IsCompact (kernelSupport K) := by
    apply (hD.prod hD).of_isClosed_subset _ hs
    unfold kernelSupport
    apply IsClosed.sdiff
    · exact isClosed_univ.prod isClosed_univ
    · exact isOpen_sUnion fun _ h => h.1
  intro C _ hC
  exact ⟨hc.inter_right (hC.isClosed.preimage continuous_fst),
    hc.inter_right (hC.isClosed.preimage continuous_snd)⟩

theorem inversion_conditional :
    Expected.inversion := by
  intro n w
  obtain ⟨T,hT,ht⟩ := WeightedAdjoint.result w
  obtain ⟨χ,hc⟩ := cutoff.1
  obtain ⟨Q,hQ,eq⟩ := WeightedAmplitude.result w hc
  let f := offset w χ 1
  have hf : ContDiff ℝ ∞ f := low w hc
  let K := ProperCalculus.smoothKernel (whole n) f + Q
  have hk (φ : KernelTest (whole n)) : K φ = normalPair w φ := by
    rw [eq]
    exact congrArg (· + Q φ) (ProperCalculus.smoothKernel_apply hf.contDiffOn φ)
  obtain ⟨X,hX,hx⟩ := (leading w).2.2
  have hp : Supported X X (1 - (n : ℝ)) (high w χ) :=
    ⟨WeightedAmplitude.estimates w hc,fun x y ξ h => hx x y ξ (right_ne_zero_of_mul h)⟩
  let a := symbol (high w χ)
  obtain ⟨_,_,hs,_,hact⟩ := CompactSymbolTransform.reduction hX hX hp
  have hl : HasLocalLeftSymbol (whole n) (1 - (n : ℝ)) K a := by
    obtain ⟨A,hA,_⟩ := KernelLimit.distributionLimit
      (KernelLimit.leftAmplitude (U := whole n) hs)
    have e : Q = A := by
      apply Change.tensorDetermines n Q A
      intro u v
      exact (hact Q hQ u v).trans (KernelLimit.agreement hs hA u v).symm
    refine ⟨K,⟨le_rfl,fun _ => rfl⟩,hs,Q,e.symm ▸ hA,f,hf.contDiffOn,?_⟩
    intro φ
    unfold K
    rw [add_sub_cancel_right]
    exact ProperCalculus.smoothKernel_apply hf.contDiffOn φ
  have hoff : SmoothOffDiagonal K := by
    obtain ⟨g,hg,eg,_⟩ := KernelLimit.regular hp.1 hQ
    refine ⟨fun z => f z + g z,hf.contDiffOn.add hg,?_⟩
    intro φ hφ
    rw [hk,eq,eg φ hφ]
    change kernelPairing f φ + kernelPairing g φ = _
    unfold kernelPairing
    simp only [add_mul]
    exact (integral_add (Change.pairing_int (Change.off_open (whole n)) hf.contDiffOn φ hφ)
      (Change.pairing_int (Change.off_open (whole n)) hg φ hφ)).symm
  have hpsi := Change.psi_of_left hoff (fun _ h => ⟨whole n,a,h,hl⟩)
  have hprop := properNormal w ht hk
  have hpr := principalHigh w hc hX hp hl
  obtain ⟨ψ,b,hb,_⟩ := id hpr
  refine ⟨T,K,hT,ht,hk,⟨hpsi,hprop⟩,⟨hpsi,fun _ h => ⟨whole n,h,a,hl,ψ,b,hb⟩⟩,?_⟩
  intro x ξ hξ
  refine ⟨⟨whole n,a,_,Set.mem_univ _,hl,hpr,(diagonal w x ξ hξ).symm⟩,?_⟩
  intro hpos
  apply inverse MicrolocalInverse.twoSided ⟨hpsi,hprop⟩ hξ
  refine ⟨whole n,a,hl,(Conic.scalarPrincipal hpr (x,ξ) (Set.mem_univ _) hξ).mpr ?_⟩
  exact (diagonal w x ξ hξ).trans_ne (Complex.ofReal_ne_zero.mpr hpos.ne')

end JointExpansions.AN16.WeightedHyperplanes

theorem _root_.«JointExpansions».«AN16».«WeightedHyperplanes».«inversion» : _root_.«JointExpansions».«AN16».«WeightedHyperplanes».«Expected».«inversion» :=
  @_root_.«JointExpansions».«AN16».«WeightedHyperplanes».«inversion_conditional»
