import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfStepPropagation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProjectedFlow
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactOrder
import Mathlib.Topology.UnitInterval
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C06_01
noncomputable section
open TopologicalSpace Set Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.HalfStepPropagation
open RealPrincipal.Geometry ProjectedFlow LocalMapping
open private cutoff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
open private smoothCut transfer from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
variable {n : ℕ} {U : Opens (E n)} {Q : Kernel U} {q : Phase n → ℝ}
  {T : DistributionSpace U →L[ℂ] DistributionSpace U}
  {w : DistributionSpace U} {s : ℝ} {S O W : Set (Phase n)}

private lemma lead (hq : RealHomogeneousOn (puncturedChart U) 1 q)
    (hp : HasPrincipal 1 Q q) :
    ∃ χ, SymbolCutoff χ ∧ CommutatorSquare.Leading 1 Q (fun z => χ z.2 * q z) := by
  classical
  obtain ⟨χ,hχ,_⟩ := cutoff n
  refine ⟨χ,hχ,fun x hx => ?_⟩
  obtain ⟨V,a,b,R,hxV,ha,hb,e⟩ := hp x hx
  have hv : V ≤ U := by obtain ⟨_,⟨h,_⟩,_⟩ := ha; exact h
  let c : Sym n := fun z => χ z.2 * q z
  have hc : ContDiffOn ℝ ∞ c ((V : Set _) ×ˢ univ) := by
    intro z hz
    exact (smoothCut V.isOpen (a := fun z => (q z : ℂ))
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hq.1.mono
        (Set.prod_mono hv Subset.rfl))) hχ hz.1).contDiffWithinAt
  obtain ⟨L,hL⟩ := hχ.2.2
  have aux (m : ℝ) (f g : Sym n) (hf : IsSymbol V m f)
      (hg : ContDiffOn ℝ ∞ g ((V : Set _) ×ˢ univ))
      (eq : ∀ z, z.1 ∈ V → max L R < ‖z.2‖ → g z = f z) : IsSymbol V m g := by
    let d : Sym n := fun z => if z.1 ∈ V then g z else f z
    have ed : EqOn d g ((V : Set _) ×ˢ univ) := fun z hz => ite_eq_left hz.1
    apply Commutator.localSym (a := d) _ ed
    apply transfer V.isOpen (hg.congr ed) hf.2.2 (max L R)
    intro z hz
    unfold d
    split
    · exact eq z ‹_› hz
    · rfl
  have eq (z : Phase n) (hz : z.1 ∈ V) (h : max L R < ‖z.2‖) : c z = b z := by
    obtain ⟨hl,hr⟩ := max_lt_iff.mp h
    exact (show c z = (q z : ℂ) by simp [c,hL _ hl]).trans (e _ hz _ hr).symm
  exact ⟨V,a,hxV,ha,aux _ b c hb.1 hc eq,
    aux _ (a-b) (a-c) hb.2 ((Commutator.localOrder ha).2.1.sub hc)
      (fun z hz h => by simp [eq z hz h])⟩


private lemma negative (h : IsProperPsi 1 Q) (p : HasPrincipal 1 Q q) :
    IsProperPsi 1 (-Q) ∧ HasPrincipal 1 (-Q) (-q) := by
  have hp : HasPrincipal 1 (-Q) (-q) := by
    intro x hx
    obtain ⟨V,a,b,R,hxV,ha,hb,e⟩ := p x hx
    have sa := Commutator.localOrder ha
    have neg {s : ℝ} {f : Sym n} (hs : IsSymbol V s f) : IsSymbol V s (-f) := by
      simpa using Commutator.subSym (Commutator.subSym hs hs) hs
    have z := Commutator.localDifference ha ha (Commutator.subSym sa sa)
    refine ⟨V,-a,-b,R,hxV,?_,⟨neg hb.1,?_⟩,?_⟩
    · simpa using Commutator.localDifference z ha
        (Commutator.subSym (Commutator.subSym sa sa) sa)
    · rw [show -a - -b = -(a-b) by abel]; exact neg hb.2
    · intro y hy ξ hξ
      simp [e y hy ξ hξ]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,hp⟩
  · simpa using Commutator.offSub (Commutator.offSub h.1.1 h.1.1) h.1.1
  · intro x hx
    obtain ⟨V,_,_,_,hxV,⟨L,⟨hv,e⟩,hl⟩,_⟩ := hp x hx
    obtain ⟨W,hw,M,⟨hW,f⟩,g⟩ := Commutator.localRealize hl hxV
    exact ⟨W,hw,M,⟨hW.trans hv,fun φ => (e (extendKernelTest hW φ)).trans (f φ)⟩,g⟩
  · simpa using Commutator.properSub (Commutator.properSub h.2 h.2) h.2

private lemma negAction (h : DualAction Q T) : DualAction (-Q) (-T) := by
  obtain ⟨A,ha,hb⟩ := h
  refine ⟨-A,fun u v => ?_,fun u v => ?_⟩
  · change -kernelAction Q u v = testPairing (-(A v)) u
    rw [ha]
    simp [testPairing,neg_mul,integral_neg]
  · change -(T u v) = u (-(A v))
    rw [hb,map_neg]

private lemma negSource (h : microlocallySobolevOn s (T w) S) :
    microlocallySobolevOn s ((-T) w) S := by
  intro z hz
  obtain ⟨χ,hχ,D,hd,hz',hf⟩ := h z hz
  refine ⟨χ,hχ,D,hd,hz',?_⟩
  have e : localizedFourier ((-T) w) χ = -localizedFourier (T w) χ := rfl
  simpa only [weightedSquareFiniteOn,e,Pi.neg_apply,norm_neg] using hf
open CommutatorSymbols (Box)
variable {V : Set (Box n)} {F : Phase n → Box n}
private lemma nq (h : RealHomogeneousOn W 1 q) : RealHomogeneousOn W 1 (-q) := by
  refine ⟨h.1.neg, fun z hz r hr => ?_⟩
  simp [h.2 z hz r hr]

private lemma rev (h : HamiltonFlowBox U q W V F) :
    HamiltonFlowBox U (-q) W (Neg.neg ⁻¹' V) (-F) := by
  obtain ⟨a,b,c,d,e,f,g,G,i,j,k⟩ := h
  refine ⟨a,b.preimage continuous_neg,nq c,d.neg,fun z hz => ?_,
    fun z hz r hr => by simp [f z hz r hr],fun z hz => ?_,
    fun v => G (-v),i.comp contDiff_neg.contDiffOn (fun _ h => h),fun v hv => ?_,?_⟩
  · simpa using e hz
  · have hn : principalHamiltonField (-q) z = -principalHamiltonField q z := by
      simp [principalHamiltonField,gradient,fderiv_fun_neg]
    rw [hn,fderiv_neg,neg_apply,map_neg,neg_neg,g z hz]
  · obtain ⟨u,v',w⟩ := j (-v) hv
    exact ⟨u,v',by simp [w]⟩
  · intro z hz
    simp [k z hz]

private lemma restrictBox (h : HamiltonFlowBox U q W V F)
    {D : Set (Box n)} (ho : IsOpen D) (hs : D ⊆ V) :
    HamiltonFlowBox U q (W ∩ F ⁻¹' D) D F := by
  obtain ⟨a,b,c,d,e,f,g,G,i,j,k⟩ := h
  refine ⟨⟨d.continuousOn.isOpen_inter_preimage a.1 ho,
    inter_subset_left.trans a.2.1,fun z hz r hr => ⟨a.2.2 _ hz.1 r hr,?_⟩⟩,
    ho,⟨c.1.mono inter_subset_left,fun z hz => c.2 z hz.1⟩,d.mono inter_subset_left,
    fun _ hz => hz.2,fun z hz => f z hz.1,fun z hz => g z hz.1,
    G,i.mono hs,fun v hv => ?_,fun z hz => k z hz.1⟩
  · rw [mem_preimage,f _ hz.1 r hr]; exact hz.2
  · obtain ⟨u,v',w⟩ := j v (hs hv)
    exact ⟨⟨u,by rw [mem_preimage,w]; exact hv⟩,v',w⟩

private lemma transverse (h : HamiltonFlowBox U q W V F)
    {γ : ℝ → Phase n} {d a b : ℝ} (hab : a ≤ b)
    (ht : Trajectory U q d γ (Icc a b)) (hm : MapsTo γ (Icc a b) W) :
    (F (γ b)).2 = (F (γ a)).2 := by
  obtain ⟨hw,_,_,hf,_,he,hder,_⟩ := h
  let P := ContinuousLinearMap.snd ℝ ℝ (CommutatorSymbols.Trans n)
  have H (t : ℝ) (h : t ∈ Icc a b) :
      HasDerivWithinAt (P ∘ F ∘ γ) (0 : CommutatorSymbols.Trans n) (Icc a b) t := by
    have hz := hm h
    have hn : (γ t).2 ≠ 0 := (hw.2.1 hz).2
    have hp : DifferentiableAt ℝ cosphereProjection (γ t) :=
      differentiableAt_fst.prodMk (((differentiableAt_snd.norm ℝ hn).inv
        (norm_ne_zero_iff.mpr hn)).smul differentiableAt_snd)
    have ef : F ∘ cosphereProjection =ᶠ[𝓝 (γ t)] F := by
      filter_upwards [hw.1.mem_nhds hz] with z hZ
      exact he z hZ _ (inv_pos.mpr (norm_pos_iff.mpr (hw.2.1 hZ).2))
    have ep : cosphereProjection (γ t) = γ t := by
      simp [cosphereProjection,(ht t h).2.1]
    have df := (hf.differentiableOn (by simp) _ hz).differentiableAt (hw.1.mem_nhds hz)
    have ec := fderiv_comp (γ t) (show DifferentiableAt ℝ F (cosphereProjection (γ t))
      from ep.symm ▸ df) hp
    rw [ef.fderiv_eq,ep] at ec
    have ea : fderiv ℝ F (γ t) (projectedHamiltonField q (γ t)) = (1,0) := by
      rw [← hder _ hz]
      exact (congrArg (fun f : Phase n →L[ℝ] Box n => f (principalHamiltonField q (γ t))) ec).symm
    have H := P.hasFDerivAt.comp_hasDerivWithinAt t
      (df.hasFDerivAt.comp_hasDerivWithinAt t (ht t h).2.2)
    rw [map_smul,ea,map_smul,show P (1,0) = 0 by rfl,smul_zero] at H
    exact H
  have hh := (convex_Icc a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t h => (H t h).hasFDerivWithinAt) (C := 0) (by intros; simp)
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [zero_mul] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

private lemma rectangle {p : Box n} (h : V ∈ 𝓝 p) :
    ∃ l r D, IsOpen D ∧ p ∈ Ioo l r ×ˢ D ∧ Ioo l r ×ˢ D ⊆ V := by
  obtain ⟨A,hA,B,hB,e⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨l,r,hp,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  exact ⟨l,r,interior B,isOpen_interior,⟨hp,mem_interior_iff_mem_nhds.mpr hB⟩,
    (Set.prod_mono hsub interior_subset).trans e⟩

private def Region (U : Opens (E n)) (q : Phase n → ℝ) (S O : Set (Phase n)) :
    Set (Phase n) := {z | ∃ A, z ∈ A ∧ ConicPhaseOpen U A ∧ A ⊆ S ∧
      ∀ (Q : Kernel U), IsProperPsi 1 Q → HasPrincipal 1 Q q →
        ∀ T, DualAction Q T → ∀ (s : ℝ) (w : DistributionSpace U),
          microlocallySobolevOn s (T w) S → microlocallySobolevOn s w O →
          microlocallySobolevOn s w A}

private lemma conic : ConicPhaseOpen U (Region U q S O) := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,?_,?_⟩
  · rintro z ⟨A,hz,h,e,t⟩
    exact mem_of_superset (h.1.mem_nhds hz) (fun _ hx => ⟨A,hx,h,e,t⟩)
  · rintro z ⟨A,hz,h,_⟩
    exact h.2.1 hz
  · rintro z ⟨A,hz,h,e,t⟩ r hr
    exact ⟨A,h.2.2 _ hz r hr,h,e,t⟩

private def Small (U : Opens (E n)) (W : Set (Phase n)) :=
  ∃ K : Set (E n), IsCompact K ∧ K ⊆ U ∧ MapsTo Prod.fst W K

private lemma cover (box : ProjectedFlow.Expected.box)
    (hq : RealHomogeneousOn (puncturedChart U) 1 q)
    (hs : ConicPhaseOpen U S) {z : Phase n} (hz : z ∈ S) (hn : NonradialAt q z) :
    ∃ W F l r D, z ∈ W ∧ W ⊆ S ∧ Small U W ∧
      HamiltonFlowBox U q W (Ioo l r ×ˢ D) F := by
  obtain ⟨K,hk,hx,hu⟩ := exists_compact_between (isCompact_singleton (x := z.1))
    U.isOpen (singleton_subset_iff.mpr (hs.2.1 hz).1)
  have h : ConicPhaseOpen U (S ∩ Prod.fst ⁻¹' interior K) :=
    ⟨hs.1.inter (isOpen_interior.preimage continuous_fst),inter_subset_left.trans hs.2.1,
      fun x h r hr => ⟨hs.2.2 _ h.1 r hr,h.2⟩⟩
  obtain ⟨W,hw,he,V,F,hb⟩ := box hq _ h z ⟨hz,hx (mem_singleton _)⟩ hn
  obtain ⟨l,r,D,ho,hz',hd⟩ := rectangle (hb.2.1.mem_nhds (hb.2.2.2.2.1 hw))
  exact ⟨W ∩ F ⁻¹' (Ioo l r ×ˢ D),F,l,r,D,⟨hw,hz'⟩,fun _ h => (he h.1).1,
    ⟨K,hk,hu,fun _ h => interior_subset (he h.1).2⟩,restrictBox hb (isOpen_Ioo.prod ho) hd⟩

private lemma along (box : ProjectedFlow.Expected.box)
    (hq : RealHomogeneousOn (puncturedChart U) 1 q) (hs : ConicPhaseOpen U S)
    (extend : ∀ W F l r D, W ⊆ S → Small U W → HamiltonFlowBox U q W (Ioo l r ×ˢ D) F →
      ∀ x ∈ W, ∀ y ∈ W, (F y).2 = (F x).2 → x ∈ Region U q S O → y ∈ Region U q S O)
    {a b d : ℝ} {γ : ℝ → Phase n} (hab : a ≤ b)
    (ht : Trajectory U q d γ (Icc a b)) (ha : γ a ∈ Region U q S O)
    (hm : ∀ t ∈ Icc a b, γ t ∈ S ∧ NonradialAt q (γ t)) : γ b ∈ Region U q S O := by
  choose W F l r D hw he hk hb using fun i : Icc a b =>
    cover box hq hs (hm i i.property).1 (hm i i.property).2
  have hc : Continuous (fun i : Icc a b => γ i) :=
    continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn γ (Icc a b) from
      fun t h => (ht t h).2.2.continuousWithinAt)
  obtain ⟨τ,hτ,mono,⟨N,hN⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun i => (fun j : Icc a b => γ j) ⁻¹' W i)
    (fun i => (hb i).1.1.preimage hc) (fun i _ => mem_iUnion.mpr ⟨i,hw i⟩)
  suffices h : ∀ k, γ (τ k) ∈ Region U q S O by simpa [hN N le_rfl] using h N
  intro k
  induction k with
  | zero => rwa [hτ]
  | succ k ih =>
    obtain ⟨i,hi⟩ := sub k
    have hle : (τ k : ℝ) ≤ τ (k+1) := mono k.le_succ
    have inc := Icc_subset_Icc (τ k).property.1 (τ (k+1)).property.2
    have m : MapsTo γ (Icc (τ k : ℝ) (τ (k+1))) (W i) :=
      fun t h => hi (show (⟨t,inc h⟩ : Icc a b) ∈ Icc (τ k) (τ (k+1)) from ⟨h.1,h.2⟩)
    have tr : Trajectory U q d γ (Icc (τ k : ℝ) (τ (k+1))) := by
      intro t h
      obtain ⟨u,v,p⟩ := ht t (inc h)
      exact ⟨u,v,p.mono inc⟩
    exact extend _ _ _ _ _ (he i) (hk i) (hb i) _ (m (left_mem_Icc.mpr hle))
      _ (m (right_mem_Icc.mpr hle)) (transverse (hb i) hle tr m) ih

private lemma lower {r : ℝ} (hrs : r ≤ s) (h : microlocallySobolevOn s w W) :
    microlocallySobolevOn r w W := by
  intro z hz
  obtain ⟨χ,hχ,D,hd,hz',hf⟩ := h z hz
  refine ⟨χ,hχ,D,hd,hz',?_⟩
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := CompactTransform.localized w χ
  have hr (x : E n) : 1 ≤ rho x := by
    unfold rho
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg ‖x‖]
  have ct : Continuous (fun ξ => rho ξ ^ (2 * r) * ‖localizedFourier w χ ξ‖ ^ 2) :=
    ((show Continuous (rho (n := n)) by unfold rho; fun_prop).rpow_const
      (fun x => Or.inl (zero_lt_one.trans_le (hr x)).ne')).mul (hc.continuous.norm.pow 2)
  apply Integrable.mono' hf ct.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hr x)) _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (hr x)
    (by linarith : 2*r ≤ 2*s)) (sq_nonneg _)

private lemma start (h : Small U W) (hw : ConicPhaseOpen U W) (w : DistributionSpace U) :
    ∃ M : ℕ, microlocallySobolevOn (-(M : ℝ)) w W := by
  obtain ⟨K,hk,hu,hm⟩ := h
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff hk hu
  obtain ⟨M,T,_,hM⟩ := CompactOrder.localized w χ
  have hp := (hM M le_rfl).1.1
  have hi := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  refine ⟨M,fun z hz => ⟨χ,hχ _ (hm hz),{ξ | ξ ≠ 0},⟨isOpen_ne_fun continuous_id
    continuous_const,fun e => e rfl,fun ξ hξ r hr => smul_ne_zero hr.ne' hξ⟩,
    (hw.2.1 hz).2,?_⟩⟩
  apply Integrable.integrableOn
  convert hi using 1
  funext x
  have hx : 0 < rho x := by unfold rho; positivity
  rw [sobolevWeight,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
    mul_pow,mul_comm (2 : ℝ),Real.rpow_mul hx.le,Real.rpow_two]

private lemma step (prop : PropagationEstimate.Expected.propagate)
    (hq : RealHomogeneousOn (puncturedChart U) 1 q)
    (hQ : IsProperPsi 1 Q) (hp : HasPrincipal 1 Q q) (hT : DualAction Q T)
    (hb : HamiltonFlowBox U q W V F)
    {I : Set (Box n)} (hi : IsOpen I) (hu : microlocallySobolevOn s w (W ∩ F ⁻¹' I))
    (ht : microlocallySobolevOn s (T w) W) (hl : microlocallySobolevOn (s-1/2) w W)
    (z : Phase n) (hz : z ∈ W) (u : ℝ) (hI : (u,(F z).2) ∈ I)
    (hs : ∀ t ∈ uIcc u (F z).1, (t,(F z).2) ∈ V) : sobolevRegularAt s w z := by
  rcases le_total u (F z).1 with h|h
  · rw [uIcc_of_le h] at hs
    exact (prop hQ hq (lead hq hp) hb h hs hi hI T hT s w ht hl hu).1 z
      ⟨hz,right_mem_Icc.mpr h,rfl⟩
  · rw [uIcc_of_ge h] at hs
    obtain ⟨hN,hp'⟩ := negative hQ hp
    have hs' : ∀ t ∈ Icc (-u) (-(F z).1), (t,-(F z).2) ∈ Neg.neg ⁻¹' V := by
      intro t ht
      change (-t,- -(F z).2) ∈ V
      rw [neg_neg]
      exact hs _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hi' : (-u,-(F z).2) ∈ Neg.neg ⁻¹' I := by
      change (- -u,- -(F z).2) ∈ I
      simpa using hI
    have hu' : microlocallySobolevOn s w (W ∩ (-F) ⁻¹' (Neg.neg ⁻¹' I)) := by
      rintro x ⟨hx,hx'⟩
      change - -F x ∈ I at hx'
      rw [neg_neg] at hx'
      exact hu x ⟨hx,hx'⟩
    exact (prop hN (nq hq) (lead (nq hq) hp') (rev hb) (neg_le_neg h) hs'
      (hi.preimage continuous_neg) hi' _ (negAction hT) s w (negSource ht) hl hu').1 z
        ⟨hz,right_mem_Icc.mpr (neg_le_neg h),rfl⟩

private lemma iterate (prop : PropagationEstimate.Expected.propagate)
    (hq : RealHomogeneousOn (puncturedChart U) 1 q)
    (hQ : IsProperPsi 1 Q) (hp : HasPrincipal 1 Q q) (hT : DualAction Q T)
    {l r : ℝ} {D : Set (CommutatorSymbols.Trans n)} (hb : HamiltonFlowBox U q W (Ioo l r ×ˢ D) F)
    (hk : Small U W) {I : Set (Box n)} (hi : IsOpen I)
    (hu : microlocallySobolevOn s w (W ∩ F ⁻¹' I))
    (ht : microlocallySobolevOn s (T w) W)
    {u : ℝ} (hx : u ∈ Ioo l r) (hin : ∀ y ∈ D, (u,y) ∈ I) :
    microlocallySobolevOn s w W := by
  obtain ⟨M,hM⟩ := start hk hb.1 w
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(s+M))
  suffices H : ∀ k : ℕ, ∀ t : ℝ, t ≤ s → t ≤ -(M : ℝ) + k/2 →
      microlocallySobolevOn t w W from H N s le_rfl (by linarith)
  intro k
  induction k with
  | zero =>
    intro t _ h
    exact lower (by simpa using h) hM
  | succ k ih =>
    intro t h h' z hz
    push_cast at h'
    have hl := ih (t-1/2) (by linarith) (by linarith)
    have hy := hb.2.2.2.2.1 hz
    exact step prop hq hQ hp hT hb hi (lower h hu) (lower h ht) hl z hz u
      (hin _ hy.2) (fun _ h => ⟨ordConnected_Ioo.uIcc_subset hx hy.1 h,hy.2⟩)

/-- Enlarge the regular region along a coordinate line. The transverse
shrinkage is chosen before the operator, distribution and order. -/
private lemma extendRegion (prop : PropagationEstimate.Expected.propagate)
    (hq : RealHomogeneousOn (puncturedChart U) 1 q)
    (W : Set (Phase n)) (F : Phase n → Box n) (l r : ℝ) (D : Set (CommutatorSymbols.Trans n))
    (hs : W ⊆ S) (hk : Small U W) (hb : HamiltonFlowBox U q W (Ioo l r ×ˢ D) F)
    (x : Phase n) (hx : x ∈ W) (y : Phase n) (hy : y ∈ W)
    (e : (F y).2 = (F x).2) (h : x ∈ Region U q S O) : y ∈ Region U q S O := by
  obtain ⟨A,hxA,ha,_,reg⟩ := h
  obtain ⟨G,hg,_,eg⟩ := hb.2.2.2.2.2.2.2
  let I := (Ioo l r ×ˢ D) ∩ G ⁻¹' A
  have hi : IsOpen I := hg.continuousOn.isOpen_inter_preimage hb.2.1 ha.1
  have fx := hb.2.2.2.2.1 hx
  have fy := hb.2.2.2.2.1 hy
  have hix : F x ∈ I := by
    refine ⟨fx,?_⟩
    rw [mem_preimage,eg x hx]
    exact ha.2.2 _ hxA _ (inv_pos.mpr (norm_pos_iff.mpr (ha.2.1 hxA).2))
  let B := (fun v => ((F x).1,v)) ⁻¹' I
  have ho : IsOpen B := hi.preimage (continuous_const.prodMk continuous_id)
  have sub : B ⊆ D := fun _ h => h.1.2
  have hb' := restrictBox hb (isOpen_Ioo.prod ho) (Set.prod_mono Subset.rfl sub)
  have hby : (F y).2 ∈ B := by rw [e]; exact hix
  refine ⟨W ∩ F ⁻¹' (Ioo l r ×ˢ B),⟨hy,fy.1,hby⟩,hb'.1,inter_subset_left.trans hs,?_⟩
  intro Q hQ hp T hT s w ht hu
  have small : Small U (W ∩ F ⁻¹' (Ioo l r ×ˢ B)) := by
    obtain ⟨K,hk,hu,hm⟩ := hk
    exact ⟨K,hk,hu,fun _ h => hm h.1⟩
  refine iterate prop hq hQ hp hT hb' small hi ?_ (fun _ h => ht _ (hs h.1)) fx.1
    (fun _ h => h)
  rintro z ⟨⟨hz,_⟩,hi'⟩
  apply reg Q hQ hp T hT s w ht hu
  have hG : G (F z) ∈ A := hi'.2
  rw [eg z hz] at hG
  have hn := norm_pos_iff.mpr (hb.1.2.1 hz).2
  simpa [cosphereProjection,smul_inv_smul₀ hn.ne'] using ha.2.2 _ hG _ hn

theorem propagate_conditional (prop : PropagationEstimate.Expected.propagate)
    : Expected.propagate := by
  intro n U q hq S O hs ho
  refine ⟨Region U q S O,conic,?_,?_,?_⟩
  · rintro z ⟨A,hz,_,h,_⟩
    exact h hz
  · intro d _ a b hab γ ht hi hm t h
    have inc := Icc_subset_Icc (le_refl a) h.2
    have tr : Trajectory U q d γ (Icc a t) := by
      intro r hr
      obtain ⟨u,v,p⟩ := ht r (inc hr)
      exact ⟨u,v,p.mono inc⟩
    apply along ProjectedFlow.box hq hs (extendRegion prop hq) h.1 tr _ (fun r hr => hm r (inc hr))
    exact ⟨S ∩ O,⟨(hm a (left_mem_Icc.mpr hab)).1,hi⟩,
      ⟨hs.1.inter ho.1,inter_subset_left.trans hs.2.1,
        fun z hz r hr => ⟨hs.2.2 _ hz.1 r hr,ho.2.2 _ hz.2 r hr⟩⟩,
      inter_subset_left,fun _ _ _ _ _ _ _ _ h _ hz => h _ hz.2⟩
  · rintro Q hQ hp T hT s w ht hu z ⟨A,hz,_,_,reg⟩
    exact reg Q hQ hp T hT s w ht hu z hz

end JointExpansions.AN19.HalfStepPropagation

theorem _root_.«JointExpansions».«AN19».«HalfStepPropagation».«propagate» : _root_.«JointExpansions».«AN19».«HalfStepPropagation».«Expected».«propagate» :=
  @_root_.«JointExpansions».«AN19».«HalfStepPropagation».«propagate_conditional» (@_root_.«JointExpansions».«AN19».«PropagationEstimate».«propagate»)
