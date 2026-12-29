import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D04_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseRecursion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_04
noncomputable section
open Set hiding pair_comm
open Filter Topology MeasureTheory JointExpansions.AN16
namespace JointExpansions.AN19.WeightedNormal
open Conic LineAdjoint LocalMapping InverseRecursion
open private constant from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseRecursion
variable {n : ℕ}
local notation "X" => E n × E n
local notation "Ω" => (⊤ : TopologicalSpace.Opens (E n))
private def UniformOn (a : Bookkeeping.Mat n 1 1) (S : Set (X)) : Prop :=
  ∃ G, OpenCone univ G ∧ S ⊆ G ∧
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ z ∈ G, R ≤ ‖z.2‖ →
      LeastSingularValueGe (a z) (c * rho z.2 ^ (-1 : ℝ))

private lemma uniformPatch {a : Bookkeeping.Mat n 1 1} {S : Set (X)}
    (hs : IsCompact S) (he : ∀ z ∈ S, MatrixEllipticAt univ (-1) a z) :
    UniformOn a S := by
  apply hs.induction_on (p := UniformOn a)
  · exact ⟨∅,⟨isOpen_empty,by simp⟩,le_rfl,1,1,one_pos,one_pos,by simp⟩
  · rintro s t h ⟨G,hg,ht,hb⟩
    exact ⟨G,hg,h.trans ht,hb⟩
  · rintro s t ⟨G,hg,hs,c,R,hc,hr,hb⟩ ⟨H,hh,ht,d,T,hd,ht',hb'⟩
    refine ⟨G ∪ H,⟨hg.1.union hh.1,?_⟩,union_subset_union hs ht,
      min c d,max R T,lt_min hc hd,hr.trans_le (le_max_left _ _),?_⟩
    · rintro z (hz|hz)
      · exact ⟨trivial,(hg.2 z hz).2.1,fun r h => Or.inl ((hg.2 z hz).2.2 r h)⟩
      · exact ⟨trivial,(hh.2 z hz).2.1,fun r h => Or.inr ((hh.2 z hz).2.2 r h)⟩
    · intro z hz h v hv
      have hp : 0 ≤ rho z.2 ^ (-1 : ℝ) := by unfold rho; positivity
      rcases hz with hz|hz
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans
          (hb z hz (le_max_left _ _ |>.trans h) v hv)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans
          (hb' z hz (le_max_right _ _ |>.trans h) v hv)
  · intro z hz
    obtain ⟨_,G,⟨hg,hz'⟩,h⟩ := he z hz
    exact ⟨G,mem_nhdsWithin_of_mem_nhds (hg.1.mem_nhds hz'),G,hg,le_rfl,h⟩

open private peq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail

private lemma rapidRays {d : Sym n} (hd : IsSymbol univ 0 d)
    {G : Set (X)} (hg : OpenCone univ G)
    (he : ∀ N : ℕ, 1 ≤ N → ∃ e : Sym n, IsSymbol univ (-(N : ℝ)) e ∧
      ∃ R : ℝ, ∀ z ∈ G, ‖z.2‖ = 1 → ∀ t : ℝ, R < t →
        d =ᶠ[𝓝 (z.1,t • z.2)] e) : RapidOnCone univ G d := by
  refine ⟨⟨0,hd⟩,hg,?_⟩
  intro s hs K D hk hD h1 hsub α β
  obtain ⟨N,hn⟩ := exists_nat_gt (-s)
  have hn' : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  obtain ⟨e,he',R,hR⟩ := he N hn'
  obtain ⟨C,hc,bc⟩ := he'.2.2 K (subset_univ _) hk α β
  obtain ⟨A,ha,ba⟩ := hd.2.2 K (subset_univ _) hk α β
  let M := Real.sqrt (1 + R^2) ^ (-s)
  refine ⟨max C (A*M),hc.trans (le_max_left _ _),?_⟩
  intro x hx v hv t ht
  let b : ℝ := ↑(∑ i, β i : ℕ)
  have hp : 1 ≤ rho (t • v) := by unfold rho; apply Real.le_sqrt_of_sq_le; nlinarith
  have hp' := zero_lt_one.trans_le hp
  by_cases h : R < t
  · have eq : mixed α β d (x,t • v) = mixed α β e (x,t • v) :=
      (peq (hR (x,v) (hsub ⟨hx,hv⟩) (h1 v hv) t h) _).self_of_nhds
    rw [eq]
    exact (bc x hx _).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hp (sub_le_sub (by linarith : -(N : ℝ) ≤ s) le_rfl))
      (Real.rpow_nonneg hp'.le _) (hc.trans (le_max_left _ _)))
  have hm : rho (t • v) ^ (-s) ≤ M := by
    apply Real.rpow_le_rpow hp'.le _ (by linarith)
    unfold rho
    rw [norm_smul,Real.norm_of_nonneg ht.le,h1 v hv,mul_one]
    apply Real.sqrt_le_sqrt
    gcongr
    exact le_of_not_gt h
  apply (ba x hx (t • v)).trans
  rw [show (0:ℝ) - b = -s + (s-b) by ring,Real.rpow_add hp',← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hm ha).trans
    (le_max_right _ _)) (Real.rpow_nonneg hp'.le _)

open private pairCLM pair_apply pair_comm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

private lemma negativeId :
    ∃ J : Kernel Ω, IsProperPsi 0 J ∧ HasLocalLeftSymbol Ω 0 J (fun _ => -1) ∧
      ∀ u v, kernelAction J u v = -testPairing u v := by
  have hs : IsSymbol (Ω : Set (E n)) 0 (fun _ => -1) := constant isOpen_univ _
  have hp := KernelLimit.leftAmplitude (U := Ω) hs
  obtain ⟨J,hJ,_⟩ := KernelLimit.distributionLimit hp
  obtain ⟨g,hg,he,_⟩ := KernelLimit.regular hp hJ
  have act (u v : TestSpace Ω) : kernelAction J u v = -testPairing u v := by
    obtain ⟨g',hg'⟩ := (FourierScale.schwartz
      (n := n) (u.hasCompactSupport.toSchwartzMap u.contDiff)).1
    change ⇑g' = fourier u at hg'
    have ig : Integrable (fourier u) := hg' ▸ g'.integrable
    have hf := FourierScale.l1 (n := n) u
      (u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)
    have e : Op (fun _ => -1) u = ⇑(-u) := by
      funext x
      change _ = -u x
      rw [(hf.2.2.2 ig).2 x u.continuous.continuousAt]
      simp [Op,inverseFourier,integral_neg]
    rw [KernelLimit.agreement hs hJ,e,← pair_apply,← pair_apply,map_neg]
  let T := -(ContinuousLinearMap.id ℂ (TestSpace Ω))
  have ctrl : Composition.Controlled T := by
    intro C hC hc
    refine ⟨C,hC,hc,fun u hu => ?_⟩
    change tsupport (-⇑u) ⊆ C
    rwa [tsupport_neg]
  refine ⟨J,⟨⟨⟨g,hg,he⟩,fun x hx => ⟨Ω,hx,J,⟨le_rfl,fun _ => rfl⟩,_,hp,hJ⟩⟩,
    Composition.proper_of_actions ctrl ctrl ?_ ?_⟩,
    ⟨J,⟨le_rfl,fun _ => rfl⟩,hs,J,hJ,?_⟩,act⟩
  · intro u v
    change _ = testPairing ⇑(-u) v
    rw [act,← pair_apply,← pair_apply,map_neg]
  · intro u v
    change _ = testPairing ⇑(-v) u
    rw [act,← pair_apply,← pair_apply,map_neg,pair_comm]
  · rw [sub_self]
    exact ⟨fun _ => 0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩

private lemma errorAction {K B M J : Kernel Ω} {N T}
    (hn : DualAction K N) (ht : DualAction B T)
    (hm : ProperCalculus.ProductKernel B K M)
    (hj : ∀ u v, kernelAction J u v = -testPairing u v) :
    DualAction (M+J) (T.comp N - ContinuousLinearMap.id ℂ _) := by
  obtain ⟨P,L,hL,prod⟩ := hm
  obtain ⟨A,ha,ea⟩ := hn
  obtain ⟨D,hd,ed⟩ := ht
  refine ⟨A.comp D - ContinuousLinearMap.id ℂ _,?_,?_⟩
  · intro u v
    change kernelAction M u v + kernelAction J u v = testPairing ⇑(A (D v) - v) u
    rw [prod,hd,hj,← pair_apply,← pair_apply,← pair_apply,map_sub]
    rw [pair_comm (D v),pair_apply,← hL.1,ha,← pair_apply,pair_comm u,sub_eq_add_neg]
  · intro f v
    change T (N f) v - f v = f (A (D v) - v)
    rw [ed,ea,map_sub]

private lemma enlarge {S H : Set (X)} (hs : IsCompact S)
    (hn : ∀ z ∈ S, ‖z.2‖ = 1) (ho : IsOpen H) (hsub : S ⊆ H) :
    ∃ L G : Set (X), IsCompact L ∧ (∀ z ∈ L, ‖z.2‖ = 1) ∧ L ⊆ H ∧
      OpenCone univ G ∧ S ⊆ G ∧ ∀ z ∈ G, ‖z.2‖ = 1 → z ∈ L := by
  obtain ⟨W,hw,hsw,hwh⟩ := exists_compact_between hs ho hsub
  let G : Set (X) := {z | z.2 ≠ 0 ∧ (z.1,unitDir z.2) ∈ interior W}
  have sub (z : X) (h : ‖z.2‖ = 1) : unitDir z.2 = z.2 := by simp [unitDir,h]
  refine ⟨W ∩ {z | ‖z.2‖ = 1},G,
    hw.inter_right (isClosed_eq continuous_snd.norm continuous_const),
    fun z h => h.2,inter_subset_left.trans hwh,⟨?_,?_⟩,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hc : ContinuousAt (fun p : X => (p.1,unitDir p.2)) z :=
      continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀
        (norm_ne_zero_iff.mpr hz.1)).smul continuousAt_snd)
    exact inter_mem (continuousAt_snd.eventually_ne hz.1)
      (hc (isOpen_interior.mem_nhds hz.2))
  · intro z hz
    refine ⟨trivial,hz.1,fun t ht => ⟨smul_ne_zero ht.ne' hz.1,?_⟩⟩
    simpa only [unitScale z.2 ht] using
      (show (z.1,unitDir z.2) ∈ interior W from hz.2)
  · intro z hz
    exact ⟨norm_ne_zero_iff.mp (by rw [hn z hz]; norm_num),
      by rw [sub z (hn z hz)]; exact hsw hz⟩
  · intro z hz h
    have e := hz.2
    rw [sub z h] at e
    exact ⟨interior_subset e,h⟩

private lemma reconstruct (wf : OperatorAction.Expected.wavefront)
    {K : Kernel Ω} {a : Sym n} {N} {w : Weight n}
    (hk : IsProperPsi (-1) K) (ha : HasLocalLeftSymbol Ω (-1) K a)
    (hv : ∀ z, VisibleAt w z → KernelEllipticAt (-1) K z)
    (hn : DualAction K N) : Reconstruction w N := by
  intro P C hC closed conic visibleOn
  let S := (C ×ˢ Metric.sphere (0 : E n) 1) ∩ (P ∪ {z | z.2 = 0})
  have hs : IsCompact S :=
    (hC.prod (isCompact_sphere (0 : E n) 1)).inter_right closed
  have h1 (z : X) (hz : z ∈ S) : ‖z.2‖ = 1 := mem_sphere_zero_iff_norm.mp hz.1.2
  have vis (z : X) (hz : z ∈ S) : VisibleAt w z := by
    refine visibleOn z (hz.2.resolve_right ?_) hz.1.1
    exact norm_ne_zero_iff.mp (by rw [h1 z hz]; norm_num)
  let A : Bookkeeping.Mat n 1 1 := fun z _ _ => a z
  have hA : EntrywiseSym (IsSymbol univ (-1)) A := fun _ _ => localOrder ha
  have hell (z) (hz : z ∈ S) : MatrixEllipticAt univ (-1) A z :=
    scalar.mp ((representative ha z trivial).2.mp (hv z (vis z hz)))
  obtain ⟨H,ho,hsub,hbd⟩ := uniformPatch hs hell
  obtain ⟨L,G,hl,hl1,hlh,hg,hsg,hgl⟩ := enlarge hs h1 ho.1 hsub
  have patch : InverseRecursion.Patch univ (-1) A L :=
    ⟨isOpen_univ,hA,hl,hl1,H,ho,hlh,hbd⟩
  obtain ⟨b,_,hb,_,est,_⟩ := inverses patch
  let f : Sym n := fun z => b z 0 0
  have hf : IsSymbol (Ω : Set (E n)) 1 f := by
    simpa only [neg_neg] using! hb.1 0 0
  obtain ⟨χ,hχ⟩ := ProperAction.cutoff Ω
  obtain ⟨B,_,hB,left⟩ := ProperAction.quantize hf χ hχ
  have loc : HasLocalLeftSymbol Ω 1 B f := ⟨B,⟨le_rfl,fun _ => rfl⟩,left⟩
  obtain ⟨M,prod,hM,_,sym⟩ := Composition.composition hB hk
  obtain ⟨c,hc,exp,_,_⟩ := sym Ω f a loc ha
  rw [add_neg_cancel] at hc hM exp
  obtain ⟨J,hJ,lj,act⟩ := negativeId (n := n)
  have hE : IsProperPsi 0 (M+J) :=
    ⟨Composition.psi_add hM.1 hJ.1,Composition.proper_add hM.2 hJ.2⟩
  have le := Composition.local_add hc lj
  have rapid : RapidOnCone univ G (c + fun _ => -1) := by
    apply rapidRays (localOrder le) hg
    intro k hk'
    obtain ⟨e,he,R,hR⟩ := est k hk'
    have hr := exp k hk'
    rw [zero_sub] at hr
    refine ⟨_,Composition.symbol_add (U := Ω) hr (he 0 0),R,?_⟩
    intro z hz hz1 t ht
    filter_upwards [hR z (hgl z hz hz1) t ht] with y hy
    have eq := congrArg (fun m : Matrix (Fin 1) (Fin 1) ℂ => m 0 0) hy
    simp only [Pi.sub_apply,productSum,Fin.sum_univ_one,Matrix.sub_apply,
      Pi.one_apply,Matrix.one_apply_eq] at eq
    change CompactComposition.expansion f a k y - 1 = e y 0 0 at eq
    simp only [Pi.add_apply,Pi.sub_apply,← eq]
    ring
  obtain ⟨T,hT⟩ := (wf hB).1
  refine ⟨G,hg,?_,B,hB,T,hT,?_⟩
  · intro z hz hx
    obtain ⟨v,r,hr,eq,_⟩ := visibleOn z hz hx
    have nz : z.2 ≠ 0 := by
      rw [eq]
      exact smul_ne_zero hr.ne' (norm_ne_zero_iff.mp
        (by rw [mem_sphere_zero_iff_norm.mp v.property]; norm_num))
    have pos := norm_pos_iff.mpr nz
    have hu : (z.1,unitDir z.2) ∈ S :=
      ⟨⟨hx,mem_sphere_zero_iff_norm.mpr (unitNorm nz)⟩,
        Or.inl (conic z hz _ (inv_pos.mpr pos))⟩
    have ray := (hg.2 _ (hsg hu)).2.2 _ pos
    simpa only [unitDir,smul_inv_smul₀ pos.ne',Prod.mk.eta] using ray
  intro u z hz bad
  have mem := ((wf hE).2 _ (errorAction hn hT prod act) 0 u).2.1 bad
  exact mem.2.2.2 ⟨Ω,0,_,G,le,hz,rapid⟩

theorem localInversion_conditional (wf : OperatorAction.Expected.wavefront) :
    Expected.localInversion := by
  intro k hk w
  obtain ⟨χ,K,p,_,_,act,hc,hp,ha,_,ell⟩ := visibility.2.2 hk w
  have proper : IsProperPsi (-1) K := ⟨hc.1,hp⟩
  obtain ⟨N,hn⟩ := (wf proper).1
  have hv : ∀ z, VisibleAt w z → KernelEllipticAt (-1) K z := by
    rintro ⟨x,ξ⟩ ⟨v,r,hr,hξ,hθ⟩
    change ξ = r • v.val at hξ
    subst ξ
    exact (ell x v r hr).2.mpr hθ
  refine ⟨K,proper,act,N,hn,?_,reconstruct wf proper
    ⟨K,⟨le_rfl,fun _ => rfl⟩,ha⟩ hv hn⟩
  intro z hz s f
  have e := ((wf proper).2 N hn s f).2.2 z (hv z hz) |>.1
  have nz : z.2 ≠ 0 := by
    obtain ⟨v,r,hr,eq,_⟩ := hz
    rw [eq]
    exact smul_ne_zero hr.ne' (norm_ne_zero_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp v.property]; norm_num))
  apply not_iff_not.mp
  simpa [sobolevWavefrontSet,nz,sub_neg_eq_add] using e.symm

end JointExpansions.AN19.WeightedNormal

theorem _root_.«JointExpansions».«AN19».«WeightedNormal».«localInversion» : _root_.«JointExpansions».«AN19».«WeightedNormal».«Expected».«localInversion» :=
  @_root_.«JointExpansions».«AN19».«WeightedNormal».«localInversion_conditional» (@_root_.«JointExpansions».«AN19».«OperatorAction».«wavefront»)
