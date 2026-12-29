import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.InverseTest
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Regularity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.NormalAgreement
import MathGenome.Internal.LinearPDE.P201.Elliptic.DirichletResolvent
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open MeasureTheory P201Specs P201Specs.NormalTrace P201.GreenConstruction
open scoped Matrix.Norms.Elementwise ENNReal
namespace FourVolumes.EQ01.InverseTest
open FluxProduct.Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
variable {n m : ℕ} {Ω : Domain n}

private lemma liftMap {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (j : F →L[ℝ] Y) (hj : Function.Injective j) (a : E →L[ℝ] Y)
    (h : ∀ x, ∃ y, j y = a x) : ∃ b : E →L[ℝ] F, ∀ x, j (b x) = a x := by
  choose b hb using h
  let l : E →ₗ[ℝ] F := {
    toFun := b
    map_add' := fun x y => hj (by rw [hb, map_add, map_add, hb, hb])
    map_smul' := fun c x => hj (by simp only [hb, map_smul, RingHom.id_apply]) }
  have hc : Continuous l := by
    apply l.continuous_of_isClosed_graph
    have he : (l.graph : Set (E × F)) = {p | a p.1 = j p.2} := by
      ext p
      change p.2 = b p.1 ↔ a p.1 = j p.2
      rw [← hb, hj.eq_iff, eq_comm]
    rw [he]
    exact isClosed_eq (a.continuous.comp continuous_fst) (j.continuous.comp continuous_snd)
  exact ⟨⟨l,hc⟩,hb⟩

private abbrev Iden (n : ℕ) : Dirichlet.MatrixField n := fun _ => 1

private lemma lap (u : H ℝ Ω 1) :
    distributionLaplacian (regularDistribution Ω (hUnderlying Ω 1 u)) =
    ∑ i, distributionDerivative {i} (regularDistribution Ω (hFirstDerivative u i)) := by
  apply Finset.sum_congr rfl
  intro i _
  have he := P201.hilbertDerivativeDistribution Ω 1 u
    (⟨{i}, by simp⟩ : P102.U4.SobolevIndex n 1)
  change distributionDerivative {i} (regularDistribution Ω (hUnderlying Ω 1 u)) =
    regularDistribution Ω (hFirstDerivative u i) at he
  rw [← he]
  exact P102.U4.derivative_add n ℝ Ω {i} {i} _

private lemma graph (u : H10 ℝ Ω) (f : Lp ℝ Ω 2) :
    HasLaplacian Ω u.val (-f) ↔ Dirichlet.Solves Ω (Iden n) (pivot Ω f) u.val := by
  rw [← P201.DirichletResolvent.distribution_iff_solves Ω (Iden n)
    (memLp_top_const _)]
  change distributionLaplacian (regularDistribution Ω (hUnderlying Ω 1 u.val)) =
    regularLpMap Ω (-f) ↔ negativeDivergenceDistribution Ω (flux (Iden n) u.val) = regularLpMap Ω f
  rw [lap, map_neg, ← neg_eq_iff_eq_neg]
  simp [negativeDivergenceDistribution, Iden, Matrix.one_apply]

private lemma onto (u : H10 ℝ Ω) (w : H ℝ Ω 2)
    (hw : hUnderlying Ω 2 w = hZeroUnderlying Ω u) : ∃ f : Lp ℝ Ω 2,
    HasLaplacian Ω u.val (-f) := by
  obtain ⟨z,v,hz,hv⟩ := h2_h1_gradient_classes Ω w
  have e : z = u.val := P201.hilbertUnderlyingInjective Ω 1 (hz.trans hw)
  subst z
  refine ⟨-(∑ i, hFirstDerivative (v i) i), ?_⟩
  change distributionLaplacian (regularDistribution Ω (hUnderlying Ω 1 u.val)) =
    regularLpMap Ω (- -∑ i, hFirstDerivative (v i) i)
  rw [neg_neg, lap, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ∀ i, hUnderlying Ω 1 (v i) = hFirstDerivative u.val i at hv
  rw [← hv]
  exact P201.hilbertDerivativeDistribution Ω 1 (v i) ⟨{i},by simp⟩

private lemma elliptic (Ω : Domain n) : Dirichlet.Elliptic Ω (Iden n) 1 := by
  filter_upwards with x ξ
  rw [one_mul, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp [Iden, Matrix.one_apply]

private lemma smooth (Ω : Domain n) (i j : Fin n) :
    Spatial.Spec.CkUpToBoundary Ω 1 (fun x => Iden n x i j) := by
  refine ⟨contDiffOn_const, continuousOn_const, fun α _ => ⟨_, ?_, Set.eqOn_refl _ _⟩⟩
  exact (P102.U4.partialWord_contDiffOn
    (⟨Set.univ, isOpen_univ⟩ : Domain n) (N := α.card)
    (f := fun x => Iden n x i j) contDiffOn_const
    (α.sort (· ≤ ·)) 0 (by simp)).continuousOn.mono (Set.subset_univ _)

private lemma regular {Ω : Domain (m+1)}
    (hb : Bornology.IsBounded (Ω : Set (Space (m+1)))) (hc : HasCkBoundary Ω 2)
    (T : Lp ℝ Ω 2 →L[ℝ] H10 ℝ Ω)
    (ht : ∀ f, Dirichlet.Solves Ω (Iden (m+1)) (pivot Ω f) (T f).val)
    (f : Lp ℝ Ω 2) :
    (∃ w, hUnderlying Ω 2 w = hZeroUnderlying Ω (T f)) ∧
    ∀ i, ∃ v, hUnderlying Ω 1 v = hFirstDerivative (T f).val i := by
  have hell (x : Space (m+1)) (_ : x ∈ Ω) (ξ : Space (m+1)) :
      1 * ‖ξ‖ ^ 2 ≤ inner ℝ (Regularity.Spec.act (Iden (m+1) x) ξ) ξ := by
    have e : Regularity.Spec.act (Iden (m+1) x) ξ = ξ := by
      ext i
      simp [Iden, Matrix.one_apply]
    rw [e, real_inner_self_eq_norm_sq, one_mul]
  obtain ⟨_,_,h⟩ := Regularity.converse Ω hb hc _ (smooth Ω) 1 one_pos hell
  have weak (v : H10 ℝ Ω) :
      (∫ x in Ω, inner ℝ (flux (Iden _) (T f).val x) (hGradient v.val x)) =
      ∫ x in Ω, f x * hZeroUnderlying Ω v x := by
    refine Eq.trans ?_ ((ht f v).trans (P201.pivotPairing Ω f v))
    have hg : ⇑(hGradient v.val) =ᵐ[domainMeasure Ω]
        fun x => WithLp.toLp 2 (fun i => hFirstDerivative v.val i x) := MemLp.coeFn_toLp _
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    simp [Iden, Matrix.one_apply]
  obtain ⟨_,w,F,_,hw,_,hF,_⟩ := h (T f) f weak
  refine ⟨⟨w,hw⟩,fun i => ⟨F i, Lp.ext ?_⟩⟩
  refine (hF i).trans (Filter.Eventually.of_forall fun x => ?_)
  simp [Iden, Matrix.one_apply]

private def derivMap (Ω : Domain n) (i : Fin n) : H10 ℝ Ω →L[ℝ] Lp ℝ Ω 2 :=
  ((PiLp.proj 2 _ ⟨{i}, by simp⟩).comp (hilbertSubmodule ℝ Ω 1).subtypeL).comp
    (hZeroSubmodule ℝ Ω).subtypeL

theorem inverse : Spec.inverse := by
  intro m Ω hb hc
  obtain ⟨T,ht,hu⟩ := P201.DirichletResolvent.variational_inverse (by omega : 1 ≤ m+1)
    Ω hb (Iden _) (memLp_top_const _) 1 one_pos (elliptic Ω)
  have hr := regular hb hc T ht
  obtain ⟨R,hR⟩ := liftMap (hUnderlying Ω 2) (P201.hilbertUnderlyingInjective Ω 2)
    ((hZeroUnderlying Ω).comp T) (fun f => (hr f).1)
  choose G hG using fun i => liftMap (hUnderlying Ω 1) (P201.hilbertUnderlyingInjective Ω 1)
    ((derivMap Ω i).comp T) (fun f => (hr f).2 i)
  have eqv (f : Lp ℝ Ω 2) (u : H10 ℝ Ω) :
      HasLaplacian Ω u.val (-f) ↔ u = T f := (graph u f).trans (hu f u)
  refine ⟨T,R,G,hR,hG,eqv,?_,?_⟩
  · intro u w hw
    obtain ⟨f,hf⟩ := onto u w hw
    have he := ((eqv f u).mp hf).symm
    refine ⟨f,⟨he, P201.hilbertUnderlyingInjective Ω 2
      ((hR f).trans ((congrArg (hZeroUnderlying Ω) he).trans hw.symm))⟩,?_⟩
    intro g hg
    have hg' := (eqv g u).mpr hg.1.symm
    apply neg_injective
    apply P102.U4.regularLp_injective Ω 2
    exact Eq.trans (Eq.symm hg') hf
  intro h D
  let B := fun i => (Trace.inclusion Ω h).comp (D.trace.comp (G i))
  refine ⟨(∑ i, ‖B i‖) + 1, by positivity, ?_⟩
  intro ν hν f
  have hm (i) := trace_mul_normal_memLp Ω h ν hν (D.trace (G i f)) i
  let b := fun i => (hm i).toLp _
  have he (i) : ⇑(b i) =ᵐ[boundaryMeasure Ω] fun x => B i f x * ν x i :=
    (hm i).coeFn_toLp
  refine ⟨∑ i, b i, ?_, ?_⟩
  · calc
      _ ≤ ∑ i, ‖b i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖B i‖ * ‖f‖ := by
        apply Finset.sum_le_sum
        intro i _
        refine le_trans ?_ ((B i).le_opNorm f)
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [he i, geometric_normal_component_le Ω ν hν i] with x hx hn
        rw [hx,norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hn
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  · refine (Lp.coeFn_fun_finsetSum Finset.univ b).trans ?_
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i

end FourVolumes.EQ01.InverseTest
