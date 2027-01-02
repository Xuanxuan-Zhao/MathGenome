import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceEstimate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceDensity
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FourierSobolev.P102.U4.SobolevSpace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSlice
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 3000000

/-- Recenter the implicit function theorem at every nearby solution.
This obtains a common open neighborhood of smoothness for all orders. -/
theorem smoothImplicit {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace U] [CompleteSpace V] [CompleteSpace W]
    {f : U × V → W} (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0)
    (hi : ((fderiv ℝ f 0).comp (.inr ℝ U V)).IsInvertible) :
    ∃ l : U → V, l 0 = 0 ∧ (∀ᶠ b in 𝓝 0, ContDiffAt ℝ ∞ l b) ∧
      (∀ᶠ b in 𝓝 0, f (b,l b) = 0) ∧
      ∀ᶠ z in 𝓝 (0 : U × V), f z = 0 ↔ l z.1 = z.2 := by
  have h : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let l := h.implicitFunction hn hi
  have e : l 0 = 0 := h.implicitFunction_apply_self hn hi
  have sol : ∀ᶠ b in 𝓝 0, f (b,l b) = 0 :=
    (h.eventually_apply_implicitFunction hn hi).mono fun _ eq => eq.trans hz
  have uniq : ∀ᶠ z in 𝓝 (0 : U × V), f z = 0 ↔ l z.1 = z.2 := by
    rw [← hz]
    exact h.eventually_apply_eq_iff_implicitFunction hn hi
  refine ⟨l,e,?_,sol,uniq⟩
  have tl : Tendsto l (𝓝 0) (𝓝 0) := e ▸
    (show ContinuousAt l 0 from (h.contDiffAt_implicitFunction hn hi).continuousAt).tendsto
  have graph : Tendsto (fun b => (b,l b)) (𝓝 0) (𝓝 (0 : U × V)) :=
    tendsto_id.prodMk_nhds tl
  have tc : Continuous (fun z => (fderiv ℝ f z).comp (.inr ℝ U V)) :=
    (hf.continuous_fderiv hn).clm_comp continuous_const
  filter_upwards [sol,graph.eventually uniq.eventually_nhds,
    graph.eventually (tc.continuousAt.tendsto.eventually hi.eventually_nhds)] with b hb hu inv
  have d : ContDiffAt ℝ ∞ f (b,l b) := hf.contDiffAt
  let k := d.implicitFunction hn inv
  have ek : k b = l b := d.implicitFunction_apply_self hn inv
  have tk : Tendsto k (𝓝 b) (𝓝 (l b)) := by
    rw [← ek]
    exact (d.contDiffAt_implicitFunction hn inv).continuousAt
  apply (d.contDiffAt_implicitFunction hn inv).congr_of_eventuallyEq
  filter_upwards [(tendsto_id.prodMk_nhds tk).eventually hu,
    d.eventually_apply_implicitFunction hn inv] with x hx he
  exact hx.mp (he.trans hb)

theorem gaugePartial {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : U × V → U) (S : U →L[ℝ] W) (D : V →L[ℝ] U)
    (sm : ContDiff ℝ ∞ T) (lin : (fderiv ℝ T 0).comp (.inr ℝ U V) = D)
    (inv : (S.comp D).IsInvertible) :
    ((fderiv ℝ (S ∘ T) 0).comp (.inr ℝ U V)).IsInvertible := by
  rw [fderiv_comp _ S.differentiableAt (sm.differentiable (by simp) _),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_assoc,lin]
  exact inv

variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Presentation B p}
  {g : RiemannianMetric M} {a : Forms P} (m : Model P g a)

theorem Model.slice : Slice P m := by
  let : CompleteSpace m.C := m.closedC.isComplete.completeSpace_coe
  let : CompleteSpace m.L := m.closedL.isComplete.completeSpace_coe
  let : CompleteSpace m.Y := m.closedY.isComplete.completeSpace_coe
  have hz : (m.S ∘ m.T) 0 = 0 := by
    change m.S (m.T (0,0)) = 0
    rw [m.identity,map_zero]
  have hi := gaugePartial m.T m.S m.D m.smooth m.linearization m.inverse
  obtain ⟨l,e,hl,sol,uniq⟩ := smoothImplicit (m.S.contDiff.comp m.smooth) hz hi
  refine ⟨l,e,hl,?_,uniq⟩
  have tl : Tendsto l (𝓝 0) (𝓝 0) := by
    simpa only [e] using hl.self_of_nhds.continuousAt.tendsto
  exact sol.and ((tendsto_id.prodMk_nhds tl).eventually m.action)

/-- Local factorization at parallel gauges, in the form needed for uniqueness.
The perpendicular log is taken before the stabilizer factor. -/
def Separation : Prop :=
  ∀ v, Transports P a a v → Parallel P a v →
    ∃ k : Maps P → m.L, Tendsto k (𝓝 v) (𝓝 0) ∧
      ∀ᶠ u in 𝓝 v, Gauges P.pieces u →
        (k u = 0 → Transports P a a u) ∧
        ∀ b c : m.C, Transports P (a + b.val) (a + c.val) u →
          m.S c = 0 → m.S (m.T (b,k u)) = 0

theorem Model.localQuotient (lim : StrongLimits P a) (sep : Separation m) :
    LocalQuotient P m := by
  obtain ⟨l,_,_,_,uniq⟩ := m.slice
  unfold LocalQuotient
  by_contra hn
  obtain ⟨z,hz,bad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  simp only [not_forall] at bad
  have fail (j : ℕ) : ∃ u, m.S (z j).1 = 0 ∧ m.S (z j).2 = 0 ∧
      Transports P (a + (z j).1.val) (a + (z j).2.val) u ∧ ¬Transports P a a u := by
    obtain ⟨b,c,u,t,h⟩ := bad j
    exact ⟨u,b,c,t,h⟩
  choose u hu using fail
  have base {b : ℕ → m.C} (hb : Tendsto b atTop (𝓝 0)) :
      Tendsto (fun j => a + (b j).val) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      ((continuous_subtype_val.tendsto _).comp hb)
  obtain ⟨v,s,hs,ht,hv,hp⟩ := lim _ _ u (base hz.fst_nhds) (base hz.snd_nhds)
    (fun j => ⟨(m.forms _).mp (z j).1.property,(m.forms _).mp (z j).2.property,
      (hu j).2.2.1⟩)
  obtain ⟨k,hk,he⟩ := sep v hv hp
  have tb : Tendsto (fun j => (z (s j)).1) atTop (𝓝 (0 : m.C)) :=
    hz.fst_nhds.comp hs.tendsto_atTop
  obtain ⟨j,hj,h0,h1⟩ := ((ht.eventually he).and
    (((tb.prodMk_nhds (tendsto_const_nhds (x := (0 : m.L)))).eventually uniq).and
      ((tb.prodMk_nhds (hk.comp ht)).eventually uniq))).exists
  obtain ⟨hb,hc,tr,no⟩ := hu (s j)
  obtain ⟨ker,transfer⟩ := hj tr.1
  apply no
  apply ker
  exact (h1.mp (transfer _ _ tr hc)).symm.trans (h0.mp (by
    change m.S (m.T ((z (s j)).1,0)) = 0
    rw [m.identity,hb]))

/-- The identification equation before differentiating once more. -/
theorem Transports.cov_eq {b c : Forms P} {u : Maps P} (h : Transports P b c u)
    (a : Forms P) (i : Fin P.n) (k : I) :
    ∀ᵐ x ∂μ, cov P a u i k x =
      value (u i) x * (value (c i k) x - value (a i k) x) -
        (value (b i k) x - value (a i k) x) * value (u i) x := by
  filter_upwards [h.1.1 i,h.2 i] with x hx ht
  unfold cov
  rw [ht k,mul_sub,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,
    (G.unitary _ hx).2,one_mul,one_mul,sub_mul]
  abel

open private fixedParallel zeroData from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceEnergy

theorem Transports.parallel {u : Maps P} (h : Transports P a a u) : Parallel P a u :=
  fixedParallel P a u h

def PrecompactAt (P : Presentation B p) (a : Forms P) :=
  ∀ (b c : ℕ → Forms P) (u : ℕ → Maps P),
    Tendsto b atTop (𝓝 a) → Tendsto c atTop (𝓝 a) →
    (∀ j, Connections P.pieces (b j) ∧ Connections P.pieces (c j) ∧
      Transports P (b j) (c j) (u j)) →
    ∃ (v : Maps P) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 v)

theorem strongLimits_of_precompact (act : SmoothAction P.pieces)
    (chart : SmoothChart P.pieces) (pre : PrecompactAt P a) : StrongLimits P a := by
  intro b c u hb hc tr
  obtain ⟨v,s,hs,hv⟩ := pre b c u hb hc tr
  obtain ⟨one,mul,inv,T,_,_,sm,_,_,_,action,_⟩ := act
  have hg : Gauges P.pieces v :=
    chart.1.mem_of_tendsto hv (Eventually.of_forall fun j => (tr (s j)).2.2.1)
  have ht : Tendsto (c ∘ s) atTop (𝓝 (T (a,v))) := by
    refine ((sm.continuous.tendsto (a,v)).comp
      ((hb.comp hs.tendsto_atTop).prodMk_nhds hv)).congr' ?_
    filter_upwards with j
    funext i
    have e := action (b (s j)) (u (s j)) i
    have f := (tr (s j)).2.2.2 i
    exact e.unique f
  have eq := tendsto_nhds_unique ht (hc.comp hs.tendsto_atTop)
  have stab : Transports P a a v := by
    refine ⟨hg,fun i => ?_⟩
    have hi := action a v i
    rw [eq] at hi
    exact hi
  exact ⟨v,s,hs,hv,stab,stab.parallel⟩

open private inModel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

theorem background_exists {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (P : Presentation B q) {A : ASD.Loc M r 1} (h : PrincipalConnection B A) :
    ∃ a, Background P A a :=
  inModel A P h

theorem perturbations (ha : Connections P.pieces a) :
    ∃ C : Submodule ℝ (Forms P), IsClosed (C : Set (Forms P)) ∧
      ∀ b, b ∈ C ↔ Connections P.pieces (a + b) := by
  obtain ⟨cl,aff⟩ := connectionModel P.pieces
  let C : Submodule ℝ (Forms P) := {
    carrier := {b | Connections P.pieces (a + b)}
    zero_mem' := by simpa using ha
    add_mem' := by
      intro b c hb hc
      change Connections P.pieces (a + (b + c))
      have h := aff (a+b) a (a+c) 1 hb ha hc
      rw [one_smul,add_sub_cancel_left,← add_assoc,add_comm b a,add_assoc] at h
      exact h
    smul_mem' := by
      intro s b hb
      change Connections P.pieces (a + s • b)
      have h := aff (a+b) a a s hb ha ha
      rw [add_sub_cancel_left,add_comm] at h
      exact h }
  exact ⟨C,cl.preimage (continuous_const.add continuous_id),fun _ => Iff.rfl⟩

/-- Compactness of the rescaled sequence suffices. The auxiliary norm
can be the Lᵖ norm of the zeroth component, bounded by unitarity. -/
theorem unscale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (N : E → ℝ) (nc : Continuous N)
    (pos : ∀ x, N x = 0 → x = 0)
    (hom : ∀ (t : ℝ) (x : E), N (t • x) = |t| * N x)
    (bd : ∃ C, ∀ j, |N (u j)| ≤ C)
    (pre : ∀ t : ℕ → ℝ, (∀ j, ‖t j • u j‖ ≤ 1) →
      ∃ (v : E) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (fun j => t (s j) • u (s j)) atTop (𝓝 v)) :
    ∃ (v : E) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 v) := by
  let t := fun j => (1 + ‖u j‖)⁻¹
  have ht (j : ℕ) : 0 < t j := by unfold t; positivity
  have iden (j : ℕ) : t j + ‖t j • u j‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (ht j)]
    calc
      _ = t j * (1 + ‖u j‖) := by rw [mul_add,mul_one]
      _ = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨v,s,hs,hv⟩ := pre t (fun j => by linarith [iden j,ht j])
  have htend : Tendsto (t ∘ s) atTop (𝓝 (1 - ‖v‖)) := by
    refine (tendsto_const_nhds.sub hv.norm).congr' (Eventually.of_forall fun j => ?_)
    change 1 - ‖t (s j) • u (s j)‖ = t (s j)
    linarith [iden (s j)]
  have nz : 1 - ‖v‖ ≠ 0 := by
    intro h
    rw [h] at htend
    obtain ⟨C,hC⟩ := bd
    have he : Tendsto (fun j => N (t (s j) • u (s j))) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun j => ?_) (show Tendsto (fun j => t (s j) * C) atTop (𝓝 0) by
        simpa using htend.mul_const C)
      rw [hom,Real.norm_eq_abs,abs_mul,abs_abs,abs_of_pos (ht _)]
      exact mul_le_mul_of_nonneg_left (hC _) (ht _).le
    have e := pos v (tendsto_nhds_unique ((nc.tendsto v).comp hv) he)
    simp [e] at h
  refine ⟨(1 - ‖v‖)⁻¹ • v,s,hs,((htend.inv₀ nz).smul hv).congr' ?_⟩
  exact Eventually.of_forall fun j => inv_smul_smul₀ (ht (s j)).ne' _

theorem graphLimit {k : ℕ} (u : ℕ → W Ω p k)
    (h : ∀ α, ∃ z, Tendsto (fun j => sobolevDerivative (u j) α) atTop (𝓝 z)) :
    ∃ w, Tendsto u atTop (𝓝 w) := by
  choose z hz using h
  let e := (PiLp.continuousLinearEquiv 1 ℂ
    (fun _ : SobolevIndex 4 k => DomainLp ℂ Ω p)).symm
  have t : Tendsto (fun j => (u j).val) atTop (𝓝 (e z)) :=
    (e.continuous.tendsto z).comp (tendsto_pi_nhds.mpr hz)
  have mem := (sobolevSubmodule_isClosed (𝕜 := ℂ) Ω k p).mem_of_tendsto t
    (Eventually.of_forall fun j => (u j).property)
  exact ⟨⟨e z,mem⟩,tendsto_subtype_rng.mpr t⟩

theorem rellichFamily {ι : Type} [Fintype ι] (hp : p ≠ ⊤)
    (u : ι → ℕ → W Ω p 1) (bd : ∀ i, Bornology.IsBounded (Set.range (u i))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∃ z,
      Tendsto (fun j => sobolevUnderlying (u i (s j))) atTop (𝓝 z) := by
  obtain ⟨e,he⟩ := GaugeBallGeometry.ballGeometry 0 1 one_pos
  obtain ⟨L,_,rep,cp⟩ := Rellich.same_exponent 3 e Ω he ℂ p hp
  let K := fun i => closure (L '' Set.range (u i))
  have compact : IsCompact (Set.pi Set.univ K) := isCompact_univ_pi fun i => cp _ (bd i)
  let f := fun j i => L (u i j)
  have mem (j : ℕ) : f j ∈ Set.pi Set.univ K :=
    fun i _ => subset_closure ⟨_,Set.mem_range_self j,rfl⟩
  obtain ⟨v,_,s,hs,hv⟩ := compact.tendsto_subseq mem
  refine ⟨s,hs,fun i => ⟨v i,((tendsto_pi_nhds.mp hv) i).congr' ?_⟩⟩
  exact Eventually.of_forall fun j => Lp.ext (rep _)

open private decomposeIndex from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
abbrev lower (p : ℝ≥0∞) [Fact (1 ≤ p)] := jetPart Ω p (zeroSobolevIndex 4 1)

theorem liftLimit (u : ℕ → W Ω p 2)
    (lo : ∃ w, Tendsto (fun j => lower p (u j)) atTop (𝓝 w))
    (hi : ∀ i, ∃ w, Tendsto (fun j => jetPart Ω p (firstIndex i) (u j)) atTop (𝓝 w)) :
    ∃ w, Tendsto u atTop (𝓝 w) := by
  apply graphLimit
  intro α
  rcases decomposeIndex α with rfl | ⟨i,β,h⟩
  · obtain ⟨w,hw⟩ := lo
    refine ⟨sobolevUnderlying w,?_⟩
    have t := ((sobolevUnderlyingCLM (𝕜 := ℂ) Ω 1 p).continuous.tendsto w).comp hw
    change Tendsto (fun j => sobolevUnderlying (jetPart Ω p (zeroSobolevIndex 4 1) (u j)))
      atTop (𝓝 (sobolevUnderlying w)) at t
    simp only [jetPart_value] at t
    exact t
  · obtain ⟨w,hw⟩ := hi i
    have e : α = jetSum β (firstIndex i) := Subtype.ext h
    rw [e]
    exact ⟨sobolevDerivative w β,((PiLp.proj (𝕜 := ℂ) 1 (fun _ : SobolevIndex 4 1 =>
      DomainLp ℂ Ω p) β).continuous.tendsto w.val).comp
        ((continuous_subtype_val.tendsto w).comp hw)⟩

theorem lowerCompact {ι : Type} [Fintype ι] (hp : p ≠ ⊤)
    (u : ι → ℕ → W Ω p 2) (bd : ∀ i, Bornology.IsBounded (Set.range (u i))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∃ z,
      Tendsto (fun j => lower p (u i (s j))) atTop (𝓝 z) := by
  let f := fun (i : ι × SobolevIndex 4 1) => jetPart Ω p i.2 ∘ u i.1
  have b (i) : Bornology.IsBounded (Set.range (f i)) := by
    unfold f
    rw [Set.range_comp]
    exact (jetPart Ω p i.2).lipschitzWith.isBounded_image (bd _)
  obtain ⟨s,hs,h⟩ := rellichFamily hp f b
  refine ⟨s,hs,fun i => graphLimit _ fun α => ?_⟩
  obtain ⟨z,hz⟩ := h (i,α)
  refine ⟨z,hz.congr' (Eventually.of_forall fun j => ?_)⟩
  change sobolevUnderlying (jetPart Ω p α (u i (s j))) =
    sobolevDerivative (u i (s j)) (jetSum α (zeroSobolevIndex 4 1))
  simp [jetPart_value,jetSum,zeroSobolevIndex]

abbrev ProductMap (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  W Ω p 2 →L[ℂ] W Ω p 1 →L[ℂ] W Ω p 1

def IsProduct (F : ProductMap p) := ∀ u v, sobolevUnderlying (F u v) =ᵐ[μ]
    fun x => sobolevUnderlying u x * sobolevUnderlying v x

theorem lowerRep (u : W Ω p 2) : sobolevUnderlying (lower p u) = sobolevUnderlying u := by
  unfold lower
  rw [jetPart_value]
  rfl

theorem productVanish {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (F : E →L[ℂ] H →L[ℂ] H)
    (u : ℕ → E) (b : ℕ → H) (a : H) (bd : ∀ j, ‖u j‖ ≤ 1) (hb : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun j => F (u j) (b j - a)) atTop (𝓝 0) := by
    have t : Tendsto (fun j => ‖F‖ * ‖b j - a‖) atTop (𝓝 0) := by
      simpa using ((hb.sub tendsto_const_nhds).norm.const_mul ‖F‖ :
        Tendsto (fun j => ‖F‖ * ‖b j - a‖) atTop (𝓝 (‖F‖ * ‖a-a‖)))
    refine squeeze_zero_norm (fun j => ?_) t
    refine ((F (u j)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (F.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (bd j))

theorem productLimit {F : ProductMap p} (hf : IsProduct F)
    (u : ℕ → W Ω p 2) (b : ℕ → W Ω p 1) (a : W Ω p 1)
    (bd : ∀ j, ‖u j‖ ≤ 1) (hu : ∃ w, Tendsto (fun j => lower p (u j)) atTop (𝓝 w))
    (hb : Tendsto b atTop (𝓝 a))
    (ha : ∃ v : W Ω p 2, sobolevUnderlying v = sobolevUnderlying a) :
    ∃ w, Tendsto (fun j => F (u j) (b j)) atTop (𝓝 w) := by
  obtain ⟨v,hv⟩ := ha
  obtain ⟨w,hw⟩ := hu
  have eq (j) : F (u j) a = F v (lower p (u j)) := by
    apply sobolevUnderlying_injective Ω 1 p
    apply Lp.ext
    filter_upwards [hf (u j) a,hf v (lower p (u j))] with x h k
    rw [h,k,hv,lowerRep,mul_comm]
  have zero := productVanish F u b a bd hb
  refine ⟨0 + F v w,(zero.add (((F v).continuous.tendsto w).comp hw)).congr' ?_⟩
  filter_upwards with j
  change F (u j) (b j - a) + F v (lower p (u j)) = _
  rw [← eq,map_sub,sub_add_cancel]

open private smoothSecond smoothPart from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

theorem Background.lift {A : ASD.Loc M r 1} (ha : Background P A a)
    (hA : PrincipalConnection B A) (i : Fin P.n) (k : I) (l m : Fin r) :
    ∃ v : W Ω p 2, sobolevUnderlying v = sobolevUnderlying (a i k l m) := by
  obtain ⟨v,hv⟩ := smoothSecond p Ω (U := ⟨(P.patch i).D,(P.patch i).openD⟩)
    (isCompact_closedBall 0 1) Metric.ball_subset_closedBall (P.patch i).large _
    (smoothPart A (P.patch i) hA k l m)
  refine ⟨v,Lp.ext ?_⟩
  filter_upwards [hv,ha.2 i k] with x hx he
  exact hx.trans (congrArg (fun z : Mat r => z l m) he.symm)

theorem Transports.jet_eq {b c : Forms P} {u : Maps P} (h : Transports P b c u)
    {F : ProductMap p} (hf : IsProduct F) (i : Fin P.n) (k : I) (l m : Fin r) :
    jetPart Ω p (firstIndex k) (u i l m) =
      (∑ n, F (u i l n) (c i k n m)) - ∑ n, F (u i n m) (b i k l n) := by
  let V := sobolevUnderlyingCLM (𝕜 := ℂ) Ω 1 p
  apply sobolevUnderlying_injective Ω 1 p
  change _ = V (_ - _)
  rw [jetPart_value,map_sub,map_sum,map_sum]
  apply Lp.ext
  filter_upwards [h.cov_eq b i k,
    Lp.coeFn_sub (∑ n, V (F (u i l n) (c i k n m))) (∑ n, V (F (u i n m) (b i k l n))),
    Lp.coeFn_fun_finsetSum Finset.univ (fun n => V (F (u i l n) (c i k n m))),
    Lp.coeFn_fun_finsetSum Finset.univ (fun n => V (F (u i n m) (b i k l n))),
    ae_all_iff.mpr (fun n => hf (u i l n) (c i k n m)),
    ae_all_iff.mpr (fun n => hf (u i n m) (b i k l n))] with x hx hm hs ht hv hw
  rw [hm,Pi.sub_apply,hs,ht]
  unfold cov at hx
  rw [sub_self,zero_mul,sub_zero,mul_sub] at hx
  have hmat := eq_sub_of_add_eq hx
  rw [sub_sub_sub_cancel_right] at hmat
  have e := congrArg (fun z : Mat r => z l m) hmat
  simp only [Matrix.of_apply,Matrix.sub_apply,Matrix.mul_apply,value] at e
  change _ = (∑ n, sobolevUnderlying (F (u i l n) (c i k n m)) x) -
    ∑ n, sobolevUnderlying (F (u i n m) (b i k l n)) x
  simp only [hv,hw]
  exact e.trans (congrArg (_ - ·) (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)))

theorem Transports.scaledJet {b c : Forms P} {u : Maps P} (h : Transports P b c u)
    {F : ProductMap p} (hf : IsProduct F) (i : Fin P.n) (k : I) (l m : Fin r) (t : ℝ) :
    jetPart Ω p (firstIndex k) ((t • u) i l m) =
      (∑ n, F ((t • u) i l n) (c i k n m)) - ∑ n, F ((t • u) i n m) (b i k l n) := by
  simp only [Pi.smul_apply,ContinuousLinearMap.map_smul_of_tower,smul_apply,
    ← Finset.smul_sum,← smul_sub,h.jet_eq hf]

def raw (u : Maps P) : Data P := fun i l m => sobolevUnderlying (u i l m)

theorem raw_bound (u : ℕ → Maps P) (hu : ∀ j, Gauges P.pieces (u j)) :
    ∃ C, ∀ j, |‖raw (u j)‖| ≤ C := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_ball (x := (0 : X)) (r := 1)).measure_lt_top.ne
  let f : Mat r → Fin r → Fin r → ℂ := fun z i j => z i j
  have fc : Continuous f := by unfold f; fun_prop
  obtain ⟨C,hC⟩ := G.compact.exists_bound_of_continuousOn fc.continuousOn
  have cp := (norm_nonneg _).trans (hC _ G.one)
  refine ⟨(measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * C,fun j => ?_⟩
  rw [abs_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m =>
    Lp.norm_le_of_ae_bound cp ?_
  filter_upwards [(hu j).1 i] with x hx
  exact (norm_le_pi_norm (f (value (u j i) x) l) m).trans
    ((norm_le_pi_norm (f (value (u j i) x)) l).trans (hC _ hx))

theorem unscaleGauges (u : ℕ → Maps P) (hu : ∀ j, Gauges P.pieces (u j))
    (pre : ∀ t : ℕ → ℝ, (∀ j, ‖t j • u j‖ ≤ 1) →
      ∃ (v : Maps P) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (fun j => t (s j) • u (s j)) atTop (𝓝 v)) :
    ∃ (v : Maps P) (s : ℕ → ℕ), StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 v) := by
  refine unscale u (fun v => ‖raw v‖) ?_ ?_ ?_ (raw_bound u hu) pre
  · refine Continuous.norm (continuous_pi fun i => continuous_pi fun l => continuous_pi fun m => ?_)
    exact (sobolevUnderlyingCLM (𝕜 := ℂ) Ω 2 p).continuous.comp
      ((continuous_apply m).comp ((continuous_apply l).comp (continuous_apply i)))
  · intro v hv
    have e := norm_eq_zero.mp hv
    funext i l m
    apply sobolevUnderlying_injective Ω 2 p
    exact congrFun (congrFun (congrFun e i) l) m
  · intro t v
    change ‖t • raw v‖ = _
    rw [norm_smul,Real.norm_eq_abs]

theorem scaledCompact (hp : p ≠ ⊤) {F : ProductMap p} (hf : IsProduct F)
    {A : ASD.Loc M r 1} (ha : Background P A a) (hA : PrincipalConnection B A)
    (b c : ℕ → Forms P) (u : ℕ → Maps P) (hb : Tendsto b atTop (𝓝 a))
    (hc : Tendsto c atTop (𝓝 a)) (tr : ∀ j, Transports P (b j) (c j) (u j))
    (t : ℕ → ℝ) (ht : ∀ j, ‖t j • u j‖ ≤ 1) :
    ∃ (v : Maps P) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun j => t (s j) • u (s j)) atTop (𝓝 v) := by
  let w := fun j => t j • u j
  have bd (i : Fin P.n) (l m : Fin r) (j : ℕ) : ‖w j i l m‖ ≤ 1 :=
    (norm_le_pi_norm (w j i l) m).trans ((norm_le_pi_norm (w j i) l).trans
      ((norm_le_pi_norm (w j) i).trans (ht j)))
  let fam := fun (d : Fin P.n × Fin r × Fin r) j => w j d.1 d.2.1 d.2.2
  have bnd (d) : Bornology.IsBounded (Set.range (fam d)) := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset ?_
    rintro _ ⟨j,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bd _ _ _ _
  obtain ⟨s,hs,lo⟩ := lowerCompact hp fam bnd
  have prod (d : ℕ → Forms P) (hd : Tendsto d atTop (𝓝 a)) (i : Fin P.n) (k : I)
      (l m x y : Fin r) : ∃ z, Tendsto (fun j =>
        F (w (s j) i l m) (d (s j) i k x y)) atTop (𝓝 z) := by
    refine productLimit hf _ _ (a i k x y) (fun j => bd i l m (s j)) (lo (i,l,m)) ?_
      (ha.lift hA i k x y)
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (hd.comp hs.tendsto_atTop) i) k) x) y
  have each (i : Fin P.n) (l m : Fin r) : ∃ z, Tendsto (fun j =>
      w (s j) i l m) atTop (𝓝 z) := by
    refine liftLimit _ (lo (i,l,m)) fun k => ?_
    choose x hx using fun n => prod c hc i k l n n m
    choose y hy using fun n => prod b hb i k n m l n
    refine ⟨(∑ n, x n) - ∑ n, y n,?_⟩
    refine ((tendsto_finsetSum _ fun n _ => hx n).sub
      (tendsto_finsetSum _ fun n _ => hy n)).congr' ?_
    exact Eventually.of_forall fun j => ((tr (s j)).scaledJet hf i k l m (t (s j))).symm
  choose v hv using each
  exact ⟨v,s,hs,tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l =>
    tendsto_pi_nhds.mpr fun m => hv i l m⟩

theorem strongLimits {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {P : Presentation B q} {a : Forms P} {A : ASD.Loc M r 1}
    (ha : Background P A a) (hA : PrincipalConnection B A) : StrongLimits P a := by
  obtain ⟨act,chart,_⟩ := ballModel 0 1 one_pos q hq h4 r P.n G P.pieces
  apply strongLimits_of_precompact act chart
  intro b c u hb hc tr
  obtain ⟨e,he⟩ := GaugeBallGeometry.ballGeometry 0 1 one_pos
  obtain ⟨F,hF⟩ := gaugeMultiplication e Ω he q hq h4
  exact unscaleGauges u (fun j => (tr j).2.2.1)
    (scaledCompact ENNReal.coe_ne_top (F := F) hF ha hA b c u hb hc fun j => (tr j).2.2)

/-- Reduction to the relative adjoint, inverse, exponential action and
separation of the parallel parameters in a fixed presentation. -/
theorem relativeSlice_of_model
    (build : ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
      (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
      (dim : M.dim = 4) (A : ASD.Loc M r 1), ASD.AntiSelfDual B g o dim A →
      ∀ (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
      ∀ (P : Presentation B q) (a : Forms P), Background P A a →
      ∃ m : Model P g a, Separation m) : result := by
  intro M hM r G B g o dim A asd q _ hq h4
  obtain ⟨P⟩ := exists_presentation hM dim B q hq h4
  obtain ⟨a,ha⟩ := background_exists P asd.1
  have lim := strongLimits hq h4 ha asd.1
  obtain ⟨m,sep⟩ := build hM B g o dim A asd q hq h4 P a ha
  exact ⟨P,a,ha,lim,m,m.slice,m.localQuotient lim sep⟩

/-- Remove the lower-order term from an elliptic estimate by compactness.
Only density of the range, e.g. from smooth solvability, is needed here. -/
theorem inverseOfEstimate {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z]
    [CompleteSpace E] [CompleteSpace H] (T : E →L[ℝ] H) (J : E → Z)
    (inj : ∀ x, T x = 0 → x = 0) (dense : DenseRange T)
    (compact : ∀ x : ℕ → E, (∀ j, ‖x j‖ ≤ 1) → ∃ s : ℕ → ℕ,
      StrictMono s ∧ CauchySeq (fun j => J (x (s j))))
    (est : ∃ C : ℝ, ∀ x y, dist x y ≤ C * (dist (T x) (T y) + dist (J x) (J y))) :
    T.IsInvertible := by
  obtain ⟨C,hC⟩ := est
  have anti : ∃ K, AntilipschitzWith K T := by
    rw [antilipschitzWith_iff_exists_mul_le_norm]
    by_contra! h
    obtain ⟨δ,_,hpos,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have pick (j : ℕ) : ∃ x, ‖x‖ = 1 ∧ ‖T x‖ < δ j := by
      obtain ⟨x,hx⟩ := h (δ j) (hpos j)
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr (by intro e; simp [e] at hx)
      refine ⟨‖x‖⁻¹ • x,?_,?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
      · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
          inv_mul_lt_iff₀ hn,mul_comm]
        exact hx
    choose x hx htx using pick
    have tx : Tendsto (fun j => T (x j)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => (htx j).le) ht
    obtain ⟨s,hs,hj⟩ := compact x (fun j => (hx j).le)
    have ts := tx.comp hs.tendsto_atTop
    have cx : CauchySeq (x ∘ s) := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0] at hj ⊢
      have ct := cauchySeq_iff_tendsto_dist_atTop_0.mp ts.cauchySeq
      exact squeeze_zero (fun _ => dist_nonneg) (fun _ => hC _ _)
        (by simpa using (ct.add hj).const_mul C)
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete cx
    have ev := inj v (tendsto_nhds_unique ((T.continuous.tendsto v).comp hv) ts)
    have eq : ‖v‖ = 1 := tendsto_nhds_unique hv.norm
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (hx (s j)).symm))
    simp [ev] at eq
  obtain ⟨K,hK⟩ := anti
  have sur : Function.Surjective T := fun y => by
    have h := dense y
    rwa [(hK.isClosed_range T.uniformContinuous).closure_eq] at h
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hK.injective)
    (LinearMap.range_eq_top.mpr sur),rfl⟩

theorem laplacianInverse (hp : p ≠ ⊤) (L : Submodule ℝ (Maps P))
    (Y : Submodule ℝ (Data P)) (cl : IsClosed (L : Set (Maps P)))
    (cy : IsClosed (Y : Set (Data P))) (T : L →L[ℝ] Y)
    (inj : ∀ x, T x = 0 → x = 0) (dense : DenseRange T)
    (est : ∃ C : ℝ, ∀ x : L, ‖x‖ ≤ C * (‖T x‖ + ‖raw x.val‖)) :
    T.IsInvertible := by
  let : CompleteSpace L := cl.isComplete.completeSpace_coe
  let : CompleteSpace Y := cy.isComplete.completeSpace_coe
  refine inverseOfEstimate (E := ↥L) (H := ↥Y) (Z := Data P) T (fun x : L => raw x.val) inj dense ?_ ?_
  · intro u hu
    let f := fun (d : Fin P.n × Fin r × Fin r) j =>
      lower p ((u j).val d.1 d.2.1 d.2.2)
    have bd (d) : Bornology.IsBounded (Set.range (f d)) := by
      have b : Bornology.IsBounded (Set.range (fun j => (u j).val d.1 d.2.1 d.2.2)) := by
        refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset ?_
        rintro _ ⟨j,rfl⟩
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (norm_le_pi_norm ((u j).val d.1 d.2.1) d.2.2).trans
          ((norm_le_pi_norm ((u j).val d.1) d.2.1).trans
            ((norm_le_pi_norm (u j).val d.1).trans (hu j)))
      rw [show f d = lower p ∘ (fun j => (u j).val d.1 d.2.1 d.2.2) from rfl,Set.range_comp]
      exact (lower p).lipschitzWith.isBounded_image b
    obtain ⟨s,hs,h⟩ := rellichFamily hp f bd
    choose z hz using h
    have t : Tendsto (fun j => raw (u (s j)).val) atTop
        (𝓝 (fun i l m => z (i,l,m) : Data P)) := by
      refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l =>
        tendsto_pi_nhds.mpr fun m => (hz (i,l,m)).congr' ?_
      exact Eventually.of_forall fun j => lowerRep _
    exact ⟨s,hs,t.cauchySeq⟩
  · obtain ⟨C,hC⟩ := est
    refine ⟨C,fun x y => ?_⟩
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← map_sub]
    exact hC (x-y)

section Restrict
variable {U V Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace V]

theorem differentiableOfIsometry (e : V →ₗᵢ[ℝ] Z) (f : U → V)
    (h : Differentiable ℝ (e ∘ f)) : Differentiable ℝ f := by
  intro x
  let D := fderiv ℝ (e ∘ f) x
  have r (v : U) : D v ∈ LinearMap.range e.toLinearMap := by
    have ht := ((h x).hasFDerivAt.hasLineDerivAt (v := v)).tendsto_slope_zero_right
    apply (e.isometry.antilipschitzWith.isClosed_range e.isometry.uniformContinuous).mem_of_tendsto ht
    filter_upwards with t
    exact ⟨t⁻¹ • (f (x + t • v) - f x),by simp⟩
  let d := e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.codRestrict (LinearMap.range e.toLinearMap) r)
  have eq : e.toContinuousLinearMap.comp d = D := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg Subtype.val (e.equivRange.apply_symm_apply ⟨D v,r v⟩)
  have hh : HasFDerivAt (e ∘ f) (e.toContinuousLinearMap.comp d) x := eq.symm ▸ (h x).hasFDerivAt
  have cf : ContinuousAt f x := e.isometry.isEmbedding.continuousAt_iff.mpr (h x).continuousAt
  exact (HasFDerivAt.of_comp_of_isEmbedding cf e.toContinuousLinearMap.hasFDerivAt
    e.isometry.isEmbedding hh EventuallyEq.rfl).differentiableAt

theorem smoothOfIsometry (e : V →ₗᵢ[ℝ] Z) (f : U → V)
    (h : ContDiff ℝ ∞ (e ∘ f)) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  induction n generalizing V Z with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact e.isometry.isEmbedding.continuous_iff.mpr h.continuous
  | succ n ih =>
    have d := differentiableOfIsometry e f (h.differentiable (by simp))
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨d,by simp,ih (show (U →L[ℝ] V) →ₗᵢ[ℝ] (U →L[ℝ] Z) from e.postcomp) _ ?_⟩
    have eq : fderiv ℝ (e ∘ f) =
        (show (U →L[ℝ] V) →ₗᵢ[ℝ] (U →L[ℝ] Z) from e.postcomp) ∘ fderiv ℝ f := by
      funext x
      exact (e.toContinuousLinearMap.hasFDerivAt.comp x (d x).hasFDerivAt).fderiv
    rw [← eq]
    exact (contDiff_infty_iff_fderiv.mp h).2
end Restrict
theorem lpDerivative {X : Type} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℝ → Lp ℂ p μ} {d : Lp ℂ p μ} (hd : HasDerivAt f d 0)
    (g : ℝ → X → ℂ) (hg : ∀ t, (f t : X → ℂ) =ᵐ[μ] g t)
    (w : X → ℂ) (hw : ∀ x, HasDerivAt (fun t => g t x) (w x) 0) :
    (d : X → ℂ) =ᵐ[μ] w := by
  obtain ⟨t,ht⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  have lim := hd.tendsto_slope_zero_right.comp ht
  obtain ⟨s,hs,hl⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  have coe (n : ℕ) : ∀ᵐ x ∂μ,
      ((t n)⁻¹ • (f (0 + t n) - f 0) : Lp ℂ p μ) x =
        (t n)⁻¹ • (g (0 + t n) x - g 0 x) := by
    filter_upwards [Lp.coeFn_smul (t n)⁻¹ (f (0+t n) - f 0),
      Lp.coeFn_sub (f (0+t n)) (f 0),hg (0+t n),hg 0] with x a b c e
    rw [a,Pi.smul_apply,b,Pi.sub_apply,c,e]
  filter_upwards [hl,ae_all_iff.mpr coe] with x hx he
  refine tendsto_nhds_unique hx (((hw x).tendsto_slope_zero_right.comp
    (ht.comp hs.tendsto_atTop)).congr' ?_)
  exact Eventually.of_forall fun j => (he (s j)).symm

set_option backward.isDefEq.respectTransparency false
open NormedSpace in
theorem entryExp {r : ℕ} (a : Matrix (Fin r) (Fin r) ℂ) (l m : Fin r) :
    HasDerivAt (fun t : ℝ => exp (t • a) l m) (a l m) 0 := by
  let L : Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => z l m
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have d : HasDerivAt (fun t : ℝ => exp (t • a)) a 0 := by
    simpa using hasDerivAt_exp_smul_const a (0:ℝ)
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ d
section Action
open NormedSpace

variable {C : Submodule ℝ (Forms P)} {L : Submodule ℝ (Maps P)}

def Exponential (E : L → Maps P) :=
  ∀ u i, ∀ᵐ x ∂μ, value (E u i) x = exp (value (u.val i) x)

theorem Exponential.gauge {E : L → Maps P} (he : Exponential E) (u : L)
    (hu : LogSection P u.val) : Gauges P.pieces (E u) := by
  constructor
  · intro i
    filter_upwards [he u i,hu.1 i] with x hx hl
    rw [hx]
    simpa using (lie_iff_exp G _).mp hl 1
  intro i j d hd
  filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (he u i)),
    ae_restrict_of_ae_restrict_of_subset d.subV (he u j),hu.2 i j d hd] with x hi hj ht
  rw [hi,hj]
  exact Eq.symm (SemiconjBy.exp_right (show SemiconjBy (value d.t x)
    (value (u.val j) x) (value (u.val i) (d.c.toFun x)) from ht.symm))

theorem Exponential.zero {E : L → Maps P} (he : Exponential E) (i : Fin P.n) :
    ∀ᵐ x ∂μ, value (E 0 i) x = 1 := by
  filter_upwards [he 0 i,Lp.coeFn_zero ℂ p μ] with x h hx
  rw [h,show value ((0 : L).val i) x = 0 from Matrix.ext fun _ _ => hx,exp_zero]

theorem Exponential.derivative {E : L → Maps P} (he : Exponential E)
    (smooth : ContDiff ℝ ∞ E) (u : L) :
    HasDerivAt (fun t : ℝ => E (t • u)) u.val 0 := by
  have d : DifferentiableAt ℝ (fun t : ℝ => E (t • u)) 0 :=
    (smooth.differentiable (by simp) _).comp 0 (by fun_prop)
  let v := deriv (fun t : ℝ => E (t • u)) 0
  have hv : HasDerivAt (fun t : ℝ => E (t • u)) v 0 := d.hasDerivAt
  suffices v = u.val by rwa [← this]
  funext i l m
  apply sobolevUnderlying_injective Ω 2 p
  apply Lp.ext
  have dd := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp hv i) l) m
  have h := ((sobolevUnderlyingCLM (𝕜 := ℂ) Ω 2 p).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 dd
  refine lpDerivative h (fun t x => exp (t • value (u.val i) x) l m) ?_
    (fun x => value (u.val i) x l m) (fun x => entryExp _ _ _)
  intro t
  have sm : ∀ᵐ x ∂μ, value ((t • u).val i) x = t • value (u.val i) x := by
    filter_upwards [ae_all_iff.mpr fun s => ae_all_iff.mpr fun z =>
      Lp.coeFn_smul t (sobolevUnderlying (u.val i s z))] with x hx
    exact Matrix.ext hx
  filter_upwards [he (t • u) i,sm] with x hx hm
  exact congrArg (fun z : Mat r => z l m) (hx.trans (congrArg exp hm))

/-- The restriction of the gauge action is smooth in the closed space of
compatible perturbations. The formula holds for all log parameters. -/
theorem smoothGaugeAction (cl : IsClosed (C : Set (Forms P)))
    (forms : ∀ b, b ∈ C ↔ Connections P.pieces (a + b))
    (logs : ∀ u : L, LogSection P u.val)
    (act : SmoothAction P.pieces) (chart : SmoothChart P.pieces) :
    ∃ (E : L → Maps P) (T : C × L → C),
      ContDiff ℝ ∞ E ∧ Exponential E ∧ ContDiff ℝ ∞ T ∧
      (∀ b, T (b,0) = b) ∧
      ∀ z, Transports P (a + z.1.val) (a + (T z).val) (E z.2) := by
  obtain ⟨_,_,e,_,_,_,se,_,_,ee,_⟩ := chart
  obtain ⟨o,_,_,t,_,_,st,ho,_,_,ht,_,idt,_,_,laws⟩ := act
  let E := e ∘ L.subtypeL
  have hex : Exponential E := fun u => ee u.val
  have eg (u : L) := hex.gauge u (logs u)
  have e0 : E 0 = o := by
    funext i
    apply coeff_ext
    filter_upwards [hex.zero i,ho i] with x hx hy
    exact hx.trans hy.symm
  let R := fun z : C × L => t (a + z.1.val,E z.2) - a
  have mem (z : C × L) : R z ∈ C := by
    rw [forms]
    unfold R
    rw [add_sub_cancel]
    exact (laws _ (eg z.2)).2.2.2.1 _ ((forms _).mp z.1.property)
  let T : C × L → C := fun z => ⟨R z,mem z⟩
  have sE : ContDiff ℝ ∞ E := se.comp L.subtypeL.contDiff
  refine ⟨E,T,sE,hex,?_,?_,?_⟩
  · let : CompleteSpace C := cl.isComplete.completeSpace_coe
    apply smoothOfIsometry C.subtypeₗᵢ
    change ContDiff ℝ ∞ R
    exact (st.comp ((contDiff_const.add (C.subtypeL.contDiff.comp contDiff_fst)).prodMk
      (sE.comp contDiff_snd))).sub contDiff_const
  · intro b
    apply Subtype.ext
    change t (a + b.val,E 0) - a = b.val
    rw [e0,idt,add_sub_cancel_left]
  · intro z
    change Transports P _ (a + (t (a + z.1.val,E z.2) - a)) _
    rw [add_sub_cancel]
    exact ⟨eg _,ht _ _⟩

/-- Entrywise product rule for the gauge transport equation. -/
theorem jetVariation (F : ProductMap p) (J : W Ω p 2 →L[ℂ] W Ω p 1)
    (g : ℝ → Coeff Ω p r 2) (c : ℝ → Coeff Ω p r 1)
    (u : Coeff Ω p r 2) (b a : Coeff Ω p r 1)
    (dg : HasDerivAt g u 0) (dc : HasDerivAt c b 0) (hc : c 0 = a)
    (l m : Fin r)
    (eq : ∀ t, J (g t l m) = (∑ n, F (g t l n) (c t n m)) -
        ∑ n, F (g t n m) (a l n)) :
    J (u l m) = ((∑ n, F (u l n) (a n m)) + ∑ n, F (g 0 l n) (b n m)) -
        ∑ n, F (u n m) (a l n) := by
  have d (y z : Fin r) := hasDerivAt_pi.mp (hasDerivAt_pi.mp dg y) z
  have e (y z : Fin r) := hasDerivAt_pi.mp (hasDerivAt_pi.mp dc y) z
  let B := F.bilinearRestrictScalars ℝ
  have dl (n : Fin r) : HasDerivAt (fun t => F (g t l n) (c t n m))
      (F (u l n) (a n m) + F (g 0 l n) (b n m)) 0 := by
    rw [← hc]
    exact (B.hasFDerivAt.comp_hasDerivAt 0 (d l n)).clm_apply (e n m)
  have dr (n : Fin r) : HasDerivAt (fun t => F (g t n m) (a l n)) (F (u n m) (a l n)) 0 :=
    (B.flip (a l n)).hasFDerivAt.comp_hasDerivAt 0 (d n m)
  have rhs := (HasDerivAt.fun_sum (u := Finset.univ) fun n _ => dl n).sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun n _ => dr n)
  rw [← Finset.sum_add_distrib]
  exact ((J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (d l m)).unique
    (rhs.congr_of_eventuallyEq (Eventually.of_forall eq))

def cross (F : ProductMap p) (g : Coeff Ω p r 2) (b : Coeff Ω p r 1)
    (l m : Fin r) := ∑ n, F (g l n) (b n m)

def reverseCross (F : ProductMap p) (b : Coeff Ω p r 1) (g : Coeff Ω p r 2)
    (l m : Fin r) := ∑ n, F (g n m) (b l n)

theorem variationValue {F : ProductMap p} (hf : IsProduct F)
    (k : I) (o u : Coeff Ω p r 2) (a b : Coeff Ω p r 1)
    (ho : ∀ᵐ x ∂μ, value o x = 1)
    (eq : ∀ l m, jetPart Ω p (firstIndex k) (u l m) =
      (cross F u a l m + cross F o b l m) - reverseCross F a u l m) :
    ∀ᵐ x ∂μ, value b x =
      Matrix.of (fun l m => sobolevDerivative (u l m) (⟨{k},by simp⟩ : SobolevIndex 4 2) x) +
      (value a x * value u x - value u x * value a x) := by
  let V := sobolevUnderlyingCLM (𝕜 := ℂ) Ω 1 p
  have left (y : Coeff Ω p r 2) (z : Coeff Ω p r 1) (l m : Fin r) :
      ∀ᵐ x ∂μ, V (cross F y z l m) x = (value y x * value z x) l m := by
    unfold cross
    rw [map_sum]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun n => V (F (y l n) (z n m))),
      ae_all_iff.mpr (fun n => hf (y l n) (z n m))] with x hx h
    exact hx.trans (Finset.sum_congr rfl fun n _ => h n)
  have right (l m : Fin r) :
      ∀ᵐ x ∂μ, V (reverseCross F a u l m) x = (value a x * value u x) l m := by
    unfold reverseCross
    rw [map_sum]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun n => V (F (u n m) (a l n))),
      ae_all_iff.mpr (fun n => hf (u n m) (a l n))] with x hx h
    exact hx.trans (Finset.sum_congr rfl fun n _ => (h n).trans (mul_comm _ _))
  have aux (l m : Fin r) :
      ∀ᵐ x ∂μ, value b x l m =
        sobolevDerivative (u l m) (⟨{k},by simp⟩ : SobolevIndex 4 2) x +
          ((value a x * value u x) l m - (value u x * value a x) l m) := by
    let A := V (cross F u a l m)
    let B := V (cross F o b l m)
    let H := V (reverseCross F a u l m)
    have j := congrArg V (eq l m)
    rw [map_sub,map_add] at j
    have hj : sobolevDerivative (u l m) (⟨{k},by simp⟩ : SobolevIndex 4 2) = A+B-H :=
      (jetPart_value (firstIndex k) _).symm.trans j
    filter_upwards [left u a l m,left o b l m,right l m,ho,
      Lp.coeFn_sub (A+B) H,Lp.coeFn_add A B] with x ha hb hr h0 hs hp
    rw [h0,one_mul] at hb
    rw [hj,hs,Pi.sub_apply,hp,Pi.add_apply,← hr,← ha,← hb]
    change B x = (A x + B x - H x) + (H x - A x)
    abel
  filter_upwards [ae_all_iff.mpr fun l => ae_all_iff.mpr (aux l)] with x hx
  exact Matrix.ext hx

theorem actionLinearization {F : ProductMap p} (hf : IsProduct F)
    {E : L → Maps P} {T : C × L → C} (se : ContDiff ℝ ∞ E)
    (he : Exponential E) (st : ContDiff ℝ ∞ T) (identity : ∀ b, T (b,0) = b)
    (act : ∀ z, Transports P (a + z.1.val) (a + (T z).val) (E z.2))
    (u : L) (i : Fin P.n) (k : I) :
    ∀ᵐ x ∂μ, value (((fderiv ℝ T 0) (0,u)).val i k) x = cov P a u.val i k x := by
  let γ := fun t : ℝ => E (t • u)
  let c := fun t : ℝ => a + (T (0,t • u)).val
  let b := ((fderiv ℝ T 0) (0,u)).val
  have dg : HasDerivAt γ u.val 0 := he.derivative se u
  have dc : HasDerivAt c b 0 := by
    have ht := ((st.differentiable (by simp) 0).hasFDerivAt.hasLineDerivAt (0,u))
    have d : HasDerivAt (fun t : ℝ => T (0,t • u)) (fderiv ℝ T 0 (0,u)) 0 := by
      simpa [HasLineDerivAt] using ht
    exact (C.subtypeL.hasFDerivAt.comp_hasDerivAt 0 d).const_add a
  have h0 : c 0 = a := by simp [c,identity]
  have h (t : ℝ) : Transports P a (c t) (γ t) := by
    simpa only [Submodule.coe_zero,add_zero] using act (0,t • u)
  apply variationValue hf k (γ 0 i) (u.val i) (a i k) (b i k)
  · simpa [γ] using he.zero i
  intro l m
  exact jetVariation F (jetPart Ω p (firstIndex k)) (fun t => γ t i) (fun t => c t i k)
    _ _ (a i k) (hasDerivAt_pi.mp dg i) (hasDerivAt_pi.mp (hasDerivAt_pi.mp dc i) k)
    (by rw [h0]) l m fun t => (h t).jet_eq hf i k l m

end Action

/-- Smooth action and its infinitesimal generator on any real subspace
of the compatible logarithms. -/
structure LogAction (P : Presentation B p) (a : Forms P) (C : Submodule ℝ (Forms P))
    (L : Submodule ℝ (Maps P)) where
  E : L → Maps P
  T : C × L → C
  expSmooth : ContDiff ℝ ∞ E
  expValue : Exponential E
  smooth : ContDiff ℝ ∞ T
  identity : ∀ b, T (b,0) = b
  action : ∀ z, Transports P (a + z.1.val) (a + (T z).val) (E z.2)
  derivative : ∀ u : L, ∀ i k, ∀ᵐ x ∂μ, value (((fderiv ℝ T 0) (0,u)).val i k) x =
    cov P a u.val i k x

variable {C : Submodule ℝ (Forms P)} {L : Submodule ℝ (Maps P)}

def LogAction.D (R : LogAction P a C L) : L →L[ℝ] C :=
  (fderiv ℝ R.T 0).comp (.inr ℝ C L)

theorem logAction_exists {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {P : Presentation B q} {a : Forms P} {C : Submodule ℝ (Forms P)}
    {L : Submodule ℝ (Maps P)}
    (cl : IsClosed (C : Set (Forms P)))
    (forms : ∀ b, b ∈ C ↔ Connections P.pieces (a + b))
    (logs : ∀ u : L, LogSection P u.val) : Nonempty (LogAction P a C L) := by
  obtain ⟨act,chart,_⟩ := ballModel 0 1 one_pos q hq h4 r P.n G P.pieces
  obtain ⟨E,T,se,he,st,idt,action⟩ := smoothGaugeAction cl forms logs act chart
  obtain ⟨e,h⟩ := GaugeBallGeometry.ballGeometry 0 1 one_pos
  obtain ⟨F,hF⟩ := gaugeMultiplication e Ω h q hq h4
  exact ⟨⟨E,T,se,he,st,idt,action,actionLinearization (F := F) hF se he st idt action⟩⟩

theorem LogAction.kernel (R : LogAction P a C L) (u : L) :
    R.D u = 0 ↔ Parallel P a u.val := by
  have h (i k) : ∀ᵐ x ∂μ, value ((R.D u).val i k) x = cov P a u.val i k x :=
    R.derivative u i k
  constructor
  · intro e i k
    filter_upwards [h i k,Lp.coeFn_zero ℂ p μ] with x hx hz
    rw [← hx,e]
    exact Matrix.ext fun _ _ => hz
  intro par
  apply Subtype.ext
  funext i k
  apply coeff_ext
  filter_upwards [h i k,par i k,Lp.coeFn_zero ℂ p μ] with x hx hp hz
  rw [hx,hp]
  exact Eq.symm (Matrix.ext fun _ _ => hz)
set_option backward.isDefEq.respectTransparency true

theorem fixedOrbit {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : V × H → V) (sm : ContDiff ℝ ∞ T) (e : ∀ b, T (b,0) = b)
    (u : H) (law : ∀ s t : ℝ, T (T (0,s • u),t • u) = T (0,(s+t) • u))
    (ker : fderiv ℝ T 0 (0,u) = 0) : T (0,u) = 0 := by
  let f := fun t : ℝ => T (0,t • u)
  have df : HasDerivAt f 0 0 := by
    have h := (sm.differentiable (by simp) 0).hasFDerivAt.hasLineDerivAt (0,u)
    simpa [f,HasLineDerivAt,ker] using h
  have all (t : ℝ) : HasDerivAt f 0 t := by
    have d : DifferentiableAt ℝ (fun b => T (b,t • u)) (f (t-t)) :=
      (sm.differentiable (by simp) _).comp _ (by fun_prop)
    have shift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have df' : HasDerivAt (fun s => f (s - t)) 0 t := by
      have h : HasDerivAt f 0 (t-t) := by rwa [sub_self]
      simpa [Function.comp_def] using h.scomp (h := fun s => s - t) t shift
    have hh := d.hasFDerivAt.comp_hasDerivAt t (show HasDerivAt (fun s => f (s - t)) 0 t from df')
    simpa [Function.comp_def,f,law] using hh
  simpa [f,e] using is_const_of_deriv_eq_zero (fun t => (all t).differentiableAt)
    (fun t => (all t).deriv) 1 0

theorem Transports.unique {b c d : Forms P} {u : Maps P}
    (h : Transports P b c u) (k : Transports P b d u) : c = d :=
  funext fun i => (h.2 i).unique (k.2 i)

def Multiplies (P : Presentation B p) (u v w : Maps P) :=
  ∀ i, ∀ᵐ x ∂μ, value (w i) x = value (u i) x * value (v i) x

theorem Transports.comp (sm : SmoothAction P.pieces) {b c d : Forms P} {u v w : Maps P}
    (h : Transports P b c u) (k : Transports P c d v) (hw : Multiplies P u v w) :
    Transports P b d w := by
  obtain ⟨_,M,_,T,_,_,_,_,mul,_,act,_,_,_,_,laws⟩ := sm
  have eq : w = M (u,v) := by
    funext i
    apply coeff_ext
    filter_upwards [hw i,mul u v i] with x a b
    exact a.trans b.symm
  have e₁ : T (b,u) = c := funext fun i => (act b u i).unique (h.2 i)
  have e₂ : T (c,v) = d := funext fun i => (act c v i).unique (k.2 i)
  obtain ⟨mem,law⟩ := (laws u h.1).2.2.2.2 v k.1
  rw [eq]
  refine ⟨mem,fun i => ?_⟩
  have l := act b (M (u,v)) i
  rwa [← law,e₁,e₂] at l

open NormedSpace in
theorem Exponential.smul {E : L → Maps P} (he : Exponential E) (u : L)
    (t : ℝ) (i : Fin P.n) :
    ∀ᵐ x ∂μ, value (E (t • u) i) x = exp (t • value (u.val i) x) := by
  filter_upwards [he (t • u) i,ae_all_iff.mpr fun s => ae_all_iff.mpr fun z =>
    Lp.coeFn_smul t (sobolevUnderlying (u.val i s z))] with x h hx
  exact h.trans (congrArg exp (Matrix.ext hx))

theorem LogAction.fixed (R : LogAction P a C L) (sm : SmoothAction P.pieces)
    (u : L) (par : Parallel P a u.val) : Transports P a a (R.E u) := by
  have tr (t : ℝ) (b : C) :
      Transports P (a + b.val) (a + (R.T (b,t • u)).val) (R.E (t • u)) := R.action (b,t • u)
  have law (s t : ℝ) : R.T (R.T (0,s • u),t • u) = R.T (0,(s+t) • u) := by
    have mul : Multiplies P (R.E (s • u)) (R.E (t • u)) (R.E ((s+t) • u)) := by
      intro i
      filter_upwards [R.expValue.smul u s i,R.expValue.smul u t i,
        R.expValue.smul u (s+t) i] with x hs ht h
      rw [hs,ht,h,add_smul]
      exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)
    exact Subtype.ext (add_left_cancel
      ((Transports.comp sm (tr s 0) (tr t (R.T (0,s • u))) mul).unique (tr (s+t) 0)))
  have hz := fixedOrbit R.T R.smooth R.identity u law
    (show fderiv ℝ R.T 0 (0,u) = 0 from (R.kernel u).mpr par)
  simpa only [hz,Submodule.coe_zero,add_zero] using R.action (0,u)
set_option backward.isDefEq.respectTransparency false

section Factor
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Return zero off the closed subspace. Continuity is needed only at zero. -/
def into (V : Submodule ℝ Z) (z : Z) : V := by
  classical
  exact if h : z ∈ V then ⟨z,h⟩ else 0

theorem into_val {V : Submodule ℝ Z} {z : Z} (hz : z ∈ V) : (into V z).val = z := by
  simp [into,hz]

theorem into_zero (V : Submodule ℝ Z) : Tendsto (into V) (𝓝 0) (𝓝 0) := by
  apply squeeze_zero_norm _ (tendsto_norm_zero (E := Z))
  intro z
  unfold into
  split
  · exact le_rfl
  · simp

/-- A product law in a chart with identity zero restricts to a local
factorization along any bounded splitting of the chart space. -/
theorem splitProduct (V : Submodule ℝ Z) [CompleteSpace V]
    (B : V × V → Z) (h : ContDiffAt ℝ ∞ B 0)
    (hl : ∀ᶠ x in 𝓝 (0 : V), B (x,0) = x.val)
    (hr : ∀ᶠ x in 𝓝 (0 : V), B (0,x) = x.val)
    (hm : ∀ᶠ z in 𝓝 (0 : V × V), B z ∈ V)
    (p : V →L[ℝ] V) :
    ∃ k : V → V, Tendsto k (𝓝 0) (𝓝 0) ∧
      ∀ᶠ x in 𝓝 (0 : V), B (p (k x), k x - p (k x)) = x.val := by
  let J := fderiv ℝ B 0
  have d : HasStrictFDerivAt B J 0 := h.hasStrictFDerivAt (by simp)
  have l : J.comp (.inl ℝ V V) = V.subtypeL := by
    have t := d.hasFDerivAt.comp (f := ContinuousLinearMap.inl ℝ V V) 0 (ContinuousLinearMap.inl ℝ V V).hasFDerivAt
    exact (t.congr_of_eventuallyEq (f₁ := V.subtypeL) (hl.mono fun _ hx => hx.symm)).unique V.subtypeL.hasFDerivAt
  have r : J.comp (.inr ℝ V V) = V.subtypeL := by
    have t := d.hasFDerivAt.comp (f := ContinuousLinearMap.inr ℝ V V) 0 (ContinuousLinearMap.inr ℝ V V).hasFDerivAt
    exact (t.congr_of_eventuallyEq (f₁ := V.subtypeL) (hr.mono fun _ hx => hx.symm)).unique V.subtypeL.hasFDerivAt
  let A := p.prod (ContinuousLinearMap.id ℝ V - p)
  have eq : J.comp A = V.subtypeL := by
    ext x
    have el : J (p x,0) = (p x).val := DFunLike.congr_fun l (p x)
    have er : J (0,x-p x) = (x-p x).val := DFunLike.congr_fun r (x-p x)
    change J (p x,x-p x) = x.val
    rw [show (p x,x-p x) = (p x,0) + (0,x-p x) by simp,map_add,el,er]
    simp
  have e : HasStrictFDerivAt (B ∘ A) V.subtypeL 0 := by
    rw [← eq]
    exact (show HasStrictFDerivAt B J (A 0) by rwa [map_zero]).comp 0 A.hasStrictFDerivAt
  let f := into V ∘ B ∘ A
  have m : ∀ᶠ x in 𝓝 (0 : V), B (A x) ∈ V :=
    (show Tendsto A (𝓝 0) (𝓝 0) by simpa using A.continuous.tendsto 0).eventually hm
  have ef : V.subtypeL ∘ f =ᶠ[𝓝 0] B ∘ A := m.mono fun _ hx => into_val hx
  have e0 : f 0 = 0 := by
    apply Subtype.ext
    exact ef.self_of_nhds.trans (by simp [show B 0 = 0 from hl.self_of_nhds])
  have cf : ContinuousAt f 0 :=
    V.subtypeₗᵢ.isometry.isEmbedding.continuousAt_iff.mpr (e.continuousAt.congr ef.symm)
  let I := ContinuousLinearEquiv.refl ℝ V
  have df : HasStrictFDerivAt f (I : V →L[ℝ] V) 0 :=
    HasStrictFDerivAt.of_comp_of_isEmbedding cf V.subtypeL.hasStrictFDerivAt
      V.subtypeₗᵢ.isometry.isEmbedding e ef
  let k := df.localInverse f I 0
  have tk : Tendsto k (𝓝 0) (𝓝 0) := by simpa only [e0] using df.localInverse_tendsto
  have inv : ∀ᶠ x in 𝓝 (0 : V), f (k x) = x := by simpa only [e0] using df.eventually_right_inverse
  refine ⟨k,tk,?_⟩
  filter_upwards [tk.eventually ef,inv] with x he hi
  exact he.symm.trans (congrArg Subtype.val hi)
end Factor

/-- Pass from factorization in log coordinates to factorization of group
elements in the image of a local exponential chart. -/
theorem chartSplit {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (V : Submodule ℝ Z) [CompleteSpace V] (E : V → Z) (l : Z → Z)
    (M : Z × Z → Z) (G : Z → Prop) (s : ContDiff ℝ ∞ E)
    (sl : ContDiffAt ℝ ∞ l (E 0)) (sm : ContDiff ℝ ∞ M)
    (id : ∀ z, M (z,E 0) = z ∧ M (E 0,z) = z)
    (gp : ∀ x y, G (M (E x,E y)))
    (left : ∀ᶠ x in 𝓝 (0 : V), l (E x) = x.val)
    (right : ∀ᶠ z in 𝓝 (E 0), G z → l z ∈ V ∧ E (into V (l z)) = z)
    (p : V →L[ℝ] V) :
    ∃ k : Z → V, Tendsto k (𝓝 (E 0)) (𝓝 0) ∧
      ∀ᶠ z in 𝓝 (E 0), G z → M (E (p (k z)), E (k z - p (k z))) = z := by
  let H := fun x : V × V => M (E x.1,E x.2)
  have sh : ContDiff ℝ ∞ H := sm.comp ((s.comp contDiff_fst).prodMk (s.comp contDiff_snd))
  have h0 : H 0 = E 0 := (id _).1
  have ht : Tendsto H (𝓝 0) (𝓝 (E 0)) := h0 ▸ sh.continuous.tendsto 0
  have mir : ∀ᶠ x in 𝓝 (0 : V × V), l (H x) ∈ V ∧ E (into V (l (H x))) = H x :=
    (ht.eventually right).mono fun x hx => hx (gp x.1 x.2)
  have d : ContDiffAt ℝ ∞ (l ∘ H) 0 :=
    (show ContDiffAt ℝ ∞ l (H 0) by rwa [h0]).comp _ sh.contDiffAt
  have hl : ∀ᶠ x in 𝓝 (0 : V), l (H (x,0)) = x.val := by
    filter_upwards [left] with x hx
    exact (congrArg l (id (E x)).1).trans hx
  have hr : ∀ᶠ x in 𝓝 (0 : V), l (H (0,x)) = x.val := by
    filter_upwards [left] with x hx
    exact (congrArg l (id (E x)).2).trans hx
  obtain ⟨k,hk,he⟩ := splitProduct V (l ∘ H) d hl hr (mir.mono fun _ h => h.1) p
  let j := into V ∘ l
  have tl : Tendsto l (𝓝 (E 0)) (𝓝 0) := by
    have h : l (E 0) = 0 := left.self_of_nhds
    simpa only [h] using sl.continuousAt.tendsto
  have tj : Tendsto j (𝓝 (E 0)) (𝓝 0) := (into_zero V).comp tl
  have tk := hk.comp tj
  have tp : Tendsto (p ∘ k ∘ j) (𝓝 (E 0)) (𝓝 0) :=
    (show Tendsto p (𝓝 0) (𝓝 0) by simpa using p.continuous.tendsto 0).comp tk
  have ts : Tendsto (fun x => k (j x) - p (k (j x))) (𝓝 (E 0)) (𝓝 0) := by
    simpa only [sub_zero,Function.comp_def] using tk.sub tp
  refine ⟨k ∘ j,tk,?_⟩
  filter_upwards [right,tj.eventually he,(tp.prodMk_nhds ts).eventually mir] with z hz eq hm gz
  have e : l (H (p (k (j z)), k (j z) - p (k (j z)))) = l z :=
    eq.trans (into_val (hz gz).1)
  exact hm.2.symm.trans ((congrArg (fun x => E (into V x)) e).trans (hz gz).2)

theorem Exponential.eq {L₁ L₂ : Submodule ℝ (Maps P)}
    {E : L₁ → Maps P} {F : L₂ → Maps P} (he : Exponential E) (hf : Exponential F)
    {x : L₁} {y : L₂} (h : x.val = y.val) : E x = F y := by
  funext i
  apply coeff_ext
  filter_upwards [he x i,hf y i] with z hz hw
  rw [hz,hw,h]

/-- Use the two factors in the order dictated by the right action. -/
theorem Model.factorization (act : SmoothAction P.pieces) (chart : SmoothChart P.pieces)
    (V : Submodule ℝ (Maps P)) (logs : ∀ u, u ∈ V ↔ LogSection P u)
    (R : LogAction P a m.C V)
    (π : V →L[ℝ] m.L)
    (par : ∀ u : V, Parallel P a (u.val - (π u).val)) (v : Maps P) (hv : Transports P a a v) :
    ∃ k : Maps P → m.L, Tendsto k (𝓝 v) (𝓝 0) ∧
      ∀ᶠ u in 𝓝 v, Gauges P.pieces u →
        ∃ w, Transports P a a w ∧ Multiplies P (m.E (k u)) w u := by
  have act' := act
  obtain ⟨o,M,J,_,sm,_,_,ho,mul,_,_,_,_,id,assoc,laws⟩ := act
  obtain ⟨_,W,E,l,hW,mem,se,sl,h0,he,left,right⟩ := chart
  have e : V = W := Submodule.ext fun u => (logs u).trans (mem u).symm
  subst W
  let : CompleteSpace V := hW.isComplete.completeSpace_coe
  let F := E ∘ V.subtypeL
  have hex : Exponential F := fun u => he u.val
  have hg (u : V) : Gauges P.pieces (F u) := hex.gauge u ((logs u).mp u.property)
  have eo : F 0 = o := by
    funext i
    apply coeff_ext
    filter_upwards [h0 i,ho i] with x hx hy
    exact hx.trans hy.symm
  let inc : m.L →L[ℝ] V := m.L.subtypeL.codRestrict V
    (fun u => (logs u.val).mpr (((m.logs _).mp u.property).1))
  have jl : ∀ᶠ x in 𝓝 (0 : V), l (F x) = x.val :=
    ((continuous_subtype_val.tendsto (0 : V)).eventually left).mono fun _ hx => hx.1
  have jr : ∀ᶠ z in 𝓝 (F 0), Gauges P.pieces z → l z ∈ V ∧ F (into V (l z)) = z := by
    filter_upwards [right] with z hz gz
    have h := hz.2.mpr gz
    exact ⟨h,(congrArg E (into_val h)).trans hz.1⟩
  obtain ⟨k,tk,hk⟩ := chartSplit V F l M (Gauges P.pieces)
    (se.comp V.subtypeL.contDiff) sl.self_of_nhds sm
    (by rw [eo]; exact fun z => (id z).symm)
    (fun x y => ((laws _ (hg x)).2.2.2.2 _ (hg y)).1) jl jr (inc.comp π)
  let j := fun u => M (u,J v)
  obtain ⟨gi,iv,vi,_⟩ := laws v hv.1
  have tj : Tendsto j (𝓝 v) (𝓝 (F 0)) := by
    rw [eo,← vi]
    exact sm.continuous.continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
  refine ⟨π ∘ k ∘ j,(show Tendsto π (𝓝 0) (𝓝 0) by
    simpa using π.continuous.tendsto 0).comp (tk.comp tj),?_⟩
  filter_upwards [tj.eventually hk] with u hu gu
  let x := k (j u)
  let y := x - inc (π x)
  have prod : M (F (inc (π x)),F y) = j u := hu ((laws u gu).2.2.2.2 _ gi).1
  have hfix : Transports P a a (F y) := by
    rw [hex.eq R.expValue (x := y) (y := y) rfl]
    exact R.fixed act' y (par x)
  refine ⟨M (F y,v),Transports.comp act' hfix hv (mul _ _),?_⟩
  have eu : M (F (inc (π x)),M (F y,v)) = u := by
    rw [← assoc,prod]
    unfold j
    rw [assoc,iv,(id u).2]
  have ex : F (inc (π x)) = m.E (π x) :=
    hex.eq (show Exponential m.E from m.expValue) rfl
  rw [ex] at eu
  have em := mul (m.E (π x)) (M (F y,v))
  rw [eu] at em
  exact em

def SliceInvariant : Prop :=
  ∀ (w : Maps P), Transports P a a w → ∀ b c : m.C,
    Transports P (a + b.val) (a + c.val) w → m.S c = 0 → m.S b = 0

theorem Model.separation (act : SmoothAction P.pieces) (chart : SmoothChart P.pieces)
    (V : Submodule ℝ (Maps P)) (logs : ∀ u, u ∈ V ↔ LogSection P u)
    (R : LogAction P a m.C V)
    (π : V →L[ℝ] m.L)
    (par : ∀ u : V, Parallel P a (u.val - (π u).val))
    (inv : SliceInvariant m)
    (tr : ∀ z, Transports P (a + z.1.val) (a + (m.T z).val) (m.E z.2)) :
    Separation m := by
  intro v hv _
  obtain ⟨k,hk,h⟩ := m.factorization act chart V logs R π par v hv
  refine ⟨k,hk,?_⟩
  have act' := act
  obtain ⟨o,M,_,T,_,_,_,ho,mul,_,action,_,_,id,_,laws⟩ := act
  have eo : m.E 0 = o := by
    funext i
    apply coeff_ext
    filter_upwards [(show Exponential m.E from m.expValue).zero i,ho i] with x hx hy
    exact hx.trans hy.symm
  filter_upwards [h] with u hu gu
  obtain ⟨w,hw,prod⟩ := hu gu
  have eq : u = M (m.E (k u),w) := by
    funext i
    apply coeff_ext
    filter_upwards [prod i,mul (m.E (k u)) w i] with x hx hy
    exact hx.trans hy.symm
  constructor
  · intro ez
    rw [ez,eo,(id w).1] at eq
    exact eq.symm ▸ hw
  intro b c hbc hc
  let d := m.T (b,k u)
  let f := T (a + d.val,w)
  have tf : Transports P (a + d.val) f w := ⟨hw.1,action _ _⟩
  have ef : f = a + c.val := (Transports.comp act' (tr (b,k u)) tf prod).unique hbc
  rw [ef] at tf
  exact inv _ hw d c tf hc

/-- Construct the projection along parallel logarithms from the inverse
on the perpendicular subspace. -/
theorem Model.projection (V : Submodule ℝ (Maps P))
    (logs : ∀ u, u ∈ V ↔ LogSection P u) (R : LogAction P a m.C V)
    (energy : ∀ x : V, m.S (R.D x) = 0 → R.D x = 0) :
    ∃ π : V →L[ℝ] m.L, ∀ x : V, Parallel P a (x.val - (π x).val) := by
  let i : m.L →L[ℝ] V := m.L.subtypeL.codRestrict V
    (fun u => (logs u.val).mpr (((m.logs _).mp u.property).1))
  have same (u : m.L) : R.D (i u) = m.D u := by
    apply Subtype.ext
    funext j k
    apply coeff_ext
    filter_upwards [R.derivative (i u) j k,m.derivative u j k] with x h e
    exact h.trans e.symm
  obtain ⟨e,he⟩ := m.inverse
  let π := e.symm.toContinuousLinearMap.comp (m.S.comp R.D)
  refine ⟨π,fun x => (R.kernel (x - i (π x))).mp ?_⟩
  apply energy
  rw [map_sub,same,map_sub,sub_eq_zero]
  change m.S (R.D x) = m.S.comp m.D (π x)
  rw [← he]
  exact (e.apply_symm_apply _).symm


section Density
open Geometry Set
local notation "𝓧" => modelWithCornersSelf ℝ X

theorem chartVector (a : Patch B) (w : X) :
    VectorFieldOn M a.W (fun y => mfderiv 𝓧 M.model a.param (a.coord y) w) := by
  let Q : M → TangentBundle 𝓧 X := fun y => ⟨a.coord y,w⟩
  have hQ : ContMDiffOn M.model (𝓧).tangent ∞ Q a.W :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓧)).comp_contMDiffOn
      (a.inverse.prodMk_space (contMDiffOn_const (c := w)))
  have h : ContMDiffOn M.model M.model.tangent ∞ (tangentMap 𝓧 M.model a.param ∘ Q) a.W :=
    fun y hy => ((a.smooth.contMDiffAt (a.openD.mem_nhds (a.backward hy))).contMDiffAt_tangentMap
      (X := Q y) (m := ∞) (by simp)).comp_contMDiffWithinAt y (hQ y hy)
  apply h.congr
  intro y hy
  apply Bundle.TotalSpace.ext (a.right hy).symm
  rfl

theorem metricSmooth (g : RiemannianMetric M) (i : Fin P.n) (j k : I) :
    ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D := by
  let a := P.patch i
  let Y := fun (l : I) y => (mfderiv 𝓧 M.model a.param (a.coord y) (coordinateVector 4 l) :
    Tangent M y)
  have h := g.smooth a.W a.openW (Y j) (Y k) (chartVector a _) (chartVector a _)
  apply (h.comp a.smooth a.forward).contDiffOn.congr
  intro x hx
  have eq (l : I) : Y l (a.param x) = mfderiv 𝓧 M.model a.param x (coordinateVector 4 l) :=
    congrArg (fun y => (mfderiv 𝓧 M.model a.param y (coordinateVector 4 l) :
      Tangent M (a.param x))) (a.left hx)
  simp only [Function.comp_apply,eq,metric,Matrix.of_apply]
  rfl

theorem metricPositive (g : RiemannianMetric M) (i : Fin P.n) {x : X}
    (hx : x ∈ (P.patch i).D) : (metric P g i x).PosDef := by
  let a := P.patch i
  let L := mfderiv 𝓧 M.model a.param x
  have hinj : Function.Injective L := by
    have he : a.coord ∘ a.param =ᶠ[𝓝 x] id :=
      (a.openD.eventually_mem hx).mono fun _ h => a.left h
    have eq := he.mfderiv_eq (I := 𝓧) (I' := 𝓧)
    rw [mfderiv_comp x ((a.inverse.contMDiffAt (a.openW.mem_nhds (a.forward hx))).mdifferentiableAt
      (by simp)) ((a.smooth.contMDiffAt (a.openD.mem_nhds hx)).mdifferentiableAt (by simp)),
      mfderiv_id] at eq
    exact Function.Injective.of_comp (g := L) (f := mfderiv M.model 𝓧 a.coord (a.param x))
      (show Function.Injective ((mfderiv M.model 𝓧 a.coord (a.param x)).comp L) by
        unfold L; rw [eq]; exact fun _ _ h => h)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext j k
    simp [Matrix.conjTranspose_apply,metric,g.symm _ (L (coordinateVector 4 k)) (L (coordinateVector 4 j)),L,a]
  intro v hv
  let A := L.toLinearMap.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearMap
  have hA : Function.Injective A := hinj.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective
  let e := (EuclideanSpace.basisFun I ℝ).toBasis
  have hn := (map_ne_zero_iff A hA).mpr ((map_ne_zero_iff _ e.equivFun.symm.injective).mpr hv)
  have h := g.positive _ _ hn
  rw [e.equivFun_symm_apply,map_sum] at h
  change 0 < star v ⬝ᵥ (Matrix.of fun j k =>
    g.g (a.param x) (A (e j)) (A (e k))) *ᵥ v
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    star_trivial,dotProduct,Matrix.mulVec,Matrix.of_apply,Finset.mul_sum,
    mul_comm] at h ⊢
  rw [Finset.sum_comm] at h
  apply lt_of_lt_of_eq h
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  exact mul_left_comm _ _ _
end Density

open Set in
theorem LogSection.zero_of_first {u : Maps P} (hu : LogSection P u)
    (hz : ∀ i, ∀ᵐ x ∂volume.restrict {x ∈ (Ω : Set X) | ∀ j < i,
        (P.patch i).param x ∉ (P.patch j).region}, value (u i) x = 0) : u = 0 := by
  have H (i : Fin P.n) : ∀ᵐ x ∂μ, value (u i) x = 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have step (j : Fin P.n) (hj : j < i) :
          ∀ᵐ x ∂volume, x ∈ domain (P.patch j) (P.patch i) → value (u i) x = 0 := by
        let := (P.countable j i).to_subtype
        have onV (d : P.pieces j i) : ∀ᵐ x ∂volume, x ∈ (d.val.V : Set X) → value (u i) x = 0 := by
          rw [← ae_restrict_iff' d.val.V.isOpen.measurableSet]
          filter_upwards [hu.2 j i d.val d.property,d.val.group,
            d.val.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.val.subU (ih j hj))]
            with x eq hg hjx
          have hh := congrArg (fun z => (value d.val.t x)ᴴ * z) eq.symm
          rw [hjx,zero_mul,mul_zero,← mul_assoc,(G.unitary _ hg).1,one_mul] at hh
          exact hh
        filter_upwards [ae_all_iff.mpr onV] with x hx hx'
        obtain ⟨d,hd,hxd⟩ := P.covers j i x hx'
        exact hx ⟨d,hd⟩ hxd
      let W := ⋃ j : Fin P.n, ⋃ _ : j < i, ⋃ d : P.pieces j i, (d.val.V : Set X)
      have ho : IsOpen W := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
        isOpen_iUnion fun d => d.val.V.isOpen
      have first : ∀ᵐ x ∂volume.restrict ((Ω : Set X) \ W), value (u i) x = 0 := by
        refine ae_restrict_of_ae_restrict_of_subset ?_ (hz i)
        intro x hx
        refine ⟨hx.1,fun j hj h => hx.2 ?_⟩
        obtain ⟨d,hd,hxd⟩ := P.covers j i x ⟨hx.1,h⟩
        exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,mem_iUnion.mpr ⟨⟨d,hd⟩,hxd⟩⟩⟩
      rw [ae_restrict_iff' (Ω.isOpen.measurableSet.diff ho.measurableSet)] at first
      rw [ae_restrict_iff' Ω.isOpen.measurableSet]
      filter_upwards [first,ae_all_iff.mpr fun j => ae_all_iff.mpr (step j)] with x h hx hxΩ
      by_cases hw : x ∈ W
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hw
        obtain ⟨lt,hh⟩ := mem_iUnion.mp hj
        obtain ⟨d,hd⟩ := mem_iUnion.mp hh
        exact hx j lt ((P.valid j i d.val d.property).1 hd)
      exact h ⟨hxΩ,hw⟩
  funext i
  apply coeff_ext
  filter_upwards [H i,Lp.coeFn_zero ℂ p μ] with x hx h
  rw [hx]
  ext j k
  exact h.symm

section Pairing
open private det_regular from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSliceAdjoint
open private matrixContinuousOn from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
open Set
theorem densityRepresentative {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {P : Presentation B q} (g : RiemannianMetric M) (u : Maps P) (i : Fin P.n) :
    ∃ F : X → Mat r, ContinuousOn F (closure (Ω : Set X)) ∧ value (u i) =ᵐ[μ] F ∧
      ContinuousOn (fun x => Real.sqrt (metric P g i x).det) (closure (Ω : Set X)) := by
  obtain ⟨e,h⟩ := GaugeBallGeometry.ballGeometry 0 1 one_pos
  obtain ⟨_,_,hL⟩ := gaugeEmbedding e Ω h q hq h4
  choose f hc hf _ using fun j k => (hL (u i j k)).2
  let F : X → Mat r := fun x => Matrix.of fun j k => f j k x
  have hF : ContinuousOn F (closure (Ω : Set X)) := matrixContinuousOn hc
  have hrep : value (u i) =ᵐ[μ] F := by
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (hf j)] with x hx
    exact Matrix.ext hx
  have he : closure (Ω : Set X) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  have hd := (det_regular (metric P g i) (metricSmooth g i)).continuousOn.sqrt
  exact ⟨F,hF,hrep,hd.mono (by rw [he]; exact (P.patch i).large)⟩

theorem logIntegrable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {P : Presentation B q} (g : RiemannianMetric M) (u : Maps P) (i : Fin P.n) :
    Integrable (fun x => Real.sqrt (metric P g i x).det *
      G.inner (value (u i) x) (value (u i) x)) μ := by
  obtain ⟨F,hF,hrep,hd⟩ := densityRepresentative hq h4 g u i
  let b : Mat r →ₗ[ℝ] Mat r →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp G.inner
  have hi : ContinuousOn (fun x => G.inner (F x) (F x)) (closure (Ω : Set X)) :=
    (b.continuous_of_finiteDimensional.comp_continuousOn hF).clm_apply hF
  have hc : IsCompact (closure (Ω : Set X)) := by
    rw [show closure (Ω : Set X) = Metric.closedBall 0 1 from closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  have hI := (hd.mul hi).integrableOn_compact (μ := volume) hc
  apply (hI.mono_set subset_closure).integrable.congr
  filter_upwards [hrep] with x hx
  simp [hx]

theorem logDefinite {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {P : Presentation B q} {a : Forms P} {u : Maps P} (hu : LogSection P u)
    (hp : Perp P g a (fun i => value (u i))) (ha : Parallel P a u) : u = 0 := by
  let W := fun i : Fin P.n => {x ∈ (Ω : Set X) | ∀ j < i,
    (P.patch i).param x ∉ (P.patch j).region}
  let f := fun i x => Real.sqrt (metric P g i x).det *
    G.inner (value (u i) x) (value (u i) x)
  have sub (i) : W i ⊆ (Ω : Set X) := fun _ h => h.1
  have pos (i) : ∀ᵐ x ∂volume.restrict (W i), value (u i) x ≠ 0 → 0 < f i x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (sub i) (hu.1 i),
      ae_restrict_of_ae_restrict_of_subset (sub i) (ae_restrict_mem Ω.isOpen.measurableSet)]
      with x hx hΩ hn
    exact mul_pos (Real.sqrt_pos.mpr (metricPositive g i
      ((P.patch i).large (Metric.ball_subset_closedBall hΩ))).det_pos) (G.positive _ hx hn)
  have nn (i) : 0 ≤ᵐ[volume.restrict (W i)] f i := by
    filter_upwards [pos i] with x hx
    by_cases h : value (u i) x = 0
    · simp [f,h]
    exact (hx h).le
  have sum : ∑ i, ∫ x in W i, f i x = 0 := hp u hu ha
  apply hu.zero_of_first
  intro i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => integral_nonneg_of_ae (nn j))).mp sum i (Finset.mem_univ i)
  have he := (integral_eq_zero_iff_of_nonneg_ae (nn i)
    ((show IntegrableOn (f i) (Ω : Set X) volume from logIntegrable hq h4 g u i).mono_set (sub i))).mp hz
  filter_upwards [he,pos i] with x hx he'
  exact Classical.byContradiction fun hn => (he' hn).ne' hx

end Pairing

/-- The remaining analytic data for a chosen bundle atlas. The action
and slice are constructed from these data below. -/
structure EllipticData (P : Presentation B p) (g : RiemannianMetric M) (a : Forms P)
    (C : Submodule ℝ (Forms P)) where
  L : Submodule ℝ (Maps P)
  Y : Submodule ℝ (Data P)
  closedL : IsClosed (L : Set (Maps P))
  closedY : IsClosed (Y : Set (Data P))
  logs : ∀ u, u ∈ L ↔ LogSection P u ∧ Perp P g a (fun i => value (u i))
  data : ∀ z, z ∈ Y ↔ Target P g a z
  S : C →L[ℝ] Y
  adjoint : ∀ b, Adjoint P g a b.val (S b).val
  energy : ∀ (u : Maps P), LogSection P u → ∀ b : C,
    (∀ i k, ∀ᵐ x ∂μ, value (b.val i k) x = cov P a u i k x) → S b = 0 → b = 0
  dense : ∀ D : L →L[ℝ] C,
    (∀ u i k, ∀ᵐ x ∂μ, value ((D u).val i k) x = cov P a u.val i k x) →
    DenseRange (S.comp D)
  estimate : ∃ K : ℝ, ∀ (u : L) (b : C),
    (∀ i k, ∀ᵐ x ∂μ, value (b.val i k) x = cov P a u.val i k x) →
    ‖u‖ ≤ K * (‖S b‖ + ‖raw u.val‖)
  invariant : ∀ w, Transports P a a w → ∀ b c : C,
    Transports P (a + b.val) (a + c.val) w → S c = 0 → S b = 0

theorem EllipticData.solve {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {P : Presentation B q} {a : Forms P} {C : Submodule ℝ (Forms P)}
    (cl : IsClosed (C : Set (Forms P)))
    (forms : ∀ b, b ∈ C ↔ Connections P.pieces (a + b))
    (d : EllipticData P g a C) : ∃ m : Model P g a, Separation m := by
  obtain ⟨R⟩ := logAction_exists hq h4 cl forms
    (fun u : d.L => ((d.logs _).mp u.property).1)
  have inv : (d.S.comp R.D).IsInvertible := by
    apply laplacianInverse ENNReal.coe_ne_top d.L d.Y d.closedL d.closedY
    · intro x hx
      obtain ⟨hu,hp⟩ := (d.logs _).mp x.property
      apply Subtype.ext
      exact logDefinite hq h4 hu hp ((R.kernel x).mp (d.energy _ hu _
        (R.derivative x) hx))
    · exact d.dense R.D R.derivative
    · obtain ⟨K,hK⟩ := d.estimate
      exact ⟨K,fun x => hK x (R.D x) (R.derivative x)⟩
  let m : Model P g a := ⟨C,d.L,d.Y,cl,d.closedL,d.closedY,forms,d.logs,d.data,R.D,d.S,
    R.derivative,d.adjoint,inv,R.E,R.T,R.expSmooth,R.expValue,
    Eventually.of_forall R.action,R.identity,R.smooth,rfl⟩
  obtain ⟨act,chart,_⟩ := ballModel 0 1 one_pos q hq h4 r P.n G P.pieces
  obtain ⟨V,_,_,_,logs,_⟩ := chart.2
  obtain ⟨U⟩ := logAction_exists hq h4 cl forms (fun x : V => (logs _).mp x.property)
  obtain ⟨π,hπ⟩ := m.projection V logs U (fun x hx =>
    d.energy _ ((logs _).mp x.property) (U.D x) (U.derivative x) hx)
  exact ⟨m,m.separation act chart V logs U π hπ d.invariant R.action⟩

theorem relativeSlice_of_elliptic
    (build : ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
      (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
      (dim : M.dim = 4) (A : ASD.Loc M r 1), ASD.AntiSelfDual B g o dim A →
      ∀ (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
      ∀ (P : Presentation B q) (a : Forms P), Background P A a →
      ∀ C : Submodule ℝ (Forms P), IsClosed (C : Set (Forms P)) →
        (∀ b, b ∈ C ↔ Connections P.pieces (a + b)) → Nonempty (EllipticData P g a C)) :
    result := by
  apply relativeSlice_of_model
  intro M hM r G B g o dim A asd q _ hq h4 P a ha
  obtain ⟨C,cl,forms⟩ := perturbations ha.1
  obtain ⟨d⟩ := build hM B g o dim A asd q hq h4 P a ha C cl forms
  exact d.solve hq h4 cl forms

theorem finite_of_local_inverse {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup Z]
    (i : V → Z) (hi : Isometry i) (E : V → Z) (l : Z → Z)
    (hc : ContinuousAt E 0) (hl : ∀ᶠ x in 𝓝 (E 0), ContinuousAt l x)
    (left : ∀ᶠ u in 𝓝 (0 : V), l (E u) = i u)
    (compact : ∀ u : ℕ → V, ∃ (z : Z) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun j => E (u (s j))) atTop (𝓝 z)) : FiniteDimensional ℝ V := by
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hl
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (left.and (hc.tendsto.eventually (Metric.closedBall_mem_nhds _ hδ)))
  apply FiniteDimensional.of_isCompact_closedBall₀ ℝ hε
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  obtain ⟨z,s,hs,hz⟩ := compact u
  have hz' : z ∈ Metric.closedBall (E 0) δ :=
    Metric.isClosed_closedBall.mem_of_tendsto hz (.of_forall fun j => (he (hu (s j))).2)
  have h : Tendsto (fun j => i (u (s j))) atTop (𝓝 (l z)) :=
    ((show ContinuousAt l z from hd hz').tendsto.comp hz).congr'
      (.of_forall fun j => (he (hu (s j))).1)
  have hm : l z ∈ i '' Metric.closedBall (0 : V) ε :=
    (hi.isClosedEmbedding.isClosedMap _ Metric.isClosed_closedBall).mem_of_tendsto h
      (.of_forall fun j => ⟨_,hu (s j),rfl⟩)
  obtain ⟨v,hv,eq⟩ := hm
  rw [← eq] at h
  exact ⟨v,hv,s,hs,hi.isEmbedding.tendsto_nhds_iff.mpr h⟩

theorem LogAction.finite_kernel {C : Submodule ℝ (Forms P)} {V : Submodule ℝ (Maps P)}
    (R : LogAction P a C V) (logs : ∀ u, u ∈ V ↔ LogSection P u)
    (act : SmoothAction P.pieces) (chart : SmoothChart P.pieces)
    (ha : Connections P.pieces a) (hs : StrongLimits P a) :
    FiniteDimensional ℝ R.D.ker := by
  obtain ⟨_,W,E,l,hW,mem,se,sl,h0,he,left,right⟩ := chart
  have e : V = W := Submodule.ext fun u => (logs u).trans (mem u).symm
  subst W
  let : CompleteSpace V := hW.isComplete.completeSpace_coe
  let : CompleteSpace R.D.ker := R.D.isClosed_ker.isComplete.completeSpace_coe
  let i := fun x : R.D.ker => x.val.val
  have hi : Isometry i := V.subtypeₗᵢ.isometry.comp R.D.ker.subtypeₗᵢ.isometry
  refine finite_of_local_inverse i hi (E ∘ i) l
    (se.continuous.comp hi.continuous).continuousAt (sl.mono fun _ h => h.continuousAt)
    (((hi.continuous.tendsto 0).eventually left).mono fun _ h => h.1) ?_
  intro u
  have ht (n) : Transports P a a (E (i (u n))) := by
    have hv : Exponential (fun x : V => E x.val) := fun x => he x.val
    have eq : E (i (u n)) = R.E (u n).val :=
      hv.eq R.expValue (x := (u n).val) rfl
    rw [eq]
    exact R.fixed act _ ((R.kernel _).mp (u n).property)
  obtain ⟨v,s,hm,hv,_⟩ := hs (fun _ => a) (fun _ => a) (fun n => E (i (u n)))
    tendsto_const_nhds tendsto_const_nhds (fun n => ⟨ha,ha,ht n⟩)
  exact ⟨v,s,hm,hv⟩
section Orthogonal
open Set
def dataMatrix (P : Presentation B p) (i : Fin P.n) : Data P →L[ℝ] Lp (Mat r) p μ :=
  ∑ j : Fin r, ∑ k : Fin r,
    let e : ℂ →L[ℝ] Mat r := (Matrix.singleLinearMap ℝ j k).toContinuousLinearMap
    let v : Data P →L[ℝ] DomainLp ℂ Ω p :=
      { toFun := fun z => z i j k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, cont := by fun_prop }
    (e.compLpL p μ).comp v

theorem dataMatrix_ae (z : Data P) (i : Fin P.n) :
    dataMatrix P i z =ᵐ[μ] readData P z i := by
  unfold dataMatrix
  simp only [sum_apply,ContinuousLinearMap.comp_apply]
  let e := fun j k : Fin r => (Matrix.singleLinearMap ℝ j k :
    ℂ →ₗ[ℝ] Mat r).toContinuousLinearMap
  let w := fun j k => (e j k).compLpL p μ (z i j k)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => ∑ k, w j k),
    ae_all_iff.mpr fun j => Lp.coeFn_fun_finsetSum Finset.univ (w j),
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
      (e j k).coeFn_compLpL (z i j k)] with x hx hy hz
  refine hx.trans ?_
  simp_rw [hy]
  refine Eq.trans ?_ (Matrix.sum_sum_single (fun j k => (z i j k : X → ℂ) x))
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hz j k

theorem integralPair {s : Set X} (hs : s ⊆ (Ω : Set X))
    (i : Fin P.n) (f : X → Mat r) (hf : MemLp f (ENNReal.conjExponent p) μ) :
    ∃ l : Data P →L[ℝ] ℝ, ∀ z, l z = ∫ x in s, G.inner (readData P z i x) (f x) := by
  let ν := (volume : Measure X).restrict s
  have hν : ν ≤ μ := Measure.restrict_mono hs le_rfl
  have h1 : ν ≤ (1 : ℝ≥0∞) • μ := by simpa using hν
  let R : Lp (Mat r) p μ →L[ℝ] Lp (Mat r) p ν :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top h1
  let b : Mat r →L[ℝ] Mat r →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp G.inner).toContinuousLinearMap
  let : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨by simp only [ENNReal.conjExponent]; exact le_self_add⟩
  have h := hf.mono_measure hν
  refine ⟨((b.lpPairing ν p (ENNReal.conjExponent p)).flip (h.toLp f)).comp
    (R.comp (dataMatrix P i)),fun z => ?_⟩
  change b.lpPairing ν p _ (R (dataMatrix P i z)) _ = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  have hr : R (dataMatrix P i z) =ᵐ[ν] readData P z i :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top h1 _).trans
      (ae_restrict_of_ae_restrict_of_subset hs (dataMatrix_ae z i))
  filter_upwards [hr,h.coeFn_toLp] with x hx hy
  rw [hx,hy]
  rfl

def CompatibleData (P : Presentation B p) (z : Data P) :=
  (∀ i, ∀ᵐ x ∂μ, readData P z i x ∈ G.lie) ∧
  ∀ i j, ∀ d ∈ P.pieces i j, ∀ᵐ x ∂volume.restrict (d.V : Set X),
    readData P z i (d.c.toFun x) * value d.t x = value d.t x * readData P z j x

theorem readData_add (z w : Data P) (i : Fin P.n) :
    ∀ᵐ x ∂μ, readData P (z + w) i x = readData P z i x + readData P w i x := by
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
    Lp.coeFn_add (z i j k) (w i j k)] with x hx
  exact Matrix.ext hx

theorem readData_smul (s : ℝ) (z : Data P) (i : Fin P.n) :
    ∀ᵐ x ∂μ, readData P (s • z) i x = s • readData P z i x := by
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
    Lp.coeFn_smul s (z i j k)] with x hx
  exact Matrix.ext hx

def compatibleSpace (P : Presentation B p) : Submodule ℝ (Data P) where
  carrier := {z | CompatibleData P z}
  zero_mem' := by
    have h := zeroData P
    constructor
    · intro i
      filter_upwards [h i] with x hx
      rw [hx]
      exact G.lie.zero_mem
    intro i j d _
    filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (h i)),
      ae_restrict_of_ae_restrict_of_subset d.subV (h j)] with x hx hy
    rw [hx,hy,zero_mul,mul_zero]
  add_mem' := by
    intro z w hz hw
    constructor
    · intro i
      filter_upwards [hz.1 i,hw.1 i,readData_add z w i] with x hx hy he
      rw [he]
      exact G.lie.add_mem hx hy
    intro i j d hd
    filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (readData_add z w i)),
      ae_restrict_of_ae_restrict_of_subset d.subV (readData_add z w j),
      hz.2 i j d hd,hw.2 i j d hd] with x hx hy h1 h2
    rw [hx,hy,add_mul,mul_add,h1,h2]
  smul_mem' := by
    intro s z hz
    constructor
    · intro i
      filter_upwards [hz.1 i,readData_smul s z i] with x hx he
      rw [he]
      exact G.lie.smul_mem s hx
    intro i j d hd
    filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU (readData_smul s z i)),
      ae_restrict_of_ae_restrict_of_subset d.subV (readData_smul s z j),
      hz.2 i j d hd] with x hx hy h
    rw [hx,hy,smul_mul_assoc,mul_smul_comm,h]

open private entries from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeLogModel

theorem compatibleClosed (P : Presentation B p) :
    IsClosed (compatibleSpace P : Set (Data P)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro z w hz hw
  let c := fun (v : Data P) (q : Fin P.n × Fin r × Fin r) => v q.1 q.2.1 q.2.2
  have hc (q) : Continuous fun v => c v q := by unfold c; fun_prop
  obtain ⟨σ,_,hs⟩ := entries (fun n => c (z n)) (c w)
    (fun q => ((hc q).tendsto _).comp hw) Finset.univ
  have hm : ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun n => readData P (z (σ n)) i x) atTop (𝓝 (readData P w i x)) := by
    filter_upwards [ae_all_iff.mpr fun q => hs q (Finset.mem_univ _)] with x hx
    intro i
    have ht : Tendsto (fun n j k => c (z (σ n)) (i,j,k) x) atTop
        (𝓝 (fun j k => c w (i,j,k) x)) :=
      tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => hx (i,j,k)
    exact (show Continuous (Matrix.of : Field r ℂ → Mat r) from
      continuous_id.matrixOf).continuousAt.tendsto.comp ht
  change ∀ n, CompatibleData P (z n) at hz
  constructor
  · intro i
    filter_upwards [hm,ae_all_iff.mpr fun n => (hz (σ n)).1 i] with x hx hn
    exact G.lie.closed_of_finiteDimensional.mem_of_tendsto (hx i) (.of_forall hn)
  intro i j d hd
  filter_upwards [d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU hm),
    ae_restrict_of_ae_restrict_of_subset d.subV hm,
    ae_all_iff.mpr fun n => (hz (σ n)).2 i j d hd] with x hx hy hn
  exact tendsto_nhds_unique_of_eventuallyEq ((hx i).mul tendsto_const_nhds)
    (tendsto_const_nhds.mul (hy j)) (.of_forall hn)
end Orthogonal

section Complements
open Set

theorem weightedMemLp {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {P : Presentation B q} (g : RiemannianMetric M) (u : Maps P) (i : Fin P.n) (t : ℝ≥0∞) :
    MemLp (fun x => Real.sqrt (metric P g i x).det • value (u i) x) t μ := by
  obtain ⟨F,hF,hrep,hd⟩ := densityRepresentative hq h4 g u i
  have hc : IsCompact (closure (Ω : Set X)) := by
    rw [show closure (Ω : Set X) = Metric.closedBall 0 1 from closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_mono subset_closure |>.trans_lt hc.measure_lt_top).ne
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn (hd.smul hF)
  refine (MemLp.of_bound (((hd.smul hF).mono subset_closure).aestronglyMeasurable
    Ω.isOpen.measurableSet) K ?_).ae_eq ?_
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hK x (subset_closure hx)
  filter_upwards [hrep] with x hx
  simp [hx]

def firstPatch (P : Presentation B p) (i : Fin P.n) :=
  {x ∈ (Ω : Set X) | ∀ j < i, (P.patch i).param x ∉ (P.patch j).region}

theorem pairing_exists {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {P : Presentation B q} (g : RiemannianMetric M) (u : Maps P) :
    ∃ L : Data P →L[ℝ] ℝ, ∀ z, L z = ∑ i, ∫ x in firstPatch P i,
      Real.sqrt (metric P g i x).det * G.inner (readData P z i x) (value (u i) x) := by
  choose l hl using fun i => integralPair (s := firstPatch P i) (fun _ h => h.1)
    i _ (weightedMemLp hq h4 g u i _)
  refine ⟨∑ i, l i,fun z => ?_⟩
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hl]
  simp only [map_smul,smul_eq_mul]

def rawLinear (P : Presentation B p) : Maps P →L[ℝ] Data P where
  toFun := raw
  map_add' := by
    intro v w
    funext i j k
    exact map_add (sobolevUnderlyingCLM (𝕜 := ℂ) Ω 2 p) (v i j k) (w i j k)
  map_smul' := by
    intro s v
    funext i j k
    exact map_smul ((sobolevUnderlyingCLM (𝕜 := ℂ) Ω 2 p).restrictScalars ℝ) s (v i j k)
  cont := by
    refine continuous_pi fun i => continuous_pi fun j => continuous_pi fun k => ?_
    exact (sobolevUnderlyingCLM (𝕜 := ℂ) Ω 2 p).continuous.comp
      ((continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i)))

theorem target_exists {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    {P : Presentation B q} (g : RiemannianMetric M) (a : Forms P) :
    ∃ Y : Submodule ℝ (Data P), IsClosed (Y : Set (Data P)) ∧
      ∀ z, z ∈ Y ↔ Target P g a z := by
  choose l hl using pairing_exists (P := P) hq h4 g
  let H := {u : Maps P // LogSection P u ∧ Parallel P a u}
  let V := ⨅ u : H, (l u.val).ker
  refine ⟨compatibleSpace P ⊓ V,(compatibleClosed P).inter ?_,fun z => ?_⟩
  · unfold V
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun u => (l u.val).isClosed_ker
  have he : z ∈ V ↔ Perp P g a (readData P z) := by
    simp only [V,Submodule.mem_iInf]
    change (∀ u : H, l u.val z = 0) ↔ _
    simp only [hl]
    exact ⟨fun h u hu hp => h ⟨u,hu,hp⟩,fun h u => h u.val u.property.1 u.property.2⟩
  rw [Submodule.mem_inf,he]
  exact and_assoc

theorem log_comap (Y : Submodule ℝ (Data P))
    (h : ∀ z, z ∈ Y ↔ Target P g a z) (u : Maps P) :
    u ∈ Y.comap (rawLinear P).toLinearMap ↔
      LogSection P u ∧ Perp P g a (fun i => value (u i)) := by
  rw [Submodule.mem_comap,h]
  exact and_assoc.symm
end Complements

/-- The relative Coulomb slice and its local quotient for a smooth ASD connection.
The logarithms and the range of the adjoint use the same orthogonality conditions,
pulled back from the data space by the zeroth Sobolev component. -/
theorem relativeSlice : result := by
  apply relativeSlice_of_elliptic
  intro M hM r G B g o dim A asd q _ hq h4 P a ha C cc hC
  obtain ⟨Y,cy,hY⟩ := target_exists (P := P) hq h4 g a
  let L := Y.comap (rawLinear P).toLinearMap
  have cl : IsClosed (L : Set (Maps P)) := cy.preimage (rawLinear P).continuous
  have hL : ∀ u, u ∈ L ↔ LogSection P u ∧ Perp P g a (fun i => value (u i)) :=
    log_comap Y hY
  have hm := metricSmooth (P := P) g
  have hp : ∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef :=
    metricPositive (P := P) g
  obtain ⟨S,hS⟩ := adjoint_exists hM B g o dim A asd q hq h4 P a ha hm hp C Y cc cy hC hY
  refine ⟨⟨L, Y, cl, cy, hL, hY, S, hS, ?_, ?_, ?_, ?_⟩⟩
  · exact adjoint_energy hM B g o dim A asd q hq h4 P a ha hm hp C Y cc cy hC hY S hS
  · exact laplacian_dense hM B g o dim A asd q hq h4 P a ha hm hp C Y cc cy hC hY L cl hL S hS
  · obtain ⟨K,hK⟩ := global_estimate hM B g o dim A asd q hq h4 P a ha hm
      (fun i _ hx => hp i hx)
    refine ⟨K, fun u b hd => ?_⟩
    obtain ⟨hu,hu'⟩ := (hL _).mp u.property
    exact hK u.val hu hu' b.val ((hC _).mp b.property) hd (S b).val
      ((hY _).mp (S b).property) (hS b)
  · exact stabilizer_invariant hM B g o dim A asd q hq h4 P a ha hm hp C Y cc cy hC hY S hS

end IndexGeometry.GEO12.ASDSlice
