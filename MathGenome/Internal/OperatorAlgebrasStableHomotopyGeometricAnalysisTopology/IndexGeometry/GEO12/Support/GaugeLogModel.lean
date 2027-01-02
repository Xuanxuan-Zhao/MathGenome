import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeLogModel
import MathGenome.Internal.FourierSobolev.P102.U4.BiLipschitzPullback
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory TopologicalSpace Filter P102.U4
open scoped ENNReal Topology Matrix.Norms.Operator Matrix
namespace IndexGeometry.GEO12.GaugeLogModel
open Gauge GaugeSpaces
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem expIntertwines : Specs.IndexGeometry.GEO12.GaugeLogModel.expIntertwines := by
  intro r a b t h
  have e : SemiconjBy t b a := h.symm
  exact Eq.symm e.exp_right

open NormedSpace in
theorem expCriterion : Specs.IndexGeometry.GEO12.GaugeLogModel.expCriterion := by
  intro r G
  let e := ContinuousLinearEquiv.refl ℝ (Mat r)
  have H : HasStrictFDerivAt exp (e : Mat r →L[ℝ] Mat r) 0 := hasStrictFDerivAt_exp_zero
  let E := H.toOpenPartialHomeomorph exp
  have hz : (0 : Mat r) ∈ E.source := H.mem_toOpenPartialHomeomorph_source
  let C : Mat r × Mat r → Mat r := fun z => z.1 * z.2 * z.1ᴴ
  have hc : Continuous C := (continuous_fst.mul continuous_snd).mul continuous_fst.matrix_conjTranspose
  obtain ⟨W,V,_,hv,hw,hv0,hsub⟩ := generalized_tube_lemma G.compact
    (isCompact_singleton (x := (0 : Mat r))) (E.open_source.preimage hc) (by
      rintro ⟨t,b⟩ ⟨_,hb⟩
      change b = 0 at hb
      simpa [C,hb] using hz)
  refine ⟨E.source ∩ V, inter_mem (E.open_source.mem_nhds hz)
    (hv.mem_nhds (hv0 rfl)), ?_⟩
  intro t ht a ha b hb
  refine ⟨fun h => ?_, expIntertwines a b t⟩
  have hct : t * b * tᴴ * t = t * b := by rw [mul_assoc, (G.unitary t ht).1, mul_one]
  have he : exp a = exp (t * b * tᴴ) := by
    have hh := h.trans (expIntertwines _ _ _ hct).symm
    simpa only [mul_assoc, (G.unitary t ht).2, mul_one] using congrArg (· * tᴴ) hh
  have heq : a = t * b * tᴴ := E.injOn ha.1 (hsub (a := (t,b)) ⟨hw ht,hb.2⟩) he
  rw [heq, hct]

variable {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r n : ℕ}

/-- Extract one subsequence for a finite array of scalar entries. -/
private theorem entries {ι : Type} [Fintype ι]
    (f : ℕ → ι → DomainLp ℂ Ω p) (g : ι → DomainLp ℂ Ω p)
    (h : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (g i))) (s : Finset ι) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i ∈ s, ∀ᵐ x ∂volume.restrict (Ω : Set X),
      Tendsto (fun k => f (σ k) i x) atTop (𝓝 (g i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨σ,hs,hσ⟩ := ih
    obtain ⟨τ,ht,hτ⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((h i).comp hs.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨σ ∘ τ,hs.comp ht,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hτ
    exact (hσ j hj).mono fun _ hx => hx.comp ht.tendsto_atTop

private theorem subseq {f : ℕ → Fin n → Coeff Ω p r 2} {g : Fin n → Coeff Ω p r 2}
    (h : Tendsto f atTop (𝓝 g)) :
    ∃ σ : ℕ → ℕ, ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set X),
      Tendsto (fun k => value (f (σ k) i) x) atTop (𝓝 (value (g i) x)) := by
  let A := sobolevUnderlyingCLM (𝕜 := ℂ) Ω 2 p
  let B := fun (v : Fin n → Coeff Ω p r 2) (q : Fin n × Fin r × Fin r) =>
    A (v q.1 q.2.1 q.2.2)
  obtain ⟨σ,_,hs⟩ := entries (fun k => B (f k)) (B g) (fun q =>
    (A.continuous.tendsto _).comp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp h q.1) q.2.1) q.2.2)) Finset.univ
  refine ⟨σ,fun i => ?_⟩
  filter_upwards [ae_all_iff.mpr fun q => hs q (Finset.mem_univ _)] with x hx
  have ht : Tendsto (fun k u v => B (f (σ k)) (i,u,v) x) atTop
      (𝓝 (fun u v => B g (i,u,v) x)) :=
    tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mpr fun v => hx (i,u,v)
  exact (show Continuous (Matrix.of : Field r ℂ → Mat r) from
    continuous_id.matrixOf).continuousAt.tendsto.comp ht

variable {G : StructureGroup r}

private theorem onOverlap (d : Overlap Ω p G) {P : X → Prop}
    (h : ∀ᵐ x ∂volume.restrict (Ω : Set X), P x) :
    ∀ᵐ x ∂volume.restrict (d.V : Set X), P (d.c.toFun x) ∧ P x :=
  (d.c.ae_comp (h.filter_mono (ae_mono (volume.restrict_mono_set d.subU)))).and
    (h.filter_mono (ae_mono (volume.restrict_mono_set d.subV)))

private def families (D : Fin n → Fin n → Set (Overlap Ω p G)) (T : Set (Mat r)) :
    Set (Fin n → Coeff Ω p r 2) :=
  {f | (∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set X), value (f i) x ∈ T) ∧
    ∀ i j, ∀ d ∈ D i j, d.intertwines (f i) (f j)}

private theorem closedFamilies (D : Fin n → Fin n → Set (Overlap Ω p G))
    {T : Set (Mat r)} (hT : IsClosed T) : IsClosed (families D T) := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hlim
  obtain ⟨σ,hσ⟩ := subseq hlim
  constructor
  · intro i
    filter_upwards [hσ i, ae_all_iff.mpr fun k => (hf (σ k)).1 i] with x hx hmem
    exact hT.mem_of_tendsto hx (Eventually.of_forall hmem)
  intro i j d hd
  filter_upwards [onOverlap d (hσ i), onOverlap d (hσ j),
    ae_all_iff.mpr fun k => (hf (σ k)).2 i j d hd] with x hi hj heq
  exact tendsto_nhds_unique_of_eventuallyEq
    (hi.1.mul (tendsto_const_nhds (x := value d.t x)))
    ((tendsto_const_nhds (x := value d.t x)).mul hj.2) (Eventually.of_forall heq)

theorem groupSpace : Specs.IndexGeometry.GEO12.GaugeLogModel.groupSpace := by
  intro Ω p hp r n G D
  exact ⟨families D G.carrier,closedFamilies D G.compact.isClosed,fun _ => Iff.rfl⟩

private theorem valueZero :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), value (0 : Coeff Ω p r 2) x = 0 := by
  filter_upwards [Lp.coeFn_zero ℂ p (volume.restrict (Ω : Set X))] with x hx
  exact Matrix.ext fun _ _ => hx

private theorem valueAdd (a b : Coeff Ω p r 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), value (a+b) x = value a x + value b x := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    Lp.coeFn_add (sobolevUnderlying (a i j)) (sobolevUnderlying (b i j))] with x hx
  exact Matrix.ext hx

private theorem valueSmul (c : ℝ) (a : Coeff Ω p r 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), value (c • a) x = c • value a x := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    Lp.coeFn_smul c (sobolevUnderlying (a i j))] with x hx
  exact Matrix.ext hx

private def logs (D : Fin n → Fin n → Set (Overlap Ω p G)) :
    Submodule ℝ (Fin n → Coeff Ω p r 2) where
  carrier := families D G.lie
  zero_mem' := by
    constructor
    · intro i
      filter_upwards [valueZero (Ω := Ω) (p := p) (r := r)] with x hx
      rw [Pi.zero_apply,hx]
      exact G.lie.zero_mem
    intro i j d _
    filter_upwards [onOverlap d (valueZero (Ω := Ω) (p := p) (r := r))] with x hx
    rw [Pi.zero_apply,Pi.zero_apply,hx.1,hx.2,zero_mul,mul_zero]
  add_mem' := by
    intro f g hf hg
    constructor
    · intro i
      filter_upwards [valueAdd (f i) (g i), hf.1 i, hg.1 i] with x hx ha hb
      rw [Pi.add_apply,hx]
      exact G.lie.add_mem ha hb
    intro i j d hd
    filter_upwards [onOverlap d (valueAdd (f i) (g i)), onOverlap d (valueAdd (f j) (g j)),
      hf.2 i j d hd,hg.2 i j d hd] with x hi hj ha hb
    rw [Pi.add_apply,Pi.add_apply,hi.1,hj.2,add_mul,mul_add,ha,hb]
  smul_mem' := by
    intro c f hf
    constructor
    · intro i
      filter_upwards [valueSmul c (f i), hf.1 i] with x hx ha
      rw [Pi.smul_apply,hx]
      exact G.lie.smul_mem c ha
    intro i j d hd
    filter_upwards [onOverlap d (valueSmul c (f i)), onOverlap d (valueSmul c (f j)),
      hf.2 i j d hd] with x hi hj ha
    rw [Pi.smul_apply,Pi.smul_apply,hi.1,hj.2,smul_mul_assoc,mul_smul_comm,ha]

theorem logSpace : Specs.IndexGeometry.GEO12.GaugeLogModel.logSpace := by
  intro Ω p hp r n G D
  exact ⟨logs D,closedFamilies D G.lie.closed_of_finiteDimensional,fun _ => Iff.rfl⟩

end IndexGeometry.GEO12.GaugeLogModel
