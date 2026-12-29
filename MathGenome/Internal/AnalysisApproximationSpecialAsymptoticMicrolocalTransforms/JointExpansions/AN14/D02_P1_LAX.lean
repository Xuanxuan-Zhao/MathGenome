import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_P1_LAX
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.SpectralLoop
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LaxMatrices
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LaxCompatibility
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LinearContinuation

open Set Filter Topology Metric
namespace JointExpansions.AN14
open Compat
noncomputable section
namespace P1
open Specs.JointExpansions.AN14

theorem compatibility : hamiltonCompatibilityIType := by
  intro T q p hT hq hp
  have ho : IsOpen (ordinaryDomainI q T) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have d : ContinuousAt (fun w : Z => w.2 - q w.1) z :=
      continuousAt_snd.sub ((hq.differentiableAt (hT.mem_nhds hz.1)).continuousAt.comp
        continuousAt_fst)
    exact inter_mem (continuousAt_fst.preimage_mem_nhds (hT.mem_nhds hz.1))
      (d.eventually_ne hz.2)
  rw [laxCompatibilityI ho (fun z hz => ⟨hq.differentiableAt (hT.mem_nhds hz.1),
    hp.differentiableAt (hT.mem_nhds hz.1), hz.2⟩)]
  have eqn (t) (ht : t ∈ T) := laxFlatI_iff (hq.differentiableAt (hT.mem_nhds ht))
    (hp.differentiableAt (hT.mem_nhds ht))
  exact ⟨fun h t ht => (eqn t ht).mp fun x hx => h (t,x) ⟨ht,hx⟩,
    fun h z hz => (eqn z.1 hz.1).mpr (h z.1 hz.1) z.2 hz.2⟩

def coeff (t q p : ℂ) (z : Z) : M :=
  !![p, z.2 - q; 4 * (z.2^2 + z.2*q + q^2) + 2*t, -p]

lemma initial (t q p a b : ℂ) :
    ∃ ψ χ : ℂ → ℂ, ψ q = a ∧ χ q = b ∧ regularSolutionI t q p ψ χ := by
  have reg (z : Z) : Reg (coeff t q p) z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [coeff] <;> fun_prop
  obtain ⟨Y,sol,init⟩ := Linear.disk (A := fun z => op (coeff t q p z))
    (b := fun _ => ![a,b]) (V := univ) isOpen_univ
    (mem_ball_self (x := q) zero_lt_one)
    (fun z _ => (reg z).diff.differentiableWithinAt) (by fun_prop)
  let ψ := fun x => Y (0,x) 0
  let χ := fun x => Y (0,x) 1
  refine ⟨ψ, χ, congrFun (init 0 trivial) 0, congrFun (init 0 trivial) 1, ?_⟩
  have sys : ∀ᶠ x in 𝓝 q, HasDerivAt ψ (p * ψ x + (x-q)*χ x) x ∧
      HasDerivAt χ ((4*(x^2+x*q+q^2)+2*t)*ψ x-p*χ x) x := by
    filter_upwards [ball_mem_nhds q zero_lt_one] with x hx
    have h := hasDerivAt_pi.mp (sol.2 0 trivial x hx)
    constructor
    · simpa [apply_op, coeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ψ, χ] using h 0
    · simpa [apply_op, coeff, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ψ, χ,
        sub_eq_add_neg] using h 1
  unfold regularSolutionI
  filter_upwards [sys, eventually_eventually_nhds.mpr sys] with x h near
  refine ⟨h.1,h.2,fun hx => ?_⟩
  have ne := sub_ne_zero.mpr hx
  constructor
  · rw [h.1.deriv]
    field_simp
    <;> ring
  · have d := (h.1.const_mul p).add (((hasDerivAt_id' x).sub_const q).mul h.2)
    have e : deriv ψ =ᶠ[𝓝 x] fun y => p * ψ y + (y-q)*χ y :=
      near.mono fun y hy => hy.1.deriv
    rw [h.1.deriv]
    apply HasDerivAt.congr_of_eventuallyEq _ e
    convert d using 1
    unfold Specs.JointExpansions.AN14.hamiltonianI
    field_simp
    <;> ring

theorem apparent : apparentIType := by
  intro t q p
  refine ⟨initial t q p, ?_⟩
  obtain ⟨f,u,fq,uq,F⟩ := initial t q p 1 0
  obtain ⟨g,v,gq,vq,G⟩ := initial t q p 0 1
  refine ⟨f,g,u,v,F,G,?_⟩
  unfold regularSolutionI at F G
  have cf := F.self_of_nhds
  have cg := G.self_of_nhds
  have c : ContinuousAt (fun x => f x * v x - g x * u x) q :=
    (cf.1.continuousAt.mul cg.2.1.continuousAt).sub
      (cg.1.continuousAt.mul cf.2.1.continuousAt)
  filter_upwards [F,G,c.eventually_ne (y := 0) (by simp [fq,uq,gq,vq])] with x hf hg hn
  intro hx
  rw [hf.1.deriv, hg.1.deriv,
    show f x * (p * g x + (x-q)*v x) - g x * (p * f x + (x-q)*u x) =
      (x-q) * (f x * v x - g x * u x) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hx) hn

end P1

theorem painleveILax : Specs.JointExpansions.AN14.painleveILaxType :=
  ⟨P1.compatibility, P1.apparent, spectralLoopI⟩

end
end JointExpansions.AN14
