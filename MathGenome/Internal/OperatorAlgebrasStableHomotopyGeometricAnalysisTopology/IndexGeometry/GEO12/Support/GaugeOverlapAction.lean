import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeOverlapAction
import MathGenome.Internal.FourierSobolev.P102.Sobolev.LipschitzExtension
import MathGenome.Internal.FourierSobolev.P102.U4.BiLipschitzPullback
import MathGenome.Internal.FourierSobolev.P102.U4.ChainProduct

noncomputable section
open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev
open scoped NNReal ENNReal Matrix
namespace IndexGeometry.GEO12.Support.GaugeOverlapAction
open IndexGeometry.GEO12.GaugeSpaces IndexGeometry.GEO12.Gauge
set_option maxHeartbeats 800000

private abbrev W (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :=
  P102.U4.Sobolev ℂ Ω k p
variable {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ} {G : StructureGroup r}

private theorem groupBound {a : Coeff Ω p r 1}
    (h : ∀ᵐ x ∂volume.restrict (Ω : Set X), value a x ∈ G.carrier) (j k : Fin r) :
    MemLp (sobolevUnderlying (a j k)) ⊤ (volume.restrict (Ω : Set X)) := by
  obtain ⟨C,hC⟩ := G.compact.exists_bound_of_continuousOn
    (show Continuous (fun m : Mat r => m j k) from continuous_apply_apply _ _).continuousOn
  exact memLp_top_of_bound (Lp.aestronglyMeasurable _) C (h.mono fun x hx => hC _ hx)

private theorem prodJet (a b : Coeff Ω p r 1)
    (ha : ∀ᵐ x ∂volume.restrict (Ω : Set X), value a x ∈ G.carrier)
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set X), value b x ∈ G.carrier) :
    ∃ w : Coeff Ω p r 1, ∀ᵐ x ∂volume.restrict (Ω : Set X),
      value w x = value a x * value b x ∧ ∀ i, partialAt w i x =
        partialAt a i x * value b x + value a x * partialAt b i x := by
  choose f hf hd using fun (j k l : Fin r) =>
    product_rule ℂ Ω p (a j l) (b l k) (groupBound ha j l) (groupBound hb l k)
  let w : Coeff Ω p r 1 := fun j k => ∑ l, f j k l
  have he (j k : Fin r) (α : SobolevIndex 4 1) : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      sobolevDerivative (w j k) α x = ∑ l, sobolevDerivative (f j k l) α x := by
    let D : W Ω p 1 →L[ℂ] DomainLp ℂ Ω p :=
      (PiLp.proj 1 _ α).comp (sobolevSubmodule ℂ Ω 1 p).subtypeL
    change ∀ᵐ x ∂_, D (∑ l, f j k l) x = _
    rw [map_sum]
    exact Lp.coeFn_fun_finsetSum Finset.univ (fun l => D (f j k l))
  refine ⟨w,?_⟩
  have entry (j k : Fin r) : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      value w x j k = (value a x * value b x) j k ∧ ∀ i, partialAt w i x j k =
        (partialAt a i x * value b x + value a x * partialAt b i x) j k := by
    filter_upwards [he j k (zeroSobolevIndex 4 1),ae_all_iff.mpr (hf j k),
      ae_all_iff.mpr fun i => he j k (firstIndex i),
      ae_all_iff.mpr fun l => ae_all_iff.mpr (hd j k l)] with x h h' e e'
    constructor
    · exact h.trans (Finset.sum_congr rfl fun l _ => h' l)
    intro i
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
    refine (e i).trans (Finset.sum_congr rfl fun l _ => ?_)
    exact (e' l i).trans (congrArg (· + _) (mul_comm _ _))
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (entry j)] with x h
  exact ⟨Matrix.ext fun j k => (h j k).1,fun i => Matrix.ext fun j k => (h j k).2 i⟩


private def lower (u : W Ω p 2) : W Ω p 1 := by
  let lift := fun α : SobolevIndex 4 1 =>
    (⟨α.val, α.property.trans (by decide)⟩ : SobolevIndex 4 2)
  refine ⟨WithLp.toLp 1 (fun α => sobolevDerivative u (lift α)), ?_⟩
  apply (mem_sobolevSubmodule_iff Ω 1 p _).mpr
  intro α
  exact (mem_sobolevSubmodule_iff Ω 2 p _).mp u.property (lift α)

private def grad (g : Coeff Ω p r 2) (i : I) (x : X) : Mat r :=
  Matrix.of fun u v => sobolevDerivative (g u v) (⟨{i},by simp⟩ : SobolevIndex 4 2) x

private theorem restrictJet {U : Opens X} (s : U ≤ Ω) (g : Coeff Ω p r 2) :
    ∃ a : Coeff U p r 1, ∀ᵐ x ∂volume.restrict (U : Set X),
      value a x = value g x ∧ ∀ i, partialAt a i x = grad g i x := by
  let a : Coeff U p r 1 := fun j k => Extension.sobolevRestrict s 1 p (lower (g j k))
  refine ⟨a, ?_⟩
  have e (j k : Fin r) := Extension.sobolevRestrict_derivative_ae s 1 p (lower (g j k))
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ae_all_iff.mpr (e j k)]
    with x h
  exact ⟨Matrix.ext fun j k => h j k (zeroSobolevIndex 4 1),
    fun i => Matrix.ext fun j k => h j k (firstIndex i)⟩

private theorem pullJet (d : Overlap Ω p G) (g : Coeff Ω p r 2) :
    ∃ a : Coeff d.V p r 1, ∀ᵐ x ∂volume.restrict (d.V : Set X),
      value a x = value g (d.c.toFun x) ∧ ∀ j, partialAt a j x = d.pull (grad g) j x := by
  obtain ⟨u,hu⟩ := restrictJet d.subU g
  obtain ⟨T,hT,hD,_⟩ := bilipschitz_sobolevPullback 4 (by decide) ℂ d.U d.V d.L d.K d.c p
  let a : Coeff d.V p r 1 := fun k l => T (u k l)
  refine ⟨a, ?_⟩
  filter_upwards [d.c.ae_comp hu,
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => hT (u k l),
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ae_all_iff.mpr (hD (u k l))]
    with x H Hv Hd
  refine ⟨Eq.trans (b := value u (d.c.toFun x)) (Matrix.ext fun k l => Hv k l) H.1, ?_⟩
  intro j
  apply Matrix.ext
  intro k l
  rw [Overlap.pull, Matrix.sum_apply]
  refine (Hd k l j).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Matrix.smul_apply, ← H.2 i]
  rfl

private theorem differentiate (d : Overlap Ω p G) (g h : Coeff Ω p r 2)
    (hg : GaugeMap G g) (hh : GaugeMap G h) (eq : d.intertwines g h) :
    ∀ᵐ x ∂volume.restrict (d.V : Set X), ∀ j,
      d.pull (grad g) j x * value d.t x + value g (d.c.toFun x) * partialAt d.t j x =
      partialAt d.t j x * value h x + value d.t x * grad h j x := by
  obtain ⟨u,hu⟩ := pullJet d g
  obtain ⟨v,hv⟩ := restrictJet d.subV h
  have gu : ∀ᵐ x ∂volume.restrict (d.V : Set X), value u x ∈ G.carrier := by
    filter_upwards [hu,d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU hg)]
      with x hx hy
    exact hx.1.symm ▸ hy
  have gv : ∀ᵐ x ∂volume.restrict (d.V : Set X), value v x ∈ G.carrier := by
    filter_upwards [hv,ae_restrict_of_ae_restrict_of_subset d.subV hh] with x hx hy
    exact hx.1.symm ▸ hy
  obtain ⟨w,hw⟩ := prodJet u d.t gu d.group
  obtain ⟨z,hz⟩ := prodJet d.t v d.group gv
  have same : ∀ᵐ x ∂volume.restrict (d.V : Set X), value w x = value z x := by
    filter_upwards [hu,hv,hw,hz,eq] with x a b c e f
    rw [c.1,e.1,a.1,b.1,f]
  have wz : w = z := by
    funext i j
    apply sobolevUnderlying_injective d.V 1 p
    exact Lp.ext (same.mono fun x hx => congrArg (fun m : Mat r => m i j) hx)
  subst z
  filter_upwards [hu,hv,hw,hz] with x a b c e
  intro j
  rw [← a.1,← b.1,← a.2 j,← b.2 j,← c.2 j,← e.2 j]

private theorem cancelLeft {u a b : Mat r} (hu : Unitary u) (e : u*a = u*b) : a = b := by
  simpa only [← mul_assoc, hu.1, one_mul] using congrArg (uᴴ * ·) e

private theorem linearize {u A B D : Mat r} (hu : Unitary u)
    (e : B = uᴴ * A * u + uᴴ * D) : u * B = A * u + D := by
  rw [e,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,hu.2,one_mul,one_mul]

private theorem frameCalculation {g h t A B C D P Q R : Mat r}
    (ug : Unitary g) (uh : Unitary h) (ut : Unitary t)
    (eq : g*t = t*h) (de : P*t + g*R = R*h + t*Q)
    (e : B = tᴴ*A*t + tᴴ*R) (f : g*C = A*g + P) (k : D = hᴴ*B*h + hᴴ*Q) :
    D = tᴴ*C*t + tᴴ*R := by
  apply cancelLeft ut
  rw [linearize ut (rfl : tᴴ*C*t + tᴴ*R = _)]
  apply cancelLeft ug
  calc
    g * (t * D) = t * (h * D) := by rw [← mul_assoc,eq,mul_assoc]
    _ = (A*t + R)*h + t*Q := by rw [linearize uh k,mul_add,← mul_assoc,linearize ut e]
    _ = A*(g*t) + (P*t + g*R) := by rw [add_mul,mul_assoc,eq,de,add_assoc]
    _ = g * (C*t + R) := by rw [mul_add,← mul_assoc g C,f,add_mul,mul_assoc,add_assoc]

theorem overlapAction : Specs.IndexGeometry.GEO12.GaugeOverlapAction.overlapAction := by
  intro Ω p hp r G d a b a' b' g h hg hh eq ab ag bh
  filter_upwards [differentiate d g h hg hh eq,eq,ab,d.group,
    d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU hg),
    d.c.ae_comp (ae_restrict_of_ae_restrict_of_subset d.subU ag),
    ae_restrict_of_ae_restrict_of_subset d.subV hh,
    ae_restrict_of_ae_restrict_of_subset d.subV bh] with x de e c t u f v k
  intro j
  apply frameCalculation (G.unitary _ u) (G.unitary _ v) (G.unitary _ t) e (de j) (c j) _ (k j)
  unfold Overlap.pull
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  exact congrArg (_ • ·) (linearize (G.unitary _ u) (f i))

end IndexGeometry.GEO12.Support.GaugeOverlapAction
