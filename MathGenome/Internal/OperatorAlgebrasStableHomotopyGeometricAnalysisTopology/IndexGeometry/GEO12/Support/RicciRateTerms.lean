import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciRateTerms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.RicciHeatTerms

noncomputable section
namespace IndexGeometry.GEO12.RicciWiring
open Geometry RicciBounds Function
variable {M : Manifold} {x : M} {k m : ℕ}

private def derivativePerm : Equiv.Perm (Fin 5) :=
  ⟨![0,1,3,4,2], ![0,1,4,2,3], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

private def divergencePerm : Equiv.Perm (Fin 5) :=
  ⟨![1,3,4,0,2], ![3,0,4,1,2], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

private def framePerm : Equiv.Perm (Fin 4) :=
  ⟨![0,2,3,1], ![0,3,1,2], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

section
variable (p : Tangent M x) (v : Slots x k) (i : Fin k) (a b r s : Tangent M x)

private lemma derivative_args :
    Sum.elim (Fin.cons p v : Slots x (k+1)) ![a,b,r,s] ∘ wire5k i derivativePerm =
      Sum.elim ![p,a,v i,s,b] (update v i r) := by
  rw [wire5k_eval]
  apply congrArg₂ Sum.elim
  · funext j
    fin_cases j <;> rfl
  · rfl

private lemma divergence_args :
    Sum.elim (Fin.cons p v : Slots x (k+1)) ![a,b,r,s] ∘ wire5k i divergencePerm =
      Sum.elim ![a,v i,s,p,b] (update v i r) := by
  rw [wire5k_eval]
  apply congrArg₂ Sum.elim
  · funext j
    fin_cases j <;> rfl
  · rfl

private lemma frame_args :
    Sum.elim v ![a,b,r,s] ∘ wire4k i 2 framePerm =
      Sum.elim ![a,v i,s,b] (update v i r) := by
  rw [wire4k_eval]
  apply congrArg₂ Sum.elim
  · funext j
    fin_cases j <;> rfl
  · rfl
end

lemma traceExchange (g : RiemannianMetric M) (y : M)
    (F : Tangent M y → Tangent M y → Tangent M y → Tangent M y → ℝ)
    (H : Tangent M y → ℝ) :
    traceMetric g y (fun a b => traceMetric g y fun r s => F a b r s * H r) =
    traceMetric g y (fun r s => traceMetric g y (fun a b => F a b r s) * H r) := by
  simp only [traceMetric, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  conv_lhs =>
    arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext; arg 2; ext; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact mul_left_comm _ _ _

private def connectionTerm (σ : Equiv.Perm (Fin 5)) (i : Fin (4+m)) : Term (m+1) :=
  ⟨1,m,Nat.add_comm 1 m,1,wire5k i σ⟩

private def movingTerm (i : Fin (4+m)) : Term m :=
  ⟨0,m,Nat.zero_add _,1,wire4k i 2 framePerm⟩

theorem rateTerms : rateTermsSpec := by
  intro m
  refine ⟨List.ofFn (connectionTerm (m := m) derivativePerm) ++
    List.ofFn (connectionTerm (m := m) divergencePerm), List.ofFn (movingTerm (m := m)), ?_⟩
  intro M g x p v
  simp only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, comp_apply,
    connectionTerm, movingTerm]
  simp only [Term.eval, one_mul]
  simp only [derivative_args p v, divergence_args p v, frame_args v, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [traceExchange g x (fun a b _ s => jet g 1 x ![p,a,v i,s,b])
          (fun r => jet g m x (update v i r)),
        traceExchange g x (fun a b _ s => jet g 1 x ![a,v i,s,p,b])
          (fun r => jet g m x (update v i r))]
    simp only [traceMetric, sub_eq_add_neg, neg_add, neg_mul, add_mul, mul_neg, mul_add,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_neg]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact traceExchange g x (fun a b _ s => jet g 0 x ![a,v i,s,b])
      (fun r => jet g m x (update v i r))

end IndexGeometry.GEO12.RicciWiring
