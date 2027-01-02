import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Completion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Homomorphisms
import Mathlib.Analysis.CStarAlgebra.lpSpace

namespace IndexGeometry.AN10.Completion
open scoped ENNReal
universe u v w

private theorem closeImage {A : Type u} {B : Type v} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalCStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Injective f) :
    ∃ (C : Type v) (_ : NonUnitalCStarAlgebra C) (j : A →⋆ₙₐ[ℂ] C),
      Function.Injective j ∧ DenseRange j ∧ ∀ a, ‖j a‖ = ‖f a‖ := by
  let S := f.range.topologicalClosure
  have : IsClosed (S : Set B) := f.range.isClosed_topologicalClosure
  let j := f.codRestrict S fun a => f.range.le_topologicalClosure (f.mem_range_self a)
  refine ⟨S, inferInstance, j, fun a b h => hf (congrArg Subtype.val h), ?_, fun a => rfl⟩
  change DenseRange (Set.inclusion (subset_closure (s := Set.range f)) ∘ Set.rangeFactorization f)
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

theorem construction : Spec.Construction.{u,v,w} := by
  intro A _ _ _ _ _ _ I E _ ρ hb hs
  let f : A →⋆ₙₐ[ℂ] lp E ∞ :=
    { toFun := fun a => ⟨fun i => ρ i a, memℓp_infty (hb a)⟩
      map_zero' := lp.ext (funext fun i => map_zero (ρ i))
      map_add' := fun a b => lp.ext (funext fun i => map_add (ρ i) a b)
      map_mul' := fun a b => lp.ext (funext fun i => map_mul (ρ i) a b)
      map_smul' := fun c a => lp.ext (funext fun i => map_smul (ρ i) c a)
      map_star' := fun a => lp.ext (funext fun i => map_star (ρ i) a) }
  have hf : Function.Injective f := fun a b h => hs a b fun i =>
    congrArg (fun x : lp E ∞ => x i) h
  obtain ⟨C, inst, j, hj, hd, hn⟩ := closeImage f hf
  refine ⟨C, inst, j, hj, hd, hn, fun a => ?_⟩
  change ‖f (star a * a)‖ = ‖f a‖ ^ 2
  rw [map_mul, map_star, CStarRing.norm_star_mul_self, sq]

private theorem extendFunction {A B C : Type*} [MetricSpace B] [MetricSpace C] [CompleteSpace C]
    {j : A → B} (hd : DenseRange j) (f : A → C)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist (j x) (j y)) :
    ∃ g : B → C, Continuous g ∧ ∀ a, g (j a) = f a := by
  have d : Dense (Set.range j) := hd
  choose r hr using fun x : Set.range j => x.property
  have hu : UniformContinuous (f ∘ r) := by
    apply LipschitzWith.uniformContinuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Function.comp_apply, hr, NNReal.coe_one, one_mul, Subtype.dist_eq] using hf (r x) (r y)
  refine ⟨d.extend (f ∘ r), (d.uniformContinuous_extend hu).continuous, fun a => ?_⟩
  let x : Set.range j := ⟨j a, a, rfl⟩
  refine (d.extend_of_ind hu x).trans (dist_le_zero.mp ?_)
  simpa only [Function.comp_apply, hr, show x.val = j a from rfl, dist_self] using hf (r x) a

private theorem continuousHom {B C : Type*} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (f : B →⋆ₙₐ[ℂ] C) : Continuous f := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_eq_norm, map_sub, NNReal.coe_one, one_mul] using
    C02.Homomorphisms.quotientAndControl.2.1 B C f (x - y)

theorem extension : Spec.Extension.{u,v,w} := by
  intro A _ _ _ _ _ _ B _ j hd C _ f hf
  obtain ⟨g, hg, he⟩ := extendFunction hd f (by
    intro x y
    simpa only [dist_eq_norm, map_sub] using hf (x - y))
  let G : B →⋆ₙₐ[ℂ] C :=
    { toFun := g
      map_zero' := by simpa using he 0
      map_add' := by
        intro x y
        induction x, y using hd.induction_on₂
        · exact isClosed_eq (by fun_prop) (by fun_prop)
        · rename_i a b
          rw [← map_add, he, he, he, map_add]
      map_mul' := by
        intro x y
        induction x, y using hd.induction_on₂
        · exact isClosed_eq (by fun_prop) (by fun_prop)
        · rename_i a b
          rw [← map_mul, he, he, he, map_mul]
      map_smul' := by
        intro c x
        induction x using hd.induction_on
        · exact isClosed_eq (by fun_prop) (by fun_prop)
        · rename_i a
          rw [← map_smul, he, he, map_smul]
          rfl
      map_star' := by
        intro x
        induction x using hd.induction_on
        · exact isClosed_eq (by fun_prop) (by fun_prop)
        · rename_i a
          rw [← map_star, he, he, map_star] }
  refine ⟨G, he, fun F hF => ?_⟩
  have h : (F : B → C) = g :=
    hd.equalizer (continuousHom F) hg (funext fun a => (hF a).trans (he a).symm)
  exact DFunLike.ext _ _ (congrFun h)

theorem comparison : Spec.Comparison.{u,v,w} := by
  intro A _ _ _ _ _ _ B _ j hd C _ k hk h
  obtain ⟨g, he, _⟩ := extension A B j hd C k h
  refine ⟨g, fun c => ?_, he⟩
  have hc := C02.Homomorphisms.quotientAndControl.2.2.2 B C g
  exact hk.induction_on (p := fun x => x ∈ Set.range g) c hc fun a => ⟨j a, he a⟩

theorem representations : Spec.Representations.{u,v,w} := by
  intro A _ _ _ _ _ _ B _ j hd H _ _ _ π
  refine ⟨fun a => C02.Homomorphisms.quotientAndControl.2.1 B _ π (j a), ?_⟩
  let S := Submodule.span ℂ {y : H | ∃ (a : A) (x : H), π (j a) x = y}
  let T := Submodule.span ℂ {y : H | ∃ (b : B) (x : H), π b x = y}
  change Dense (T : Set H) ↔ Dense (S : Set H)
  constructor
  · intro h
    have ht : T ≤ S.topologicalClosure := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, x, rfl⟩
      have hc : Continuous fun b => π b x := (continuousHom π).clm_apply continuous_const
      exact hd.induction_on (p := fun z => π z x ∈ S.topologicalClosure) b
        (S.isClosed_topologicalClosure.preimage hc)
        fun a => S.le_topologicalClosure (Submodule.subset_span ⟨a, x, rfl⟩)
    exact fun x => closure_minimal ht S.isClosed_topologicalClosure (h x)
  · intro h
    have hs : S ≤ T := by
      apply Submodule.span_mono
      rintro _ ⟨a, x, rfl⟩
      exact ⟨j a, x, rfl⟩
    exact Dense.mono hs h

end IndexGeometry.AN10.Completion
