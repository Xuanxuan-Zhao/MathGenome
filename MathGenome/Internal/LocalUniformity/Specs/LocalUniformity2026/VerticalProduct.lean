import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ResultV
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FiniteModels
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Substitute
import Mathlib.Topology.Homotopy.Product

open scoped Manifold ContDiff

namespace LocalUniformity.VerticalProductSpec

noncomputable section

universe u v u' v'

private theorem simplyConnectedProduct (G : Type v) (H : Type v')
    [TopologicalSpace G] [TopologicalSpace H] [SimplyConnectedSpace G] [SimplyConnectedSpace H] :
    SimplyConnectedSpace (G × H) := by
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨inferInstance, ?_⟩
  intro x y p q
  obtain ⟨a⟩ := SimplyConnectedSpace.paths_homotopic
    (p.map continuous_fst) (q.map continuous_fst)
  obtain ⟨b⟩ := SimplyConnectedSpace.paths_homotopic
    (p.map continuous_snd) (q.map continuous_snd)
  have hp : (p.map continuous_fst).prod (p.map continuous_snd) = p := by ext t <;> rfl
  have hq : (q.map continuous_fst).prod (q.map continuous_snd) = q := by ext t <;> rfl
  rw [← hp, ← hq]
  exact ⟨Path.Homotopic.prodHomotopy a b⟩

private local instance productCharts (G : NilpotentLieGroup.{u,v})
    (H : NilpotentLieGroup.{u',v'}) : ChartedSpace (G.Model × H.Model) (G.G × H.G) :=
  prodChartedSpace G.Model G.G H.Model H.G

/-- The direct product with the product smooth structure. -/
abbrev productGroup (G : NilpotentLieGroup.{u,v}) (H : NilpotentLieGroup.{u',v'}) :
    NilpotentLieGroup.{max u u', max v v'} where
  Model := G.Model × H.Model
  G := G.G × H.G
  manifold := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold ((𝓘(ℝ, G.Model)).prod (𝓘(ℝ, H.Model))) ∞ (G.G × H.G))
  lieGroup := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (LieGroup ((𝓘(ℝ, G.Model)).prod (𝓘(ℝ, H.Model))) ∞ (G.G × H.G))
  simplyConnected := simplyConnectedProduct G.G H.G

private theorem latticeProduct {G : Type v} {H : Type v'} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    {Γ : Subgroup G} {Λ : Subgroup H} (hΓ : IsLattice Γ) (hΛ : IsLattice Λ) :
    IsLattice (Γ.prod Λ) := by
  let := hΓ.1
  let := hΛ.1
  let := hΓ.2
  let := hΛ.2
  let f : (G ⧸ Γ) × (H ⧸ Λ) → (G × H) ⧸ (Γ.prod Λ) := fun p =>
    Quotient.liftOn₂ p.1 p.2 (fun x y => QuotientGroup.mk (x,y)) (by
      intro x x' y y' hx hy
      exact QuotientGroup.eq.mpr ⟨QuotientGroup.leftRel_apply.mp hx,
        QuotientGroup.leftRel_apply.mp hy⟩)
  refine ⟨(Homeomorph.Set.prod (Γ : Set G) (Λ : Set H)).discreteTopology_iff.mpr inferInstance,
    Function.Surjective.compactSpace (f := f) ?_ ?_⟩
  swap
  · intro y
    obtain ⟨⟨g,h⟩, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨(QuotientGroup.mk g, QuotientGroup.mk h), rfl⟩
  · rw [← ((QuotientGroup.isOpenQuotientMap_mk (N := Γ)).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := Λ))).continuous_comp_iff]
    exact QuotientGroup.continuous_mk

private theorem layerLatticeProduct {G : Type v} {H : Type v'} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (S : Subgroup G) (T : Subgroup H) {Γ : Subgroup G} {Λ : Subgroup H}
    (hΓ : IsLattice (Γ.subgroupOf S)) (hΛ : IsLattice (Λ.subgroupOf T)) :
    IsLattice ((Γ.prod Λ).subgroupOf (S.prod T)) := by
  let h : S × T ≃ₜ (S.prod T) := (Homeomorph.Set.prod (S : Set G) (T : Set H)).symm
  let e : S × T ≃* (S.prod T) := ⟨h.toEquiv, fun _ _ => rfl⟩
  let K := (Γ.subgroupOf S).prod (Λ.subgroupOf T)
  let L := (Γ.prod Λ).subgroupOf (S.prod T)
  let := (latticeProduct hΓ hΛ).1
  let := (latticeProduct hΓ hΛ).2
  have hm (x : S × T) : h x ∈ (L : Set (S.prod T)) ↔ x ∈ (K : Set (S × T)) := Iff.rfl
  let f : (S × T) ⧸ K → (S.prod T) ⧸ L := Quotient.lift
    (fun x => QuotientGroup.mk (e x)) (by
      intro x y hxy
      apply QuotientGroup.eq.mpr
      rw [← map_inv, ← map_mul]
      exact (hm _).mpr (QuotientGroup.leftRel_apply.mp hxy))
  refine ⟨(h.subtype (fun x => (hm x).symm)).discreteTopology_iff.mp inferInstance,
    Function.Surjective.compactSpace (f := f) ?_ ?_⟩
  swap
  · intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨QuotientGroup.mk x, rfl⟩
  · apply (QuotientGroup.isQuotientMap_mk K).continuous_iff.mpr
    exact (QuotientGroup.continuous_mk (N := L)).comp h.continuous

/-- The filtration is padded by its existing trivial terms before taking the product. -/
def productSpace {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{u',v'}}
    {j k l : ℕ} (A : FilteredNilmanifold G j) (B : FilteredNilmanifold H k)
    (hj : j ≤ l) (hk : k ≤ l) : FilteredNilmanifold (productGroup G H) l where
  lattice := A.lattice.prod B.lattice
  isLattice := latticeProduct A.isLattice B.isLattice
  layer i := (A.layer i).prod (B.layer i)
  layer_zero := by simp [A.layer_zero, B.layer_zero, Subgroup.top_prod_top]
  layer_one := by simp [A.layer_one, B.layer_one, Subgroup.top_prod_top]
  decreasing _ _ h := fun _ x => ⟨A.decreasing h x.1, B.decreasing h x.2⟩
  trivial i h := by simp [A.trivial i (hj.trans_lt h), B.trivial i (hk.trans_lt h),
    Subgroup.bot_prod_bot]
  commutator_le i s :=
    (Subgroup.commutator_prod_prod (A.layer i) (A.layer s) (B.layer i) (B.layer s)).le.trans
      (fun _ x => ⟨A.commutator_le i s x.1, B.commutator_le i s x.2⟩)
  closed i := (A.closed i).prod (B.closed i)
  connected i := (A.connected i).prod (B.connected i)
  rational i := layerLatticeProduct _ _ (A.rational i) (B.rational i)

section
variable {G : NilpotentLieGroup.{u,v}} {H : NilpotentLieGroup.{u',v'}}
  {j k l : ℕ} {A : FilteredNilmanifold G j} {B : FilteredNilmanifold H k}
  (hj : j ≤ l) (hk : k ≤ l)

def firstCoset : (productSpace A B hj hk).Quotient → A.Quotient :=
  Quotient.lift (fun x => QuotientGroup.mk x.1) (fun _ _ e =>
    QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp e).1)

def secondCoset : (productSpace A B hj hk).Quotient → B.Quotient :=
  Quotient.lift (fun x => QuotientGroup.mk x.2) (fun _ _ e =>
    QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp e).2)

def productObservable (F : A.Quotient → ℂ) (J : B.Quotient → ℂ) :
    (productSpace A B hj hk).Quotient → ℂ := fun x =>
  F (firstCoset hj hk x) * conjugate (J (secondCoset hj hk x))

end

def exponentialStatement : Prop :=
  ∀ (G : NilpotentLieGroup.{u,v}) (H : NilpotentLieGroup.{u',v'})
    (X : (productGroup G H).Algebra), (productGroup G H).exp X = (G.exp X.1, H.exp X.2)

def bracketStatement : Prop :=
  ∀ (G : NilpotentLieGroup.{u,v}) (H : NilpotentLieGroup.{u',v'})
    (X Y : (productGroup G H).Algebra),
    (⁅X, Y⁆ : (productGroup G H).Algebra) =
      (LieAlgebra.ad ℝ G.Algebra X.1 Y.1, LieAlgebra.ad ℝ H.Algebra X.2 Y.2)

def basisStatement : Prop :=
  ∀ {j k l d e : ℕ} (A : FiniteModelsSpec.Model.{u,v} j d)
    (B : FiniteModelsSpec.Model.{u',v'} k e) (hj : j ≤ l) (hk : k ≤ l)
    (M : ℝ), 1 ≤ M → A.basis.structureConstantsHeightAtMost M →
    B.basis.structureConstantsHeightAtMost M →
    ∃ (V : AdaptedIntegralBasis (productSpace A.space B.space hj hk) (d + e))
      (σ : Fin (d + e) ≃ (Fin d ⊕ Fin e)),
      V.structureConstantsHeightAtMost M ∧
      (∀ X : (productGroup A.group B.group).Algebra, ∀ i,
        V.basis.repr X (σ.symm i) =
          Sum.elim (fun s => A.basis.basis.repr X.1 s) (fun s => B.basis.basis.repr X.2 s) i) ∧
      (∀ x y,
        A.basis.quotientDistance (firstCoset hj hk x) (firstCoset hj hk y) ≤ V.quotientDistance x y ∧
        B.basis.quotientDistance (secondCoset hj hk x) (secondCoset hj hk y) ≤ V.quotientDistance x y)

def factorizationStatement : Prop :=
  ∀ l : ℕ, ∃ C : ℕ,
    ∀ {j k d e : ℕ} (A : FiniteModelsSpec.Model.{u,v} j d)
      (B : FiniteModelsSpec.Model.{u',v'} k e) (hj : j ≤ l) (hk : k ≤ l)
      (T : Submodule ℝ A.group.Algebra) (a : Module.Basis (Fin 1) ℝ T) (Z : T) (m : ℤ)
      (F : A.space.Quotient → ℂ) (J : B.space.Quotient → ℂ)
      (f : A.space.AdaptedPolynomial) (g : B.space.AdaptedPolynomial)
      (M δ : ℝ) (r : ℤ) (q n : ℕ) (I : ShortInterval) (R : ℝ),
    let L := (q : ℝ) * n
    let W := productSpace A.space B.space hj hk
    let h : ℝ → (productGroup A.group B.group).G := fun t => (FilteredLieGroup.AdaptedPolynomial.eval f t, FilteredLieGroup.AdaptedPolynomial.eval g t)
    let D := 2 + ((d + e : ℕ) : ℝ) + Real.log (2 * M / δ)
    let Q := InvSizeSpec.Q D C
    2 ≤ M → 0 < δ → δ < 1 / 10 → 0 < q → 0 < n →
    A.basis.structureConstantsHeightAtMost M → B.basis.structureConstantsHeightAtMost M →
    FiniteModelsSpec.Observable A M F → FiniteModelsSpec.Observable B M J →
    ResultVSpec.LineData A.basis T a Z m F M →
    D ^ C ≤ Real.log (n : ℝ) →
    δ ≤ ‖ResultVSpec.progressionMean (X := W) (productObservable hj hk F J) h r q n‖ →
    0 < I.length → 1 ≤ R → I.length / L ≤ R → |(I.v - (r : ℝ)) / L| ≤ R →
    ∃ (V : AdaptedIntegralBasis W (d + e)) (σ : Fin (d + e) ≃ (Fin d ⊕ Fin e))
      (S : Subgroup (productGroup A.group B.group).G)
      (ε w γ : ℝ → (productGroup A.group B.group).G),
      V.structureConstantsHeightAtMost M ∧
      (∀ X : (productGroup A.group B.group).Algebra, ∀ i,
        V.basis.repr X (σ.symm i) =
          Sum.elim (fun s => A.basis.basis.repr X.1 s) (fun s => B.basis.basis.repr X.2 s) i) ∧
      V.subgroupHeightAtMost S Q ∧
      V.smoothOn ε ⟨r, L⟩ Q ∧
      V.smoothOn ε I (SubstituteSpec.smoothBound l Q R) ∧
      W.IsAdapted w ∧ V.denominatorAtMost γ (Q * (q : ℝ) ^ l) ∧
      (∀ t, h t = ε t * w t * γ t) ∧ (∀ t, w t ∈ S) ∧
      (∀ X : T, (A.group.exp (X : A.group.Algebra), 1) ∈ S →
        A.group.exp (X : A.group.Algebra) = 1)

end

end LocalUniformity.VerticalProductSpec
