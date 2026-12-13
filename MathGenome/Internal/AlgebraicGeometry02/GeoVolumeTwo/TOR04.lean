import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TOR04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.StarStep
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.IndexDrop
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR03

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace GeoVolumeTwo.TOR04
open Toric TOR04Spec
universe u

lemma chartPullback {X Y U : Scheme.{u}} (i : U ⟶ X) (j : U ⟶ Y) (p : X ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] [IsSeparated p]
    (h : i ≫ p = j) (d : DenseRange i) : IsPullback i (𝟙 _) p j := by
  have e : i ≫ p = 𝟙 _ ≫ j := by rw [h, Category.id_comp]
  let q := pullback.lift i (𝟙 _) e
  have a : q ≫ pullback.fst p j = i := pullback.lift_fst _ _ _
  have b : q ≫ pullback.snd p j = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsOpenImmersion (q ≫ pullback.fst p j) := a.symm ▸ ‹IsOpenImmersion i›
  have : IsOpenImmersion q := IsOpenImmersion.of_comp q (pullback.fst p j)
  have : IsClosedImmersion (q ≫ pullback.snd p j) := by rw [b]; infer_instance
  have : IsClosedImmersion q := IsClosedImmersion.of_comp q (pullback.snd p j)
  have dense : Dense (Set.range q) := by
    apply (pullback.fst p j).isOpenEmbedding.isInducing.dense_iff.mpr
    intro x
    apply closure_mono _ (d (pullback.fst p j x))
    rintro _ ⟨y,rfl⟩
    exact ⟨q y, ⟨y,rfl⟩, by rw [← Scheme.Hom.comp_apply, a]⟩
  have iso : IsIso q := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    apply TopologicalSpace.Opens.ext
    exact (q.isClosedEmbedding.isClosed_range.closure_eq.symm.trans dense.closure_eq)
  exact IsPullback.of_iso_pullback ⟨e⟩ (asIso q) a b

variable {N : Type u} [AddCommGroup N] {Δ Γ Θ : Set (Set (RealSpace N))}

lemma regularSimplicial {σ : Set (RealSpace N)} (h : Regular σ) : Simplicial σ := by
  obtain ⟨n,r,b,i,rfl⟩ := h
  refine ⟨r,fun j => b (i j),rfl,?_⟩
  convert (b.baseChange ℝ).linearIndependent.comp i i.injective using 1
  funext j
  exact (b.baseChange_apply ℝ (i j)).symm

lemma indexSteps {ws : List N} (h : IndexRun Δ ws Γ) : Steps Δ ws Γ := by
  induction h with
  | done => exact .done _
  | step drop _ ih =>
    obtain ⟨fan,_,_,_,_,τ,I,a,center,_⟩ := drop
    exact .step fan center.1 center.2.1 center.2.2.1 ih

lemma prepend {R : Set (Set (RealSpace N))} {ws : List N}
    (h : StarRun R Δ Θ) (fan : IsFan Δ) (tail : Steps Θ ws Γ) :
    ∃ vs, Steps Δ vs Γ := by
  induction h with
  | done => exact ⟨_,tail⟩
  | step _ _ mem prim inside _ ih =>
    obtain ⟨vs,hvs⟩ := ih (StarStep.single fan mem prim inside).1 tail
    exact ⟨_,.step fan mem prim inside hvs⟩

lemma refineFan (fan : IsFan Δ) :
    ∃ Γ ws, Steps Δ ws Γ ∧ IsFan Γ ∧ Subdivides Γ Δ ∧ support Γ = support Δ ∧
      (∀ σ ∈ Γ, Regular σ) ∧ (∀ σ ∈ Δ, Regular σ → σ ∈ Γ) ∧
      ((∀ σ ∈ Δ, Regular σ) → ws = [] ∧ Γ = Δ) := by
  by_cases reg : ∀ σ ∈ Δ, Regular σ
  · exact ⟨Δ,[],.done _,fan,⟨fun σ h => ⟨σ,h,Set.Subset.rfl⟩,
      fun σ h _ hx => ⟨σ,h,Set.Subset.rfl,hx⟩⟩,rfl,reg,fun _ h _ => h,fun _ => ⟨rfl,rfl⟩⟩
  obtain ⟨Θ,run,ft,st,et,sim,kt⟩ := StarStep.simplicialize fan
  obtain ⟨ws,Γ,run',fg,sg,eg,rg,kg,_⟩ := IndexDrop.terminate ft sim
  obtain ⟨vs,hvs⟩ := prepend run fan (indexSteps run')
  exact ⟨Γ,vs,hvs,fg,StarStep.transSub sg st,eg.trans et,rg,
    fun σ h r => kg σ (kt σ h (regularSimplicial r)) r,fun h => (reg h).elim⟩

theorem resolution : TOR04Spec.resolution.{u} := by
  intro N _ Δ fan
  obtain ⟨Γ,ws,steps,fg,sub,supp,reg,keep,nil⟩ := refineFan fan
  refine ⟨Γ,ws,steps,fg,sub,supp,reg,keep,nil,?_⟩
  intro k _ _
  refine ⟨ToricCharts.construction k fg,ToricCharts.construction k fan,?_⟩
  intro A B
  obtain ⟨⟨p,hp,_⟩,props⟩ := TOR03.subdivision A B sub
  obtain ⟨proper,bir⟩ := props p hp
  refine ⟨(TOR03.criteria A).1.mpr reg,p,hp,proper,bir,?_⟩
  intro σ h r
  have s := keep σ h r
  have m : Set.MapsTo (realMap (LinearMap.id : N →ₗ[ℤ] N)) σ σ := by
    rw [realMap,LinearMap.baseChange_id]
    exact fun _ hx => hx
  have eq := ToricCharts.induced_chartwise _ _ A B p hp σ s σ h m
  have idEq := ToricCharts.induced_chartwise _ _ B B _ (ToricCharts.identity B) σ h σ h m
  rw [Category.comp_id] at idEq
  have := A.immersion σ s
  have := B.immersion σ h
  refine ⟨s,chartPullback _ _ p (eq.trans idEq.symm) ?_⟩
  apply Dense.mono _ A.dense
  rintro _ ⟨x,rfl⟩
  rw [← A.onChart σ s]
  exact ⟨_,rfl⟩

end GeoVolumeTwo.TOR04
