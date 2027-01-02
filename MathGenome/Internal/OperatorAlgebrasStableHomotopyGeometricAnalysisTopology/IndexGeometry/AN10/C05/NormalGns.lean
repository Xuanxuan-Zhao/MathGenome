import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.NormalGns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.NormalMap
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C05
open IndexGeometry.AN10.Star Filter Topology
open scoped ComplexOrder InnerProductSpace
open private closedNorm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositiveLift
open private weak strong from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies
open private imageNet from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.NormalMap
universe u v w
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : StarSubalgebra ℂ (Operator H)}
  {φ : M →L[ℂ] ℂ} {π : M →⋆ₙₐ[ℂ] Operator K} {ξ : K}

set_option maxHeartbeats 400000

open scoped CStarAlgebra in
private lemma bundleRep (hM : isVonNeumann H M) (ρ : M →⋆ₙₐ[ℂ] Operator K) :
    ∃ f : M →L[ℂ] (⊤ : StarSubalgebra ℂ (Operator K)),
      (∀ a, (f a).val = ρ a) ∧ (∀ a : M, 0 ≤ a.val → 0 ≤ (f a).val) := by
  let : IsClosed (M : Set (Operator H)) := closedNorm M hM
  let : CStarAlgebra M := {}
  let f : M →L[ℂ] (⊤ : StarSubalgebra ℂ (Operator K)) :=
    { toFun := fun a => ⟨ρ a, by simp⟩
      map_add' := fun a b => Subtype.ext (map_add ρ a b)
      map_smul' := fun c a => Subtype.ext (map_smul ρ c a)
      cont := (map_continuous ρ).subtype_mk (fun _ => by simp) }
  refine ⟨f, fun _ => rfl, ?_⟩
  intro a ha
  obtain ⟨b,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (show 0 ≤ a from ha)
  change 0 ≤ ρ (star b * b)
  rw [map_mul, map_star]
  exact star_mul_self_nonneg _

private lemma fullVN : isVonNeumann K (⊤ : StarSubalgebra ℂ (Operator K)) := by
  let : TopologicalSpace (Operator K) := ultraweak K
  unfold isVonNeumann Spec.isVonNeumann
  change @IsClosed _ (wot K) Set.univ
  exact @isClosed_univ _ (wot K)

theorem normalRepresentation : Spec.normalRepresentation.{u,v,w} := by
  intro H _ _ _ K _ _ _ M hM ρ
  obtain ⟨f,hf,hp⟩ := bundleRep hM ρ
  have h := normalMap.{u,v,w} H K M _ hM fullVN f hp
  let : TopologicalSpace M := .induced Subtype.val (ultraweak H)
  let : TopologicalSpace (Operator K) := ultraweak K
  unfold isNormal Spec.isNormal at h
  rw [continuous_induced_rng] at h
  change Continuous (fun a => (f a).val) ↔ _ at h
  unfold Spec.mapPreservesSuprema at h
  simp only [hf] at h
  exact h

private lemma sandwich (hn : isNormalFunctional H M φ.toLinearMap)
    (b c : M) {ι : Type w} {l : Filter ι} {A : ι → M} {a : M}
    (hu : Tendsto (fun i => (A i).val) l (@nhds _ (ultraweak H) a.val)) :
    Tendsto (fun i => φ (star b * (A i * c))) l (𝓝 (φ (star b * (a * c)))) := by
  let : TopologicalSpace (Operator H) := ultraweak H
  let : TopologicalSpace M := .induced Subtype.val (ultraweak H)
  have h₁ := ((fixedContinuity H).2.2 c.val (ultraweak H) (by simp)).2
  have h₂ := ((fixedContinuity H).2.2 (star b.val) (ultraweak H) (by simp)).1
  have ht : Tendsto (fun i => star b * (A i * c)) l (𝓝 (star b * (a * c))) := by
    rw [nhds_induced, tendsto_comap_iff]
    exact (h₂.tendsto _).comp ((h₁.tendsto _).comp hu)
  exact (hn.tendsto _).comp ht

private lemma matrixEntry (he : ∀ a, φ a = ⟪ξ, π a ξ⟫_ℂ) (b a c : M) :
    φ (star b * (a * c)) = ⟪π b ξ, π a (π c ξ)⟫_ℂ := by
  rw [he, map_mul, map_mul, map_star]
  exact ContinuousLinearMap.adjoint_inner_right (π b) ξ (π a (π c ξ))

private lemma cyclicSuprema (hM : isVonNeumann H M)
    (hn : isNormalFunctional H M φ.toLinearMap)
    (hd : DenseRange (fun a => π a ξ)) (he : ∀ a, φ a = ⟪ξ, π a ξ⟫_ℂ) :
    Spec.repSuprema.{u,v,w} π := by
  intro ι _ _ _ A ha hm hb a hl
  obtain ⟨f,hf,hp⟩ := bundleRep hM π
  obtain ⟨hx,hy,hz⟩ := imageNet hp ha hm hb
  obtain ⟨T, -, -, lub, lim⟩ := MonotoneNets.vonNeumannSupremum K _ fullVN ι
    (fun i => (f (A i)).val) (fun i => (f (A i)).property) hx hy hz
  simp only [hf] at lub lim
  obtain ⟨L, -, -, hL, hs⟩ := MonotoneNets.vonNeumannSupremum H M hM ι
    (fun i => (A i).val) (fun i => (A i).property) ha hm hb
  rw [hL.unique hl] at hs
  have hw : Tendsto (fun i => (A i).val) atTop (@nhds _ (wot H) a.val) :=
    weak.mpr fun x y => tendsto_const_nhds.inner (strong.mp hs x)
  obtain ⟨C,hC⟩ := hb
  have hu := (boundedConvergence H ι atTop (fun i => (A i).val) a.val C
    (Eventually.of_forall hC)).1.mp hw
  have eq : T = π a := by
    apply DFunLike.coe_injective
    apply hd.equalizer T.continuous (π a).continuous
    funext c
    change T (π c ξ) = π a (π c ξ)
    apply ext_inner_left ℂ
    intro y
    apply congrFun (hd.equalizer (continuous_id.inner (continuous_const (y := T (π c ξ))))
      (continuous_id.inner (continuous_const (y := π a (π c ξ)))) ?_) y
    funext b
    have ht := sandwich hn b c (A := A) (a := a) hu
    simp only [matrixEntry he] at ht
    exact tendsto_nhds_unique (tendsto_const_nhds.inner (strong.mp lim (π c ξ))) ht
  rwa [eq] at lub

theorem normalGns : Spec.normalGns.{u,v} := by
  intro H _ _ _ K _ _ _ M hM φ _ _ hn π ξ hd he
  constructor
  · have hs := cyclicSuprema.{u,v,u} hM hn hd he
    exact (normalRepresentation.{u,v,u} H K M hM π).mpr ⟨hs,hs⟩
  intro hf
  have zero (a : M) (ha : π a ξ = 0) : a = 0 := by
    apply hf
    rw [he, map_mul, map_star, mul_apply_eq_comp, ha, map_zero, inner_zero_right]
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    apply zero
    rw [map_sub, hab, sub_self]
    rfl
  · rintro _ ⟨a,rfl⟩ ha
    rw [zero a ha, map_zero]

end IndexGeometry.AN10.C05
