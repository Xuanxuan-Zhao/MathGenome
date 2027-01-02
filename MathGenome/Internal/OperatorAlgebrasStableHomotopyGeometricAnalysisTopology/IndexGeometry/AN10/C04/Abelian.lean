import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.Abelian
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C04.GroupCstar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Gn
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.FourierLCA
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.GroupAlgebra
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C04.Abelian
open MeasureTheory Haar.Spec GroupCstar FourierAN06.LCA
open scoped ZeroAtInfty ComplexConjugate
open private extendFunction from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Completion
universe u v w
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
variable {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] {μ : Measure G}
    {m : ScalarLp μ 1 →L[ℂ] ScalarLp μ 1 →L[ℂ] ScalarLp μ 1}
    {j : ScalarLp μ 1 →ₗᵢ⋆[ℂ] ScalarLp μ 1} (L : Laws μ m j)
    {B : Type v} [NonUnitalCStarAlgebra B] (b : Inclusion μ m j B)
    (F : ScalarLp μ 1 →L[ℂ] C₀(PontryaginDual G, ℂ))
    (hf : ∀ f χ, F f χ = ∫ t, f t * conj (χ t : ℂ) ∂μ)

open ExpandedFA.BanachAlgebra.GroupAlgebraCharacters
include L in
private lemma productEq [μ.IsHaarMeasure] [μ.Regular] (f g : ScalarLp μ 1) :
    m f g = FourierAN06.LCA.convolution μ f g := by
  let := convolutionRing μ
  change m f g = f * g
  induction f, g using L.hd.induction_on₂
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rename_i a b
    rw [L.mi]
    have e (x : Cc G) : L.i x = (x.integrable (μ := μ)).toL1 x :=
      Lp.ext ((L.rep x).trans x.integrable.coeFn_toL1.symm)
    apply Lp.ext
    refine (L.rep _).trans ?_
    rw [e a,e b]
    filter_upwards [convolution_ae_of_continuous_compact μ a.continuous a.hasCompactSupport
      b.continuous b.hasCompactSupport] with t ht
    exact (L.cv a b t).trans ht.symm

include L hf in
private lemma adjointEq [μ.IsHaarMeasure] [μ.Regular] (hμ : LeftHaar μ)
    (f : ScalarLp μ 1) : F (j f) = star (F f) := by
  have d (s : G) : delta μ s = 1 := by
    symm
    apply D11.Ch21.ModularFunction.modularFunction_unique μ hμ
    apply (D11.Ch21.ModularFunction.factor_iff_measure_eq μ s _).mpr
    refine ⟨one_pos,?_⟩
    rw [ENNReal.ofReal_one, one_smul]
    change μ.map (fun t => t * s⁻¹) = μ
    simp_rw [mul_comm _ s⁻¹]
    exact D11.Ch21.HaarTranslationIntegral.map_left_translation_eq_self μ hμ _
  induction f using L.hd.induction_on
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rename_i a
    rw [L.ji]
    apply ZeroAtInftyContinuousMap.ext
    intro χ
    have e (x : Cc G) : F (L.i x) χ = ∫ t, x t * conj (χ t : ℂ) ∂μ := by
      rw [hf]
      apply integral_congr_ae
      filter_upwards [L.rep x] with t ht
      rw [ht]
    change F (L.i (L.a a)) χ = conj (F (L.i a) χ)
    rw [e,e,← integral_conj,← integral_inv_eq_self (fun t => L.a a t * conj (χ t : ℂ)) μ]
    simp only [L.ad,d,inv_one,one_smul,inv_inv,map_inv,Circle.coe_inv_eq_conj,
      Complex.conj_conj,map_mul,Complex.star_def]

include L hf in
private lemma upper [μ.IsHaarMeasure] [μ.Regular] (f : ScalarLp μ 1) :
    ‖b.emb f‖ ≤ ‖F f‖ := by
  have hc (x y : B) : x * y = y * x := by
    induction x, y using b.dense.induction_on₂
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rename_i a d
      rw [← b.mul, ← b.mul, productEq L, productEq L]
      exact congrArg b.emb (convolution_comm μ a d)
  let : NonUnitalCommCStarAlgebra B :=
    { (inferInstance : NonUnitalCStarAlgebra B) with mul_comm := hc }
  let := Banach.characterTopology B
  obtain ⟨E,_,hi⟩ := Gn.nonunital B
  have hn : ‖b.emb f‖ = ‖E (b.emb f)‖ := by
    simpa only [map_zero, dist_zero_right] using (hi.dist_eq (b.emb f) 0).symm
  rw [hn]
  change ‖(E (b.emb f)).toBCF‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro ψ
  let p : ScalarLp μ 1 →ₗ[ℂ] ℂ :=
    { toFun := fun a => E (b.emb a) ψ
      map_add' := fun a d => by rw [map_add,map_add]; rfl
      map_smul' := fun z a => by rw [map_smul,map_smul]; rfl }
  change ‖p f‖ ≤ _
  by_cases hp : p = 0
  · simp [hp]
  have mul (x y) : p (FourierAN06.LCA.convolution μ x y) = p x * p y := by
    rw [← productEq L]
    change E (b.emb (m x y)) ψ = _
    rw [b.mul,map_mul]
    rfl
  obtain ⟨χ,hχ,_⟩ := (FourierAN06.LCA.character_classification μ p hp mul).1
  rw [hχ,show fourier μ f χ = F f χ from (hf f χ).symm]
  exact (F f).toBCF.norm_coe_le_norm χ

include L hf in
private lemma identify [μ.IsHaarMeasure] [μ.Regular] (hμ : LeftHaar μ)
    (hd : DenseRange F) (hn : ∀ f, ‖b.emb f‖ = ‖F f‖) :
    ∃ E : B ≃⋆ₐ[ℂ] C₀(PontryaginDual G, ℂ), Isometry E ∧ ∀ f, E (b.emb f) = F f := by
  have hm (x y) : F (m x y) = F x * F y := by
    apply ZeroAtInftyContinuousMap.ext
    intro χ
    change F (m x y) χ = F x χ * F y χ
    rw [productEq L,hf,hf,hf]
    exact FourierAN06.LCA.fourier_convolution μ χ x y
  have distEq (x y) : dist (F x) (F y) = dist (b.emb x) (b.emb y) := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,hn]
  obtain ⟨g,hg,he⟩ := extendFunction b.dense F (fun x y => (distEq x y).le)
  have hi : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    induction x, y using b.dense.induction_on₂
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rename_i a d
      rw [he,he,distEq]
  have hs : Function.Surjective g := by
    intro y
    exact hd.induction_on (p := fun z => z ∈ Set.range g) y hi.isClosedEmbedding.isClosed_range
      (fun x => ⟨b.emb x,he x⟩)
  refine ⟨{ toEquiv := Equiv.ofBijective g ⟨hi.injective,hs⟩
            map_mul' := ?_
            map_add' := ?_
            map_star' := ?_
            map_smul' := ?_ },hi,he⟩
  · intro x y
    change g (x*y) = g x * g y
    induction x, y using b.dense.induction_on₂
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rename_i a d
      rw [← b.mul,he,he,he,hm]
  · intro x y
    change g (x+y) = g x + g y
    induction x, y using b.dense.induction_on₂
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rename_i a d
      rw [← map_add,he,he,he,map_add]
  · intro x
    change g (star x) = star (g x)
    induction x using b.dense.induction_on
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rename_i a
      rw [← b.adj,he,he,adjointEq L F hf hμ]
  · intro z x
    change g (z • x) = z • g x
    induction x using b.dense.induction_on
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rename_i a
      rw [← map_smul,he,he,map_smul]

theorem identification : Spec.identification.{u,v,w} := by
  intro G _ _ _ _ _ μ hμ m j L B _ b C _ c hb hc
  obtain ⟨i,r,ν,_,T,F,R,_,hd,_,hf,hr,hm⟩ :=
    FourierLCA.coordinates.2.2.2 μ hμ
  have red (f) : ‖c.emb f‖ = ‖F f‖ := by
    obtain ⟨S,hS,hs⟩ := hc f
    have e : S = R f := ContinuousLinearMap.ext fun x => (hS x).trans (hr f x).symm
    rw [hs,e]
    exact (hm f).2.1
  have univ (f) : ‖b.emb f‖ = ‖F f‖ := by
    refine le_antisymm (upper L b F hf f) ?_
    rw [hb,← (hm f).2.1]
    exact (GroupCstar.universal.{u,u,v} μ hμ (H := ScalarLp μ 2)).1
      ⟨leftRegular μ hμ,(C04.convolution.1 μ hμ 2 (by simp)).2⟩ f (R f) (hr f)
  obtain ⟨E,he,he'⟩ := identify L b F hf hμ hd univ
  obtain ⟨D,hD,hD'⟩ := identify L c F hf hμ hd red
  exact ⟨E,D,he,hD,fun f χ => by rw [he',hD',hf]; exact ⟨rfl,rfl⟩⟩

end IndexGeometry.AN10.C04.Abelian
