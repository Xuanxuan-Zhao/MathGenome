import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.DiscreteBiduality
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CompactAbelianCharacters
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace AN06.Groups.DiscreteBiduality

open Topology

universe u

theorem dualProductTopology : Specs.AN06.Groups.DiscreteBiduality.dualProductTopology.{u} := by
  intro A _ _ _
  refine ⟨ContinuousMonoidHom.isClosedEmbedding_coe, ?_⟩
  ext f
  constructor
  · rintro ⟨χ, rfl⟩
    exact ⟨map_one χ, map_mul χ⟩
  · rintro ⟨h₁, hmul⟩
    let χ : A →ₜ* Circle :=
      { toFun := f
        map_one' := h₁
        map_mul' := hmul
        continuous_toFun := continuous_of_discreteTopology }
    exact ⟨χ, rfl⟩

/-- Divisibility of the circle gives extension from arbitrary subgroups, via Baer's criterion. -/
private theorem extendCircleHom {A : Type u} [CommGroup A] (H : Subgroup A)
    (f : H →* Circle) : ∃ g : A →* Circle, ∀ a : H, g a = f a := by
  let : DivisibleBy (Additive Circle) ℤ :=
    Circle.exp_surjective.divisibleBy Circle.expHom (fun a n => map_zsmul Circle.expHom n a)
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible (Additive Circle)).extension_property_addMonoidHom
    H.subtype.toAdditive (show Function.Injective H.subtype.toAdditive from Subtype.val_injective)
    f.toAdditive
  exact ⟨g.toMultiplicative, fun a => DFunLike.congr_fun hg (Additive.ofMul a)⟩

private theorem exists_nontrivial_circle_root {n : ℕ} (hn : n ≠ 1) :
    ∃ z : Circle, z ^ n = 1 ∧ z ≠ 1 := by
  by_cases h₀ : n = 0
  · exact ⟨Circle.exp Real.pi, by simp [h₀], Circle.exp_pi_ne_one⟩
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  let θ : ℝ := 2 * Real.pi / n
  have hθpos : 0 < θ := by dsimp [θ]; positivity
  have hθle : θ ≤ Real.pi := by
    dsimp [θ]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    calc
      2 * Real.pi ≤ (n : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right hn₂ Real.pi_pos.le
      _ = Real.pi * n := mul_comm _ _
  refine ⟨Circle.exp θ, ?_, ?_⟩
  · rw [← Circle.exp_nsmul, nsmul_eq_mul, mul_comm]
    convert Circle.exp_two_pi using 2
    exact div_mul_cancel₀ _ (by positivity)
  · intro h
    have heq := congrArg (fun z : Circle => (z : ℂ).arg) h
    rw [Circle.arg_exp (by linarith [Real.pi_pos]) hθle] at heq
    simpa using hθpos.ne' (by simpa using heq)

private theorem exists_character_ne_one {A : Type u} [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] {a : A} (ha : a ≠ 1) :
    ∃ χ : PontryaginDual A, χ a ≠ 1 := by
  let H := Subgroup.zpowers a
  let b : H := ⟨a, Subgroup.mem_zpowers a⟩
  have hb : b ≠ 1 := fun h => ha (congrArg Subtype.val h)
  obtain ⟨z, hz, hzne⟩ := exists_nontrivial_circle_root
    (n := orderOf b) (fun h => hb (orderOf_eq_one_iff.mp h))
  have hgen (x : H) : x ∈ Subgroup.zpowers b := by
    obtain ⟨m, hm⟩ := x.property
    exact ⟨m, Subtype.ext hm⟩
  let f := monoidHomOfForallMemZpowers hgen (orderOf_dvd_of_pow_eq_one hz)
  obtain ⟨g, hg⟩ := extendCircleHom H f
  refine ⟨{ toMonoidHom := g, continuous_toFun := continuous_of_discreteTopology }, ?_⟩
  change g a ≠ 1
  rw [show g a = z from (hg b).trans (monoidHomOfForallMemZpowers_apply_gen ..)]
  exact hzne

theorem charactersSeparatePoints :
    Specs.AN06.Groups.DiscreteBiduality.charactersSeparatePoints.{u} := by
  intro A _ _ _ a b hab
  obtain ⟨χ, hχ⟩ := exists_character_ne_one (a := a / b) (div_ne_one.mpr hab)
  refine ⟨χ, fun h => hχ ?_⟩
  rw [map_div, h, div_self']

section Surjectivity

open scoped Pointwise
open MeasureTheory
open CompactAbelianCharacters (characterContinuous)

variable {A : Type u} [CommGroup A] [TopologicalSpace A]

private noncomputable def coordinate (a : A) : C(PontryaginDual A, ℂ) :=
  characterContinuous (bidualEval a)

private theorem coordinate_one : coordinate (1 : A) = 1 := by
  ext χ
  change (χ 1 : ℂ) = 1
  rw [map_one, Circle.coe_one]

private theorem coordinate_mul (a b : A) :
    coordinate (a * b) = coordinate a * coordinate b := by
  ext χ
  change (χ (a * b) : ℂ) = (χ a : ℂ) * (χ b : ℂ)
  rw [map_mul, Circle.coe_mul]

private theorem coordinate_inv (a : A) : coordinate a⁻¹ = star (coordinate a) := by
  ext χ
  rw [ContinuousMap.star_apply]
  change (χ a⁻¹ : ℂ) = star (χ a : ℂ)
  rw [map_inv]
  exact Circle.coe_inv_eq_conj _

private noncomputable def coordinateAlgebra : StarSubalgebra ℂ C(PontryaginDual A, ℂ) := by
  let S := Set.range (coordinate (A := A))
  let V := Submodule.span ℂ S
  have hone : (1 : C(PontryaginDual A, ℂ)) ∈ V :=
    Submodule.subset_span (s := S) ⟨1, coordinate_one⟩
  refine
    { carrier := V
      zero_mem' := V.zero_mem
      add_mem' := V.add_mem
      one_mem' := hone
      mul_mem' := ?_
      algebraMap_mem' := ?_
      star_mem' := ?_ }
  · intro f g hf hg
    have hmul : S * S ⊆ S := by
      intro k hk
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Set.mem_mul.mp hk
      exact ⟨a * b, coordinate_mul a b⟩
    have hfg := Submodule.mul_mem_mul (M := V) (N := V) hf hg
    exact Submodule.span_mono hmul (by simpa only [V, Submodule.span_mul_span] using hfg)
  · intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact V.smul_mem c hone
  · intro f hf
    change f ∈ Submodule.span ℂ S at hf
    change star f ∈ V
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, rfl⟩ := hf
      exact Submodule.subset_span (s := S) ⟨a⁻¹, coordinate_inv a⟩
    | zero => simpa only [star_zero] using V.zero_mem
    | add f g _ _ hf hg => simpa only [star_add] using V.add_mem hf hg
    | smul c f _ hf => simpa only [star_smul] using V.smul_mem (star c) hf

private theorem coordinate_span_dense [CompactSpace (PontryaginDual A)] :
    Dense (Submodule.span ℂ (Set.range (coordinate (A := A))) : Set C(PontryaginDual A, ℂ)) := by
  classical
  have hsep : (coordinateAlgebra (A := A)).SeparatesPoints := by
    intro χ ψ h
    obtain ⟨a, ha⟩ : ∃ a, χ a ≠ ψ a := by
      by_contra! heq
      exact h (PontryaginDual.ext heq)
    exact ⟨coordinate a, ⟨coordinate a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩,
      fun heq => ha (Subtype.ext heq)⟩
  have hd := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep
  rw [dense_iff_closure_eq]
  change closure ((coordinateAlgebra (A := A)) : Set C(PontryaginDual A, ℂ)) = Set.univ
  rw [← StarSubalgebra.topologicalClosure_coe, hd, StarSubalgebra.coe_top]

private theorem bidualEval_surjective [CompactSpace (PontryaginDual A)] :
    Function.Surjective (bidualEval (G := A)) := by
  classical
  let D := PontryaginDual A
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  intro ψ
  by_contra! hψ
  let J := compactContinuousToLp D 2
  let v := J (characterContinuous ψ)
  let L := (innerSL ℂ v).comp J
  have horth := CompactAbelianCharacters.orthonormalCharacters D
  have hspan : Submodule.span ℂ (Set.range (coordinate (A := A))) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact horth.inner_eq_zero (Ne.symm (hψ a))
  have hself : L (characterContinuous ψ) = 0 :=
    closure_minimal hspan L.isClosed_ker (coordinate_span_dense (characterContinuous ψ))
  have hv : v = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp hself
  have hn : ‖v‖ = 1 := horth.norm_eq_one ψ
  rw [hv, norm_zero] at hn
  exact zero_ne_one hn

end Surjectivity

/-- Canonical character biduality for arbitrary discrete abelian groups. -/
theorem discreteBiduality : Specs.AN06.Groups.DiscreteBiduality.discreteBiduality.{u} := by
  intro A _ _ _
  have hinj : Function.Injective (bidualEval (G := A)) := by
    intro a b hab
    by_contra h
    obtain ⟨χ, hχ⟩ := charactersSeparatePoints A h
    exact hχ (DFunLike.congr_fun hab χ)
  let e := MulEquiv.ofBijective (bidualEval (G := A)) ⟨hinj, bidualEval_surjective⟩
  let : DiscreteTopology (PontryaginDual (PontryaginDual A)) := inferInstance
  exact ⟨⟨e, continuous_of_discreteTopology, continuous_of_discreteTopology⟩, fun _ => rfl⟩

end AN06.Groups.DiscreteBiduality
