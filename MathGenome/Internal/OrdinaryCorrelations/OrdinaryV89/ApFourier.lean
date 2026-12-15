import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApFourier
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteFourier

open LocalUniformity
open OrdinaryV89.ApFourierSpec
open scoped BigOperators

namespace OrdinaryV89.ApFourier

noncomputable section

universe u v

def coefficient : coefficientType.{u} := FiniteFourier.coefficient

def cyclicCharacters : cyclicCharactersType := FiniteFourier.cyclicCharacters

def cyclicFourier : cyclicFourierType := FiniteFourier.cyclicFourier

def dirichletEquiv : dirichletEquivType := FiniteFourier.dirichletEquiv

theorem unitary : unitaryStatement.{u} := FiniteFourier.unitary

theorem completeness : completenessStatement.{u} := FiniteFourier.completeness

theorem characterOrthogonality : characterOrthogonalityStatement.{u} :=
  FiniteFourier.characterOrthogonality

theorem pointOrthogonality : pointOrthogonalityStatement.{u} :=
  FiniteFourier.pointOrthogonality

theorem inversion : inversionStatement.{u} := FiniteFourier.inversion

theorem parseval : parsevalStatement.{u} := FiniteFourier.parseval

theorem cyclicPhase : cyclicPhaseStatement := FiniteFourier.cyclicPhase

theorem cyclicInversion : cyclicInversionStatement := FiniteFourier.cyclicInversion

theorem cyclicParseval : cyclicParsevalStatement := FiniteFourier.cyclicParseval

theorem dirichletOfUnit : dirichletOfUnitStatement := FiniteFourier.dirichletOfUnit

theorem dirichletOffUnits : dirichletOffUnitsStatement := FiniteFourier.dirichletOffUnits

theorem translationUnitary : translationUnitaryStatement.{u} := by
  intro G _ _ a f g
  exact Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem jointEigenbasis : jointEigenbasisStatement.{u} := by
  intro G _ _
  obtain ⟨b, hb⟩ := completeness (G := G)
  refine ⟨b, hb, ?_, ?_⟩
  · intro χ a x
    rw [hb, AddChar.map_add_eq_mul, mul_comm]
  · intro χ ψ
    simpa only [hb] using characterOrthogonality χ ψ

theorem jointEigenvector : jointEigenvectorStatement.{u} := by
  intro G _ _ f eigenvalue hf htranslate
  have horigin (x : G) : f x = eigenvalue x * f 0 := by
    simpa only [zero_add] using htranslate x 0
  have h0 : f 0 ≠ 0 := by
    intro h
    exact hf (funext fun x => by simp [horigin x, h])
  have hone : eigenvalue 0 = 1 := by
    apply mul_right_cancel₀ h0
    rw [← horigin, one_mul]
  have hadd (x y : G) : eigenvalue (x + y) = eigenvalue x * eigenvalue y := by
    apply mul_right_cancel₀ h0
    rw [← horigin, htranslate y x, horigin x]
    ring
  let χ : AddChar G ℂ := ⟨eigenvalue, hone, hadd⟩
  refine ⟨h0, χ, fun _ => rfl, ?_, fun a => unitary χ a⟩
  intro x
  exact (horigin x).trans (mul_comm _ _)

theorem geometricSum : geometricSumStatement := by
  classical
  intro d _ a
  let χ := ApFourierSpec.cyclicCharacters d (a : ZMod d)
  have hsum :
      (∑ x : ZMod d, χ x) =
        ∑ j ∈ Finset.range d, additivePhase ((a : ℝ) * (j : ℝ) / (d : ℝ)) := by
    refine Finset.sum_nbij' ZMod.val (fun j : ℕ => (j : ZMod d)) ?_ ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr x.val_lt
    · simp
    · intro x _
      exact ZMod.natCast_zmod_val x
    · intro j hj
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
    · intro x _
      have h := cyclicPhase d a (x.val : ℤ)
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h
  rw [← hsum, ← div_eq_inv_mul]
  have havg : (∑ x : ZMod d, χ x) / (d : ℂ) = 𝔼 x : ZMod d, χ x := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  rw [havg, AddChar.expect_eq_ite]
  have hzero : χ = 0 ↔ (d : ℤ) ∣ a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd a d]
    change AddChar.zmodAddEquiv (a : ZMod d) = 0 ↔ _
    rw [map_eq_zero_iff _ (AddChar.zmodAddEquiv (n := d)).injective]
  simp only [hzero]

theorem productCharacters : productCharactersStatement.{u, v} := by
  classical
  intro ι _ G _ _
  let assemble (χ : ∀ i, AddChar (G i) ℂ) : AddChar (∀ i, G i) ℂ :=
    { toFun := fun x => ∏ i, χ i (x i)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        simp only [Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib] }
  let restrict (χ : AddChar (∀ i, G i) ℂ) (i : ι) : AddChar (G i) ℂ :=
    { toFun := fun x => χ (Pi.single i x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [Pi.single_add, AddChar.map_add_eq_mul] }
  refine ⟨⟨assemble, restrict, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro χ
    funext i
    ext x
    change (∏ j, χ j (Pi.single i x j)) = χ i x
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, AddChar.map_zero_eq_one]
    · simp
  · intro χ
    ext x
    change (∏ i, χ (Pi.single i (x i))) = χ x
    calc
      _ = χ (∑ i, Pi.single i (x i)) := (map_sum χ.toAddMonoidHom _ _).symm
      _ = χ x := by rw [Finset.univ_sum_single]

theorem unitsOne : unitsOneStatement := by
  intro a
  have : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  exact Units.ext (Subsingleton.elim _ _)

end

end OrdinaryV89.ApFourier
