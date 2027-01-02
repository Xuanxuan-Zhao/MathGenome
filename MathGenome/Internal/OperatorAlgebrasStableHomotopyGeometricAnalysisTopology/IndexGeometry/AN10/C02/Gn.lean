import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C02.Gn
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DeletedCharacter
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Star
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.CStar.CommutativeRepresentation

noncomputable section
namespace IndexGeometry.AN10.Gn
open Banach
open scoped ZeroAtInfty
open ExpandedFA.CStar.CommutativeRepresentation
universe u

theorem unital : Specs.IndexGeometry.AN10.Gn.unital.{u} := by
  intro A _
  let := characterTopology A
  refine ⟨(ExpandedFA.BanachAlgebra.Characters.characterHomeomorph A).symm.compactSpace, ?_⟩
  rcases subsingleton_or_nontrivial A with h | h
  · exact (zero_representation A).2
  obtain ⟨e, he, hi⟩ := representation A
  exact ⟨e, fun a χ => DFunLike.congr_fun (he a) χ, hi⟩

section
variable {B D : Type u} [Ring B] [Algebra ℂ B] [Ring D] [Algebra ℂ D]
local instance top (B : Type u) [Ring B] [Algebra ℂ B] :
    TopologicalSpace (Character B) := characterTopology B

private lemma contEval (b : B) : Continuous (fun χ : Character B => χ.val b) :=
  (continuous_apply b).comp
    (show Continuous (fun χ : Character B => fun a => χ.val a) from continuous_induced_dom)

private def transport (e : B ≃ₐ[ℂ] D) : Character B ≃ₜ Character D where
  toEquiv := characterEquiv.trans ((e.arrowCongr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ)).trans characterEquiv.symm)
  continuous_toFun := continuous_induced_rng.mpr (continuous_pi fun d => contEval (e.symm d))
  continuous_invFun := continuous_induced_rng.mpr (continuous_pi fun b => contEval (e b))
end

private theorem deleted (A : Type u) [NonUnitalCommCStarAlgebra A] :
    letI := characterTopology A
    letI := characterTopology (Unitization ℂ A)
    ∃ p : Character (Unitization ℂ A), (∀ x, p.val x = x.fst) ∧
      ∃ e : Character A ≃ₜ {ψ // ψ ≠ p},
        ∀ χ a, (e χ).val.val (a : A) = χ.val a := by
  let := characterTopology A
  let := characterTopology (Unitization ℂ A)
  let := characterTopology (forcedUnitization A)
  obtain ⟨_, _, p, hp, _, e, _, he⟩ := DeletedCharacter.extension A
  let t := transport (show forcedUnitization A ≃ₐ[ℂ] Unitization ℂ A from WithLp.unitizationAlgEquiv ℂ)
  let d : {ψ // ψ ≠ p} ≃ₜ {ψ // ψ ≠ t p} :=
    t.subtype fun x => (not_congr t.injective.eq_iff).symm
  refine ⟨t p, fun x => hp (WithLp.toLp 1 x), e.trans d, fun χ a => ?_⟩
  change (e χ).val.val (inclusion A a) = χ.val a
  exact (he (e χ) a).symm.trans
    (congrArg (fun ξ : Character A => ξ.val a) (e.symm_apply_apply χ))

private theorem pullback {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    ∃ E : C₀(Y, ℂ) ≃ᵢ C₀(X, ℂ), ∀ f x, E f x = f (e x) := by
  let R := fun f : C₀(Y, ℂ) => f.comp e.toCocompactMap
  have hi : Isometry R := by
    refine Isometry.of_dist_eq fun f g => ?_
    change dist (R f).toBCF (R g).toBCF = dist f.toBCF g.toBCF
    apply le_antisymm
    · exact (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x =>
        BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) (e x)
    · apply (BoundedContinuousFunction.dist_le dist_nonneg).2
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      exact BoundedContinuousFunction.dist_coe_le_dist (f := (R f).toBCF) (g := (R g).toBCF) x
  refine ⟨{ toEquiv := Equiv.ofBijective R ⟨hi.injective, ?_⟩
            isometry_toFun := hi }, fun _ _ => rfl⟩
  intro f
  refine ⟨f.comp e.symm.toCocompactMap, ZeroAtInftyContinuousMap.ext fun x => ?_⟩
  change f (e.symm (e x)) = f x
  rw [e.symm_apply_apply]

theorem nonunital : Specs.IndexGeometry.AN10.Gn.nonunital.{u} := by
  intro A _
  let := characterTopology A
  let := characterTopology (Unitization ℂ A)
  obtain ⟨hc, G, hG, iG⟩ := unital (Unitization ℂ A)
  have : T2Space (Character (Unitization ℂ A)) :=
    (ExpandedFA.BanachAlgebra.Characters.characterHomeomorph (Unitization ℂ A)).isEmbedding.t2Space
  obtain ⟨p, hp, e, he⟩ := deleted A
  obtain ⟨R, hR, _, _, _⟩ := DeletedCharacter.restriction _ p
  obtain ⟨P, hP⟩ := pullback e
  let j := Unitization.inrNonUnitalStarAlgHom ℂ A
  have scalar (x : Unitization ℂ A) : G x p = x.fst := (hG x p).trans (hp x)
  let K := {f : C(Character (Unitization ℂ A), ℂ) // f p = 0}
  let L : A → K := fun a => ⟨G (j a), scalar (j a)⟩
  have iL : Isometry L := by
    refine Isometry.of_dist_eq fun a b => ?_
    exact (iG.dist_eq (j a) (j b)).trans (Unitization.isometry_inr (𝕜 := ℂ) |>.dist_eq a b)
  have sL : Function.Surjective L := by
    rintro ⟨f, hf⟩
    obtain ⟨x, rfl⟩ := G.surjective f
    have hx : x.fst = 0 := (scalar x).symm.trans hf
    exact ⟨x.snd, Subtype.ext (congrArg G (Unitization.ext hx.symm rfl : j x.snd = x))⟩
  let F := fun a => P (R (L a))
  have iF : Isometry F := P.isometry.comp (R.isometry.comp iL)
  have sF : Function.Surjective F := P.surjective.comp (R.surjective.comp sL)
  have eval (a : A) (χ : Character A) : F a χ = G (j a) (e χ).val :=
    (hP _ _).trans (hR _ _)
  have val (a : A) (χ : Character A) : F a χ = χ.val a :=
    (eval a χ).trans ((hG _ _).trans (he χ a))
  refine ⟨{ toEquiv := Equiv.ofBijective F ⟨iF.injective, sF⟩
            map_add' := ?_
            map_mul' := ?_
            map_star' := ?_
            map_smul' := ?_ }, val, iF⟩
  · intro a b
    apply ZeroAtInftyContinuousMap.ext
    intro χ
    change F (a * b) χ = F a χ * F b χ
    rw [val, val, val, χ.property.2]
  · intro a b
    apply ZeroAtInftyContinuousMap.ext
    intro χ
    change F (a + b) χ = F a χ + F b χ
    rw [val, val, val, map_add]
  · intro a
    apply ZeroAtInftyContinuousMap.ext
    intro χ
    change F (star a) χ = star (F a χ)
    rw [eval, eval, map_star, map_star]
    rfl
  · intro z a
    apply ZeroAtInftyContinuousMap.ext
    intro χ
    change F (z • a) χ = z • F a χ
    rw [val, val, map_smul]

end IndexGeometry.AN10.Gn
