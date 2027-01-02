import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.NormalStateModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Modular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.NormalGns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.NormalImage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Gns
import Batteries.Tactic.OpenPrivate

namespace IndexGeometry.AN10.Modular
open Star.Spec C05.Spec
open private closedNorm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositiveLift
universe u v

/-- A cyclic representation of a unital algebra acts unitally on the whole space. -/
private lemma cyclicUnital {A : Type u} [CStarAlgebra A]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₙₐ[ℂ] Operator K) (Ω : K) (hd : DenseRange (fun a => π a Ω)) :
    ∃ ρ : A →⋆ₐ[ℂ] Operator K, ∀ a, ρ a = π a := by
  have hu : π 1 = 1 := by
    apply DFunLike.coe_injective
    apply hd.equalizer (π 1).continuous (1 : Operator K).continuous
    funext a
    change (π 1 * π a) Ω = π a Ω
    rw [← map_mul, one_mul]
  exact ⟨{ toFun := π
           map_zero' := map_zero π
           map_one' := hu
           map_add' := map_add π
           map_mul' := map_mul π
           map_star' := map_star π
           commutes' := fun c => by
             simp only [Algebra.algebraMap_eq_smul_one, map_smul, hu] }, fun _ => rfl⟩

set_option maxHeartbeats 600000 in
theorem normalStateModel : Spec.normalStateModel.{u} := by
  intro H _ _ _ M hM φ hp hn hnormal hf
  let : IsClosed (M : Set (Operator H)) := closedNorm M hM
  let : CStarAlgebra M := {}
  obtain ⟨K, g, ip, comp, π, Ω, _, hd, he, hsq, _, _⟩ := C03.Gns.existence M φ hp
  change DenseRange (fun a => π a Ω) at hd
  obtain ⟨ρ, hr⟩ := cyclicUnital π Ω hd
  have hu : ‖Ω‖ = 1 := by
    rw [hn] at hsq
    nlinarith [norm_nonneg Ω]
  have hc := (C05.normalGns H K M hM φ hp hn hnormal π Ω hd he).1
  have hρ : @Continuous M (Operator K) (.induced Subtype.val (ultraweak H))
      (ultraweak K) ρ := by
    rw [show (ρ : M → Operator K) = (fun a => π a) from funext hr]
    exact hc
  have hN := (C05.normalImage H K M hM ρ hρ).1
  obtain ⟨hs, hi, hv⟩ := cyclicTransport K M φ ⟨hp, hf⟩ ρ ρ.range Ω rfl hN
    (by simpa only [hr] using hd) hu (fun a => by rw [hr]; exact he a)
  let e := StarAlgEquiv.ofInjective ρ hi
  exact ⟨K, g, ip, comp, ρ.range, Ω, e, hs, fun a => hv a (e a) rfl,
    C05.normalIso H K M ρ.range hM hN e⟩

end IndexGeometry.AN10.Modular
