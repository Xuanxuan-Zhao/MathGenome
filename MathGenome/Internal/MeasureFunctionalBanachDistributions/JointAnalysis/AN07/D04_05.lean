import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TorusCoefficients

open ExpandedFA.PartIV.Periodic
namespace JointAnalysis.AN07.D04_05
open TorusProductSpec

variable {a b : ℕ}

private noncomputable def tensorLinear :
    Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] Smooth ℂ (a+b) :=
  LinearMap.mk₂ ℂ tensor
    (by
      intro f h g
      apply Subtype.ext
      funext x
      exact add_mul (f.val _) (h.val _) (g.val _))
    (by
      intro c f g
      apply Subtype.ext
      funext x
      exact mul_assoc c (f.val _) (g.val _))
    (by
      intro f g h
      apply Subtype.ext
      funext x
      exact mul_add (f.val _) (g.val _) (h.val _))
    (by
      intro c f g
      apply Subtype.ext
      funext x
      exact mul_left_comm (f.val _) c (g.val _))

private lemma extend_pairing (L M : Smooth ℂ a →ₗ[ℂ] ℂ)
    (hl : Continuous L) (hm : Continuous M)
    (h : ∀ n : Lattice a, L (character (-n)) = M (character (-n)))
    (f : Smooth ℂ a) : L f = M f := by
  have e := uniqueness a ⟨L, hl⟩ ⟨M, hm⟩ (funext h)
  exact DFunLike.congr_fun e f

theorem schwartzKernel : D04_05Spec.schwartzKernel := by
  intro a b ha hb B represents
  constructor
  · constructor
    · intro hB
      obtain ⟨_, U, hu, _⟩ := TorusCoefficients.coefficients a b ha hb B hB
      refine ⟨U, ?_⟩
      intro f g
      have hc := U.continuous.comp (TorusProduct.joint a b)
      let T := tensorLinear (a := a) (b := b)
      refine extend_pairing (B.flip g) (U.toLinearMap.comp (T.flip g))
        (hB.comp (continuous_id.prodMk continuous_const))
        (hc.comp (continuous_id.prodMk continuous_const)) ?_ f
      intro n
      refine extend_pairing (B (character (-n))) (U.toLinearMap.comp (T (character (-n))))
        (hB.comp (continuous_const.prodMk continuous_id))
        (hc.comp (continuous_const.prodMk continuous_id)) ?_ g
      intro m
      let e := blocks a b ℤ
      have h := hu (e.symm (n,m))
      rw [TorusProduct.chars a b] at h
      change U (tensor (character (-(e (e.symm (n,m))).1))
        (character (-(e (e.symm (n,m))).2))) =
        B (character (-(e (e.symm (n,m))).1)) (character (-(e (e.symm (n,m))).2)) at h
      rw [e.apply_symm_apply] at h
      exact h.symm
    · rintro ⟨U, hU⟩
      change ∀ f g, B f g = U (tensor f g) at hU
      simp_rw [hU]
      exact U.continuous.comp (TorusProduct.joint a b)
  · intro U V hU hV
    apply uniqueness
    funext n
    unfold distributionCoeff
    rw [TorusProduct.chars a b]
    exact (hU _ _).symm.trans (hV _ _)

end JointAnalysis.AN07.D04_05
