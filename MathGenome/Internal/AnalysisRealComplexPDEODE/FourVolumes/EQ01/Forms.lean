import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms

noncomputable section
namespace FourVolumes.EQ01.Forms
universe u v w

abbrev paperInner : Spec.paperInnerType.{u,v} := @Spec.paperInner
abbrev Antidual : Spec.AntidualType.{u,v} := @Spec.Antidual
abbrev Form : Spec.FormType.{u,v,w} := @Spec.Form
abbrev HasBound : Spec.HasBoundType.{u,v,w} := @Spec.HasBound
abbrev testFirst : Spec.testFirstType.{u,v,w} := @Spec.testFirst
abbrev Coupling : Spec.CouplingType.{v,w} := @Spec.Coupling
abbrev constraint : Spec.constraintType.{v,w} := @Spec.constraint
abbrev transpose : Spec.transposeType.{v,w} := @Spec.transpose
abbrev kernel : Spec.kernelType.{v,w} := @Spec.kernel
abbrev annihilator : Spec.annihilatorType.{v} := @Spec.annihilator
abbrev restricted : Spec.restrictedType.{v} := @Spec.restricted
abbrev block : Spec.blockType.{v,w} := @Spec.block

section Transfer
variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 V] [NormedSpace 𝕜 W]

@[simp] theorem testFirst_apply (a : Form 𝕜 V W) (x : V) (y : W) :
    testFirst a y x = a x y := rfl

theorem equation_iff (a : Form 𝕜 V W) (x : V) (f : Antidual 𝕜 W) :
    a x = f ↔ ∀ y, testFirst a y x = f y :=
  ⟨fun h y => by rw [testFirst_apply, h], fun h => ContinuousLinearMap.ext h⟩

end Transfer

section Real
variable {V Q : Type*} [NormedAddCommGroup V] [NormedAddCommGroup Q]
  [NormedSpace ℝ V] [NormedSpace ℝ Q]

theorem real_antidual : Antidual ℝ V = (V →L[ℝ] ℝ) := rfl

@[simp] theorem transpose_apply (b : Coupling V Q) (q : Q) (x : V) :
    transpose b q x = constraint b x q := rfl

theorem mem_annihilator (K : Submodule ℝ V) (f : V →L[ℝ] ℝ) :
    f ∈ annihilator K ↔ ∀ x ∈ K, f x = 0 := by
  change f.comp K.subtypeL = 0 ↔ _
  exact ⟨fun h x hx => DFunLike.congr_fun h (⟨x, hx⟩ : K),
    fun h => ContinuousLinearMap.ext fun x => h x x.property⟩

@[simp] theorem restricted_apply (K : Submodule ℝ V) (a : Coupling V V) (x y : K) :
    restricted K a x y = a x y := rfl

@[simp] theorem block_apply (a : Coupling V V) (b : Coupling V Q) (x : V × Q) :
    block a b x = (a x.1 + transpose b x.2, constraint b x.1) := rfl

end Real
end FourVolumes.EQ01.Forms
