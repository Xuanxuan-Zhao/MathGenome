import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Hilbert.Conventions

noncomputable section
namespace FourVolumes.EQ01.Forms.Spec
open ExpandedFA.Hilbert.Conventions.Spec
universe u v w

def paperInnerType :=
  ∀ (𝕜 : Type u) {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V], V → V → 𝕜
def paperInner : paperInnerType.{u,v} :=
  fun 𝕜 _ _ _ _ x y => inner 𝕜 y x

def AntidualType :=
  ∀ (𝕜 : Type u) (V : Type v) [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V], Type (max u v)
abbrev Antidual : AntidualType.{u,v} := fun 𝕜 V _ _ _ => V →L⋆[𝕜] 𝕜

def FormType :=
  ∀ (𝕜 : Type u) (V : Type v) (W : Type w) [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 W], Type (max u v w)
abbrev Form : FormType.{u,v,w} :=
  fun 𝕜 V W _ _ _ _ _ => V →L[𝕜] Antidual 𝕜 W

def HasBoundType :=
  ∀ {𝕜 : Type u} {V : Type v} {W : Type w} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 W], Form 𝕜 V W → ℝ → Prop
def HasBound : HasBoundType.{u,v,w} :=
  fun a M => ∀ x y, ‖a x y‖ ≤ M * ‖x‖ * ‖y‖

def testFirstType :=
  ∀ {𝕜 : Type u} {V : Type v} {W : Type w} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace 𝕜 V] [NormedSpace 𝕜 W],
    Form 𝕜 V W → BoundedSesquilinearFormValue 𝕜 W V
def testFirst : testFirstType.{u,v,w} :=
  fun a => a.flip

def CouplingType :=
  ∀ (V : Type v) (Q : Type w) [NormedAddCommGroup V] [NormedAddCommGroup Q]
    [NormedSpace ℝ V] [NormedSpace ℝ Q], Type (max v w)
abbrev Coupling : CouplingType.{v,w} :=
  fun V Q _ _ _ _ => V →L[ℝ] Q →L[ℝ] ℝ

def constraintType :=
  ∀ {V : Type v} {Q : Type w} [NormedAddCommGroup V] [NormedAddCommGroup Q]
    [NormedSpace ℝ V] [NormedSpace ℝ Q], Coupling V Q → (V →L[ℝ] Q →L[ℝ] ℝ)
abbrev constraint : constraintType.{v,w} := fun b => b

def transposeType :=
  ∀ {V : Type v} {Q : Type w} [NormedAddCommGroup V] [NormedAddCommGroup Q]
    [NormedSpace ℝ V] [NormedSpace ℝ Q], Coupling V Q → (Q →L[ℝ] V →L[ℝ] ℝ)
def transpose : transposeType.{v,w} := fun b => b.flip

def kernelType :=
  ∀ {V : Type v} {Q : Type w} [NormedAddCommGroup V] [NormedAddCommGroup Q]
    [NormedSpace ℝ V] [NormedSpace ℝ Q], Coupling V Q → Submodule ℝ V
abbrev kernel : kernelType.{v,w} := fun b => b.ker

def annihilatorType :=
  ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V],
    Submodule ℝ V → Submodule ℝ (V →L[ℝ] ℝ)
def annihilator : annihilatorType.{v} :=
  fun K => ((ContinuousLinearMap.compL ℝ K _ ℝ).flip K.subtypeL).ker

def restrictedType :=
  ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Submodule ℝ V), Coupling V V → Coupling K K
def restricted : restrictedType.{v} :=
  fun K a => ((ContinuousLinearMap.compL ℝ K _ ℝ).flip K.subtypeL).comp (a.comp K.subtypeL)

def blockType :=
  ∀ {V : Type v} {Q : Type w} [NormedAddCommGroup V] [NormedAddCommGroup Q]
    [NormedSpace ℝ V] [NormedSpace ℝ Q], Coupling V V → Coupling V Q →
    (V × Q →L[ℝ] (V →L[ℝ] ℝ) × (Q →L[ℝ] ℝ))
def block : blockType.{v,w} :=
  fun {V Q} _ _ _ _ a b =>
    let fst := ContinuousLinearMap.fst ℝ V Q
    let snd := ContinuousLinearMap.snd ℝ V Q
    (a.comp fst + (transpose b).comp snd).prod (b.comp fst)

end FourVolumes.EQ01.Forms.Spec
