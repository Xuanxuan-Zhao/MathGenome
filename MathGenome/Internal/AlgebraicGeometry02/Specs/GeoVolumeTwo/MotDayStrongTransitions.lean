import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayMixedTransport
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Transitions
open Mot Mot.Day MotYonedaFree.Transport Operations Core SSet
variable (F : MonoidalDiagram.{v}) {n k : ℕ}
def move (φ : Fin n → Option (Fin k)) : value F n ⟶ value F k :=
  let e := (nerve.edgeMk (x := (⟨n⟩ : PointedArity.{v+1})) (y := ⟨k⟩) φ).map F
  eqToHom (congrArg underlying e.src_eq).symm ≫ edgeFunctor e.edge ≫
    eqToHom (congrArg underlying e.tgt_eq)

def collapse (n : ℕ) : Fin n → Option (Fin 1) := fun _ => some 0

variable (G : SymmetricMonoidal.{v})
def chart (m : ℕ) : power (value G.val 1) m ⟶ value G.val m :=
  (G.property m).choose

def operation (m : ℕ) : power (value G.val 1) m ⟶ value G.val 1 :=
  chart G m ≫ move G.val (collapse m)


def assemble {P B : SSet.{v}} (φ : Fin n → Option (Fin k))
    (f : ∀ j, power P (arity φ j) ⟶ B) : power P n ⟶ power B k :=
  collect fun j => Core.select P φ j ≫ f j

def mixed {P : SSet.{v}} (f : P ⟶ value G.val 1) (m : ℕ) :=
  tuple f m ≫ operation G m

variable {F G : SymmetricMonoidal.{v}} (j : Vertex (strong F G))
abbrev base := nerve PointedArity.{v+1}
def prism : base.{v} ⊗ Δ[1] ⟶ Categories.{v} :=
  uncurry (unname ((forgetEndpoints _ _).app _ j))

def diagonal (φ : Fin n → Option (Fin k)) : Relations.Arrow Categories.{v} :=
  (prism (F := F) (G := G) j).app _
    ((nerve.edgeMk (x := (⟨n⟩ : PointedArity.{v+1})) (y := ⟨k⟩) φ).edge,
     stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

namespace Expected
def operationLinear : Prop :=
  ∀ (H : SymmetricMonoidal.{v}), Compatible.{u,v} H → ∀ m, Linear.{u,v} (operation H m)

def transitionComparison : Prop :=
  ∀ (H : SymmetricMonoidal.{v}) {n k : ℕ} (φ : Fin n → Option (Fin k)),
    NaturallyEquivalent (move H.val φ)
      (segalMap H.val n ≫ assemble φ (fun o => operation H (arity φ o)) ≫ chart H k)

def mixedLinear : Prop :=
  ∀ (H : SymmetricMonoidal.{v}) {P : SSet.{v}} (f : P ⟶ value H.val 1),
    Compatible.{u,v} H → Relations.Preserves.{v,u} f → ∀ m, Linear.{u,v} (mixed H f m)

def strongComparison : Prop :=
  ∀ {F G : SymmetricMonoidal.{v}} (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1),
    component (F := F) (G := G) j f →
    ∃ c : ∀ n, value F.val n ⟶ value G.val n,
      (∀ n, Monoidal.Realizes (diagonal (F := F) (G := G) j (some : Fin n → Option (Fin n))) (c n)) ∧
      (∀ n, NaturallyEquivalent (c n ≫ segalMap G.val n) (segalMap F.val n ≫ tuple f n)) ∧
      ∀ {n k : ℕ} (φ : Fin n → Option (Fin k)),
        ∃ d : value F.val n ⟶ value G.val k,
          Monoidal.Realizes (diagonal (F := F) (G := G) j φ) d ∧
          NaturallyEquivalent d (move F.val φ ≫ c k) ∧
          NaturallyEquivalent d (c n ≫ move G.val φ) ∧
          NaturallyEquivalent d (segalMap F.val n ≫
            assemble φ (fun o => mixed G f (arity φ o)) ≫ chart G k)
end Expected
end GeoVolumeTwo.MotDay.Transitions
