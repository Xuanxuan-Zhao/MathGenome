import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayStrongTransitions

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction.Unary
open Mot Mot.Day Operations Transitions
variable {F G E : SymmetricMonoidal.{v}} {n k l : ℕ}

def model {A : SSet.{v}} (E : SymmetricMonoidal.{v}) (φ : Fin n → Option (Fin k))
    (g : A ⟶ value E.val 1) :=
  assemble φ (fun j => mixed E g (Core.arity φ j)) ≫ chart E k

def Matches (j : Vertex (strong F G)) (b : Vertex (strong F E))
    (ψ : Fin k → Option (Fin l)) (p : value G.val k ⟶ value E.val l) : Prop :=
  ∀ (a : value F.val k ⟶ value G.val k) (d : value F.val k ⟶ value E.val l),
    Monoidal.Realizes (diagonal (F := F) (G := G) j (some : Fin k → Option (Fin k))) a →
    Monoidal.Realizes (diagonal (F := F) (G := E) b ψ) d →
    NaturallyEquivalent d (a ≫ p)

def extensionModel (E : SymmetricMonoidal.{v}) (g : value G.val 1 ⟶ value E.val 1)
    (ψ : Fin k → Option (Fin l)) :=
  segalMap G.val k ≫ model E ψ g

def verticalModel (E : SymmetricMonoidal.{v}) (g : value G.val 1 ⟶ value E.val 1) (n : ℕ) :=
  segalMap G.val n ≫ tuple g n ≫ chart E n

/-- The same unary extension controls operations, composites and diagonals. -/
def Models (j : Vertex (strong F G)) (f : value F.val 1 ⟶ value G.val 1)
    (b : Vertex (strong F E)) (g : value G.val 1 ⟶ value E.val 1) : Prop :=
  Relations.Preserves.{v,u} g ∧
  (∃ h, component (F := F) (G := E) b h ∧ NaturallyEquivalent (f ≫ g) h) ∧
  (∀ r, Linear.{u,v} (mixed E g r)) ∧
  (∀ r, NaturallyEquivalent (operation G r ≫ g) (mixed E g r)) ∧
  NaturallyEquivalent (extensionModel (G := G) E g (some : Fin 1 → Option (Fin 1))) g ∧
  (∀ {n k l : ℕ} (φ : Fin n → Option (Fin k)) (ψ : Fin k → Option (Fin l)),
    NaturallyEquivalent (extensionModel (G := G) E g (fun i => (φ i).bind ψ))
      (move G.val φ ≫ extensionModel (G := G) E g ψ) ∧
    NaturallyEquivalent (extensionModel (G := G) E g (fun i => (φ i).bind ψ))
      (extensionModel (G := G) E g φ ≫ move E.val ψ) ∧
    ∀ (r : value F.val n ⟶ value G.val k) (s : value F.val n ⟶ value E.val l),
      Monoidal.Realizes (diagonal (F := F) (G := G) j φ) r →
      Monoidal.Realizes (diagonal (F := F) (G := E) b (fun i => (φ i).bind ψ)) s →
      NaturallyEquivalent s (r ≫ extensionModel (G := G) E g ψ)) ∧
  (∀ (p : value G.val 1 ⟶ value E.val 1), Relations.Preserves.{v,u} p →
    ∀ h, component (F := F) (G := E) b h → NaturallyEquivalent (f ≫ p) h →
    NaturallyEquivalent p g ∧
    ∀ c : Vertex (strong G E), component (F := G) (G := E) c p →
      ∀ {n k : ℕ} (ψ : Fin n → Option (Fin k)),
        ∃ d, Monoidal.Realizes (diagonal (F := G) (G := E) c ψ) d ∧
          NaturallyEquivalent d (extensionModel (G := G) E g ψ))

def Expected.extensionModels : Prop :=
  ∀ {F G E : SymmetricMonoidal.{v}} (j : Vertex (strong F G))
    (f : value F.val 1 ⟶ value G.val 1),
    component (F := F) (G := G) j f → Yoneda.free.{u,v} f →
    Compatible.{u,v} G → Presentable.{v,u} (value E.val 1) → Compatible.{u,v} E →
    (∀ (D : SSet.{v}) [D.Quasicategory], HasSmallColimits.{v,u} D →
      ∀ n, CategoricalEquivalence (Operations.restriction.{u,v} f D n)) →
    ∀ b : Vertex (strong F E), ∃ g, Models.{u,v} j f b g

end GeoVolumeTwo.MotDay.Restriction.Unary
