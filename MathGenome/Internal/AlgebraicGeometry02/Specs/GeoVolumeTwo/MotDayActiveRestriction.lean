import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayExtensionModels

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.MotDay.Restriction.Active
open Mot Mot.Day Mot.SmallCategories MotYonedaFree MotYonedaFree.Transport
open SSet Operations Transitions
variable {A B : SSet.{v}}

def condition (G : SymmetricMonoidal.{v}) (D : SSet.{v}) (n : ℕ)
    (x : Vertex (Mapping (value G.val n) D)) : Prop :=
  Linear.{u,v} (chart G n ≫ unname x)

abbrev space (A B : SSet.{v}) := (core (Mapping A B)).toSSet
def pull (D : SSet.{v}) (a : A ⟶ B) : space B D ⟶ space A D :=
  Core.induced ((MonoidalClosed.pre a).app D)

/-- The comparison is prescribed on the actual rim in the original
mapping core. No auxiliary slot comparison or deformation of the rim
to a strict chart model is required for an active one-output chain. -/
def Expected.extend : Prop :=
  ∀ {G F : SymmetricMonoidal.{v}} {D T : SSet.{v}} {n : ℕ} [D.Quasicategory] {j : Vertex (strong F G)}
    {f : value F.val 1 ⟶ value G.val 1} (hj : component (F := F) (G := G) j f)
    (hy : CategoricalEquivalence (restriction.{u,v} f D n))
    {a : value F.val n ⟶ value G.val n}
    (ha : Monoidal.Realizes (Transitions.diagonal (F := F) (G := G) j
      (some : Fin n → Option (Fin n))) a)
    (S : T.Subcomplex) (r : S.toSSet ⟶ space (value G.val n) D)
    (hr : ∀ x : Vertex S.toSSet, condition.{u,v} G D n (r.app _ x).val)
    (b : T ⟶ space (value F.val n) D)
    (H : S.toSSet ⊗ Δ[1] ⟶ space (value F.val n) D)
    (s : ι₀ ≫ H = S.ι ≫ b) (t : ι₁ ≫ H = r ≫ pull D a),
    ∃ (d : T ⟶ space (value G.val n) D) (K : T ⊗ Δ[1] ⟶ space (value F.val n) D),
      S.ι ≫ d = r ∧ (S.ι ▷ Δ[1]) ≫ K = H ∧ ι₀ ≫ K = b ∧ ι₁ ≫ K = d ≫ pull D a ∧
      ∀ x : Vertex T, condition.{u,v} G D n (d.app _ x).val

def Expected.modelLinear : Prop :=
  ∀ {G F E : SymmetricMonoidal.{v}} {j : Vertex (strong F G)} {b : Vertex (strong F E)}
    {f : value F.val 1 ⟶ value G.val 1} {p : value G.val 1 ⟶ value E.val 1}
    (m : Unary.Models.{u,v} j f b p) (n : ℕ),
    condition.{u,v} G (value E.val 1) n
      (Named (Unary.extensionModel (G := G) E p (collapse n)))

end GeoVolumeTwo.MotDay.Restriction.Active
