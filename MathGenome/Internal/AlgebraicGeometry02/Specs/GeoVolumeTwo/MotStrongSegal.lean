import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStrongDiagramHorns
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtensionCompactInclusion

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.StrongSegal
open Motivic Pointed CompactSmash MotYonedaFree MotYonedaFree.Transport
variable {A C D : SSet.{u+1}}

abbrev compacts (C : SSet.{u+1}) := fullPart C (Compact.{u+1,u})

abbrev SM := SymmetricMonoidal.{u+1}
abbrev base (F : SM.{u}) := value F.val 1
abbrev strong (F G : SM.{u}) := mappingSpace (Named F.val) (Named G.val)

/-- Evaluate a transformation of finite-pointed-set diagrams at arity one. -/
def Underlying {F G : SM.{u}} (a : Vertex (strong F G)) (f : base F ⟶ base G) : Prop :=
  let t := unname a.val.2 ≫ Diagram.evaluate Categories (nerveEquiv.symm ⟨1⟩)
  let z := SSet.yonedaEquiv t
  ∃ (h : (z.ob 0).val = base F) (k : (z.ob 1).val = base G),
    eqToHom h.symm ≫ edgeFunctor z ≫ eqToHom k = f

def Tensor (F : SM.{u}) (m : C ⊗ C ⟶ C) (e : base F ⟶ C) : Prop :=
  CategoricalEquivalence e ∧ NaturallyEquivalent (foldMap F.val ≫ e)
    (lift (projection F.val 2 0 ≫ e) (projection F.val 2 1 ≫ e) ≫ m)

def Target (G : SM.{u}) : Prop :=
  Presentable.{u+1,u} (base G) ∧
  ∃ m : base G ⊗ base G ⟶ base G, Separate m ∧ Tensor G m (𝟙 _)


def FilteredRestriction (C : SSet.{u+1}) : Prop :=
  ∀ D : SSet.{u+1}, Presentable.{u+1,u} D →
    Kan.Trivial ((fullPart (Mapping C D)
      (fun v => CompactGeneration.PreservesFiltered (unname v))).ι ≫
      (MonoidalClosed.pre (compacts C).ι).app D)

def filtered (F G : SM.{u}) (v : Vertex (strong F G)) : Prop :=
  ∃ f, Underlying v f ∧ CompactGeneration.PreservesFiltered f

def Expected.localMarking : Prop :=
  ∀ (k : Type u) [Field k] (M : Model k) (p : Construction M), Result p →
    FilteredRestriction (category p) →
    ∀ (F : SM.{u}) (e : base F ⟶ category p), Tensor F p.sm e →
    ∀ (B : SM.{u}) (i : Vertex (strong B F)) (a : base B ⟶ base F)
      (b : base B ⟶ (compacts (category p) : SSet)),
      CompactInclusion.Realizes (F := F) (B := B) e i a b →
      ∀ G : SM.{u}, Target G → ∃ R, DiagramHorns.Local i G (filtered F G) R
end GeoVolumeTwo.Mot.StrongSegal
