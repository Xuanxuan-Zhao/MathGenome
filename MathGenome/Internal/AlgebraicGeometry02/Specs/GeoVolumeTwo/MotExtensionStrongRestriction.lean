import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtensionCompactInclusion

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.StrongRestriction
open Motivic Pointed CompactSmash MotYonedaFree MotYonedaFree.Transport
variable {A C D : SSet.{u+1}}

abbrev compacts (C : SSet.{u+1}) := fullPart C (Compact.{u+1,u})

def FinitePreserving (F : A ⟶ D) : Prop :=
  ∀ J : SSet.{u+1}, Filtered.Below Cardinal.aleph0.{u} J →
    ∀ (f : J ⟶ A) c, IsColimit f c →
      ∃ d, Diagram.imageCocone F f c d ∧ IsColimit _ d

abbrev SM := SymmetricMonoidal.{u+1}
abbrev base (F : SM.{u}) := value F.val 1
abbrev diagrams := Mapping (nerve PointedArity.{u+2}) Categories.{u+1}
abbrev strong (F G : SM.{u}) := mappingSpace (Named F.val) (Named G.val)

/-- Evaluate a transformation of finite-pointed-set diagrams at arity one. -/
def Underlying {F G : SM.{u}} (a : Vertex (strong F G)) (f : base F ⟶ base G) : Prop :=
  let t := unname a.val.2 ≫ Diagram.evaluate Categories (nerveEquiv.symm ⟨1⟩)
  let z := SSet.yonedaEquiv t
  ∃ (h : (z.ob 0).val = base F) (k : (z.ob 1).val = base G),
    eqToHom h.symm ≫ edgeFunctor z ≫ eqToHom k = f

abbrev selected (F G : SM.{u}) (P : (base F ⟶ base G) → Prop) :=
  fullPart (strong F G) (fun a => ∃ f, Underlying a f ∧ P f)

/-- Restriction by a strong functor is composition in the diagram category.
The two short edges and the composite vary over the entire source space. -/
def Restricts {B F : SM.{u}} (i : Vertex (strong B F)) (G : SM.{u}) : Prop :=
  let X := selected F G (Relations.Preserves.{u+1,u})
  let Y := selected B G FinitePreserving
  ∃ (r : (X : SSet) ⟶ (Y : SSet)) (h : (X : SSet) ⟶ Mapping Δ[2] diagrams),
    WeakEquivalence r ∧
    h ≫ edgeRestriction _ 2 = SSet.const i.val.2 ∧
    h ≫ edgeRestriction _ 0 = X.ι ≫ forgetEndpoints _ _ ∧
    h ≫ edgeRestriction _ 1 = r ≫ Y.ι ≫ forgetEndpoints _ _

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

def Criterion (C : SSet.{u+1}) : Prop :=
  ∀ D : SSet.{u+1}, Presentable.{u+1,u} D → ∀ f : C ⟶ D,
    Relations.Preserves.{u+1,u} f ↔
      CompactGeneration.PreservesFiltered f ∧ FinitePreserving ((compacts C).ι ≫ f)

def Expected.restriction : Prop :=
  ∀ (k : Type u) [Field k] (M : Model k) (p : Construction M), Result p →
    FilteredRestriction (category p) → Criterion (category p) →
    ∀ (F : SM.{u}) (e : base F ⟶ category p), Tensor F p.sm e →
    ∀ (B : SM.{u}) (i : Vertex (strong B F)) (a : base B ⟶ base F)
      (b : base B ⟶ (compacts (category p) : SSet)),
      CompactInclusion.Realizes (F := F) (B := B) e i a b →
      ∀ G : SM.{u}, Target G → Restricts i G

end GeoVolumeTwo.Mot.StrongRestriction
