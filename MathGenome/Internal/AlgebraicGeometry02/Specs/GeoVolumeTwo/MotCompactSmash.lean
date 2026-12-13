import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.CompactSmash
open CompactGeneration Motivic Pointed SSet.HomotopyCategory
variable {C : SSet.{u+1}}

/-- The full subcategory is specified by its vertex predicate. Require both
a small set of representatives and small mapping spaces. -/
def EssentiallySmallCompacts (C : SSet.{u+1}) : Prop :=
  (∃ G : Set (Vertex C), Small.{u} G ∧ (∀ x ∈ G, Compact.{u+1,u} x) ∧
    ∀ x, Compact.{u+1,u} x → ∃ y ∈ G, Nonempty (mk x ≅ mk y)) ∧
  ∀ x : Vertex C, Compact.{u+1,u} x → ∀ y, Compact.{u+1,u} y → SmallMapping.{u+1,u} x y

def FiniteClosed (C : SSet.{u+1}) : Prop :=
  ∀ K : SSet.{u+1}, Filtered.Below Cardinal.aleph0.{u} K →
    ∀ f : K ⟶ C, (∀ i : Vertex K, Compact.{u+1,u} (f.app _ i)) →
      ∀ c, IsColimit f c → Compact.{u+1,u} (apex f c)

def UnitObject (sm : C ⊗ C ⟶ C) (e : Vertex C) : Prop :=
  NaturallyEquivalent (lift (SSet.const e) (𝟙 C) ≫ sm) (𝟙 C) ∧
  NaturallyEquivalent (lift (𝟙 C) (SSet.const e) ≫ sm) (𝟙 C)

/-- Push out a free pointed map against collapse to the zero object.
In particular the section at infinity gives (P¹,∞). -/
def Cofiber (a : C _⦋1⦌) (t : Vertex C) : Prop :=
  ∃ f : Span ⟶ C, SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = a ∧
    Initial (C.δ 0 (SSet.yonedaEquiv (branch 1 (by decide) ≫ f))) ∧
    ∃ c, IsColimit f c ∧ apex f c = t

variable {k : Type u} [Field k] {M : Model k}
abbrev category (p : Construction M) := Under ((localization M).app _ p.pt)
abbrev generators (p : Construction M) : B k ⟶ category p :=
  M.j ≫ localization M ≫ p.free

structure Result (p : Construction M) : Prop where
  filtered : PreservesFiltered (forget ((localization M).app _ p.pt))
  freeCompact : ∀ b : Vertex (B k), Compact.{u+1,u} ((generators p).app _ b)
  presentation : ∀ x, Presentation {y | FiniteColimitOf (generators p) y} x
  retract : ∀ x, Compact.{u+1,u} x → ∃ y, FiniteColimitOf (generators p) y ∧ RetractsFrom x y
  small : EssentiallySmallCompacts (category p)
  finite : FiniteClosed (category p)
  smash : ∀ x, Compact.{u+1,u} x → ∀ y, Compact.{u+1,u} y →
    Compact.{u+1,u} (p.sm.app _ (x,y))
  unit : ∃ e, UnitObject p.sm e ∧ Compact.{u+1,u} e
  /-- Uniform in the scheme and section, hence applies to Spec k → P¹ at infinity. -/
  pointed : ∀ (X Y : MotSite.Site k) (a : X ⟶ Y),
    let b := (generators p).app _ (nerve.edgeMk a).edge
    (∃ t, Cofiber b t) ∧ ∀ t, Cofiber b t → Compact.{u+1,u} t

def Expected.compacts : Prop :=
  ∀ (k : Type u) [Field k], ∃ (M : Model k) (p : Construction M), Result p

end GeoVolumeTwo.Mot.CompactSmash
