import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductOperator

noncomputable section
namespace IndexGeometry.TOP05.SupportSpec
open RelativeKSpec GluingSpec BundleKSpec ProductSpec
open scoped OnePoint unitInterval
open Topology
universe u
variable {Y : Type u} [TopologicalSpace Y]

/-- Restriction of the seam to the point at infinity. -/
def atInfinity {U : Set (OnePoint Y)} (h : ∞ ∈ U) (a : Triple U) :
    Triple ({∞} : Set (OnePoint Y)) :=
  let j : C(({∞} : Set (OnePoint Y)), U) :=
    ⟨fun x => ⟨x.val, (show x.val = ∞ from x.property).symm ▸ h⟩,
      continuous_subtype_val.subtype_mk _⟩
  ⟨a.E,a.F,a.even,a.odd, {
    e := fun x => a.seam.e (j x)
    cont := by intro T _ b v hv; exact a.seam.cont (j.comp b) v hv
    back := by intro T _ b v hv; exact a.seam.back (j.comp b) v hv }⟩

/-- Stable triples on the compactification, with representatives
invertible on a whole neighborhood of infinity. -/
def triplesType : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y],
    ∃ e : Classes ({∞} : Set (OnePoint Y)) ≃ compactSupport 0 Y,
      (∀ a b, e (add a b) = e a + e b) ∧
      (∀ (a : Triple ({∞} : Set (OnePoint Y))) E F, Represents a.E E → Represents a.F F →
        (e (RelativeKSpec.mk a)).val = ofBundle E - ofBundle F) ∧
      ∀ z, ∃ (U : Set (OnePoint Y)) (_ : IsOpen U) (h : ∞ ∈ U) (a : Triple U),
        IsCompact (((↑) : Y → OnePoint Y) ⁻¹' U)ᶜ ∧
        e (RelativeKSpec.mk (atInfinity h a)) = z

/-- Any compact pair, in particular a Thom disk with sphere boundary,
with its interior parametrized by Y. -/
def pairType : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    (A : Set X) (h : IsClosed A) (j : Y → X), IsOpenEmbedding j → Set.range j = Aᶜ →
    ∃ (d : (pairSpace A h) ≃ₜ OnePoint Y)
      (e : compactSupport 0 Y ≃+ RelativeKSpec.relative A h)
      (t : Classes A ≃ RelativeKSpec.relative A h),
      d (pairSpace A h).point = ∞ ∧ (∀ y, d (collapse A h (j y)) = ↑y) ∧
      (∀ (z : compactSupport 0 Y) E F, z.val = ofBundle E - ofBundle F →
        (e z).val = ofBundle (E.pullback ⟨d,d.continuous⟩) -
          ofBundle (F.pullback ⟨d,d.continuous⟩)) ∧
      (∀ a b, t (add a b) = t a + t b) ∧
      ∀ a z, t (RelativeKSpec.mk a) = z ↔ ∃ G r, Descends h a G r ∧
        z.val = ofBundle G - ofBundle (.trivial ℂ (pairSpace A h) r)

def extensionType : Prop :=
  ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace Y] [T2Space Y] [LocallyCompactSpace Z] [T2Space Z]
    (j : Y → Z), IsOpenEmbedding j →
    ∃ (c : C(OnePoint Z,OnePoint Y)) (p : K0 (OnePoint Y) →+ K0 (OnePoint Z))
      (e : compactSupport 0 Y →+ compactSupport 0 Z),
      (∀ y, c ↑(j y) = ↑y) ∧ (∀ x, x ∉ Set.range (fun y => (↑(j y) : OnePoint Z)) → c x = ∞) ∧
      BundleGroup.Pulls c p ∧ ∀ z, (e z).val = p z.val

/-- Endpoint restrictions of a family with a single compact support. -/
def homotopyType : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (K : Set Y), IsCompact K →
    ∀ (a : Triple ((Prod.fst : OnePoint Y × I → OnePoint Y) ⁻¹'
      (((↑) : Y → OnePoint Y) '' K)ᶜ))
      (E F : PlaneBundle ℂ (OnePoint Y × I)), Represents a.E E → Represents a.F F →
      ∀ (z w : compactSupport 0 Y),
      z.val = ofBundle (E.pullback (endpoint _ 0)) - ofBundle (F.pullback (endpoint _ 0)) →
      w.val = ofBundle (E.pullback (endpoint _ 1)) - ofBundle (F.pullback (endpoint _ 1)) →
      z = w

def productSupportType : Prop :=
  ∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {E F : PlaneBundle ℂ X} {G H : PlaneBundle ℂ Y}
    (d : OddFamily E F) (k : OddFamily G H) (f : C(Z,X)) (g : C(Z,Y))
    (S T : Set Z), IsCompact (S ∩ T) →
    (∀ z, z ∉ S → Function.Bijective (operator d (f z))) →
    (∀ z, z ∉ T → Function.Bijective (operator k (g z))) →
    ∃ K : Set Z, IsCompact K ∧ K ⊆ S ∩ T ∧
      ∀ z, z ∉ K → Function.Bijective (up d k (f z,g z))
def atInfinityType := BundleSpec.signature (@atInfinity.{u})

/-- Extend a compactly supported family through an open embedding of
cylinders and then restrict to the endpoints. The two operations agree
at either end, including when the tubes vary with the parameter. -/
def cylinderType : Prop :=
  ∀ {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace Y] [T2Space Y] [LocallyCompactSpace Z] [T2Space Z]
    (j : Y × I → Z × I), IsOpenEmbedding j →
    ∃ (c : C(OnePoint Z × I, OnePoint (Y × I)))
      (p : I → (K0 (OnePoint (Y × I)) →+ K0 (OnePoint Z)))
      (e : I → (compactSupport 0 (Y × I) →+ compactSupport 0 Z)),
      (∀ y, c (↑(j y).1,(j y).2) = ↑y) ∧
      (∀ x, x ∉ Set.range (fun y => ((↑(j y).1 : OnePoint Z),(j y).2)) → c x = ∞) ∧
      (∀ t, BundleGroup.Pulls (c.comp (endpoint _ t)) (p t)) ∧
      (∀ t z, (e t z).val = p t z.val) ∧ e 0 = e 1

open JointGeometry.Spectra.Specs
variable {X : Type u} [TopologicalSpace X]

def radius (E : PlaneBundle ℂ X) (g : E.Metric) (v : E.Total) : ℝ :=
  Real.sqrt (E.inner g (E.proj v) (E.vector v) (E.vector v)).re

abbrev Disk (E : PlaneBundle ℂ X) (g : E.Metric) :=
  {v : E.Total // radius E g v ≤ 1}

def boundary (E : PlaneBundle ℂ X) (g : E.Metric) : Set (Disk E g) :=
  {v | radius E g v.val = 1}

def augmented (A : Set X) : BasedSpace.{u} :=
  based (Quot (collapseRel (Sum.elim (fun _ : Unit => True) (· ∈ A)))) (Quot.mk _ (.inl ()))

def Comparison [CompactSpace X] [T2Space X] [T2Space Y] [LocallyCompactSpace Y]
    (A : Set X) (h : IsClosed A) (j : Y → X) : Prop :=
    ∃ (d : (pairSpace A h) ≃ₜ OnePoint Y)
      (e : compactSupport 0 Y ≃+ RelativeKSpec.relative A h)
      (t : Classes A ≃ RelativeKSpec.relative A h),
      d (pairSpace A h).point = ∞ ∧ (∀ y, d (collapse A h (j y)) = ↑y) ∧
      (∀ (z : compactSupport 0 Y) E F, z.val = ofBundle E - ofBundle F →
        (e z).val = ofBundle (E.pullback ⟨d,d.continuous⟩) -
          ofBundle (F.pullback ⟨d,d.continuous⟩)) ∧
      (∀ a b, t (add a b) = t a + t b) ∧
      ∀ a z, t (RelativeKSpec.mk a) = z ↔ ∃ G r, Descends h a G r ∧
        z.val = ofBundle G - ofBundle (.trivial ℂ (pairSpace A h) r)

def diskType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : PlaneBundle ℂ X) (g : E.Metric),
    ∃ (_ : T2Space E.Total) (_ : LocallyCompactSpace E.Total)
      (_ : CompactSpace (Disk E g)) (h : IsClosed (boundary E g))
      (j : E.Total → Disk E g),
      IsOpenEmbedding j ∧ Set.range j = (boundary E g)ᶜ ∧
      (∀ v, (j v).val = E.point (E.proj v)
        (((↑((1 + radius E g v)⁻¹) : ℂ)) • E.vector v)) ∧
      Comparison (boundary E g) h j ∧
      ∃ (d : (augmented (boundary E g)) ≃ₜ pairSpace (boundary E g) h)
        (e : RelativeKSpec.relative (boundary E g) h ≃+ reduced ℂ (augmented (boundary E g))),
        d (augmented (boundary E g)).point = (pairSpace (boundary E g) h).point ∧
        (∀ v, d (Quot.mk (collapseRel (Sum.elim (fun _ : Unit => True) (· ∈ boundary E g))) (Sum.inr v)) = collapse (boundary E g) h v) ∧
        ∀ (z : RelativeKSpec.relative (boundary E g) h) F G, z.val = ofBundle F - ofBundle G →
          (e z).val = ofBundle (F.pullback ⟨d,d.continuous⟩) -
            ofBundle (G.pullback ⟨d,d.continuous⟩)

end IndexGeometry.TOP05.SupportSpec
