import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Orthogonal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SpaceBridge

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.EnrichedSpec
open OrthogonalSpec
universe u

def indexing : Prop :=
  (∀ a b c, Continuous (fun p : J b c × J a b => compose p.1 p.2)) ∧
  (∀ a b (f : J a b), compose (unit b) f = f ∧ compose f (unit a) = f ∧
    (∀ c, compose (∞ : J b c) f = ∞ ∧ compose f (∞ : J c a) = ∞)) ∧
  (∀ a b c d (f : J c d) (g : J b c) (h : J a b),
    compose f (compose g h) = compose (compose f g) h) ∧
  (∀ a b c d, Continuous (fun p : J a b × J c d => directSum p.1 p.2)) ∧
  (∀ a b c d (f : J a b), directSum f (∞ : J c d) = ∞ ∧ directSum (∞ : J c d) f = ∞) ∧
  (∀ a b, directSum (unit a) (unit b) = unit (a+b)) ∧
  ∀ a b c d e g (f : J b c) (h : J a b) (i : J e g) (j : J d e),
    compose (directSum f i) (directSum h j) = directSum (compose f h) (compose i j)

def gen (m : ℕ) (K : Spaces.Objects.{u}) (x : K.val) : (free m K).level m :=
  Quot.mk _ (ULift.up (unit m), x)

def eta (E : Seq.{u}) (n : ℕ) (x : E.obj.stage n) : (prolongation E).level n :=
  inject E n ⟨n, unit n, x⟩

/-- Compact Hausdorff probes of the k-ified end of based mapping spaces. -/
def family {X Y : OrthogonalSpectrum.{u}} (T : CompHaus.{u}) (f : T → Map X Y) : Prop :=
  ∀ n, Continuous (fun p : T × X.val.level n => (f p.1).level n p.2)

def seqFamily {X Y : Seq.{u}} (T : CompHaus.{u}) (f : T → (X ⟶ Y)) : Prop :=
  ∀ n, Continuous (fun p : T × X.obj.stage n => (f p.1).hom.level n p.2)

def freeLaw : Prop :=
  ∀ (m : ℕ) (K : Spaces.Objects.{u}), ∃ h : IsSpectrum (free m K),
    ∀ X : OrthogonalSpectrum.{u},
    ∃ e : Map ⟨free m K,h⟩ X ≃ BasedMap K.val (X.val.level m),
      (∀ f x, e f x = f.level m (gen m K x)) ∧
      ∀ (T : CompHaus.{u}) (f : T → Map ⟨free m K,h⟩ X),
        family T f ↔ Continuous (fun p : T × K.val => e (f p.1) p.2)

def kanLaw : Prop :=
  ∃ h : ∀ E : Seq.{u}, IsSpectrum (prolongation E),
    (∀ (E F : Seq.{u}) (f : E ⟶ F), ∃ g : Map ⟨prolongation E,h E⟩ ⟨prolongation F,h F⟩,
      g.level = prolongMap f) ∧
    ∀ (E : Seq.{u}) (X : OrthogonalSpectrum.{u}),
    ∃ e : Map ⟨prolongation E,h E⟩ X ≃ (E ⟶ restrict X),
      (∀ f n x, (e f).hom.level n x = f.level n (eta E n x)) ∧
      ∀ (T : CompHaus.{u}) (f : T → Map ⟨prolongation E,h E⟩ X),
        family T f ↔ seqFamily T (fun t => e (f t))

def SeqFree (E : Seq.{u}) (m : ℕ) (K : Spaces.Objects.{u})
    (i : BasedMap K.val (E.obj.stage m)) : Prop :=
  ∀ X : Seq.{u}, Function.Bijective (fun f : E ⟶ X => (f.hom.level m).comp i)

def comparison : Prop :=
  (∀ m (K : Spaces.Objects.{u}),
    (∃ (E : Seq.{u}) (i : BasedMap K.val (E.obj.stage m)), SeqFree E m K i) ∧
    ∀ (E : Seq.{u}) (i : BasedMap K.val (E.obj.stage m)), SeqFree E m K i →
      ∃ (h : IsSpectrum (prolongation E)) (k : IsSpectrum (free m K)),
        Nonempty ((⟨prolongation E,h⟩ : OrthogonalSpectrum) ≅ ⟨free m K,k⟩)) ∧
  ∀ K : Spaces.Objects.{u}, ∃ h : IsSpectrum (free 0 K),
    Nonempty (Sequential.suspensionSpectrumOf K ≅ restrict ⟨free 0 K,h⟩)

end IndexGeometry.TOP05.EnrichedSpec
