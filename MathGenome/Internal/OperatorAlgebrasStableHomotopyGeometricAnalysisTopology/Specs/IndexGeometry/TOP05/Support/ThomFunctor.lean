import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottSpace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Telescope

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointTopology.Bundles.Grass
open JointTopology.Homotopy Topology
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.ThomFunctorSpec
open BottSpaceSpec ThomLevels ThomTowerSpec Sequential
abbrev H := stableCategory.{0}
abbrev L := stableLocalization.{0}

variable {B : BU}
structure Base (B : BU) where
  X : Type
  [top : TopologicalSpace X]
  [haus : T2Space X]
  f : C(X,B.Space)
attribute [instance] Base.top Base.haus

structure Over (P Q : Base B) where
  g : C(P.X,Q.X)
  over : ∀ x, Q.f (g x) = P.f x

variable {P Q R : Base B}
def Over.id (P : Base B) : Over P P := ⟨.id _,fun _ => rfl⟩
def Over.thenMap (u : Over P Q) (v : Over Q R) : Over P R :=
  ⟨v.g.comp u.g,fun x => (v.over _).trans (u.over x)⟩

abbrev point (B : BU) : Base B := ⟨Unit,.const _ B.pt⟩
abbrev universal (B : BU) [T2Space B.Space] : Base B := ⟨B.Space,.id _⟩

/-- The rank filtration is by inverse images of BU(r). The infinity
section is included even over points not yet appearing in this rank. -/
def Supports (P : Base B) (A : Utower) (r : ℕ) (x : P.X) (y : A.level r) :=
  y = A.pt r ∨ ∃ (N : ℕ) (a : Frame ℂ r N), ∃ v,
    P.f x = B.tower.inc r (extendPlane le_top (spanMap a)) ∧ y = A.rep a v

abbrev Raw (P : Base B) (A : Utower) (r : ℕ) :=
  {z : P.X × A.level r // Supports P A r z.1 z.2} ⊕ Unit

def infinity (P : Base B) (A : Utower) (r : ℕ) : Raw P A r → Prop
  | .inl z => z.val.2 = A.pt r
  | .inr _ => True

def level (P : Base B) (A : Utower) (r : ℕ) : BasedSpace.{0} :=
  letI : TopologicalSpace (Raw P A r) := TopologicalSpace.compactlyGenerated.{0} _
  based (Quot (collapseRel (infinity P A r))) (Quot.mk _ (.inr ()))

def mk (P : Base B) (A : Utower) (r : ℕ) (x : P.X) (y : A.level r)
    (h : Supports P A r x y) : level P A r := Quot.mk _ (.inl ⟨(x,y),h⟩)

structure RankModel (P : Base B) (A : Utower) where
  d : ∀ r, BasedMap (suspension (suspension (level P A r))) (level P A (r+1))
  E : SequentialSpectrum.{0}
  stages : interleaves (level P A) d E
  line : ∀ r N (a : Frame ℂ r N), ∃ b, addsLine a b ∧
    ∀ x, P.f x = B.tower.inc r (extendPlane le_top (spanMap a)) →
    ∀ (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ v h,
      ∃ h', d r (suspMk _ t (suspMk _ u (mk P A r x (A.rep a v) h))) =
        mk P A (r+1) x (A.rep b (Fin.cons (⟨chart t,chart u⟩ : ℂ) v)) h'

def rankConstruction : Prop := ∃ A : Utower, ∀ (B : BU) (P : Base B), Nonempty (RankModel P A)

structure Realization (B : BU) where
  A : Utower
  obj : ∀ P : Base B, RankModel P A
  map : ∀ {P Q}, Over P Q → ((obj P).E ⟶ (obj Q).E)
  formula : ∀ {P Q} (u : Over P Q) r,
    ∃ m : BasedMap (level P A r) (level Q A r),
      HEq ((map u).hom.level (2*r)) m ∧
      HEq ((map u).hom.level (2*r+1)) (suspMap m) ∧
      ∀ x y h, ∃ h', m (mk P A r x y h) = mk Q A r (u.g x) y h'
  identity : ∀ P, map (Over.id P) = 𝟙 _
  compose : ∀ {P Q R} (u : Over P Q) (v : Over Q R), map (u.thenMap v) = map u ≫ map v

namespace Realization
variable (M : Realization B)
def T (P : Base B) := L.obj (M.obj P).E
def arrow (u : Over P Q) : M.T P ⟶ M.T Q := L.map (M.map u)
def relative (u : Over P Q) := L.obj (convenientMappingCofiber (M.map u))

def Invariance : Prop :=
  ∀ {P Q} (u : Over P Q), HPi.Spec.weakEquivalence u.g → IsIso (M.arrow u)

def Transport : Prop :=
  ∀ {P Q : Base B} (g : C(P.X,Q.X)), HPi.Spec.weakEquivalence g →
    P.f.Homotopic (Q.f.comp g) → Nonempty (M.T P ≅ M.T Q)

def Unions : Prop :=
  ∀ [Preadditive H] (D : TelescopeSpec.J.{0} ⥤ ConvenientSpectrum.{0})
    (c : Cocone D) (P : TelescopeSpec.J.{0} → Base B) (Q : Base B)
    (j : ∀ i, Over (P i) Q) (s : ∀ i, Over (P i) (P (TelescopeSpec.next i)))
    (e : ∀ i, D.obj i ≅ (M.obj (P i)).E) (z : c.pt ≅ (M.obj Q).E),
    (∀ i, D.map (TelescopeSpec.step i) ≫ (e _).hom = (e i).hom ≫ M.map (s i)) →
    (∀ i, c.ι.app i ≫ z.hom = (e i).hom ≫ M.map (j i)) →
    (∀ i x, (j _).g ((s i).g x) = (j i).g x) →
    (∀ i, IsClosedEmbedding (j i).g) →
    (∀ x, ∃ i, x ∈ Set.range (j i).g) →
    (∀ U : Set Q.X, (∀ i, IsClosed ((j i).g ⁻¹' U)) → IsClosed U) →
    TelescopeSpec.Tel (D ⋙ L) (L.mapCocone c)
end Realization

abbrev diskBase (d : ℕ) (Q : Base B) (f : C(Disk d × Q.X,B.Space)) : Base B :=
  ⟨Disk d × Q.X,f⟩

abbrev boundary (d : ℕ) (Q : Base B) (f : C(Disk d × Q.X,B.Space)) : Base B :=
  ⟨{z : Disk d × Q.X // rim z.1},f.comp ⟨Subtype.val,continuous_subtype_val⟩⟩

def edge (d : ℕ) (Q : Base B) (f : C(Disk d × Q.X,B.Space)) :
    Over (boundary d Q f) (diskBase d Q f) :=
  ⟨⟨Subtype.val,continuous_subtype_val⟩,fun _ => rfl⟩

def Realization.Excision (M : Realization B) : Prop :=
  ∀ {P R : Base B} (u : Over P R), IsClosedEmbedding u.g →
    ∀ (d : ℕ) (Q : Base B) (a : C(Disk d × Q.X,R.X)),
    IsQuotientMap a → (∀ z, a z ∈ Set.range u.g ↔ rim z.1) →
    (∀ z w, ¬rim z.1 → a z = a w → z = w) →
    Nonempty (M.relative u ≅ M.relative (edge d Q (R.f.comp a)))

open JointGeometry.StableModels.SuspensionGeometry.Specs

def Realization.DiskFormula (M : Realization B) : Prop :=
  ∀ (d : ℕ) (Q : Base B) (f : C(Disk d × Q.X,B.Space)),
    f.Homotopic (Q.f.comp .snd) →
    Nonempty (M.relative (edge d Q f) ≅
      L.obj (suspensionFunctor.obj^[d] (M.obj Q).E))

/-- The target uses the interleaved spectrum and the product of the same
universal tower as the pullback construction. -/
def Realization.MU (M : Realization B) [T2Space B.Space] : Prop :=
  ∃ (R : ThomRingSpec.Ring M.A)
    (d : ∀ r, BasedMap (suspension (suspension (M.A.level r))) (M.A.level (r+1)))
    (E : SequentialSpectrum.{0}),
    M.A.finiteReduction ∧ M.A.blocks ∧ ThomRingSpec.comparison R ∧
    ThomRingSpec.swapHomotopy R ∧ interleaves M.A.level d E ∧
    (∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
      d r (suspMk _ t (suspMk _ u x)) = ThomRingSpec.shift R r ⟨chart t, chart u⟩ x) ∧
    Nonempty (M.T (universal B) ≅ L.obj E)

scoped instance loopsHaus (k : ℕ) : T2Space (Loops k) := T2Space.of_injective_continuous
  (f := fun γ : Loops k => fun t => γ t) (fun _ _ e => Path.ext e)
  (continuous_pi fun t => continuous_id.eval continuous_const)

abbrev loops (F : BottSystem B) (k : ℕ) : Base B := ⟨Loops k,F.map k⟩
abbrev box (F : BottSystem B) (P Q : Base B) : Base B :=
  ⟨P.X × Q.X,⟨fun x => F.sum (P.f x.1,Q.f x.2),
    F.sum.continuous.comp ((P.f.continuous.comp continuous_fst).prodMk
      (Q.f.continuous.comp continuous_snd))⟩⟩

def boxMap (F : BottSystem B) {S : Base B} (u : Over P Q) (v : Over R S) :
    Over (box F P R) (box F Q S) :=
  ⟨⟨fun z => (u.g z.1,v.g z.2), (u.g.continuous.comp continuous_fst).prodMk
    (v.g.continuous.comp continuous_snd)⟩,fun z => congrArg F.sum (Prod.ext (u.over _) (v.over _))⟩

abbrev cyl (F : BottSystem B) (k : ℕ) : Base B := ⟨I × Loops k × Loops k,F.H k⟩
def start (F : BottSystem B) (k : ℕ) :
    Over (box F (loops F k) (loops F k)) (cyl F k) :=
  ⟨⟨fun z => (0,z),continuous_const.prodMk continuous_id⟩,fun z => (F.product k z.1 z.2).1⟩
def finish (F : BottSystem B) (k : ℕ) : Over
    (⟨Loops k × Loops k,(F.map k).comp (F.mul k)⟩ : Base B) (cyl F k) :=
  ⟨⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩,fun z => (F.product k z.1 z.2).2⟩
def multiply (F : BottSystem B) (k : ℕ) : Over
    (⟨Loops k × Loops k,(F.map k).comp (F.mul k)⟩ : Base B) (loops F k) :=
  ⟨F.mul k,fun _ => rfl⟩
def origin (F : BottSystem B) (k : ℕ) : Over (point B) (loops F k) :=
  ⟨.const _ (Path.refl (base k)),fun _ => F.unit k⟩

open OrthogonalComparison ConvolutionSpec OrthogonalSpec MonoidalCategory HomotopicalAlgebra
abbrev SH := orthWeak.{0}.Localization

structure Products (F : BottSystem B) (M : Realization B) (e : H ≌ SH)
    [MonoidalCategory SH] where
  unit : 𝟙_ SH ≅ e.functor.obj (M.T (point B))
  external : ∀ P Q, e.functor.obj (M.T P) ⊗ e.functor.obj (M.T Q) ≅
    e.functor.obj (M.T (box F P Q))
  natural : ∀ {P Q R S} (u : Over P Q) (v : Over R S),
    (e.functor.map (M.arrow u) ⊗ₘ e.functor.map (M.arrow v)) ≫ (external Q S).hom =
    (external P R).hom ≫ e.functor.map (M.arrow (boxMap F u v))
  transport : ∀ k, IsIso (M.arrow (finish F k))
  mul : ∀ k, let X := e.functor.obj (M.T (loops F k))
             X ⊗ X ⟶ X
  formula : ∀ k, letI := transport k
    mul k = (external _ _).hom ≫ e.functor.map
      (M.arrow (start F k) ≫ inv (M.arrow (finish F k)) ≫ M.arrow (multiply F k))
  left : ∀ k, ((unit.hom ≫ e.functor.map (M.arrow (origin F k))) ▷ _) ≫ mul k =
    (λ_ _).hom
  right : ∀ k, (_ ◁ (unit.hom ≫ e.functor.map (M.arrow (origin F k)))) ≫ mul k =
    (ρ_ _).hom
  assoc : ∀ k, (mul k ▷ _) ≫ mul k = (α_ _ _ _).hom ≫ (_ ◁ mul k) ≫ mul k
  stable : ∀ k (u : Over (loops F k) (loops F (k+1))), (∀ a, Pad (k := k) a (u.g a)) →
    let t := e.functor.map (M.arrow u)
    mul k ≫ t = (t ⊗ₘ t) ≫ mul (k+1) ∧
    unit.hom ≫ e.functor.map (M.arrow (origin F k)) ≫ t =
      unit.hom ≫ e.functor.map (M.arrow (origin F (k+1)))

def Multiplicative (F : BottSystem B) (M : Realization B) : Prop :=
  ∃ (e : H ≌ SH) (_ : ModelCategory Sp.{0}) (_ : MonoidalCategory Sp.{0}) (_ : SymmetricCategory Sp.{0})
    (_ : (cofibrantObjects Sp.{0}).IsMonoidal)
    (_ : MonoidalCategory SH) (_ : SymmetricCategory SH)
    (_ : (CofibrantObject.ι ⋙ orthQ.{0}).Braided)
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B)),
    weakEquivalences Sp.{0} = orthWeak ∧ cofibrations Sp.{0} = LevelSpec.cof LevelSpec.orth ∧
    (∀ {A B C D : Sp.{0}} (i : A ⟶ B) (j : C ⟶ D),
      PushoutProductSpec.induced (d A C) (d B D) i j (i ⊗ₘ j)) ∧
    Nonempty (orthQ ⋙ e.inverse ≅ restriction ⋙ L) ∧ Nonempty (Products F M e)

structure ThomModel (F : BottSystem B) extends Realization B where
  invariant : toRealization.Invariance
  transport : toRealization.Transport
  unions : toRealization.Unions
  excision : toRealization.Excision
  disk : toRealization.DiskFormula
  sphere : ∃ S : ConvenientSpectrum.{0}, S.obj = sphereSpectrum ∧
    Nonempty (toRealization.T (point B) ≅ L.obj S)
  universalMU : ∀ [T2Space B.Space], toRealization.MU
  products : Multiplicative F toRealization

def realization : Prop := ∀ B : BU, Nonempty (Realization B)
def construction : Prop := ∀ (B : BU) (F : BottSystem B), Nonempty (ThomModel F)
def modelValue := @ThomModel
def modelType := BundleSpec.signature (@ThomModel)
end IndexGeometry.TOP05.ThomFunctorSpec
