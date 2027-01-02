import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSpace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Refine
import Mathlib.Topology.Homotopy.Equiv

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular
open IndexGeometry.TOP05 CategoryTheory HomologicalComplex
open scoped unitInterval
namespace IndexGeometry.TOP08.ThomFamily
universe u
variable {A B X Y : TopCat.{u}}

def plusMap (f : C(A,B)) : BasedMap (Spaces.plus A) (Spaces.plus B) :=
  ⟨⟨Sum.map f id, f.continuous.sumMap continuous_id⟩, rfl⟩

def space (p : C(A,X)) := mappingCone (plusMap p)

structure Square (p : C(A,X)) (q : C(B,Y)) where
  total : C(A,B)
  base : C(X,Y)
  comm : ∀ a, q (total a) = base (p a)

variable {p : C(A,X)} {q : C(B,Y)}

def Square.map (s : Square p q) : BasedMap (space p) (space q) := by
  let b := (coneInclusion (plusMap q)).comp (plusMap s.base)
  let v : C(I × Spaces.plus A,space q) :=
    ⟨fun z => coneCylinder (plusMap q) (z.1,plusMap s.total z.2),
     (coneCylinder _).continuous.comp (continuous_fst.prodMk
       ((plusMap s.total).hom.continuous.comp continuous_snd))⟩
  refine ⟨⟨Quot.lift (Sum.elim b.hom v) ?_, continuous_quot_lift _
    (continuous_sumElim.mpr ⟨b.hom.continuous,v.continuous⟩)⟩,rfl⟩
  intro _ _ h
  cases h with
  | bottom a =>
    refine (coneCylinder_zero (plusMap q) (plusMap s.total a)).trans ?_
    apply congrArg (coneInclusion (plusMap q))
    cases a with
    | inl a => exact congrArg Sum.inl (s.comm a)
    | inr => rfl
  | top a => exact coneCylinder_one (plusMap q) _
  | base t => exact coneCylinder_point (plusMap q) t

def identity (p : C(A,X)) : Square p p :=
  ⟨.id _, .id _, fun _ => rfl⟩

def Square.comp {C Z : TopCat.{u}} {r : ContinuousMap C Z}
    (t : Square q r) (s : Square p q) : Square p r :=
  ⟨t.total.comp s.total,t.base.comp s.base, fun a =>
    (t.comm _).trans (congrArg t.base (s.comm a))⟩

def Equivalence {U V : BasedSpace.{u}} (f : BasedMap U V) : Prop :=
  ∃ g : BasedMap V U, (g.hom.comp f.hom).HomotopicRel (.id _) {U.point} ∧
    (f.hom.comp g.hom).HomotopicRel (.id _) {V.point}

def Fibration (p : C(A,X)) : Prop :=
  ∀ (Z : TopCat.{u}) (h : C(I × Z,X)) (f : C(Z,A)), (∀ z, p (f z) = h (0,z)) →
    ∃ H : C(I × Z,A), (∀ z, H (0,z) = f z) ∧ ∀ t z, p (H (t,z)) = h (t,z)

abbrev pullTotal (p : C(A,X)) (f : C(Y,X)) :=
  TopCat.of {z : Y × A // f z.1 = p z.2}

def pull (p : C(A,X)) (f : C(Y,X)) : C(pullTotal p f,Y) :=
  ⟨fun z => z.val.1,continuous_subtype_val.fst⟩

def comparison (p : C(A,X)) (f : C(Y,X)) : Square (pull p f) p :=
  ⟨⟨fun z => z.val.2,continuous_subtype_val.snd⟩,f,fun z => z.property.symm⟩

abbrev pt := TopCat.of (PUnit : Type u)
abbrev fibre (p : C(A,X)) (x : X) := TopCat.of {a : A // p a = x}
def atPoint (p : C(A,X)) (x : X) : C(fibre p x,pt.{u}) := .const _ PUnit.unit
def includePoint (p : C(A,X)) (x : X) : Square (atPoint p x) p :=
  ⟨⟨Subtype.val,continuous_subtype_val⟩,.const _ x,fun a => a.property⟩

abbrev H (X : TopCat.{u}) (i : ℤ) := (OrdinarySpec.sing.obj X).homology i
abbrev R (T : BasedSpace.{u}) (i : ℤ) := (OrdinarySpec.red T).homology i
abbrev push {T U : BasedSpace.{u}} (g : BasedMap T U) (i : ℤ) :=
  homologyMap (OrdinarySpec.push g) i
abbrev forward (f : C(X,Y)) (i : ℤ) :=
  homologyMap (OrdinarySpec.sing.map (TopCat.ofHom f)) i

def Spherical (p : C(A,X)) (k : ℕ) : Prop :=
  Fibration p ∧ ∀ x, Nonempty (ContinuousMap.HomotopyEquiv (fibre p x) ↥(Sphere k))

def OnFibre (s : Square p q) (x : X) : Square (atPoint p x) (atPoint q (s.base x)) :=
  ⟨⟨fun a => ⟨s.total a.val,(s.comm _).trans (congrArg s.base a.property)⟩,
    (s.total.continuous.comp continuous_subtype_val).subtype_mk _⟩,.id _,fun _ => rfl⟩

/-- Trivialization of fibre homology, invariant under every path lift starting at
the inclusion of the initial fibre. The coefficient line is H₀ of a point. -/
structure Orientation (p : C(A,X)) (k : ℕ) where
  localIso : ∀ x, R (space (atPoint p x)) k ≅ H pt.{u} 0
  invariant : ∀ (x y : X) (γ : Path x y) (v : Square (atPoint p x) (atPoint p y))
    (L : C(I × fibre p x,A)), (∀ a, L (0,a) = a.val) →
    (∀ t a, p (L (t,a)) = γ t) → (∀ a, L (1,a) = (v.total a).val) →
    push v.map k ≫ (localIso y).hom = (localIso x).hom

def FiniteCW (X : TopCat.{u}) : Prop :=
  ∃ _ : CWStructure X, Finite (Σ n, Cell X n)

structure Oriented (k : ℕ) where
  E : TopCat.{u}
  base : TopCat.{u}
  proj : C(E,base)
  finite : FiniteCW base
  spherical : Spherical proj k
  orientation : Orientation proj k

def projection (V : PlaneBundle ℝ X) (g : V.Metric) :
    C(TopCat.of (Thom.Sphere V g),X) := by
  have h : Continuous V.proj := continuous_sigma_iff.mpr fun n =>
    continuous_subtype_val.comp (FiberBundle.continuous_proj (V.part n).F (V.part n).E)
  exact ⟨fun a => V.proj a.val.val,h.comp (continuous_subtype_val.comp continuous_subtype_val)⟩

end IndexGeometry.TOP08.ThomFamily

namespace IndexGeometry.TOP08.ThomFamilySpec
open ThomFamily
universe u

def functorial : Prop :=
  (∀ {A X : TopCat.{u}} (p : C(A,X)), (identity p).map = BasedMap.id _) ∧
  ∀ {A B D X Y Z : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)} {r : C(D,Z)}
    (s : Square p q) (t : Square q r), (t.comp s).map = t.map.comp s.map

def homotopy : Prop :=
  ∀ {A B X Y : TopCat.{u}} {p : C(A,X)} {q : C(B,Y)} (s t : Square p q)
    (L : s.total.Homotopy t.total) (K : s.base.Homotopy t.base),
    (∀ i a, q (L (i,a)) = K (i,p a)) →
    s.map.hom.HomotopicRel t.map.hom {(space p).point}

def transport : Prop :=
  ∀ {A X Y : TopCat.{u}} (p : C(A,X)), Fibration p →
    ∀ {f g : C(Y,X)} (K : f.Homotopy g),
    ∃ (s : Square (pull p f) (pull p g)) (L : C(I × pullTotal p f,A)),
      s.base = .id _ ∧ (∀ z, L (0,z) = z.val.2) ∧
      (∀ i z, p (L (i,z)) = K (i,z.val.1)) ∧
      (∀ z, L (1,z) = (s.total z).val.2) ∧
      ((comparison p g).map.hom.comp s.map.hom).HomotopicRel
        (comparison p f).map.hom {(space (pull p f)).point}

def baseChange : Prop :=
  ∀ {A X Y : TopCat.{u}} (p : C(A,X)), Fibration p →
    ∀ e : ContinuousMap.HomotopyEquiv Y X,
    ThomFamily.Equivalence (comparison p e.toFun).map

def suspensionLaw : Prop :=
  ∀ {A X : TopCat.{u}} (p : C(A,X)),
    ∃ e : suspension (space p) ≃ₜ mappingCone (suspMap (plusMap p)),
      e (suspension (space p)).point = (mappingCone (suspMap (plusMap p))).point ∧
      (∀ t x, e (suspMk _ t (coneInclusion (plusMap p) x)) =
        coneInclusion (suspMap (plusMap p)) (suspMk _ t x)) ∧
      ∀ t i a, e (suspMk _ t (coneCylinder (plusMap p) (i,a))) =
        coneCylinder (suspMap (plusMap p)) (i,suspMk _ t a)

def vector : Prop :=
  ∀ (X : TopCat.{u}), FiniteCW X → ∀ (V : PlaneBundle ℝ X) (g : V.Metric),
    let p := projection V g
    ∃ e : space p ≃ₜ Thom.space V g,
      e (space p).point = (Thom.space V g).point ∧
      (∀ x : X, ∃ d : Thom.Disk V g, d.val = V.point x 0 ∧
        e (coneInclusion (plusMap p) (.inl x)) = Thom.mk V g d) ∧
      ∀ (t : I) (a : Thom.Sphere V g), ∃ d : Thom.Disk V g,
        d.val = V.point (p a) ((t : ℝ) • V.vector a.val.val) ∧
        e (coneCylinder (plusMap p) (t,.inl a)) = Thom.mk V g d

def thom : Prop :=
  ∀ k : ℕ, ∃ T : ∀ (P : Oriented.{u} k) (i : ℤ),
      R (space P.proj) (i + k) ≅ H P.base i,
    (∀ (P : Oriented.{u} k) (x : P.base),
      push (includePoint P.proj x).map (0 + (k : ℤ)) ≫ (T P 0).hom =
        (eqToHom (congrArg (R (space (atPoint P.proj x))) (zero_add (k : ℤ)))) ≫
        (P.orientation.localIso x).hom ≫ forward (includePoint P.proj x).base 0) ∧
    ∀ (P Q : Oriented.{u} k) (s : Square P.proj Q.proj),
      (∀ x, push (OnFibre s x).map k ≫ (Q.orientation.localIso (s.base x)).hom =
        (P.orientation.localIso x).hom) →
      ∀ i : ℤ, push s.map (i + k) ≫ (T Q i).hom = (T P i).hom ≫ forward s.base i

def replacement : Prop :=
  ∀ X : TopCat.{u}, FiniteCW X →
    ∃ (n : ℕ) (K : Refinement.Mesh (EuclideanSpace ℝ (Fin n))),
      Nonempty (ContinuousMap.HomotopyEquiv X ↥(Refinement.space K))

end IndexGeometry.TOP08.ThomFamilySpec

namespace IndexGeometry.TOP08.ThomFamily
universe u
variable {A X : TopCat.{u}}

/-- A space over X with a distinguished point in each fibre. -/
structure Sectioned (X : TopCat.{u}) where
  total : TopCat.{u}
  proj : C(total,X)
  sec : C(X,total)
  law : ∀ x, proj (sec x) = x

namespace Sectioned
variable (D : Sectioned X)

inductive SectionRel : D.total ⊕ (PUnit : Type u) → D.total ⊕ (PUnit : Type u) → Prop
  | sectionPt (x : X) : SectionRel (.inl (D.sec x)) (.inr .unit)

def reduced : BasedSpace := based (Quot D.SectionRel) (Quot.mk _ (.inr .unit))
def collapse : C(D.total,D.reduced) :=
  ⟨fun z => Quot.mk D.SectionRel (.inl z),continuous_quot_mk.comp continuous_inl⟩

/-- The two ends and the section cylinder collapse separately at each x. -/
inductive SuspRel : X ⊕ (I × D.total) → X ⊕ (I × D.total) → Prop
  | left (z : D.total) : SuspRel (.inr (0,z)) (.inl (D.proj z))
  | right (z : D.total) : SuspRel (.inr (1,z)) (.inl (D.proj z))
  | axis (t : I) (x : X) : SuspRel (.inr (t,D.sec x)) (.inl x)

def suspend : Sectioned X where
  total := TopCat.of (Quot D.SuspRel)
  proj := ⟨Quot.lift (Sum.elim id (fun z => D.proj z.2)) (by
    intro _ _ h
    cases h with
    | left | right => rfl
    | axis t x => exact D.law x), continuous_quot_lift _
      (continuous_sumElim.mpr ⟨continuous_id,D.proj.continuous.comp continuous_snd⟩)⟩
  sec := ⟨fun x => Quot.mk D.SuspRel (.inl x),continuous_quot_mk.comp continuous_inl⟩
  law _ := rfl

def latitude : C(I × D.total,D.suspend.total) :=
  ⟨fun z => Quot.mk D.SuspRel (.inr z),continuous_quot_mk.comp continuous_inr⟩

end Sectioned

variable (p : C(A,X))
inductive FibreConeRel : (X ⊕ X) ⊕ (I × A) → (X ⊕ X) ⊕ (I × A) → Prop
  | bottom (a : A) : FibreConeRel (.inr (0,a)) (.inl (.inl (p a)))
  | top (a : A) : FibreConeRel (.inr (1,a)) (.inl (.inr (p a)))

def fibreCone : Sectioned X where
  total := TopCat.of (Quot (FibreConeRel p))
  proj := ⟨Quot.lift (Sum.elim (Sum.elim id id) (fun z => p z.2)) (by
    intro _ _ h; cases h <;> rfl),continuous_quot_lift _
      (continuous_sumElim.mpr ⟨continuous_sumElim.mpr ⟨continuous_id,continuous_id⟩,
        p.continuous.comp continuous_snd⟩)⟩
  sec := ⟨fun x => Quot.mk (FibreConeRel p) (.inl (.inr x)),
    continuous_quot_mk.comp (continuous_inl.comp continuous_inr)⟩
  law _ := rfl

def centre : C(X,(fibreCone p).total) :=
  ⟨fun x => Quot.mk (FibreConeRel p) (.inl (.inl x)),
    continuous_quot_mk.comp (continuous_inl.comp continuous_inl)⟩

def radius : C(I × A,(fibreCone p).total) :=
  ⟨fun z => Quot.mk (FibreConeRel p) (.inr z),continuous_quot_mk.comp continuous_inr⟩

end IndexGeometry.TOP08.ThomFamily

namespace IndexGeometry.TOP08.ThomFamilySpec
open ThomFamily
universe u

def quotientCone : Prop :=
  ∀ {A X : TopCat.{u}} (p : C(A,X)),
    ∃ e : (fibreCone p).reduced ≃ₜ space p,
      e (fibreCone p).reduced.point = (space p).point ∧
      (∀ x : X, e ((fibreCone p).collapse (centre p x)) = coneInclusion (plusMap p) (.inl x)) ∧
      ∀ (t : I) (a : A), e ((fibreCone p).collapse (radius p (t,a))) =
        coneCylinder (plusMap p) (t,.inl a)

def quotientSuspension : Prop :=
  ∀ {X : TopCat.{u}} (D : Sectioned X),
    ∃ e : D.suspend.reduced ≃ₜ suspension D.reduced,
      e D.suspend.reduced.point = (suspension D.reduced).point ∧
      ∀ (t : I) (z : D.total),
        e (D.suspend.collapse (D.latitude (t,z))) = suspMk D.reduced t (D.collapse z)

end IndexGeometry.TOP08.ThomFamilySpec
