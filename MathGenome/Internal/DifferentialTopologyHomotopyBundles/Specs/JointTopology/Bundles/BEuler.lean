import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BThomClass

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000
open CategoryTheory P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (vertex)
namespace JointTopology.EulerSpec
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems
universe u w
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
abbrev base (X : Type w) [TopologicalSpace X] : Pair.{w} := ⟨TopCat.of X, ∅⟩

def sectionMap : base X ⟶ absolutePair (punctured V) where
  map := TopCat.ofHom ⟨Bundle.zeroSection V.F V.E,
    Bundle.Trivialization.continuous_zeroSection ℝ⟩
  mapsTo := fun _ h => h.elim

def collapse : ModuleCat.extendScalars.{0} (Int.castRingHom ℤ) ≅ 𝟭 (ModuleCat.{0} ℤ) :=
  eqToIso (congrArg (fun f : ℤ →+* ℤ => ModuleCat.extendScalars.{0} f)
    (Subsingleton.elim _ (RingHom.id ℤ))) ≪≫ ModuleCat.extendScalarsId ℤ

def sectionCoeff : pullback (sectionMap V).map (coeff V O) ⟶ O.system where
  app x := collapse.hom.app (O.system.obj x)
  naturality := by
    rintro x y ⟨p⟩
    exact collapse.hom.naturality (O.system.map (FundamentalGroupoid.fromPath (.mk p)))

attribute [-instance] AddCommGroup.toIntModule
abbrev integralGroup := localH ℤ (base X) O.system V.rank

def restriction (c : integralGroup V O) : Prop :=
  ∀ (e : Lift V), (∀ x, LiftCompatible V x (e x)) →
  ∀ U, normalized V O e U →
  ∀ a : cycles ℤ (absolutePair (punctured V)) (coeff V O) V.rank,
    Submodule.Quotient.mk a = forgetLocal ℤ (punctured V) (coeff V O) V.rank U →
    ∃ b : cycles ℤ (base X) O.system V.rank,
      Submodule.Quotient.mk b = c ∧
      ∀ s, b.val.val s = collapse.hom.app (O.system.obj ⟨vertex s 0⟩)
        (a.val.val (Top03Specs.LocalSingular.postcompose (sectionMap V).map s))

def integralEuler (_hr : 0 < V.rank) : integralGroup V O :=
  Classical.epsilon (restriction V O)

variable (R : Type u) [CommRing R]

def scalarMap (M : ModuleCat.{0} ℤ) :
    M →+ (ModuleCat.extendScalars (Int.castRingHom R)).obj M :=
  (TensorProduct.mk ℤ ((ModuleCat.restrictScalars (Int.castRingHom R)).obj
    (ModuleCat.of R R)) M (1 : R)).toAddMonoidHom

variable {L : System.{0,0,w} ℤ X} {K : System.{u,u,w} R X} {n : ℕ}

def represents (f : ∀ x, L.obj x →+ K.obj x)
    (c : localH ℤ (base X) L n) (d : localH R (base X) K n) : Prop :=
  ∀ a : cycles ℤ (base X) L n, Submodule.Quotient.mk a = c →
    ∃ b : cycles R (base X) K n, Submodule.Quotient.mk b = d ∧
      ∀ s, b.val.val s = f ⟨vertex s 0⟩ (a.val.val s)

def euler (hr : 0 < V.rank) : localH R (base X) (line V O R) V.rank :=
  Classical.epsilon (represents R (K := line V O R)
    (fun x => scalarMap R (O.system.obj x)) (integralEuler V O hr))

abbrev ordinary (R : Type u) [CommRing R] (X : Type w) [TopologicalSpace X] (n : ℕ) :=
  localH R (base X) (constLine R X) n

def convert (t : constLine ℤ X ≅ L) (x : FundamentalGroupoid X) :
    L.obj x →+ (constLine R X).obj x :=
  (Int.castRingHom R).toAddMonoidHom.comp (t.inv.app x).hom.toAddMonoidHom

def orientedEuler (hr : 0 < V.rank) (t : constLine ℤ X ≅ O.system) : ordinary R X V.rank :=
  Classical.epsilon (represents R (K := constLine R X) (convert R t) (integralEuler V O hr))

/-- In rank zero the canonical orientation line is the constant integral line.
The isomorphism takes 1 to the chosen generator, possibly varying by component. -/
def unitTest (c : ordinary ℤ X 0) : Prop :=
  ∃ a : cycles ℤ (base X) (constLine ℤ X) 0,
    Submodule.Quotient.mk a = c ∧ ∀ s, a.val.val s = (1 : ℤ)

def zeroEuler (_hr : V.rank = 0) : ordinary ℤ X 0 :=
  Classical.epsilon (unitTest (X := X))

def signedEuler (hr : V.rank = 0) (t : constLine ℤ X ≅ constLine ℤ X) : ordinary R X 0 :=
  Classical.epsilon (represents R (K := constLine R X) (convert R t) (zeroEuler V hr))

def restrictionType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    (hr : 0 < V.rank), restriction V O (integralEuler V O hr) ∧ ∃! c, restriction V O c

def imagesType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    (R : Type u) [CommRing R] (hr : 0 < V.rank),
    represents R (K := line V O R) (fun x => scalarMap R (O.system.obj x))
      (integralEuler V O hr) (euler V O R hr) ∧
    ∀ t : constLine ℤ X ≅ O.system, represents R (K := constLine R X)
      (convert R t) (integralEuler V O hr) (orientedEuler V O R hr t)

def zeroType : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (hr : V.rank = 0)
    (R : Type u) [CommRing R], unitTest (zeroEuler V hr) ∧
    ∀ t : constLine ℤ X ≅ constLine ℤ X,
      represents R (K := constLine R X) (convert R t) (zeroEuler V hr) (signedEuler V R hr t) ∧
      ∃ b : cycles R (base X) (constLine R X) 0,
        Submodule.Quotient.mk b = signedEuler V R hr t ∧
        ∀ s, b.val.val s = (Int.castRingHom R) (t.hom.app ⟨vertex s 0⟩ (1 : ℤ))

set_option linter.checkUnivs false
private abbrev typeOf {α : Sort _} (_ : α) := α
abbrev integralEulerType := typeOf (@integralEuler.{w})
abbrev eulerType := typeOf (@euler.{u,w})
abbrev orientedEulerType := typeOf (@orientedEuler.{u,w})
abbrev zeroEulerType := typeOf (@zeroEuler.{w})
abbrev signedEulerType := typeOf (@signedEuler.{u,w})
abbrev eulerValue : eulerType.{u,w} := @euler.{u,w}
abbrev orientedEulerValue : orientedEulerType.{u,w} := @orientedEuler.{u,w}
abbrev signedEulerValue : signedEulerType.{u,w} := @signedEuler.{u,w}
end JointTopology.EulerSpec
