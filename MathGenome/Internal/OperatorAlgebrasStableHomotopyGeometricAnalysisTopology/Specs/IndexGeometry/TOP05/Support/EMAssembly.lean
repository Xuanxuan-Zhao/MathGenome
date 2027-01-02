import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Linearize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_9

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs HomotopicalAlgebra
open HomologicalComplex P202Specs.ChainLES
open scoped MonoidalCategory
namespace IndexGeometry.TOP05.EMAssemblySpec
open OrthogonalSpec OrthogonalComparison ConvolutionSpec TheoriesSpec LinearizeSpec
open Cohomology ExactSpec Sequential SpaceBridge
open OrdinarySpec (cov red coneSeq)
universe u

variable (A : Type u) [AddCommGroup A]

/-- The target spectrum at X has levels A[Sⁿ ∧ X]. -/
def target (X : Spaces.Objects.{u}) : Diagram.{u} where
  level n := linear A ((free 0 X).level n)
  act j := push A _ _ ((free 0 X).act j)

def assemble (X : Spaces.Objects.{u}) (n : ℕ) (v : (HB A).level n) (x : X.val) :
    (target A X).level n :=
  push A (S n).point ((free 0 X).level n).point (fun z => smashPoint _ _ z x) v

structure Construction where
  coeff : IsSpectrum (HB A)
  valid : ∀ X : Spaces.Objects.{u}, IsSpectrum (target A X)
  freeValid : ∀ X : Spaces.Objects.{u}, IsSpectrum (free 0 X)
  assembly : ∀ (Q : Sp.{u}) (q : Map Q ⟨HB A,coeff⟩) (X : Spaces.Objects.{u})
    (D : Sp.{u}), Day Q ⟨free 0 X,freeValid X⟩ D → Map D ⟨target A X,valid X⟩
  formula : ∀ Q q X D d n y x,
    (assembly Q q X D d).level n (d.p n 0 y (EnrichedSpec.gen 0 X x)) =
      assemble A X n (q.level n y) x
  onFree : ∀ {X Y : Spaces.Objects.{u}}, BasedMap X.val Y.val →
    Map ⟨free 0 X,freeValid X⟩ ⟨free 0 Y,freeValid Y⟩
  onFree_apply : ∀ {X Y : Spaces.Objects.{u}} (f : BasedMap X.val Y.val) n v,
    (onFree (X := X) (Y := Y) f).level n v = freeMap 0 (K := X) (L := Y) f n v
  mapX : ∀ {X Y : Spaces.Objects.{u}}, BasedMap X.val Y.val →
    Map ⟨target A X,valid X⟩ ⟨target A Y,valid Y⟩
  mapX_apply : ∀ {X Y : Spaces.Objects.{u}} (f : BasedMap X.val Y.val) n v,
    (mapX (X := X) (Y := Y) f).level n v =
      push A ((free 0 X).level n).point ((free 0 Y).level n).point
        (freeMap 0 (K := X) (L := Y) f n) v

def pointSet : Prop := ∀ (A : Type u) [AddCommGroup A], Nonempty (Construction A)

abbrev ordinary (j : ℤ) (X : CW.{u}) := ((cov A).obj (red X.val)).homology j

/-- Fix ordinary suspension by the boundary for the cone of the identity. -/
def ordinaryModel (T : Homology.Theory.{u}) (e : ∀ j X, T.H j X ≃+ ordinary A j X) : Prop :=
  (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
    e j Y (T.push j f a) = homologyMap ((cov A).map (OrdinarySpec.push f)) j (e j X a)) ∧
  ∀ (X : CW.{u}) s,
    let C := coneSeq (BasedMap.id X.val)
    ∃ (q : C.X₃ ⟶ red (suspension X.val)) (k : DegreewiseShortExact (C.map (cov A))),
      C.g ≫ q = OrdinarySpec.push (collapse (BasedMap.id X.val)) ∧
      ∀ j : ℤ, IsIso (connecting k (j+1) j (by simp)) ∧
        ∀ z, e (j+1) (Susp X s) (T.shift j X s ((e j X).symm
          (connecting k (j+1) j (by simp) z))) = homologyMap ((cov A).map q) (j+1) z

abbrev groups (D : Sp.{u}) (j : ℤ) := stableGroup (restrict D) j
abbrev inducedPi {D E : Sp.{u}} (f : Map D E) (j : ℤ) :=
  (stableGroupFunctor j).map (restriction.map (show D ⟶ E from f))

/-- Compute the derived smash by the Day product of cofibrant objects.
The comparison must factor through the actual stable map of assembly. -/
def comparison : Prop := ∀ (A : Type u) [AddCommGroup A] (P : Presentation.{u}),
  letI := P.model
  letI := P.strict
  ∃ c : Construction A,
  let B : Sp := ⟨HB A,c.coeff⟩
  let F : CW → Sp := fun X => ⟨free 0 (space X),c.freeValid _⟩
  let W : CW → Sp := fun X => ⟨target A (space X),c.valid _⟩
  ∃ (Q : Sp) (q : Q ⟶ B), IsCofibrant Q ∧ orthWeak q ∧ (∀ X, IsCofibrant (F X)) ∧
  ∃ (T U : Homology.Theory.{u}) (η : Homology.Comparison T U)
    (r : ∀ j X, T.H j X ≃+ reducedHomology P (restrict B) j (space X))
    (e : ∀ j X, U.H j X ≃+ ordinary A j X)
    (d : ∀ j X, T.H j X ≃+ groups (Q ⊗ F X) j)
    (w : ∀ j X, groups (W X) j ≃+ ordinary A j X),
    ordinaryModel A U e ∧
    (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
      r j Y (T.push j f a) = pushMap P (restrict B) j f (r j X a)) ∧
    (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
      d j Y (T.push j f a) = inducedPi (𝟙 Q ⊗ₘ (show F X ⟶ F Y from
        c.onFree (X := space X) (Y := space Y) f)) j (d j X a)) ∧
    (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
      w j Y (inducedPi (c.mapX (X := space X) (Y := space Y) f) j a) =
        homologyMap ((cov A).map (OrdinarySpec.push f)) j (w j X a)) ∧
    ∀ j X, Function.Bijective (η.app j X) ∧
      ∀ a, e j X (η.app j X a) = w j X
        (inducedPi (c.assembly Q q (space X) _ (P.d Q (F X))) j (d j X a))

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- Transport the suspension of Theorem 1.9 along its own comparison
with the groups of the derived smash. -/
def spectralShift (p : Presentation.{u}) (E : SequentialSpectrum.{u})
    (j : ℤ) (X : CW.{u}) (s : IsObject (suspension X.val)) :
    reducedHomology p E j (space X) ≃+
      reducedHomology p E (j+1) (space (Susp X s)) := by
  letI := p.derived
  letI := Exactness.smashAdj p E
  let T := Exactness.homTheory (Exactness.smashF p E) (Exactness.smashSuspension p E)
  let F := p.comparison.functor ⋙ MonoidalCategory.tensorLeft
    (p.comparison.functor.obj (localizeSpectrum.obj E))
  let e : ∀ i Y, T.H i Y ≃+ reducedHomology p E i (space Y) :=
    fun i Y => ((Exactness.comparePi p i).app
      (F.obj (localizeSpectrum.obj (Exactness.free Y)))).addCommGroupIsoToAddEquiv
  exact (e j X).symm.trans ((T.shift j X s).trans (e (j+1) (Susp X s)))

/-- Identify an orthogonal representative with the image of its restriction. -/
def repIso (p : Presentation.{u}) (D : Sp.{u}) :
    orthQ.obj D ≅ p.comparison.functor.obj (localizeSpectrum.obj (restrict D)) :=
  (p.comparison.counitIso.app _).symm ≪≫
    p.comparison.functor.mapIso (p.restricts.some.app D)

/-- From the cofibrant Day product to the derived product, using the
monoidal descent map, the replacement q and the free spectrum identification. -/
def fromDay (p : Presentation.{u}) (B Q D : Sp.{u}) (q : Q ⟶ B)
    (X : CW.{u}) (i : suspensionSpectrumOf (space X) ≅ restrict D)
    (j : ℤ) :
    letI := p.model
    letI := p.strict
    IsCofibrant Q → IsCofibrant D →
      (groups (Q ⊗ D) j ⟶ reducedHomology p (restrict B) j (space X)) := by
  letI := p.model
  letI := p.strict
  letI := p.closedCof
  letI := p.derived
  letI := p.descent
  intro hQ hD
  let K := CofibrantObject.ι ⋙ orthQ.{u}
  let μ := Functor.Monoidal.μIso K (⟨Q,hQ⟩ : CofibrantObject Sp) ⟨D,hD⟩
  let a := orthQ.map q ≫ (repIso p B).hom
  let b := (repIso p D).hom ≫ p.comparison.functor.map (localizeSpectrum.map i.inv)
  exact (Theories.homotopyOnRepresentative j).inv.app (Q ⊗ D) ≫
    (TheoriesSpec.homotopy j).map (μ.inv ≫ (a ⊗ₘ b))

/-- The same witnesses compute assembly through monoidal descent and
intertwine spectral and ordinary suspension. Naturality for the collapse
map then intertwines the boundaries defined by inverse suspension. -/
def comparisonSuspension : Prop := ∀ (A : Type u) [AddCommGroup A] (P : Presentation.{u}),
  letI := P.model
  letI := P.strict
  ∃ c : Construction A,
  let B : Sp := ⟨HB A,c.coeff⟩
  let F : CW → Sp := fun X => ⟨free 0 (space X),c.freeValid _⟩
  let W : CW → Sp := fun X => ⟨target A (space X),c.valid _⟩
  ∃ (Q : Sp) (q : Q ⟶ B), orthWeak q ∧
  ∃ (hQ : IsCofibrant Q) (hF : ∀ X, IsCofibrant (F X))
    (i : ∀ X, suspensionSpectrumOf (space X) ≅ restrict (F X)),
    (∀ X (x : X.val), (i X).hom.hom.level 0 x = EnrichedSpec.gen 0 (space X) x) ∧
  ∃ (T U : Homology.Theory.{u}) (η : Homology.Comparison T U)
    (r : ∀ j X, T.H j X ≃+ reducedHomology P (restrict B) j (space X))
    (e : ∀ j X, U.H j X ≃+ ordinary A j X)
    (d : ∀ j X, T.H j X ≃+ groups (Q ⊗ F X) j)
    (w : ∀ j X, groups (W X) j ≃+ ordinary A j X),
    ordinaryModel A U e ∧
    (∀ j X a, fromDay P B Q (F X) q X (i X) j hQ (hF X) (d j X a) = r j X a) ∧
    (∀ j X s a, r (j+1) (Susp X s) (T.shift j X s a) =
      spectralShift P (restrict B) j X s (r j X a)) ∧
    (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
      r j Y (T.push j f a) = pushMap P (restrict B) j f (r j X a)) ∧
    (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
      d j Y (T.push j f a) = inducedPi (𝟙 Q ⊗ₘ (show F X ⟶ F Y from
        c.onFree (X := space X) (Y := space Y) f)) j (d j X a)) ∧
    (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
      w j Y (inducedPi (c.mapX (X := space X) (Y := space Y) f) j a) =
        homologyMap ((cov A).map (OrdinarySpec.push f)) j (w j X a)) ∧
    ∀ j X, Function.Bijective (η.app j X) ∧
      ∀ a, e j X (η.app j X a) = w j X
        (inducedPi (c.assembly Q q (space X) _ (P.d Q (F X))) j (d j X a))

end IndexGeometry.TOP05.EMAssemblySpec
