import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpaceCofibers_ConeGeometry

/-! Based Eilenberg–Mac Lane spaces for mod-two singular cohomology. -/

noncomputable section

open CategoryTheory Opposite
open scoped Topology unitInterval
open JointGeometry.Spectra.Specs
open JointGeometry.Homology.Specs
open JointGeometry.SpaceCofibers.Specs

universe u

namespace JointGeometry.EMSpaces.Specs

abbrev F₂ := ZMod 2

def discreteCoefficients : BasedSpace.{u} :=
  @based (ULift.{u} F₂) ⊥ (ULift.up 0)

def loops (Y : BasedSpace.{u}) : BasedSpace.{u} :=
  based (Path Y.point Y.point) (Path.refl Y.point)

/-- The actual compact-open loop adjoint of a map from the reduced suspension. -/
def loopAdjoint {X Y : BasedSpace.{u}} (f : BasedMap (suspension X) Y) :
    BasedMap X (loops Y) := by
  let g (x : X) : Path Y.point Y.point :=
    { toFun := fun t => f (suspMk X t x)
      continuous_toFun := f.hom.continuous.comp
        ((continuous_suspMk X).comp (continuous_id.prodMk continuous_const))
      source' := by rw [suspMk_eq_point (Or.inl rfl), f.point_eq]
      target' := by rw [suspMk_eq_point (Or.inr (Or.inl rfl)), f.point_eq] }
  refine ⟨⟨g, Path.continuous_uncurry_iff.mp ?_⟩, ?_⟩
  · exact f.hom.continuous.comp ((continuous_suspMk X).comp continuous_swap)
  · apply Path.ext
    funext t
    change f (suspMk X t X.point) = Y.point
    rw [suspMk_eq_point (Or.inr (Or.inr rfl)), f.point_eq]

/-- Pullback of a class is constant on based homotopy classes and identifies
those classes bijectively with reduced singular cohomology. -/
def Represents (n : ℕ) (K : BasedCW.{u}) (ι : reducedHC F₂ K.space n) : Prop :=
  ∀ X : BasedCW.{u},
    ∃ e : basedHomotopyClasses X.toBasedSpace K.toBasedSpace ≃ reducedHC F₂ X.space n,
      ∀ f : BasedMap X.toBasedSpace K.toBasedSpace,
        e (Quotient.mk _ f) = pullback F₂ n f ι

/-- All positive homotopy groups and the component statement in degree zero. -/
def HasHomotopyGroups (n : ℕ) (K : BasedCW.{u}) : Prop :=
  (∀ m : ℕ, m + 1 ≠ n → Subsingleton (π_ (m + 1) K.toBasedSpace K.point)) ∧
  (∀ m : ℕ, m + 1 = n →
    Nonempty (π_ (m + 1) K.toBasedSpace K.point ≃* Multiplicative F₂)) ∧
  (0 < n → PathConnectedSpace K.toBasedSpace) ∧
  (n = 0 → ∃ e : K.toBasedSpace ≃ₜ discreteCoefficients.{u},
    e K.point = discreteCoefficients.point)

set_option maxHeartbeats 900000 in
/-- The suspension comparison is normalized by the positive reduced singular
connecting map of the cone and its base. -/
def IsSuspensionComparison (X : BasedCW.{u}) (k : ℤ)
    (s : reducedHC F₂ X.space k ≅ reducedHC F₂ (suspension X.toBasedSpace).space (k + 1)) :
    Prop := by
  open P202Specs.ChainLES in
  exact
    let A := X.toBasedSpace
    let P := ConeGeometry.conePair A
    let S := suspension A
    let Q : Pair.{u} := ⟨S.space, {S.point}⟩
    ∃ (f : P ⟶ Q) (b : TopCat.of A ⟶ P.sub),
      (∀ x, f.map x = ConeGeometry.toSuspension A x) ∧
      (∀ x, (b x).1 = ConeGeometry.coneBase A x) ∧
      ∀ h : DegreewiseShortExact (reducedPairSequence F₂ P),
        ∃ q : reducedHC F₂ S.space (k + 1) ≅ reducedHCR F₂ Q (k + 1),
          Foundations.reducedPairProjection F₂ Q (k + 1) = q.inv ∧
          (reducedCohomologyFunctor F₂ k).map b.op ≫ s.hom ≫ q.hom ≫
            Foundations.reducedPairCohomologyMap F₂ f (k + 1) =
              connecting h k (k + 1) (by simp)

namespace Expected

def existsFamily : Prop :=
  ∃ (K : ℕ → BasedCW.{u})
    (ι : ∀ n : ℕ, reducedHC F₂ (K n).space n)
    (structureMap : ∀ n : ℕ, BasedMap (suspension (K n).toBasedSpace) (K (n + 1)).toBasedSpace),
    (∀ n, HasHomotopyGroups n (K n)) ∧
    (∀ n, Represents n (K n) (ι n)) ∧
    ∃ s : ∀ (X : BasedCW.{u}) (k : ℤ),
      reducedHC F₂ X.space k ≅ reducedHC F₂ (suspension X.toBasedSpace).space (k + 1),
      (∀ X k, IsSuspensionComparison X k (s X k)) ∧
      (∀ {X Y : BasedCW.{u}} (f : BasedMap X.toBasedSpace Y.toBasedSpace) (k : ℤ),
        pullback F₂ k f ≫ (s X k).hom = (s Y k).hom ≫ pullback F₂ (k + 1) (suspMap f)) ∧
      ∀ n, HasBasedInverse (loopAdjoint (structureMap n)) ∧
        pullback F₂ (n + 1 : ℤ) (structureMap n) (ι (n + 1)) = (s (K n) n).hom (ι n)

end Expected
end JointGeometry.EMSpaces.Specs
