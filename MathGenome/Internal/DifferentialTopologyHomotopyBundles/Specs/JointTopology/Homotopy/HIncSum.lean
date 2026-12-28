import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C3_8

noncomputable section
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.CellularChains (referenceDiskPair)
namespace JointTopology.Incidence.Splitting
universe u
abbrev K := P202Specs.SingularChains.ordinaryFunctor.{0,0,u} ℤ ℤ
abbrev C (X : TopCat.{u}) (k : ℤ) := (K.obj X).X k
abbrev inc (P : Pair.{u}) (k : ℤ) := (K.map P.inclusion).f k
abbrev proj (P : Pair.{u}) (k : ℤ) := (projection K P).f k
abbrev bd (X : TopCat.{u}) (k : ℤ) := (K.obj X).d k (k-1)

def Represents (P : Pair.{u}) (k : ℤ) (x : C P.space k)
    (z : relativeHomology ℤ ℤ P k) : Prop :=
  ∃ a : (ordinary ℤ ℤ P).cycles k,
    (ordinary ℤ ℤ P).iCycles k a = proj P k x ∧ (ordinary ℤ ℤ P).homologyπ k a = z

variable {m n : ℕ} {P : Pair.{0}}
abbrev restPair (D : Family P m n) : Pair.{u} := upPair ⟨P.space,D.rest⟩
abbrev disk (m : ℕ) := referenceDiskPair.{u} m
def enter (D : Family P m n) (i : Fin n) : (disk.{u} m).space ⟶ (upPair.{u} P).space :=
  TopCat.ofHom ⟨fun x => ULift.up (D.param i x.down),
    continuous_uliftUp.comp ((D.param i).continuous.comp continuous_uliftDown)⟩

def chainsType : Prop :=
  ∀ {m n : ℕ} {P : Pair.{0}} (D : Family P m n) (s : Fin n → ℤ)
    (o : (H.{u} m).obj (upPair P) ≃ₗ[ℤ] (H m).obj (disk m)), Oriented D s o →
  ∀ z : (H m).obj (upPair.{u} P),
    ∃ (x : C (disk.{u} m).space m) (r : C (restPair.{u} D).sub m),
      Represents (disk m) m x (o z) ∧
      let t := (∑ i, s i • (K.map (enter D i)).f m x) + (show C (upPair.{u} P).space m from inc (restPair D) m r)
      Represents (upPair P) m t z ∧
      ∃ b : C (upPair.{u} P).sub ((m : ℤ)-1), bd _ m t = inc (upPair P) _ b

/-- Gluing uses the same disk chain on both halves, with the second
orientation reversed. The boundary cycles live in the complement itself. -/
def sphereType : Prop :=
  ∀ {m n : ℕ} (D : Family (spherePair m) m n) (s : Fin n → ℤ)
    (o : (H.{u} m).obj (upPair (spherePair m)) ≃ₗ[ℤ] (H m).obj (disk m)), Oriented D s o →
  ∀ z : (H m).obj (upPair.{u} (spherePair m)),
    let S := upPair.{u} (spherePair m)
    let N := restPair.{u} D
    ∃ (x : C (disk.{u} m).space m) (a : (K.obj S.space).cycles m)
      (b : Fin n → (K.obj N.sub).cycles ((m : ℤ)-1)),
      Represents (disk m) m x (o z) ∧
      Represents S m ((K.obj S.space).iCycles m a) z ∧
      (∀ i, inc N _ ((K.obj N.sub).iCycles _ (b i)) =
        bd S.space m ((K.map (enter D i)).f m x)) ∧
      (∑ i, s i • (K.obj N.sub).homologyπ _ (b i)) = 0 ∧
      ∀ (Y : TopCat.{u}) (f g : S.space ⟶ Y), N.inclusion ≫ f = N.inclusion ≫ g →
        ∃ glue : Fin n → (K.obj Y).cycles m,
          (∀ i, (K.obj Y).iCycles m (glue i) =
            (K.map f).f m ((K.map (enter D i)).f m x) -
            (K.map g).f m ((K.map (enter D i)).f m x)) ∧
          homologyMap (K.map f) m ((K.obj S.space).homologyπ m a) -
            homologyMap (K.map g) m ((K.obj S.space).homologyπ m a) =
            ∑ i, s i • (K.obj Y).homologyπ m (glue i)
end JointTopology.Incidence.Splitting
