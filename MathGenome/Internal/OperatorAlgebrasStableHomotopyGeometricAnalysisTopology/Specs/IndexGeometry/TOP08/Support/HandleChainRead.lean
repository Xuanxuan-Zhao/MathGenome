import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleSimple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftRealization

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace IndexGeometry.TOP08.HandleChainRead
open CategoryTheory HomologicalComplex P202.Cellular JointTopology
open JointTopology.CellChains JointTopology.CellComparison JointTopology.CellQuotients
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Homotopy
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass.Triple
open P202Specs.SingularChains P202Specs.ChainLES P202Specs.Topology
open P202Specs.SpheresDisks P202Specs.LocalOrientation P202Specs.CompactOrientation
open SimpleMaps HandleSimple HandleHomology DeckSpec
open scoped MonoidAlgebra

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CWStructure X] [CWStructure Y]

abbrev Row (A : Subcomplex X) (n : ℕ) := group A ℤ ℤ n
abbrev bd (A : Subcomplex X) (n : ℕ) := CellChains.boundary A ℤ ℤ n
def Closed (A : Subcomplex X) (n : ℕ) (x : Row A n) :=
  (CCell A).d n ((ComplexShape.down ℕ).next n) x = 0

def projectStage (A : Subcomplex X) (n : ℕ) :=
  pushH n (tripleProjection (show (stagePair A (n+1)).subspace ⊆ (layer A n).subspace
    from fun _ h => Or.inl h))

/-- The representative on the n-skeleton is unique on cycles. -/
def read (A : Subcomplex X) (n : ℕ) (x : Row A n) : H (total A) n :=
  pushH n (toUnion A (n+1)) (Function.invFun (projectStage A n) x)

/-- A quotient presentation of the natural isomorphism. The map may be a
section into a pulled-back cover, a deck map, inclusion or relative projection. -/
def naturalSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X) (n : ℕ),
    (∀ x, Closed A n x ↔ ∃! z, projectStage A n z = x) ∧
    (∀ u : H (total A) n, ∃ x, Closed A n x ∧ read A n x = u) ∧
    (∀ x y, Closed A n x → Closed A n y →
      (read A n x = read A n y ↔ ∃ w, bd A n w = x - y)) ∧
    (∀ x y, Closed A n x → Closed A n y →
      read A n (x+y) = read A n x + read A n y) ∧
    ∀ {Y : Type} [TopologicalSpace Y] [CWStructure Y] (B : Subcomplex Y)
      (f : CellularMap X Y) (h : Set.MapsTo f.map A.carrier B.carrier) x,
      Closed A n x → Closed B n (layerPush A B f h n x) ∧
      read B n (layerPush A B f h n x) = pushH n (onTotal A B f h) (read A n x)

abbrev seq (U V : Set Z) (h : U ⊆ V) := tripleSequence (ordinaryFunctor ℤ ℤ) h

def Witness {U V : Set Z} (h : U ⊆ V) (n : ℕ)
    (x : H ((⟨TopCat.of Z,V⟩ : Pair)) (↑(n+1 : ℕ))) (y : H (subspacePair U V) n) : Prop :=
  let T := seq U V h
  let i := (↑(n+1 : ℕ) : ℤ)
  ∃ (v : T.X₂.X i) (z : T.X₃.cycles i) (u : T.X₁.cycles n),
    T.g.f i v = T.X₃.iCycles i z ∧ T.f.f n (T.X₁.iCycles n u) = T.X₂.d i n v ∧
    T.X₃.homologyπ i z = x ∧ T.X₁.homologyπ n u = y

/-- Push the two classes to any target triple, with the positive differential. -/
def tripleSpec : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] (A B : Subcomplex X) (D : Subcomplex Y)
    (h : A.carrier ⊆ B.carrier) (i : CellularMap Y X)
    (hi : Set.MapsTo i.map D.carrier A.carrier)
    (ib : ∀ y, i.map y ∈ B.carrier)
    {U V : Set Z} (uv : U ⊆ V) (f : C(X,Z))
    (a : Set.MapsTo f A.carrier U) (b : Set.MapsTo f B.carrier V)
    (n : ℕ) (x : Row A (n+1)) (y : Row D n),
    Closed D n y → bd A n x = layerPush D A i hi n y →
    Witness uv n
      (pushH (↑(n+1 : ℕ)) (show total B ⟶ (⟨TopCat.of Z,V⟩ : Pair) from ⟨TopCat.ofHom f,b⟩)
        (read B (n+1) (layerPush A B (CellularMap.id X) h (n+1) x)))
      (pushH n (show total D ⟶ subspacePair U V from
        ⟨TopCat.ofHom ⟨fun y => ⟨f (i.map y),b (ib y)⟩,
          (f.continuous.comp i.map.continuous).subtype_mk _⟩,fun _ hy => a (hi hy)⟩)
        (read D n y))

variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
  {P : Presentation B} {p : D → B} {T : Chains (deckGroup p)}

/-- Cellular coordinates on the index cuts. Only chain group data are
required. The middle coordinates are before projection past the next cut. -/
structure Realization (P : Presentation B) (p : D → B) {T : Chains (deckGroup p)}
    (F : Filtration T) where
  cw : ∀ n, CWStructure (fullLift p (P.F (n+1)))
  A : ∀ n, letI := cw n; Subcomplex (fullLift p (P.F (n+1)))
  carrier : ∀ n, (A n).carrier = stageSet p (P.F (n+1)) (P.F n)
  M : ∀ n, letI := cw (n+1); Subcomplex (fullLift p (P.F (n+2)))
  prev : ∀ n, (M n).carrier = stageSet p (P.F (n+2)) (P.F n)
  inc : ∀ n, letI := cw n; letI := cw (n+1)
             CellularMap (fullLift p (P.F (n+1))) (fullLift p (P.F (n+2)))
  incl : ∀ n x, ((inc n).map x).val = x.val
  cut : ∀ n j : ℕ, T.V j →+ @Row _ _ (cw n) (A n) j
  kill : ∀ (n j : ℕ) x, x ∈ F.part n j → cut n j x = 0
  chain : ∀ (n j : ℕ) x, x ∈ F.part (n+1) (↑(j+1 : ℕ)) →
    @bd _ _ (cw n) (A n) j (cut n (j+1) x) = cut n j (T.d j x)
  middle : ∀ n : ℕ, T.V (↑(n+1 : ℕ)) →+ @Row _ _ (cw (n+1)) (M n) (n+1)
  project : ∀ n x, x ∈ F.part (n+2) (↑(n+1 : ℕ)) →
    letI := cw (n+1)
    ∀ h : (M n).carrier ⊆ (A (n+1)).carrier,
      layerPush (M n) (A (n+1)) (CellularMap.id _) h (n+1) (middle n x) = cut (n+1) (n+1) x
  restrict : ∀ (n : ℕ) x, x ∈ F.part (n+2) (↑(n+1 : ℕ)) → T.d n x ∈ F.part (n+1) n →
    letI := cw n
    letI := cw (n+1)
    ∀ h : Set.MapsTo (inc n).map (A n).carrier (M n).carrier,
      bd (M n) n (middle n x) = layerPush (A n) (M n) (inc n) h n (cut n n (T.d n x))

variable {F : Filtration T}
def Realization.value (R : Realization P p F) (n : ℕ) (x : T.V n) : C P p n :=
  letI := R.cw n
  pushH n (show total (R.A n) ⟶ Q P p n from
    ⟨𝟙 _,fun _ h => (R.carrier n).le h⟩) (read (R.A n) n (R.cut n n x))

def filteredSpec : Prop :=
  ∀ {B D : Type} [TopologicalSpace B] [TopologicalSpace D]
    {P : Presentation B} {p : D → B} {T : Chains (deckGroup p)}
    {F : Filtration T} (R : Realization P p F) (n : ℕ),
    (∀ x y, x ∈ F.part (n+1) n → F.Congruent n n x y → R.value n x = R.value n y) ∧
    ∀ x, x ∈ F.part (n+2) (↑(n+1 : ℕ)) → T.d n x ∈ F.part (n+1) n →
      RepresentsBoundary P p n (R.value (n+1) x) (R.value n (T.d n x))

def orientationSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] (A : Subcomplex X)
    (n : ℕ) (o : H (punctured n) n), IsGenerator ℤ o →
    ∃! z : H (diskPair n) n, IsGenerator ℤ z ∧ pushH n (intoLocal n) z = o ∧
      ∀ f : diskPair n ⟶ total A,
        ∃ x, Closed A n x ∧ read A n x = pushH n f z

open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
open SimpleMaps.Transport
def coefficientSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X] (b : X),
    let p : HCover.Spec.Total b → X := SubgroupCover.endpoint ⊥
    SimplyConnectedSpace (HCover.Spec.Total b) ∧ regularCover p ∧
    ∃ e : Pi1 X b ≃* deckGroup p,
      (∀ g q, (e g).val q = HCover.Spec.prepend g q) ∧
      ∀ {Y : Type} [TopologicalSpace Y] [CWStructure Y] (f : C(Y,X))
        [CWStructure (DeckSpec.Space f b)] {A : Subcomplex Y}
        {ω : ∀ n, DiskOrientation.{0} n} {l : Choices f b A}
        (L : Frame f b A ω l) {U : Chains (Pi1 X b)} (E : Enumeration L U)
        (n : ℕ) (g : Pi1 X b),
        (∀ q, ((L.action.act g).map q).val.2 = (e g).val q.val.2) ∧
        (∀ x, coord E n (leftC L.action g n x) =
          MonoidAlgebra.single g (1 : ℤ) • coord E n x) ∧
        (∀ j, coord E n (diskClass L.B n (L.idx n ⟨E.index n j,l n (E.index n j)⟩)
          (ω n)) = Pi.single j 1) ∧
        ∀ x, U.d n (coord E (n+1) x) = coord E n (bd L.B n x)


/-- A section over a cellular map into the base, including the inclusion of a
block, gives the indicated map on the integral homology of the block pair. -/
def sectionSpec : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CWStructure X] [CWStructure Y] {p : C(X,Z)} {b : Z}
    [CWStructure (DeckSpec.Space p b)] {A : Subcomplex X}
    {ω : ∀ n, DiskOrientation.{0} n} {l : Choices p b A}
    (L : Frame p b A ω l) (D : Subcomplex Y) (k : CellularMap Y X),
    Set.MapsTo k.map D.carrier A.carrier →
    ∀ s : C(Y,DeckSpec.Space p b), (∀ y, (s y).val.1 = k.map y) →
      ∃ (i : CellularMap Y (DeckSpec.Space p b)) (h : Set.MapsTo i.map D.carrier L.B.carrier),
        i.map = s ∧ ∀ (n : ℕ) x, Closed D n x →
          Closed L.B n (layerPush D L.B i h n x) ∧
          read L.B n (layerPush D L.B i h n x) = pushH n (onTotal D L.B i h) (read D n x)

/-- Transport from enumerated rows to the action used by CoreModel. The
second projection can be restricted to any pair on the base. -/
def transportSpec : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure Y]
    (b : X),
    let p : HCover.Spec.Total b → X := SubgroupCover.endpoint ⊥
    ∀ e : Pi1 X b ≃* deckGroup p, (∀ g q, (e g).val q = HCover.Spec.prepend g q) →
    ∀ {f : C(Y,X)} [CWStructure (DeckSpec.Space f b)] {A : Subcomplex Y}
      {ω : ∀ n, DiskOrientation.{0} n} {l : Choices f b A}
      (L : Frame f b A ω l) {U : Chains (Pi1 X b)} (E : Enumeration L U)
      (V W : Set X) (t : total L.B ⟶ liftedPair p V W),
      (∀ q : DeckSpec.Space f b, (t.map q).val = q.val.2) →
      ∀ (n : ℕ) x, Closed L.B n x → ∀ r : ℤ[Pi1 X b],
        let y := (coord E n).symm (r • coord E n x)
        Closed L.B n y ∧ pushH n t (read L.B n y) =
          (rep (action p (MonoidHom.id _) V W) n).asAlgebraHom
            (MonoidAlgebra.mapDomainRingEquiv ℤ e r) (pushH n t (read L.B n x))
end IndexGeometry.TOP08.HandleChainRead
