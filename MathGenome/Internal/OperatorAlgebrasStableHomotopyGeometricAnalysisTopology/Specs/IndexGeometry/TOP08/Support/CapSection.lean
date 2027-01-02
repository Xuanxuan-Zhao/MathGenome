import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Kernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PD

noncomputable section
namespace IndexGeometry.TOP08.CapSectionSpec
open SimpleMaps KernelSpec DeckSpec P202.Cellular P202Specs.Topology JointTopology.Homotopy
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {C D K : Chains G}

def augD (C D : Chains G) (i : ℤ)
    (z : C.V (i+1) × D.V (i+1) × D.V (i+1+1)) :=
  (C.d i z.1, D.d i z.2.1, z.2.1 - D.d (i+1) z.2.2)

def proj (f : Map C D) (i : ℤ) (z : C.V i × D.V i × D.V (i+1)) :=
  f.app i z.1 + z.2.1

/-- In these bases the first shear adds (j,H) times the target coordinate,
and the second subtracts f times the resulting source coordinate. -/
def Split (f : Map C D) (k : Fiber f K) (j : Map D C) : Prop :=
  ∃ (H : ∀ i, D.V i →ₗ[ℤ[G]] D.V (i+1))
    (E : ∀ i, (K.V i × D.V i) ≃ₗ[ℤ[G]] (C.V i × D.V i × D.V (i+1))),
    (∀ i b c x, E i (k.e i (b,c),x) =
      (c + j.app i x, x - f.app i (c + j.app i x), b + H i x)) ∧
    (∀ i z x, proj f i (E i (z,x)) = x) ∧
    ∀ i z x, augD C D i (E (i+1) (z,x)) = E i (K.d i z,D.d i x)

def Strictify : Prop := ∀ {G : Type u} [Group G] {C D K : Chains G}
    (f : Map C D) (k : Fiber f K) (j : Map D C),
    Homotopic (comp f j) (identity D) → Split f k j

def IdentityPairs : Prop := ∀ {G : Type u} [Group G] (D : Chains G),
  ∃ E : ∀ i, (D.V i × D.V (i+1)) ≃ₗ[ℤ[G]] (D.V i × D.V (i+1)),
    (∀ i a b, E i (a,b) = (a + D.d i b,b)) ∧
    ∀ i a b, let z := E (i+1) (a,b)
             (D.d i z.1, z.1 - D.d (i+1) z.2) = E i (0,a)

open HCover.Spec CategoryTheory PDSpec LocalSpec P202Specs.AlexanderWhitney
open P202Specs.SingularChains (Simplex simplexEquiv face chainMap)
open KTheoryFoundations.EquivariantPrismChainsSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

def Intervening : Prop := ∀ {X Y : TopCat.{u}} {n : ℕ} {A : Set X} {B : Set Y}
    (f : X ⟶ Y) (z : H A n) (w : H B n), pairDegreeOne f z w →
    ∃ c : cycles A n, cls c = z ∧ ∀ t : cycles B n, cls t = w →
      ∃ h, Singular.diff Y B n h =
        Singular.π Y B n (((chainMap ℤ ℤ f).f n).hom c.val) - Singular.π Y B n t.val

variable {X Y : TopCat.{u}} [CWStructure X] [CWStructure Y]
abbrev Total (f : C(X,Y)) (b : Y) := TopCat.of (DeckSpec.Space f b)

/-- A chain map into the signed, reversed regular singular cochains.
The involution is already applied to the evaluated cochain. -/
structure InverseCo (b : Y) (B : Set Y) (n : ℕ) (D : Chains (Pi1 Y b)) where
  val : ∀ p q : ℕ, p+q=n → Simplex (Total (ContinuousMap.id Y) b) p →
    D.V q →ₗ[groupRing b] groupRing b
  rel : ∀ p q e s, (∀ t, (simplexEquiv (Total (ContinuousMap.id Y) b) p s t).val.1 ∈ B) → val p q e s = 0
  deck : ∀ p q e s t (g : Pi1 Y b), (∀ r, simplexEquiv (Total (ContinuousMap.id Y) b) p t r = move (f := ContinuousMap.id Y) g (simplexEquiv (Total (ContinuousMap.id Y) b) p s r)) →
    ∀ x, val p q e t x = val p q e s x * MonoidAlgebra.single g⁻¹ 1
  comm : ∀ p q (e : p+(q+1)=n) s x,
    val (p+1) q (by omega) s (D.d q x) =
      (-1 : ℤ)^(p+1) • ∑ i : Fin (p+2), (-1 : ℤ)^i.val • val p (q+1) e (face i s) x
  closed : ∀ s x, (∑ i : Fin (n+2), (-1 : ℤ)^i.val • val n 0 rfl (face i s) x) = 0

def Capped {f : C(X,Y)} {b : Y} {A : Subcomplex X} {B : Set Y}
    {ω : ∀ n, DiskOrientation.{u} n} {l : Choices f b A}
    [CWStructure (DeckSpec.Space f b)] (P : Frame f b A ω l)
    {C D : Chains (Pi1 Y b)} (a : Enumeration P C) {n : ℕ}
    (α : InverseCo b B n D) (c : P202Specs.SingularChains.Chains ℤ X n)
    (j : Map D C) : Prop :=
  ∃ (s : Simplex X n → Simplex (Total f b) n)
    (t : Simplex X n → Simplex (Total (ContinuousMap.id Y) b) n),
    (∀ r y, (simplexEquiv (Total f b) n (s r) y).val.1 = simplexEquiv X n r y) ∧
    (∀ r y, (simplexEquiv (Total (ContinuousMap.id Y) b) n (t r) y).val.2 = (simplexEquiv (Total f b) n (s r) y).val.2) ∧
    (∀ i : ℤ, (n : ℤ) < i → j.app i = 0) ∧
    ∀ (p q : ℕ) (e : p+q=n) x i, j.app q x i =
      c.sum fun r m => m • (α.val p q e (interval (t r) 0 p (by omega)) x *
        Framed.down P q (Singular.π (Total f b) P.B.carrier q
          (Finsupp.single (interval (s r) p q e.le) 1)) (a.index q i))

/-- Use the pushed representative itself on the target. For a different
representative the intervening relative chain is supplied by Intervening. -/
def Sections : Prop :=
  ∀ {X Y : TopCat.{u}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (A : Subcomplex X) (B : Subcomplex Y) (n : ℕ)
    (z : H A.carrier n) (w : H B.carrier n) (f : X ⟶ Y) (b : Y),
    finitePair.{u,u} A n z → finitePair.{u,u} B n w → pairDegreeOne f z w →
    ∀ (U : Subcomplex X) (V : Subcomplex Y) (W : Set Y),
    ((U.carrier = ∅ ∧ V.carrier = ∅ ∧ W = B.carrier) ∨
      (U = A ∧ V = B ∧ W = ∅)) →
    ∀ (ω : ∀ k, DiskOrientation.{u} k) (l : Choices f.hom b U)
      (r : Choices (ContinuousMap.id Y) b V)
      [CWStructure (DeckSpec.Space f.hom b)] [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
      (P : Frame f.hom b U ω l) (Q : Frame (ContinuousMap.id Y) b V ω r)
      {C D K : Chains (Pi1 Y b)} (a : Enumeration P C) (d : Enumeration Q D)
      (m : ∀ k, Rows b U k →ₗ[groupRing b] Rows b V k)
      (p : Map C D) (k : Fiber p K),
      inducedRows P Q f.hom m →
      (∀ (t : ℕ) i j, p.app t (Pi.single i 1) j =
        m t (Finsupp.single (a.index t i) 1) (d.index t j)) →
      ∃ (c : cycles A.carrier n) (α : InverseCo b W n D) (j : Map D C) (h : Map D D),
        cls c = z ∧ Capped (X := X) (Y := Y) P a α c.val j ∧
        Capped (X := Y) (Y := Y) Q d α (((chainMap ℤ ℤ f).f n).hom c.val) h ∧
        Homotopic (comp p j) h ∧ Homotopic h (identity D) ∧
        Homotopic (comp p j) (identity D) ∧ Split p k j


open JointTopology.CellComparison JointTopology.CellChains P202Specs.RelativeSingularChains

abbrev continuousPair {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [CWStructure M] [CWStructure N] (A : Subcomplex M) (B : Subcomplex N)
    (F : C(M,N)) (h : Set.MapsTo F A.carrier B.carrier) : total A ⟶ total B :=
  ⟨TopCat.ofHom F,h⟩

abbrev continuousPush {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [CWStructure M] [CWStructure N] (A : Subcomplex M) (B : Subcomplex N)
    (F : C(M,N)) (h : Set.MapsTo F A.carrier B.carrier) : Sing A ⟶ Sing B :=
  (relativeFunctor (P202Specs.SingularChains.chainFunctor ℤ ℤ)).map (continuousPair A B F h)

def ContinuousSections : Prop :=
  ∀ {X Y : TopCat.{u}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (A : Subcomplex X) (B : Subcomplex Y) (n : ℕ)
    (z : H A.carrier n) (w : H B.carrier n) (f : X ⟶ Y) (b : Y),
    finitePair.{u,u} A n z → finitePair.{u,u} B n w → pairDegreeOne f z w →
    ∀ (U : Subcomplex X) (V : Subcomplex Y) (W : Set Y),
    ((U.carrier = ∅ ∧ V.carrier = ∅ ∧ W = B.carrier) ∨
      (U = A ∧ V = B ∧ W = ∅)) →
    ∀ (ω : ∀ k, DiskOrientation.{u} k) (l : Choices f.hom b U)
      (r : Choices (ContinuousMap.id Y) b V)
      [CWStructure (DeckSpec.Space f.hom b)] [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
      (P : Frame f.hom b U ω l) (Q : Frame (ContinuousMap.id Y) b V ω r)
      {C D : Chains (Pi1 Y b)} (a : Enumeration P C) (d : Enumeration Q D),
      ∃ (F : C(DeckSpec.Space f.hom b, DeckSpec.Space (ContinuousMap.id Y) b))
        (hF : Set.MapsTo F P.B.carrier Q.B.carrier)
        (p : Map C D) (K : Chains (Pi1 Y b)) (k : Fiber p K),
        (∀ x, (F x).val = (f x.val.1,x.val.2)) ∧
        (∀ (q : ℕ) x, p.app q (Transport.coord a q x) =
          Transport.coord d q ((P.cmp.e.hom ≫ continuousPush P.B Q.B F hF ≫ Q.cmp.e.inv).f q x)) ∧
      ∃ (c : cycles A.carrier n) (α : InverseCo b W n D) (j : Map D C) (h : Map D D),
        cls c = z ∧ Capped (X := X) (Y := Y) P a α c.val j ∧
        Capped (X := Y) (Y := Y) Q d α (((chainMap ℤ ℤ f).f n).hom c.val) h ∧
        Homotopic (comp p j) h ∧ Homotopic h (identity D) ∧
        Homotopic (comp p j) (identity D) ∧ Split p k j

end IndexGeometry.TOP08.CapSectionSpec
