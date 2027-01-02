import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CapSection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothPD

noncomputable section
namespace IndexGeometry.TOP08.KernelDualitySpec
open SimpleMaps KernelSpec SmoothPDSpec DeckSpec
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G] {A B C D U V K L : Chains G} {n : ℕ}

def Pull (E : Dual n A V) (F : Dual n B U) (p : Map A B) (u : Map U V) : Prop :=
  ∀ (s i : ℤ) (e : s+i=n) j k,
    u.app i (Pi.single (F.index s i e j) 1) (E.index s i e k) =
      bar (p.app s (Pi.single k 1) j)

/-- Cone of minus the cochain pullback. Explicit coordinates for the reversed
dual of Fiber p, with the shifted target functional reoriented by (-1)^(s+1)
in dual degree n-s. -/
structure CoFiber (u : Map U V) (L : Chains G) where
  e : ∀ i, (V.V (i+1) × U.V i) ≃ₗ[ℤ[G]] L.V (i+1)
  basis : ∀ i, Standard (e i)
  bd : ∀ i v a, L.d (i+1) (e (i+1) (v,a)) =
    e i (V.d (i+1) v - u.app (i+1) a,-U.d i a)

def DualModel : Prop := ∀ {G : Type} [Group G] {A B U V K : Chains G} {n : ℕ}
    (p : Map A B) (k : Fiber p K) (E : Dual n A V) (F : Dual n B U),
    ∃ (u : Map U V) (L T : Chains G) (l : CoFiber u L) (J : Dual n K T)
      (t : Map L T), Pull E F p u ∧ torsion t 0 ∧
      ∀ (s i : ℤ) (h : s+(i+1)=n) v a y x,
        let z := t.app (i+1) (l.e i (v,a))
        (∑ j, z (J.index s (i+1) h j) * bar (k.e s (y,x) j)) =
          (∑ j, v (E.index s (i+1) h j) * bar (x j)) +
          ((-1 : ℤ)^((s+1)%2).toNat) • ∑ j, a (F.index (s+1) i (by omega) j) * bar (y j)

/-- The two projections from the common fibre give the cap comparison.
The last equation identifies the kernel block on representatives. -/
def Comparison : Prop := ∀ {G : Type} [Group G] {U V C D K L : Chains G}
    (u : Map U V) (h : Map V C) (r : Map C D) (g : Map U D)
    (k : Fiber r K) (l : CoFiber u L),
    torsion h 0 → torsion g 0 → Homotopic (comp r (comp h u)) g →
    ∃ (j : Map D C) (b : Map L K), CapSectionSpec.Split r k j ∧ torsion b 0 ∧
      ∀ (i : ℤ) (v : V.V (i+1)) (y : D.V (i+1+1)), V.d i v = 0 →
        D.d (i+1) y + r.app (i+1) (h.app (i+1) v) = 0 →
        ∃ w, b.app (i+1) (l.e i (v,0)) = k.e (i+1) (y,h.app (i+1) v) + K.d (i+1) w

def Orthogonal : Prop := ∀ {G : Type} [Group G] {A B U V K : Chains G} {n : ℕ}
    (p : Map A B) (k : Fiber p K) (E : Dual n A V) (F : Dual n B U)
    (u : Map U V), Pull E F p u →
    ∀ (s i : ℤ) (e : (s+1)+(i+1)=n) (a : U.V (i+1)) y x,
    U.d i a = 0 → k.e (s+1) (y,x) ∈ LinearMap.ker (K.d s) →
    (∑ j, u.app (i+1) a (E.index (s+1) (i+1) (by omega) j) * bar (x j)) = 0

open P202.Cellular P202Specs.Topology DualCells P202Specs.CupProduct
/-- Unreduced cap boundary formula, retaining the boundary contribution. -/
def Boundary : Prop := ∀ {X : Type} [TopologicalSpace X] [CWStructure X]
    {b : X} {A B : Subcomplex X} {C D : Chains (Pi1 X b)}
    (P : Model A b C) (Q : Model B b D) {p q n : ℕ}
    (w : ZChain (IdSpace b) (n+1)) (e : p+q=n) j k,
    (∑ l : Fin (C.r (p+1)), bar (C.d p (Pi.single l 1) j) *
        entry P Q w (p+1) q (by omega) l k) +
    (-1 : ℤ)^p • (∑ l : Fin (D.r (q+1)), entry P Q w p (q+1) (by omega) j l *
        D.d q (Pi.single l 1) k) =
    entry P Q (chainBoundary ℤ (TopCat.of (IdSpace b)) n w) p q e j k

open CapSectionSpec LocalSpec CategoryTheory JointTopology.Homotopy
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical
section
variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] {f : C(X,Y)} {b : Y}
  {R : Subcomplex X} {T : Subcomplex Y} {ω : ∀ k, DiskOrientation.{0} k}
  {a : Choices f b R} {c : Choices (ContinuousMap.id Y) b T}
  [CWStructure (DeckSpec.Space f b)] [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
  {P : Frame f b R ω a} {Q : Frame (ContinuousMap.id Y) b T ω c}
  {M N : Chains (Pi1 Y b)}

def Lift (m : Enumeration P M) (d : Enumeration Q N) (p : Map M N) : Prop :=
  ∃ (F : C(DeckSpec.Space f b, DeckSpec.Space (ContinuousMap.id Y) b))
    (hF : Set.MapsTo F P.B.carrier Q.B.carrier),
    (∀ x, (F x).val = (f x.val.1,x.val.2)) ∧
    ∀ (q : ℕ) x, p.app q (Transport.coord m q x) =
      Transport.coord d q ((P.cmp.e.hom ≫ continuousPush P.B Q.B F hF ≫ Q.cmp.e.inv).f q x)

def readFace (m : Enumeration P M) (q : ℕ) (s : S (DeckSpec.Space f b) q) (j : Fin (M.r q)) :=
  Framed.down P q (Singular.π (Total f b) P.B.carrier q
    (Finsupp.single s 1)) (m.index q j)
end

def Geometric : Prop :=
  ∀ {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    (A : Subcomplex X) (B : Subcomplex Y) (n : ℕ)
    (z : PDSpec.H A.carrier n) (w : PDSpec.H B.carrier n) (f : X ⟶ Y) (b : Y),
    simplePair A n z → simplePair B n w → PDSpec.pairDegreeOne f z w →
    ∀ (R S' : Subcomplex X) (T W : Subcomplex Y),
    ((R.carrier = ∅ ∧ T.carrier = ∅ ∧ S' = A ∧ W = B) ∨
      (R = A ∧ T = B ∧ S'.carrier = ∅ ∧ W.carrier = ∅)) →
    ∀ (ω : ∀ k, DiskOrientation.{0} k) (a : Choices f.hom b R)
      (c : Choices (ContinuousMap.id Y) b T) (a' : Choices f.hom b S')
      (c' : Choices (ContinuousMap.id Y) b W)
      [CWStructure (DeckSpec.Space f.hom b)] [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
      (P : Frame f.hom b R ω a) (Q : Frame (ContinuousMap.id Y) b T ω c)
      (P' : Frame f.hom b S' ω a') (Q' : Frame (ContinuousMap.id Y) b W ω c')
      {M N C D U V : Chains (Pi1 Y b)}
      (m : Enumeration P M) (d : Enumeration Q N) (m' : Enumeration P' C) (d' : Enumeration Q' D)
      (E : Dual n M V) (F : Dual n N U),
      ∃ (p : Map M N) (r : Map C D) (h : Map V C)
        (v : ZChain (DeckSpec.Space f.hom b) n) (z' : PDSpec.cycles A.carrier n),
        Lift (X := X) (Y := Y) m d p ∧ Lift (X := X) (Y := Y) m' d' r ∧
        PDSpec.cls z' = z ∧ push (⟨projection f.hom b,
          continuous_fst.comp continuous_subtype_val⟩ : C(DeckSpec.Space f.hom b,X)) n v = z'.val ∧
        (∀ (s t : ℕ) (e : s+t=n) j k,
          h.app t (Pi.single (E.index s t (by omega) j) 1) k =
          v.sum fun x l => l • (bar (readFace (X := X) (Y := Y) m s (front e x) j) *
            readFace (X := X) (Y := Y) m' t (back e x) k)) ∧
        torsion h 0 ∧ ∀ u, Pull E F p u → torsion (comp r (comp h u)) 0


/-- The simple equivalence of the actual fibres in either cap order.
The evaluation on a fibre cycle is the original evaluation on its source
coordinate. The target summand makes no contribution. -/
def FibreDuality : Prop :=
  ∀ {G : Type} [Group G] {A B C D U V K : Chains G} {n : ℕ} {R : Chains G}
    (p : Map A B) (r : Map C D) (k : Fiber p K) (l : Fiber r R)
    (E : Dual n A V) (F : Dual n B U) (h : Map V C),
    torsion h 0 → (∀ u, Pull E F p u → torsion (comp r (comp h u)) 0) →
    ∃ (T : Chains G) (J : Dual n K T) (b : Map T R) (c : Map R T),
      torsion b 0 ∧ torsion c 0 ∧ Homotopic (comp c b) (identity T) ∧
      Homotopic (comp b c) (identity R) ∧
      ∀ (s i : ℤ) (e : s+(i+1)=n) (v : V.V (i+1)) (y : D.V (i+1+1)),
        V.d i v = 0 → D.d (i+1) y + r.app (i+1) (h.app (i+1) v) = 0 →
        ∃ z : T.V (i+1), T.d i z = 0 ∧
          (∃ w, b.app (i+1) z = l.e (i+1) (y,h.app (i+1) v) + R.d (i+1) w) ∧
          ∀ d x, (∑ j, z (J.index s (i+1) e j) * bar (k.e s (d,x) j)) =
            ∑ j, v (E.index s (i+1) e j) * bar (x j)

/-- Evaluation of the cap boundary on a closed cochain with the front-cap sign. -/
def BoundaryEvaluation : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] {b : X} {A B : Subcomplex X}
    {C D : Chains (Pi1 X b)} {p q n : ℕ} (P : Model A b C) (Q : Model B b D)
    (w : ZChain (IdSpace b) (n+1)) (e : p+q=n) (v : C.V p),
    (∀ l : Fin (C.r (p+1)), ∑ j, v j * bar (C.d p (Pi.single l 1) j) = 0) →
    (-1 : ℤ)^p • D.d q (fun k => ∑ j, v j * entry P Q w p (q+1) (by omega) j k) =
      (fun k => ∑ j, v j * entry P Q (chainBoundary ℤ (TopCat.of (IdSpace b)) n w) p q e j k)

end IndexGeometry.TOP08.KernelDualitySpec
