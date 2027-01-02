import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreThomTower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LocalCoefficients

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped unitInterval TensorProduct DirectSum
namespace IndexGeometry.TOP08.CellPages
open TOP05.Couples ThomFamily FibreEvaluationSpec FibreStableCone LocalSpec
universe u

abbrev homology {A G B : Type u} [AddCommGroup A] [AddCommGroup G] [AddCommGroup B]
    (f : A →+ G) (g : G →+ B) :=
  g.ker ⧸ f.range.comap g.ker.subtype

def pageCalculation : Prop :=
  ∀ (C : Couple.{u}) (S : Sequence C) (p n : ℤ)
    (A G B : Ab.{u}) (f : A →+ G) (g : G →+ B) (e : C.E p n ≃+ G),
    (∀ x, Z C 1 p n x ↔ g (e x) = 0) →
    (∀ x, TOP05.Couples.B C 1 p n x ↔ e x ∈ f.range) →
    ∃ h : homology f g ≃+ (S.page 1 p n).G,
      ∀ x hx (hz : g (e x) = 0),
        h (QuotientAddGroup.mk (⟨e x,hz⟩ : g.ker)) = (S.page 1 p n).cls x hx

def firstMap : Prop :=
  ∀ (T : Diagram.{u}) (C : Couple.{u}) (R : Target C) (S : Sequence C),
    T.Presents C R →
    ∃ e : ∀ p n, (S.page 0 p n).G ≃+ T.E p n,
      ∀ p n x, e (p+1) (n+1) (S.d 0 p (p+1) n (by simp) x) =
        T.j (p+1) (n+1) (T.k p n (e p n x))

variable {X U V : TopCat.{u}} (O : Operations.{u}) (P : Precomposition O)
  (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (b : ℤ)
abbrev F (p : C(U,X)) (x : X) := atPt (space (atPoint p x))
abbrev mapsAt (x : X) := SectionDegree.ab O (stage (F p x) (l+b.toNat))
  (stage (F q x) (k+(-b).toNat))
abbrev thomAt (x : X) := FibreThomTower.grp O (b+l).toNat (-(b+l)).toNat (F q x)

def Along {x y : X} (γ : Path x y) (v : Square (atPoint p x) (atPoint p y)) : Prop :=
  ∃ H : C(I × fibre p x,U), (∀ a, H (0,a) = a.val) ∧
    (∀ t a, p (H (t,a)) = γ t) ∧ ∀ a, H (1,a) = (v.total a).val

structure Coordinates (G : X → Ab.{u}) where
  sys : System.{u,u} X
  atSite : ∀ x, G x ≃+ sys.F x
  constant : Ab.{u}
  frame : ∀ x, sys.F x ≃+ constant
  parallel : ∀ {x y : X} (γ : Path x y) z,
    frame y (sys.transport (Path.Homotopic.Quotient.mk γ) z) = frame x z

def mapTransport (M : Coordinates (mapsAt O p q k l b)) : Prop :=
  ∀ {x y : X} (γ : Path x y) (v : Square (atPoint p y) (atPoint p x))
    (w : Square (atPoint q x) (atPoint q y)), Along p γ.symm v → Along q γ w →
    ∀ z, M.sys.transport (Path.Homotopic.Quotient.mk γ) (M.atSite x z) =
      M.atSite y (post O _ (O.liftMap (ptMap w.map) (k+(-b).toNat))
        (P.pre _ (O.liftMap (ptMap v.map) (l+b.toNat)) z))

def thomTransport (M : Coordinates (thomAt O q l b)) : Prop :=
  ∀ {x y : X} (γ : Path x y) (w : Square (atPoint q x) (atPoint q y)), Along q γ w →
    ∀ z, M.sys.transport (Path.Homotopic.Quotient.mk γ) (M.atSite x z) =
      M.atSite y (FibreThomTower.induced O (ptMap w.map) _ _ z)

variable [CWStructure X]
def emptyPair (X : TopCat.{u}) [CWStructure X] : Subcomplex X :=
  ⟨fun _ => ∅,fun _ _ h => h.elim⟩

abbrev coD (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (G : Ab.{u}) (i j : ℕ) :
    ((K.X i) →+ G) →+ ((K.X j) →+ G) :=
  { toFun := fun f => f.comp (K.d j i).hom.toAddMonoidHom
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

abbrev chD (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (G : Ab.{u}) (i j : ℕ) :=
  (TensorProduct.map (LinearMap.id (M := G) (R := ℤ)) (K.d i j).hom).toAddMonoidHom

abbrev coH (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (G : Ab.{u}) (n : ℕ) :=
  homology (coD K G (n-1) n) (coD K G n (n+1))
abbrev chH (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (G : Ab.{u}) (n : ℕ) :=
  homology (chD K G (n+1) n) (chD K G n (n-1))

abbrev disk (n : ℕ) := TopCat.of (ULift.{u} (Disk n))
def rim (n : ℕ) : Set (disk.{u} n) := {z | z.down ∈ Set.range (boundaryInclusion n)}
abbrev CellAt (X : TopCat.{u}) [CWStructure X] := DeckSpec.RelCell (emptyPair X)
def chart (n : ℕ) (c : CellAt X n) : C(disk.{u} n,X) :=
  ⟨fun z => characteristic X n c.val z.down,
    (characteristic X n c.val).continuous.comp continuous_uliftDown⟩
abbrev point (n : ℕ) (c : CellAt X n) := characteristic X n c.val (centre n)
abbrev unitParam := TOP05.Spaces.plus pt.{u}

abbrev diskCo (n : ℕ) (c : CellAt X n) :=
  SectionDegree.degree O
    (Relative.obj (SectionModel.source (ThomFamily.pull p (chart n c)) l unitParam) (rim n))
    (SectionModel.target (ThomFamily.pull q (chart n c)) k) (n-b)

abbrev diskCh (n : ℕ) (c : CellAt X n) :=
  FibreThomTower.layer O (FibreThomTower.sub (ThomFamily.pull q (chart n c))
    (Set.subset_univ (rim n))) (FibreThomTower.pos l (-↑n-b)) (FibreThomTower.neg l (-↑n-b))

abbrev coIndex (C : Couple.{u}) (b : ℤ) (n : ℕ) := C.E n (n-b)
abbrev chIndex (C : Couple.{u}) (b : ℤ) (n : ℕ) := C.E (-↑n) (-↑n-b)

def dOne (C : Couple.{u}) (r i s j' : ℤ) (hr : r+1=s) (hi : i+1=j') :
    C.E r i →+ C.E s j' := by
  subst s j'
  exact (j C (r+1) (i+1)).comp (TOP05.Couples.k C r i)

abbrev coFirst (C : Couple.{u}) (b : ℤ) (n : ℕ) :
    coIndex C b n →+ coIndex C b (n+1) := dOne C _ _ _ _ (by omega) (by omega)
abbrev chFirst (C : Couple.{u}) (b : ℤ) (n : ℕ) :
    chIndex C b (n+1) →+ chIndex C b n := dOne C _ _ _ _ (by omega) (by omega)

variable (L : Cancellation O)

structure CoLayers (T : SectionTower O P L p q k l unitParam)
    (M : Coordinates (mapsAt O p q k l b)) (ω : ∀ n, DiskOrientation.{u} n) where
  product : ∀ n, coIndex T.C b n ≃+ (∀ c, diskCo O p q k l b n c)
  shift : ∀ n c, diskCo O p q k l b n c ≃+ M.sys.F (point n c)
  coords : ∀ n, coIndex T.C b n ≃+ ((CCell (emptyPair X)).X n →+ M.constant)
  eval : ∀ n x c, coords n x (DeckSpec.diskClass (emptyPair X) n c (ω n)) =
    M.frame (point n c) (shift n c (product n x c))
  differential : ∀ n x, coords (n+1) (coFirst T.C b n x) =
    coD (CCell (emptyPair X)) M.constant n (n+1) (coords n x)

open scoped Classical
structure ChLayers (T : FibreThomTower.ThomTower O L q l)
    (M : Coordinates (thomAt O q l b)) (ω : ∀ n, DiskOrientation.{u} n) where
  wedge : ∀ n, chIndex T.couple b n ≃+ (⨁ c, diskCh O q l b n c)
  shift : ∀ n c, diskCh O q l b n c ≃+ M.sys.F (point n c)
  coords : ∀ n, chIndex T.couple b n ≃+ (M.constant ⊗[ℤ] (CCell (emptyPair X)).X n)
  insert : ∀ n c z, coords n ((wedge n).symm (DirectSum.of _ c z)) =
    (M.frame (point n c) (shift n c z)) ⊗ₜ[ℤ] (DeckSpec.diskClass (emptyPair X) n c (ω n))
  differential : ∀ n x, coords n (chFirst T.couple b n x) =
    chD (CCell (emptyPair X)) M.constant (n+1) n (coords (n+1) x)

def computation : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ (T : SectionTower O P L p q k l unitParam) (R : FibreThomTower.ThomTower O L q l),
    ∃ ω : ∀ n, DiskOrientation.{u} n, ∀ b : ℤ,
    ∃ (M : Coordinates (mapsAt O p q k l b)) (N : Coordinates (thomAt O q l b)),
      mapTransport O P p q k l b M ∧ thomTransport O q l b N ∧
      Nonempty (CoLayers O P p q k l b L T M ω) ∧
      Nonempty (ChLayers O q l b L R N ω) ∧
      (∀ n : ℕ,
        Nonempty ((T.S.page 1 n (n-b)).G ≃+ coH (CCell (emptyPair X)) M.constant n) ∧
        Nonempty (coH (CCell (emptyPair X)) M.constant n ≃+ coH (Sing (emptyPair X)) M.constant n) ∧
        Nonempty ((R.pages.page 1 (-↑n) (-↑n-b)).G ≃+ chH (CCell (emptyPair X)) N.constant n) ∧
        Nonempty (chH (CCell (emptyPair X)) N.constant n ≃+ chH (Sing (emptyPair X)) N.constant n)) ∧
      ∀ i : ℤ, i < 0 → Subsingleton (T.S.page 1 i (i-b)).G ∧
        Subsingleton (R.pages.page 1 (-i) (-i-b)).G
end IndexGeometry.TOP08.CellPages
