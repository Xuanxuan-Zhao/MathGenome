import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseComparison

noncomputable section
namespace IndexGeometry.TOP08.CollapseComparison
open TOP05.Couples JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
section
variable {X U V : TopCat.{u}} [CWStructure X] (p : C(U,X)) (q : C(V,X)) (k l n : ℕ)

structure LayerData (a : classes (bare p l) (n+k+l)) where
  O : Operations.{u}
  P : Precomposition O
  L : Cancellation O
  S : SectionTower O P L p q k l unitParam
  T : FibreThomTower.ThomTower O L q l
  sec : Presentation (sectionDiagram O P L (source p l unitParam) (target q k)) S.C S.T
  th : Presentation (FibreThomTower.diagram O L q l) T.couple T.target
  localIso : Comparisons O P L (source p l unitParam) (target q k)
  disks : ∀ b, ProductData S b
  row : ∀ b d x, (disks b).row d x =
    (localIso d (d-b)).iso.symm (sec.e d (d-b) x)
  insert : ∀ b d c, DiskInsertion q l O b d c
  split : ∀ b d, chIndex T.couple b d ≃+ (∀ c, diskCh O q l b d c)
  single : ∀ b (d : ℕ) c z, th.e (-↑d) (-↑d-b) ((split b d).symm (Pi.single c z)) =
    FibreStableCone.post O (sphere (FibreThomTower.pos l (-↑d-b))) (insert b d c).send z
  lift : Lift p k l n O a
  d₁ : C(sk X n,X)
  d₂ : C(sk X n,X)
  H : (inclusion X n).Homotopy d₁
  K : (inclusion X n).Homotopy d₂
  cellular : productSkeleton d₁ d₂ n
  transport : Travels H K (source p l unitParam) (bare q k)
  out : ∀ r i, Output q k l n O L r i
  g : ∀ r i, S.C.E r i →+ (translate T.couple n).E r i
  represents : ∀ r i x (N : ℕ), ∃ m s, N ≤ m ∧ Encodes p q k l O r i m s
    ((localIso r i).iso.symm (sec.e r i x))
  encode : ∀ r i m s, ∃! x, Encodes p q k l O r i m s
    ((localIso r i).iso.symm (sec.e r i x))
  raise : ∀ r i m (s : strict p q k l r i m) x,
    Encodes p q k l O r i m s ((localIso r i).iso.symm (sec.e r i x)) →
    ∃ s' : strict p q k l r i (m+1),
      Encodes p q k l O r i (m+1) s' ((localIso r i).iso.symm (sec.e r i x)) ∧
      ∀ t z, ∃ y,
        y.val = (domain p l ((-i).toNat+m)).latitude (t,z.val) ∧
        (s'.map y).val = (codomain q k (i.toNat+m)).latitude (t,(s.map z).val)
  formula : ∀ r i m (s : strict p q k l r i m) x,
    Encodes p q k l O r i m s ((localIso r i).iso.symm (sec.e r i x)) →
    ∃ φ, (transport.run ((-i).toNat+m) (i.toNat+m)).formula n r s φ ∧
    LayerValue p q k l n O L lift r i (out r i) m φ
      (th.e (r-n) (i-n) (g r i x))
  signedFormula : ∀ (sign : ℤ → ℤ → ℤ), (∀ r i, sign r i = 1 ∨ sign r i = -1) → ∀ r i m (s : strict p q k l r i m) x,
    Encodes p q k l O r i m s ((localIso r i).iso.symm (sec.e r i x)) →
    ∃ φ, (transport.run ((-i).toNat+m) (i.toNat+m)).formula n r s φ ∧
    LayerValue p q k l n O L lift r i (out r i) m φ
      (sign r i • th.e (r-n) (i-n) ((sign r i • g r i) x))
end

def layerExistence : Prop :=
  ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
    (n : ℕ) (z : PDSpec.Absolute X n), PDSpec.finiteComplex.{u,u} X n z →
    ∀ (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ a : classes (bare p l) (n+k+l), Nonempty (LayerData p q k l n a)
end IndexGeometry.TOP08.CollapseComparison
