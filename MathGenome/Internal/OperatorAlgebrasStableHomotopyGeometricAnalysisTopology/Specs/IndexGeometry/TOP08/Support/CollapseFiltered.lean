import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseLayer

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
open Relative
abbrev globalStrict (r i : ℤ) (m : ℕ) :=
  MapRel (domain p l ((-i).toNat+m)) (codomain q k (i.toNat+m)) (skeleton X (r-1))

def ColumnEncodes (O : Operations.{u}) (r i : ℤ) (m : ℕ)
    (s : globalStrict p q k l r i m)
    (x : SectionDegree.degree O (column (source p l unitParam) r) (target q k) i) : Prop :=
  let D := source p l unitParam
  let A := column D r
  let c := (-i).toNat+m
  let d := i.toNat+m
  ∃ g : Maps (stage A c) (codomain q k d),
    (∀ w z, g.map (atWord A c w ((includeBase D _).map z)) =
      s.map (atWord D c w z)) ∧
    (∀ w t z, g.map (atWord A c w (Relative.cylinder D _ (t,z))) =
      (codomain q k d).sec (D.proj z.val)) ∧
    x = FibreStableCone.post O (stage A (-i).toNat) (pathIn O q k i)
      (cls (D := stage A (-i).toNat) (E := codomain q k i.toNat) m
        (renameMap (flatten A _ _).symm (flatten (bare q k) _ _).symm g))

/-- The same suspended lift is evaluated before projection to the layer.
The two heterogeneous equalities regroup the suspension indices. -/
def ColumnValue {a : classes (bare p l) (n+k+l)} (B : LayerData p q k l n a)
    (Y : FilteredPairing.Outputs B.O q) (r i : ℤ) (m : ℕ)
    (s : globalStrict p q k l r i m)
    (y : (FibreThomTower.diagram B.O B.L q l).D (r-n) (i-n)) : Prop :=
  let c := (-i).toNat+m
  let d := i.toNat+m
  let D := rebase (inclusion X n) (source p l unitParam)
  let E := codomain q k d
  let A := sphere (n+k+l+(-i).toNat)
  let U := skeleton X (-(r-n))
  let Z := FilteredPairing.outputStage q (k+i.toNat) U
  let T := B.transport.run c d
  ∀ v : Maps (stage (sphere (n+k+l)) c) (reducedStage D c),
    B.lift.b = cls (D := sphere (n+k+l)) (E := FilteredPairing.R D) c v →
    ∃ f : Maps (reducedStage D c) (stage Z m),
      (∀ z, let w := changedInput (inclusion X n) (source p l unitParam) c z
            let b := f.map (B.lift.reduction.e c ((stage D c).collapse z))
            (B.d₂ w.val.1 ∈ skeleton X (r-1) → b = (stage Z m).sec .unit) ∧
            (B.d₁ w.val.1 ∈ U →
              ∃ (u : Graph (Y := TopCat.of (I × sk X n)) B.K.toContinuousMap E.proj)
                (e : (rebase (inclusion X n) E).total)
                (t : (stage (fibreCone q) (k+d)).total),
                u.val = ((1,w.val.1),s.map (T.forward (1,w))) ∧
                e.val = (w.val.1,T.back u) ∧ HEq t (T.out (1,e)) ∧
                HEq b ((Y.out (k+d)).val U t))) ∧
      (B.out r i).shift.right y = cls (D := A) (E := Z) m
        (renameMap (liftSphere (n+k+l) (-i).toNat m) rfl (FibreStableCone.comp f v))

structure FilteredData (a : classes (bare p l) (n+k+l)) where
  B : LayerData p q k l n a
  Y : FilteredPairing.Outputs B.O q
  f : ∀ r i, B.S.C.D r i →+ (translate B.T.couple n).D r i
  s : letI := B.O.group (bare p l) (bare q k) ∅
      B.S.T.A 0 ≃+ Stable (bare p l) (bare q k) ∅
  t : letI := B.O.group (sphere (n+k+l)) (FilteredPairing.R (bare q k)) ∅
      B.T.target.A (0-n) ≃+ classes (bare q k) (n+k+l)
  F : letI := B.O.group (bare p l) (bare q k) ∅
      letI := B.O.group (sphere (n+k+l)) (FilteredPairing.R (bare q k)) ∅
      Stable (bare p l) (bare q k) ∅ →+ classes (bare q k) (n+k+l)
  evaluates : CollapseDualitySpec.evaluates _ _ _ a F
  square : ∀ r x, F (s (B.S.T.f r 0 x)) = t (B.T.target.f (r-n) (0-n) (f r 0 x))
  ci : ∀ r i x, f r i (TOP05.Couples.i B.S.C r i x) =
    TOP05.Couples.i (translate B.T.couple n) r i (f (r+1) i x)
  cj : ∀ r i x, B.g r i (j B.S.C r i x) = j (translate B.T.couple n) r i (f r i x)
  represents : ∀ r i x (N : ℕ), ∃ m s, N ≤ m ∧
    ColumnEncodes p q k l B.O r i m s (B.sec.d r i x)
  encode : ∀ r i m s, ∃! x, ColumnEncodes p q k l B.O r i m s (B.sec.d r i x)
  raise : ∀ r i m (s : globalStrict p q k l r i m) x,
    ColumnEncodes p q k l B.O r i m s (B.sec.d r i x) →
    ∃ s' : globalStrict p q k l r i (m+1),
      ColumnEncodes p q k l B.O r i (m+1) s' (B.sec.d r i x) ∧
      ∀ t z, s'.map ((domain p l ((-i).toNat+m)).latitude (t,z)) =
        (codomain q k (i.toNat+m)).latitude (t,s.map z)
  formula : ∀ r i m s x, ColumnEncodes p q k l B.O r i m s (B.sec.d r i x) →
    ColumnValue p q k l n B Y r i m s (B.th.d (r-n) (i-n) (f r i x))
end
def filteredExistence : Prop :=
  ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
    (n : ℕ) (z : PDSpec.Absolute X n), PDSpec.finiteComplex.{u,u} X n z →
    ∀ (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ a : classes (bare p l) (n+k+l), Nonempty (FilteredData p q k l n a)
end IndexGeometry.TOP08.CollapseComparison
