import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionProduct

noncomputable section
namespace IndexGeometry.TOP08.CollapseComparison
open TOP05.Couples JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
section Layer
open JointGeometry.Spectra.Specs P202.Cellular ThomFamily
variable {W X : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
    (D : Sectioned W) (E : Sectioned X) (d₁ d₂ : C(W,X)) (n p : ℤ)

def productSkeleton : Prop :=
  ∀ w, ∃ i j : ℤ, i+j ≤ n ∧ d₁ w ∈ skeleton X i ∧ d₂ w ∈ skeleton X j

def rectangle : Set D.total :=
  {z | d₁ (D.proj z) ∈ skeleton X (n-p) ∧ d₂ (D.proj z) ∈ skeleton X p}

def old : Set D.total :=
  {z | d₁ (D.proj z) ∈ skeleton X (n-p-1) ∨ d₂ (D.proj z) ∈ skeleton X (p-1)}

abbrev upper := {v : E.total // E.proj v ∈ skeleton X (n-p)}
def killed (v : upper E n p) : Prop :=
  E.proj v.val ∈ skeleton X (n-p-1) ∨ ∃ x, v.val = E.sec x
inductive LayerRel : upper E n p ⊕ (PUnit : Type u) → upper E n p ⊕ (PUnit : Type u) → Prop
  | zero (v) : killed E n p v → LayerRel (.inl v) (.inr .unit)
def layerSpace := based (Quot (LayerRel E n p)) (Quot.mk _ (.inr .unit))
def insertLayer : C(upper E n p,layerSpace E n p) :=
  ⟨fun v => Quot.mk _ (.inl v),continuous_quot_mk.comp continuous_inl⟩

end Layer

section Translation
variable (T : Couple.{u}) (n : ℤ)

/-- Translate the Thom couple. In column p and total cohomological
degree i the Thom skeleton and homotopy degree are n-p and n-i. -/
def translate : Couple.{u} where
  D p i := T.D (p-n) (i-n)
  E p i := T.E (p-n) (i-n)
  i p q i h := T.i _ _ _ (by omega)
  j p q i h := T.j _ _ _ (by omega)
  k p q i j h h' := T.k _ _ _ _ (by omega) (by omega)
  exact_ij _ _ _ _ _ _ := T.exact_ij _ _ _ _ _ _
  exact_jk _ _ _ _ _ _ _ _ := T.exact_jk _ _ _ _ _ _ _ _
  exact_ki _ _ _ _ _ _ := T.exact_ki _ _ _ _ _ _

end Translation
section
variable (X : TopCat.{u}) [CWStructure X] [Finite (Σ j, Cell X j)] (n : ℕ)
abbrev sk := TopCat.of (skeleton X n)
def inclusion : C(sk X n,X) := ⟨Subtype.val,continuous_subtype_val⟩
end

structure Presentation (D : Diagram.{u}) (C : Couple.{u}) (B : Target C) where
  d : ∀ r i, C.D r i ≃+ D.D r i
  e : ∀ r i, C.E r i ≃+ D.E r i
  total : ∀ i, B.A i ≃+ D.total i
  inc : ∀ r i x, d r i (TOP05.Couples.i C r i x) = D.i r i (d (r+1) i x)
  quo : ∀ r i x, e r i (j C r i x) = D.j r i (d r i x)
  bd : ∀ r i x, d (r+1) (i+1) (TOP05.Couples.k C r i x) = D.k r i (e r i x)
  forget : ∀ r i x, total i (B.f r i x) = D.forget r i (d r i x)

section
variable {X W : TopCat.{u}} {ι d₁ d₂ : C(W,X)} (H : ι.Homotopy d₁) (K : ι.Homotopy d₂)
  (D E : Sectioned X)

/-- Fibre maps along shortened paths. The last two legs are composed. -/
structure Travel where
  forward : C(I × (rebase ι D).total,D.total)
  along : ∀ t z, D.proj (forward (t,z)) = K (t,z.val.1)
  axis : ∀ t x, forward (t,(rebase ι D).sec x) = D.sec (K (t,x))
  start : ∀ z, forward (0,z) = z.val.2
  back : C(Graph (Y := TopCat.of (I × W)) K.toContinuousMap E.proj,E.total)
  overBack : ∀ z, E.proj (back z) = ι z.val.1.2
  axisBack : ∀ z, z.val.2 = E.sec (K z.val.1) → back z = E.sec (ι z.val.1.2)
  startBack : ∀ z, z.val.1.1 = 0 → back z = z.val.2
  out : C(I × (rebase ι E).total,E.total)
  overOut : ∀ t z, E.proj (out (t,z)) = H (t,z.val.1)
  axisOut : ∀ t x, out (t,(rebase ι E).sec x) = E.sec (H (t,x))
  startOut : ∀ z, out (0,z) = z.val.2

structure Travels where
  run : ∀ a b, Travel H K (stage D a) (stage E b)
  input : ∀ a b t s (z : (rebase ι (stage D a)).total),
    (run (a+1) b).forward (t,⟨(z.val.1,(stage D a).latitude (s,z.val.2)),z.property⟩) =
      (stage D a).latitude (s,(run a b).forward (t,z))
  back : ∀ a b s (z : Graph (Y := TopCat.of (I × W)) K.toContinuousMap (stage E b).proj),
    (run a (b+1)).back ⟨(z.val.1,(stage E b).latitude (s,z.val.2)),z.property⟩ =
      (stage E b).latitude (s,(run a b).back z)
  output : ∀ a b t s (z : (rebase ι (stage E b)).total),
    (run a (b+1)).out (t,⟨(z.val.1,(stage E b).latitude (s,z.val.2)),z.property⟩) =
      (stage E b).latitude (s,(run a b).out (t,z))
  sameIn : ∀ a b, (run a b).forward = (run a 0).forward
  sameBack : ∀ a b, (run a b).back = (run 0 b).back
  sameOut : ∀ a b, (run a b).out = (run 0 b).out

variable [CWStructure X]
abbrev PartialMap (r : ℤ) :=
  MapRel (restrict D (skeleton X r)) (restrict E (skeleton X r))
    {x | x.val ∈ skeleton X (r-1)}

def Travel.formula {H : ι.Homotopy d₁} {K : ι.Homotopy d₂} {D E : Sectioned X}
    (T : Travel H K D E) (n r : ℤ) (s : PartialMap D E r)
    (g : BasedMap (rebase ι D).reduced (layerSpace E n r)) : Prop :=
  (∀ z ∈ old (rebase ι D) d₁ d₂ n r, g ((rebase ι D).collapse z) =
    (layerSpace E n r).point) ∧
  ∀ z : rectangle (rebase ι D) d₁ d₂ n r,
    ∃ (v : (restrict D (skeleton X r)).total) (y : Graph (Y := TopCat.of (I × W)) K.toContinuousMap E.proj)
      (w : (rebase ι E).total) (u : CollapseComparison.upper E n r),
      v.val = T.forward (1,z.val) ∧ y.val = ((1,z.val.val.1),(s.map v).val) ∧
      w.val = (z.val.val.1,T.back y) ∧ u.val = T.out (1,w) ∧
      g ((rebase ι D).collapse z.val) = insertLayer E n r u
end

section Coordinates
variable {X U V : TopCat.{u}} [CWStructure X] (p : C(U,X)) (q : C(V,X))
  (k l n : ℕ) (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)

abbrev domain (p : C(U,X)) (l m : ℕ) := stage (source p l unitParam) m
abbrev codomain (q : C(V,X)) (k m : ℕ) := stage (bare q k) m

/-- The lift is on the model with the two-point parameter. Its image
in the unparametrized model is required to represent the given class. -/
structure Lift (a : classes (bare p l) (n+k+l)) where
  removeUnit : Maps (tensor (fibreCone p) unitParam) (fibreCone p)
  unit : ∀ z, removeUnit.map (pair (fibreCone p) unitParam (.inl .unit,z)) = z
  b : classes (rebase (inclusion X n) (source p l unitParam)) (n+k+l)
  reduction : Reduction (rebase (inclusion X n) (source p l unitParam))
  plain : Reduction (bare p l)
  supported : ∀ m (v : Maps (stage (sphere (n+k+l)) m)
      (reducedStage (rebase (inclusion X n) (source p l unitParam)) m)),
    b = cls (D := sphere (n+k+l)) (E := FilteredPairing.R _) m v →
    ∃ g : Maps (reducedStage (rebase (inclusion X n) (source p l unitParam)) m)
      (reducedStage (bare p l) m),
      (∀ z, g.map (reduction.e m ((stage (rebase (inclusion X n) (source p l unitParam)) m).collapse z)) =
        plain.e m ((stage (bare p l) m).collapse
          ((O.liftMap (O.liftMap removeUnit l) m).map
            (((rebaseChange (inclusion X n) (source p l unitParam)).forget.iterate m).val z)))) ∧
      a = cls (D := sphere (n+k+l)) (E := FilteredPairing.R _) m (FibreStableCone.comp g v)

abbrev strict (r i : ℤ) (m : ℕ) :=
  PartialMap (domain p l ((-i).toNat+m)) (codomain q k (i.toNat+m)) r

/-- Relate a strict map on the closed column to the cone representative
used by the section tower. The cone on the boundary goes to zero. -/
def Encodes (r i : ℤ) (m : ℕ) (s : strict p q k l r i m)
    (x : localGroup O (source p l unitParam) (target q k) r i) : Prop :=
  let D := source p l unitParam
  let A := localObj D (stepIncl r)
  let c := (-i).toNat+m
  let d := i.toNat+m
  ∃ g : Maps (stage A c) (codomain q k d),
    (∀ w z, ∃ y : (restrict (stage D c) (skeleton X r)).total,
      y.val = atWord D c w z.val ∧
      g.map (atWord A c w (piece D (stepIncl r) z)) = (s.map y).val) ∧
    (∀ w t z, g.map (atWord A c w (edge D (stepIncl r) (t,z))) =
      (codomain q k d).sec (D.proj z.val)) ∧
    x = FibreStableCone.post O (stage A (-i).toNat) (pathIn O q k i)
      (cls (D := stage A (-i).toNat) (E := codomain q k i.toNat) m
        (renameMap (flatten A _ _).symm (flatten (bare q k) _ _).symm g))

def inclusionInt (X : TopCat.{u}) [CWStructure X] (j : ℤ) : C(TopCat.of (skeleton X j),X) := ⟨Subtype.val,continuous_subtype_val⟩
abbrev arr (r : ℤ) : Arrow.{u} := ⟨_,_,FibreThomTower.advance q (r-n)⟩

/-- The output cone is compared to a strict quotient after increasing
both suspension indices by the same amount. Route records each twist
in the connecting morphism. -/
structure Output (r i : ℤ) where
  shift : FilteredPairing.Transport.Change O (arr q n r)
    (FibreThomTower.pos l (i-n)) (FibreThomTower.neg l (i-n))
    (n+k+l+(-i).toNat) (k+i.toNat)
  route : Route O L _ _ _ shift
  project : Maps (cone (O.liftMap (arr q n r).v (k+i.toNat)))
    (atPt (layerSpace (codomain q k i.toNat) n r))
  side : ∀ t z, project.map (cyl _ (t,z)) = (layerSpace (codomain q k i.toNat) n r).point
  centre_eq : ∀ w (x : skeleton X (-(r-n))),
    ∃ y : CollapseComparison.upper (codomain q k i.toNat) n r,
      HEq y.val (atWord (fibreCone q) (k+i.toNat) w (ThomFamily.centre q x.val)) ∧
      project.map ((incl _).map (atWord (arr q n r).V (k+i.toNat) w
        (coneInclusion (plusMap (ThomFamily.pull q (inclusionInt X (-(r-n))))) (.inl x)))) =
        insertLayer _ n r y
  radius_eq : ∀ w t (z : pullTotal q (inclusionInt X (-(r-n)))),
    ∃ y : CollapseComparison.upper (codomain q k i.toNat) n r,
      HEq y.val (atWord (fibreCone q) (k+i.toNat) w (radius q (t,z.val.2))) ∧
      project.map ((incl _).map (atWord (arr q n r).V (k+i.toNat) w
        (coneCylinder (plusMap (ThomFamily.pull q (inclusionInt X (-(r-n))))) (t,.inl z)))) =
        insertLayer _ n r y
  detects : Function.Bijective (FibreStableCone.post O (sphere (n+k+l+(-i).toNat)) project)
  reduction : ∀ m, layerSpace (codomain q k (i.toNat+m)) n r ≃ₜ
    (stage (atPt (layerSpace (codomain q k i.toNat) n r)) m).total
  zero : ∀ z, reduction 0 z = z
  based : ∀ m, reduction m (layerSpace _ n r).point =
    (stage (atPt (layerSpace (codomain q k i.toNat) n r)) m).sec .unit
  lat : ∀ m t z, reduction (m+1) (insertLayer _ n r
    ⟨(codomain q k (i.toNat+m)).latitude (t,z.val),z.property⟩) =
      (stage (atPt (layerSpace (codomain q k i.toNat) n r)) m).latitude
        (t,reduction m (insertLayer _ n r z))

def changedInput {W : TopCat.{u}} (f : C(W,X)) (D : Sectioned X) (m : ℕ)
    (z : (stage (rebase f D) m).total) : (rebase f (stage D m)).total :=
  ⟨((stage (rebase f D) m).proj z,((rebaseChange f D).forget.iterate m).val z),
    (((rebaseChange f D).forget.iterate m).proj z).symm⟩

theorem liftSphere (d c m : ℕ) :
    stage (sphere.{u} d) (c+m) = stage (sphere (d+c)) m := by
  unfold sphere
  rw [flatten,flatten,add_assoc]

/-- Evaluate the section on the lifted collapse, at a common height.
A sign in the chosen bidegree is allowed only together with the
commuting comparison squares and the prescribed total map. -/
def LayerValue {a : classes (bare p l) (n+k+l)} (B : Lift p k l n O a)
    (r i : ℤ) (Q : Output q k l n O L r i) (m : ℕ)
    (g : BasedMap (rebase (inclusion X n) (domain p l ((-i).toNat+m))).reduced
      (layerSpace (codomain q k (i.toNat+m)) n r))
    (y : (FibreThomTower.diagram O L q l).E (r-n) (i-n)) : Prop :=
  let c := (-i).toNat+m
  let D := rebase (inclusion X n) (source p l unitParam)
  let A := sphere (n+k+l+(-i).toNat)
  let Z := atPt (layerSpace (codomain q k i.toNat) n r)
  ∀ v : Maps (stage (sphere (n+k+l)) c) (reducedStage D c),
    B.b = cls (D := sphere (n+k+l)) (E := FilteredPairing.R D) c v →
    ∃ f : Maps (reducedStage D c) (stage Z m),
      (∀ z, f.map (B.reduction.e c ((stage D c).collapse z)) =
        Q.reduction m (g ((rebase (inclusion X n) (domain p l c)).collapse
          (changedInput (inclusion X n) (source p l unitParam) c z)))) ∧
      FibreStableCone.post O A Q.project (Q.shift.middle y) =
        cls (D := A) (E := Z) m
          (renameMap (liftSphere (n+k+l) (-i).toNat m) rfl (FibreStableCone.comp f v))

open FibreThomTower in
structure DiskInsertion (b : ℤ) (d : ℕ) (c : CellAt X d) where
  cell : Square (ThomFamily.pull (ThomFamily.pull q (chart d c))
    (show C(TopCat.of (Set.univ : Set (disk d)), disk d) from ⟨Subtype.val,continuous_subtype_val⟩))
    (ThomFamily.pull q (inclusionInt X (-(-(d : ℤ)))))
  cellBase : ∀ z, (cell.base z).val = chart d c z.val
  cellTotal : ∀ z, (cell.total z).val.2 = z.val.2.val.2
  face : Square (ThomFamily.pull (ThomFamily.pull q (chart d c))
    (show C(TopCat.of (rim d), disk d) from ⟨Subtype.val,continuous_subtype_val⟩))
    (ThomFamily.pull q (inclusionInt X (-(-(d : ℤ)+1))))
  faceBase : ∀ z, (face.base z).val = chart d c z.val
  faceTotal : ∀ z, (face.total z).val.2 = z.val.2.val.2
  send : Maps (cone (O.liftMap (sub (ThomFamily.pull q (chart d c))
      (Set.subset_univ (rim d))) (neg l (-↑d-b))))
    (cone (O.liftMap (advance q (-↑d)) (neg l (-↑d-b))))
  base : ∀ z, send.map ((incl _).map z) =
    (incl _).map ((O.liftMap (ptMap cell.map) (neg l (-↑d-b))).map z)
  side : ∀ t z, send.map (cyl _ (t,z)) =
    cyl _ (t,(O.liftMap (ptMap face.map) (neg l (-↑d-b))).map z)

structure Model (a : classes (bare p l) (n+k+l))
    (S : SectionTower O P L p q k l unitParam) (T : FibreThomTower.ThomTower O L q l)
    (M : TOP05.Couples.Comparison S.C (translate T.couple n)) where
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
  sign : ℤ → ℤ → ℤ
  unitSign : ∀ r i, sign r i = 1 ∨ sign r i = -1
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
    ∃ g, (transport.run ((-i).toNat+m) (i.toNat+m)).formula n r s g ∧
    LayerValue p q k l n O L lift r i (out r i) m g
      (sign r i • th.e (r-n) (i-n) (M.g r i x))
end Coordinates

section
variable {X U V : TopCat.{u}} [CWStructure X] (p : C(U,X)) (q : C(V,X)) (k l n : ℕ)

structure Geometric (a : classes (bare p l) (n+k+l)) where
  O : Operations.{u}
  P : Precomposition O
  L : Cancellation O
  S : SectionTower O P L p q k l unitParam
  T : FibreThomTower.ThomTower O L q l
  M : TOP05.Couples.Comparison S.C (translate T.couple n)
  s : letI := O.group (bare p l) (bare q k) ∅
      S.T.A 0 ≃+ Stable (bare p l) (bare q k) ∅
  t : letI := O.group (sphere (n+k+l)) (FilteredPairing.R (bare q k)) ∅
      T.target.A (0-n) ≃+ classes (bare q k) (n+k+l)
  F : letI := O.group (bare p l) (bare q k) ∅
      letI := O.group (sphere (n+k+l)) (FilteredPairing.R (bare q k)) ∅
      Stable (bare p l) (bare q k) ∅ →+ classes (bare q k) (n+k+l)
  evaluates : CollapseDualitySpec.evaluates _ _ _ a F
  square : ∀ r x, F (s (S.T.f r 0 x)) = t (T.target.f (r-n) (0-n) (M.f r 0 x))
  model : Model p q k l n O P L a S T M
end

def existence : Prop :=
  ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
    (n : ℕ) (z : PDSpec.Absolute X n), PDSpec.finiteComplex.{u,u} X n z →
    ∀ (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ a : classes (bare p l) (n+k+l), Nonempty (Geometric p q k l n a)
end IndexGeometry.TOP08.CollapseComparison
