import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseRectangleMaps
noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open TOP05.Couples P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CollapseDualitySpec CollapseOrientationSpec CollapseComparison
open CategoryTheory CellPages.SectionIncidence
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}

namespace TransportSpec
open RectangleSpec
open CellPages FibreStableCone JointGeometry.Spectra.Specs JointTopology.CellComparison
open scoped Classical unitInterval
abbrev Twice (D : Sectioned X) (a c : ℕ) := stage (stage D a) c

def words (D : Sectioned X) {a c : ℕ} (w : Word c) (v : Word a) (z : D.total) :=
  atWord (stage D a) c w (atWord D a v z)

abbrev Writes (p : C(U,X)) (D : Sectioned X) (a c : ℕ) :=
  ∀ x, Maps (Twice (F p x) a c) (site (Twice D a c) x)

def Correct {D : Sectioned X} {a c : ℕ}
    (j : (fibreCone p).total → D.total) (e : Writes p D a c) : Prop :=
  ∀ x, (∃ r : Maps (site (Twice D a c) x) (Twice (F p x) a c),
    comp r (e x) = ident _ ∧ comp (e x) r = ident _) ∧
  ∀ (w : Word c) (v : Word a),
    let h := fun z => ((e x).map (words (F p x) w v z)).val.2
    h ((F p x).sec .unit) = words D w v (j ((fibreCone p).sec x)) ∧
    h (coneInclusion (plusMap (atPoint p x)) (.inl .unit)) = words D w v (j (centre p x)) ∧
    ∀ t (z : fibre p x), h (coneCylinder (plusMap (atPoint p x)) (t,.inl z)) =
      words D w v (j (radius p (t,z.val)))

def Agrees {D : Sectioned X} {a c : ℕ} (e : Writes p D a c) (O : Operations.{u})
    {x y : X} (M : Maps (site (Twice D a c) x) (site (Twice D a c) y)) : Prop :=
  ∀ (γ : Path x y) (v : Square (atPoint p x) (atPoint p y)), Along p γ v →
    Track (comp M (e x)) (comp (e y) (O.liftMap (O.liftMap (ptMap v.map) a) c))

def Compatible {D : Sectioned X} {a c : ℕ} (e : Writes p D a c) : Prop :=
  ∀ (O : Operations.{u}) {Y : TopCat.{u}} [LocallyCompactSpace Y]
    {f g : C(Y,X)} (K : f.Homotopy g) (y : Y),
    let E := Twice D a c
    (∀ (L : Leg E K) (M : Maps (site E (f y)) (site E (g y))),
      (∀ z, (M.map z).val.2 = (L.finish.map ⟨(y,z.val.2),z.property⟩).val.2) →
      Agrees e O M) ∧
    (∀ {g' : C(Y,X)} {H : f.Homotopy g'} {B : Sectioned X} (T : Travel H K B E)
      (M : Maps (site E (g y)) (site E (f y))),
      (∀ z, (M.map z).val.2 = T.back ⟨((1,y),z.val.2),(K.apply_one y).trans z.property⟩) →
      Agrees e O M)

def transport : Prop :=
  ∀ {X U : TopCat.{u}} [CWStructure X] {p : C(U,X)} {k : ℕ},
    Spherical p k → Orientation p k → ∀ a c,
    (∃ e : Writes p (fibreCone p) a c, Correct id e ∧ Compatible e) ∧
    (∃ e : Writes p (tensor (fibreCone p) unitParam) a c,
      Correct (fun z => pair _ unitParam (.inl .unit,z)) e ∧ Compatible e)

def middle : Prop :=
  ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X] [Finite (Σ j, Cell X j)]
    {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
    {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)
    (r i : ℤ), Spherical p k → Spherical q l → Orientation p k → Orientation q l →
    0 ≤ r → r ≤ n → ∀ (R : RectangleModel G r i) (m : ℕ),
    ∃ e : Writes q (fibreCone q) k (i.toNat+m), Correct id e ∧
    ∀ (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat) (Z : Label G u t),
      let E := codomain q k (i.toNat+m)
      let T := G.model.transport.run ((-i).toNat+m) (i.toNat+m)
      ∀ M : Maps (site E (point _ u)) (site E (point _ t)),
      (∀ z, ∃ (w : Graph (Y := TopCat.of (I × sk X n)) G.model.K.toContinuousMap E.proj)
          (b : (rebase (CollapseComparison.inclusion X n) E).total)
          (h : chart _ t Z.val.2.2 = E.proj (T.out (1,b))),
        w.val = ((1,Z.val.1),(R.front m u).put Z.val.2.1 z) ∧
        b.val = (Z.val.1,T.back w) ∧
        M.map z = (R.rear m t).get Z.val.2.2 (T.out (1,b)) h) → Agrees e G.O M

end TransportSpec
end IndexGeometry.TOP08.CollapseCap
