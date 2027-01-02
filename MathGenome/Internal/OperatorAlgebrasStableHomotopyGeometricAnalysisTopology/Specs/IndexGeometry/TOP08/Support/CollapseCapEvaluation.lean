import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseCap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseCapProductCells
noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open TOP05.Couples P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CollapseDualitySpec CollapseOrientationSpec CollapseComparison
open CategoryTheory CellPages.SectionIncidence
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
open CellPages JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical TensorProduct
section
variable (O : Operations.{u}) {b : ℤ} (M : CellPages.Coordinates (mapsAt O p q k l b))
abbrev withThomSites (e : ∀ x, thomAt O q l b x ≃+ M.sys.F x) :
    CellPages.Coordinates (thomAt O q l b) where
  sys := M.sys
  atSite := e
  constant := M.constant
  frame := M.frame
  parallel := M.parallel
end
def reindexE (T : Couple.{u}) {r i s j : ℤ} (hr : r = s) (hi : i = j) :
    T.E r i ≃+ T.E s j := by
  subst s j
  exact AddEquiv.refl _
abbrev liftSource [CWStructure X] (p : C(U,X)) (l n : ℕ) :=
  rebase (CollapseComparison.inclusion X n) (source p l unitParam)
namespace EvaluationSpec
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
    (G : Geometric p q k l n a)

def supported (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (hp : Spherical p k) (op : Orientation p k)
    (C : Data (bundle n z h p k hp op) n) (c : PDSpec.cycles (X := sk X n) ∅ n) : Prop :=
  let f := CollapseComparison.inclusion X n
  let D := liftSource p l n
  ∃ (_lc : LocallyCompactSpace (sk X n)) (fin : FiniteCW (sk X n)) (sph : Spherical (pull p f) k) (o : Orientation (pull p f) k),
  let Q : Oriented k := ⟨_,_,pull p f,fin,sph,o⟩
  ThomSuspensionSpec.positive Q (bundle n z h p k hp op) (ThomFamily.comparison p f) ∧
  ∃ (B : Data Q n) (R : Reduction (family (pull p f) l)) (m : ℕ)
    (v : Maps (stage (sphere (n+k+l)) m) (reducedStage D m))
    (g : Maps (reducedStage D m) (reducedStage (family (pull p f) l) m)),
    B.thom = C.thom ∧ B.src.gen = C.src.gen ∧
    G.model.lift.b = cls (D := sphere (n+k+l)) (E := FilteredPairing.R D) m v ∧
    (∀ y, ∃ t : (stage (family (pull p f) l) m).total,
      (stage (family (pull p f) l) m).proj t = (stage D m).proj y ∧
      (((coneChange p f).iterate l).iterate m).down t =
        (G.O.liftMap (G.O.liftMap G.model.lift.removeUnit l) m).map
          (((rebaseChange f (source p l unitParam)).forget.iterate m).val y) ∧
      g.map (G.model.lift.reduction.e m ((stage D m).collapse y)) =
        R.e m ((stage (family (pull p f) l) m).collapse t)) ∧
    image B l m (FibreStableCone.comp g v) = PDSpec.cls c

def contraction [Finite (Σ j, Cell X j)] {j d : ℕ} (e : j+d=n)
    (ω : ∀ t, DiskOrientation.{u} t) (A : Ab.{u})
    (v : (CCell (emptyPair X)).X j →+ A) (c : PDSpec.cycles (X := sk X n) ∅ n) :
    A ⊗[ℤ] (CCell (emptyPair X)).X d :=
  letI := ProductSpec.cellList X j
  letI := ProductSpec.cellList X d
  ∑ a : CellAt X j, ∑ b : CellAt X d, productDegrees ω e G.model.d₁ G.model.d₂ c a b •
    (v (DeckSpec.diskClass (emptyPair X) j a (ω j)) ⊗ₜ[ℤ]
      DeckSpec.diskClass (emptyPair X) d b (ω d))

def calculation : Prop :=
    ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
      (n : ℕ) (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
      (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (hp : Spherical p k) (hq : Spherical q l)
      (op : Orientation p k) (oq : Orientation q l),
      let D := bundle n z h p k hp op
      ∀ (C : Data D n), compatible C →
      ∀ (a : Collapse D n l) (w : PDSpec.cycles (X := X) ∅ n),
      (PDSpec.cls w = z ∨ PDSpec.cls w = -z) →
      PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w) → Normalized C l a (PDSpec.cls w) →
      ∀ (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r) (hs : r ≤ n),
      letI : Finite (Σ j, Cell X j) := h.1
      let j := r.toNat
      let d := ((n : ℤ)-r).toNat
      let b := r-i
      ∃ (M : CellPages.Coordinates (mapsAt G.O p q k l b))
        (A : Coefficients p q k l G.O G.P op b M.sys)
        (sites : ∀ x, thomAt G.O q l b x ≃+ M.sys.F x)
        (ω : ∀ t, DiskOrientation.{u} t)
        (co : CoLayers G.O G.P p q k l b G.L G.S M ω)
        (ch : ChLayers G.O q l b G.L G.T (withThomSites G.O M sites) ω)
        (s ε : ℤˣ),
        A.co = M.atSite ∧ mapTransport G.O G.P p q k l b M ∧
        thomTransport G.O q l b (withThomSites G.O M sites) ∧
        (∀ t, co.product t = (G.model.disks b).product t) ∧
        (∀ t c y, ch.coords t ((G.model.split b t).symm (Pi.single c y)) =
          M.frame (point t c) (ch.shift t c y) ⊗ₜ[ℤ] DeckSpec.diskClass (emptyPair X) t c (ω t)) ∧
        ∀ x, Z G.S.C 1 r i x →
          let v := co.coords j (reindexE G.S.C (show r = ↑j by unfold j; omega)
            (show i = ↑j-b by unfold j b; omega) x)
          let y : M.constant ⊗[ℤ] (CCell (emptyPair X)).X d := ch.coords d (reindexE G.T.couple
            (show r-n = -↑d by unfold d; omega) (show i-n = -↑d-b by unfold d b; omega)
            (G.M.g r i x))
          coD (CCell (emptyPair X)) M.constant j (j+1) v = 0 ∧
          ∃ (c : PDSpec.cycles (X := sk X n) ∅ n) (u : PDSpec.cycles (X := X) ∅ n),
            supported G z h hp op C c ∧
            u.val = ((P202Specs.SingularChains.chainMap ℤ ℤ
              (TopCat.ofHom (CollapseComparison.inclusion X n))).f n).hom c.val ∧
            PDSpec.cls u = ε • PDSpec.cls w ∧
            y - s • contraction G (show j+d=n by unfold j d; omega) ω M.constant v c ∈
              (chD (CCell (emptyPair X)) M.constant (d+1) d).range
end EvaluationSpec
end IndexGeometry.TOP08.CollapseCap
