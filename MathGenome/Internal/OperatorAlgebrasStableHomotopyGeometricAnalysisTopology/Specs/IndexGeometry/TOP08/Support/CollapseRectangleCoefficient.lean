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
open CellPages JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical TensorProduct
namespace CoefficientSpec
open RectangleSpec FibreStableCone JointGeometry.Spectra.Specs

variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {r : ℤ}
  {u : CellAt X r.toNat} {t : CellAt X ((n:ℤ)-r).toNat}

def fixedLabel (i : ℤ) (m : ℕ) (Z : Label G u t) :
    Maps (S n k l i m) (M G i m u t) where
  map := ⟨tag (G := G) (r := r) (i := i) (m := m) u t Z,
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩
  «over» _ := rfl
  based _ := Quot.sound ⟨.inr rfl,.inr rfl⟩
  vanishes _ h := h.elim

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
        (charts : DiskCoordinates.Charts.{u})
        (action : ∀ j c, DiskCoordinates.DiskAction charts G.O G.P G.L p q k l b j c)
        (σ : ℕ → ℤˣ) (R : RectangleModel G r i),
        A.co = M.atSite ∧ mapTransport G.O G.P p q k l b M ∧
        thomTransport G.O q l b (withThomSites G.O M sites) ∧
        (∀ t, co.product t = (G.model.disks b).product t) ∧
        (∀ t c y, ch.coords t ((G.model.split b t).symm (Pi.single c y)) =
          M.frame (point t c) (ch.shift t c y) ⊗ₜ[ℤ] DeckSpec.diskClass (emptyPair X) t c (ω t)) ∧
        σ 0 = 1 ∧
        (∀ j x c, co.coords j x (DeckSpec.diskClass (emptyPair X) j c (ω j)) =
          (σ j)⁻¹ • M.frame (point j c) (M.atSite (point j c)
            ((action j c).shift ((G.model.disks b).product j x c)))) ∧
        R.base = A.base ∧ Factors R ∧
        ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ β : ℤˣ,
        ∀ (u : CellAt X j) (v : diskCo G.O p q k l b j u),
          let x := (column G r i hr).symm (Pi.single u v)
          ∀ s : strict p q k l r i m, concentrated u s →
          Encodes p q k l G.O r i m s ((G.model.localIso r i).iso.symm (G.model.sec.e r i x)) →
          ∀ (t : CellAt X d) (g : Maps (RectangleSpec.M G i m u t)
            (stage (projectedTarget q k n r i) m)), outgoing R u t s g →
          ∀ Z : Label G u t,
            let y := (projectOutput G r i).symm
              (cls (D := sphere (n+k+l+(-i).toNat)) (E := projectedTarget q k n r i) m
                (comp g (fixedLabel (r := r) i m Z)))
            let y' := reindexE G.T.couple (show r-n = -↑d by unfold d; omega)
              (show i-n = -↑d-b by unfold d b; omega) y
            M.frame (point d t) (ch.shift d t (G.model.split b d y' t)) =
              (β : ℤ) • M.frame (point j u) (M.atSite (point j u) ((action j u).shift v))
end CoefficientSpec
end IndexGeometry.TOP08.CollapseCap
