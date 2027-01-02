import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DiagonalRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ConnectiveK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Telescope

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.CentralSpec
open ConvolutionSpec OrthogonalSpec ConfigurationSpec PermutationSpec SymmetricSpec DiagonalSpec ConnectiveSpec

abbrev model (a : Action) (v : IsSpectrum (diagram a)) : Sim :=
  U.obj (⟨diagram a,v⟩ : Sp.{0})

def Represents {a : Action} {v : IsSpectrum (diagram a)}
    (r : SymRing (model a v)) (z : PiK a v 2) (b : Rep 2) (x : ClassMap (model a v)) : Prop :=
  Lift a v 2 b z ∧
  (∀ q s t, ev (A := level 1) (x.val q s) t = b (fun j => time (s j) t)) ∧
  (∀ q n s y, r.pair q 1 n (x.val q s) y =
    (model a v).act (perm q (swapBlocks 1 n)) (r.pair q n 1 y (x.val q s))) ∧
  ∃ L, Laws r x L

def representatives : Prop :=
  ∃ (a : Action) (v : IsSpectrum (diagram a)) (m : Mult a v) (r : SymRing (model a v))
    (B : Test), AssemblySpec.Models a ∧ Comparison B ∧ Polynomial a v m B ∧
    (∀ i j x y, atLabel (m.pair i j x y) = productAt x y) ∧
    (∀ q i j x y t, ev (A := level (i+j)) (r.pair q i j x y) t =
      m.pair i j (ev (A := level i) x t) (ev (A := level j) y t)) ∧
    positive (model a v) ∧
    (∀ i, 0 < i → P202Specs.Topology.IsWeakHomotopyEquivalence
      (adjoint ((spectrum a v).obj.structureMap i)).hom) ∧
    (∃ m' : OrthRing (⟨diagram a,v⟩ : Sp.{0}), m'.toPairing = m ∧
      ∀ q t, ev (A := level 0) (r.one q) t = m'.one) ∧
    ∃ (g : C(BottSpec.S2,ConnectiveSpec.D)) (u : PiK a v 2) (b d : Rep 2)
      (x y : ClassMap (model a v)),
      B _ BottSpec.beta g ∧ g ∞ = ConnectiveSpec.D.point ∧
      (∀ w, b w = asPath (g (square (w 0) (w 1))) (w 2)) ∧
      Represents r u b x ∧ Represents r (-u) d y

open CategoryTheory.Limits TelescopeSpec TriangleSpec

/-- The geometric comparison criterion for the telescope, with a single
choice of homotopy functors for all diagrams and all cocones. -/
def comparisonCriterion : Prop :=
  ∀ [Preadditive H.{0}], ∃ P : ℤ → H.{0} ⥤ AddCommGrpCat.{0},
    (∀ j, Nonempty (L ⋙ P j ≅ Sequential.stableGroupFunctor j)) ∧
    ∀ (F : TelescopeSpec.J.{0} ⥤ H.{0}) (c d : Cocone F), Tel F c →
      (∀ j, Nonempty (IsColimit ((P j).mapCocone d))) →
      ∃ e : c.pt ≅ d.pt, ∀ i, c.ι.app i ≫ e.hom = d.ι.app i


/-- Degree d at stage i has numerator degree d+2i in the polynomial
ring. The Laurent coefficient always uses the original positive generator. -/
def numerator (d : ℤ) (i : ℕ) (x : ℤ) : Prop :=
  (0 ≤ d + 2 * (i : ℤ) ∧ Even d) ∨ x = 0

def fractions : Prop :=
  ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
    let value := fun (i : ℕ) (x : ℤ) => ε ^ i * x
    (∀ x, value 0 x = x) ∧
    (∀ i x, value (i+1) (ε*x) = value i x) ∧
    (∀ i j x y, value (i+j) (x*y) = value i x * value j y) ∧
    (∀ d z, (∃ i x, numerator d i x ∧ value i x = z) ↔ Even d ∨ z = 0) ∧
    (∀ i j x y, value i x = value j y ↔
      ∃ k : ℕ, i ≤ k ∧ j ≤ k ∧ ε^(k-i)*x = ε^(k-j)*y) ∧
    (∀ d e i j x y, numerator d i x → numerator e j y →
      numerator (d+e) (i+j) (x*y)) ∧
    (numerator (-2) 1 1 ∧ value 0 ε * value 1 1 = 1)

/-- Coordinates for the homotopy cocone in degree d. -/
def signedColimit : Prop :=
  ∀ (d ε : ℤ), ε = 1 ∨ ε = -1 →
  ∀ (F : TelescopeSpec.J.{0} ⥤ AddCommGrpCat.{0}) (c : Cocone F)
    (a : ∀ i, F.obj i →+ ℤ) (b : c.pt →+ ℤ),
    (∀ i, Function.Injective (a i) ∧
      ∀ x, x ∈ Set.range (a i) ↔ numerator d i.down x) →
    Function.Injective b →
    (∀ z, z ∈ Set.range b ↔ Even d ∨ z = 0) →
    (∀ i x, b (c.ι.app i x) = ε ^ i.down * a i x) →
    Nonempty (IsColimit c)

def signedComparison : Prop :=
  ∀ [Preadditive H.{0}], ∃ P : ℤ → H.{0} ⥤ AddCommGrpCat.{0},
    (∀ j, Nonempty (L ⋙ P j ≅ Sequential.stableGroupFunctor j)) ∧
    ∀ (F : TelescopeSpec.J.{0} ⥤ H.{0}) (c : Cocone F), Tel F c →
    ∀ (Y : H.{0}) (w : ∀ i, F.obj i ⟶ Y) (ε : ℤ), ε = 1 ∨ ε = -1 →
    (∀ i, F.map (step i) ≫ w (next i) = w i) →
    (∀ d, ∃ (a : ∀ i, (P d).obj (F.obj i) →+ ℤ) (b : (P d).obj Y →+ ℤ),
      (∀ i, Function.Injective (a i) ∧
        ∀ x, x ∈ Set.range (a i) ↔ numerator d i.down x) ∧
      Function.Injective b ∧
      (∀ z, z ∈ Set.range b ↔ Even d ∨ z = 0) ∧
      ∀ i x, b ((P d).map (w i) x) = ε ^ i.down * a i x) →
    ∃ e : c.pt ≅ Y, ∀ i, c.ι.app i ≫ e.hom = w i

end IndexGeometry.TOP05.CentralSpec
namespace IndexGeometry.TOP05.CentralSpec
open ConvolutionSpec OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec

/-- Loop coordinates are numbered from innermost to outermost. -/
def iter : ℕ → BasedSpace.{0} → BasedSpace.{0}
  | Nat.zero, Y => Y
  | Nat.succ n, Y => iter n (loops Y)

def run : ∀ (n : ℕ) (Y : BasedSpace.{0}), iter n Y → (Fin n → I) → Y
  | Nat.zero, _, x, _ => x
  | Nat.succ n, Y, x, t => asPath (run n (loops Y) x (fun i => t i.succ)) (t 0)

abbrev space (A : Sp.{0}) (k : ℕ) := iter (k*3) (A.val.level (k+k))

def times {k : ℕ} {q : Deg} (s : Args k q) (t : PermutationSpec.D q) :
    Fin (k*3) → I :=
  fun i => time (s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) t

def levelComparison : Prop :=
  ∀ (A : Sp.{0}) (k : ℕ), SSet.KanComplex (sing (space A k)) ∧
  ∃ E : ∀ p, (sing (space A k)).obj p ≃ DiagonalSpec.Level (U.obj A) k p,
    (∀ p, E p ((singularLevel (space A k)).pt p) = pt (U.obj A) k p) ∧
    (∀ p q (f : p ⟶ q) x, rest f (E p x) = E q ((sing (space A k)).map f x)) ∧
    ∀ p x q (f : p ⟶ q) s t,
      ev (A := A.val.level (k+k)) ((E p x).ev q f s) t =
        run (k*3) (A.val.level (k+k)) (ev (A := space A k) x (t.map f.unop)) (times s t)
end IndexGeometry.TOP05.CentralSpec
namespace IndexGeometry.TOP05.CentralSpec
open ConvolutionSpec OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec

open Opposite KTheoryFoundations.Topology
open scoped Simplicial
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

def diagonalLevel (R : Sim) (k : ℕ) : Based.{0} where
  obj := {
    obj := DiagonalSpec.Level R k
    map := fun f => TypeCat.ofHom (rest (R := R) (a := k) f)
    map_id := by
      intro p
      ext x q f s
      change x.ev q (𝟙 p ≫ f) s = _
      rw [Category.id_comp]
      rfl
    map_comp := by
      intro p q r f g
      ext x t h s
      change x.ev t ((f ≫ g) ≫ h) s = _
      rw [Category.assoc]
      rfl }
  pt := pt R k
  nat := by intros; rfl

def advance {R : Sim} (L : DiagonalSpec.Data R) {k : ℕ} {q : Deg}
    (y : DiagonalSpec.Level R k q) (s : Edge q) : DiagonalSpec.Level R (k+1) q :=
  L.act (finRotate (k+1)) (L.mul y (L.unit q s))

/-- The underlying sequential spectrum and localization map, including
the precise position of the new coordinate in the adjoint structure maps. -/
def sequentialModel : Prop :=
  ∃ (F : Sim ⥤ Seq.{0})
    (e : ∀ (R : Sim) k, SSet.toTop.obj (R.level k).obj ≃ₜ (F.obj R).obj.stage k),
    realizesLevels F ∧
    (∀ R k, e R k (vertex ((R.level k).pt (op ⦋0⦌))) = ((F.obj R).obj.stage k).point) ∧
    (∀ R k q (y : (R.level k).obj.obj q) (t : PermutationSpec.D q) (s : Edge q),
      asPath (adjoint ((F.obj R).obj.structureMap k) (e R k (realizationChart y t))) (time s t) =
        e R (k+1) (realizationChart (R.act ⟨_,.susp s⟩ y) t)) ∧
    ∀ (R : Sim) (r : SymRing R) (x : ClassMap R) (L : DiagonalSpec.Data R), Laws r x L →
    ∃ (Z : Seq.{0}) (j : F.obj R ⟶ Z)
      (u : ∀ k, SSet.toTop.obj (diagonalLevel R k).obj ≃ₜ Z.obj.stage k),
      (∀ k, u k (vertex ((diagonalLevel R k).pt (op ⦋0⦌))) = (Z.obj.stage k).point) ∧
      (∀ k q (y : (diagonalLevel R k).obj.obj q) (t : PermutationSpec.D q) (s : Edge q),
        asPath (adjoint (Z.obj.structureMap k) (u k (realizationChart y t))) (time s t) =
          u (k+1) (realizationChart (X := (diagonalLevel R (k+1)).obj) (advance L y s) t)) ∧
      ∀ k q (y : (R.level k).obj.obj q) (t : PermutationSpec.D q),
        j.hom.level k (e R k (realizationChart y t)) =
          u k (realizationChart (X := (diagonalLevel R k).obj) (L.loc y) t)

def diagonalFibrant : Prop :=
  ∀ (A : Sp.{0}) (k : ℕ), SSet.KanComplex (diagonalLevel (U.obj A) k).obj

end IndexGeometry.TOP05.CentralSpec
namespace IndexGeometry.TOP05.CentralSpec
open ConvolutionSpec OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec
open CategoryTheory.Limits Opposite KTheoryFoundations.Topology
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
def evaluateLoop (Y : BasedSpace.{0}) : BasedMap (suspension (loops Y)) Y := by
  refine suspDesc ⟨fun p => asPath p.2 p.1,?_⟩ ?_
  · exact (show Continuous (fun p : Path Y.point Y.point × I => p.1 p.2) from
      continuous_eval).comp continuous_swap
  · rintro ⟨s,z⟩ (h|h|h)
    · exact (congrArg (asPath z) h).trans (Path.source _)
    · exact (congrArg (asPath z) h).trans (Path.target _)
    · change z = _ at h
      subst z
      rfl


def expandCube (d n : ℕ) (Y : BasedSpace.{0}) :
    CubicalLoop (d+2) (iter n Y) → CubicalLoop (d+n+2) Y := by
  induction n generalizing Y with
  | zero => exact id
  | succ n ih => exact fun a => mapLoop (evaluateLoop Y) (suspendLoop (ih (loops Y) a))

open scoped Simplicial in
def topLevel (R : Sim) (k : ℕ) : BasedSpace.{0} :=
  based (SSet.toTop.obj (diagonalLevel R k).obj) (vertex ((diagonalLevel R k).pt (op ⦋0⦌)))

/-- The stage with index k in stable degree d+2-k has numerator degree d+2+k.
The class is taken at level 2k of A via the stable colimit inclusion. -/
def Computes (A : Sp.{0}) (k : ℕ) (w : BasedMap (topLevel (U.obj A) k) (space A k)) : Prop :=
      P202Specs.Topology.IsWeakHomotopyEquivalence w.hom ∧
      (∀ p (y : (diagonalLevel (U.obj A) k).obj.obj p) (t : PermutationSpec.D p) s,
        run (k*3) (A.val.level (k+k)) (w (realizationChart y t)) (times s t) =
          ev (A := A.val.level (k+k)) ((show DiagonalSpec.Level _ _ _ from y).ev p (𝟙 p) s) t) ∧
      ∀ d : ℕ,
        let j : ℤ := (d+k+2 : ℕ)
        let B := stablePiDiagram (restrict A).obj j
        ∃ e : Additive (Spaces.pi (d+2) (topLevel (U.obj A) k)) ≃+
            ↥(Sequential.stableGroup (restrict A) j),
          ∀ a : CubicalLoop (d+2) (topLevel (U.obj A) k),
            ∃ b : B.obj (k+k),
              HEq (Additive.ofMul (Quotient.mk' (expandCube d (k*3) (A.val.level (k+k))
                (mapLoop w a)))) b ∧ colimit.ι B (k+k) b = e (Additive.ofMul (Quotient.mk' a))

def stageGroups : Prop :=
  ∀ (A : Sp.{0}), (∀ i, 0 < i → P202Specs.Topology.IsWeakHomotopyEquivalence
    (adjoint ((restrict A).obj.structureMap i)).hom) →
  ∀ k, 0 < k →
    ∃ w : BasedMap (topLevel (U.obj A) k) (space A k),
      Computes A k w
end IndexGeometry.TOP05.CentralSpec
namespace IndexGeometry.TOP05.CentralSpec
open ConvolutionSpec OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec Opposite
open KTheoryFoundations.Topology
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
abbrev Blocks (n : ℕ) := Fin n → Fin 3 → I
abbrev DiagramPoint (A : Sp.{0}) (n : ℕ) := Blocks n → A.val.level (n+n)
abbrev CubeClass (A : Sp.{0}) := (Fin 3 → I) → A.val.level 1

def ringPower {A : Sp.{0}} (m : OrthRing A) (b : CubeClass A) :
    ∀ n, Blocks n → A.val.level n :=
  Nat.rec (motive := fun n => Blocks n → A.val.level n) (fun _ => m.one)
    (fun n ih s => m.pair n 1 (ih (s ∘ Fin.castSucc)) (b (s (Fin.last n))))

def view {A : Sp.{0}} {k : ℕ} (w : BasedMap (topLevel (U.obj A) k) (space A k))
    {p : Deg} (y : DiagonalSpec.Level (U.obj A) k p) (t : PermutationSpec.D p) :
    DiagramPoint A k :=
  fun s => run (k*3) (A.val.level (k+k))
    (w (realizationChart (X := (diagonalLevel (U.obj A) k).obj) y t))
    (fun i => s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

def combine {A : Sp.{0}} (m : OrthRing A) {a c : ℕ}
    (y : DiagramPoint A a) (z : DiagramPoint A c) : DiagramPoint A (a+c) :=
  fun s => A.val.act (permutation (shuffle a a c c))
    (m.pair _ _ (y (s ∘ Fin.castAdd c)) (z (s ∘ Fin.natAdd a)))

def rotatePoint {A : Sp.{0}} {a c : ℕ} (e : E a c) (y : DiagramPoint A a) :
    DiagramPoint A c :=
  fun s => A.val.act (permutation (block e e)) (y (s ∘ e))

def insertPoint {A : Sp.{0}} (m : OrthRing A) (b : CubeClass A) {k : ℕ}
    (z : A.val.level k) : DiagramPoint A k :=
  fun s => m.pair k k (ringPower m b k s) z

def agrees {A : Sp.{0}} (m : OrthRing A) (r : SymRing (U.obj A))
    (b : CubeClass A) (x : ClassMap (U.obj A)) : Prop :=
  (∀ q t, ev (A := A.val.level 0) (r.one q) t = m.one) ∧
  (∀ q i j y z t, ev (A := A.val.level (i+j)) (r.pair q i j y z) t =
    m.pair i j (ev (A := A.val.level i) y t) (ev (A := A.val.level j) z t)) ∧
  ∀ q s t, ev (A := A.val.level 1) (x.val q s) t = b (fun i => time (s i) t)

def Formula {A : Sp.{0}} (m : OrthRing A) (b : CubeClass A)
    (L : DiagonalSpec.Data (U.obj A))
    (w : ∀ k, BasedMap (topLevel (U.obj A) k) (space A k)) : Prop :=
  (∀ a c p (y : DiagonalSpec.Level (U.obj A) a p) (z : DiagonalSpec.Level (U.obj A) c p) t,
    view (w (a+c)) (L.mul y z) t = combine m (view (w a) y t) (view (w c) z t)) ∧
  (∀ k p (y : ((U.obj A).level k).obj.obj p) t,
    view (w k) (L.loc y) t = insertPoint m b (ev (A := A.val.level k) y t)) ∧
  (∀ a c p (e : E a c) (y : DiagonalSpec.Level (U.obj A) a p) t,
    view (w c) (L.act e y) t = rotatePoint e (view (w a) y t)) ∧
  ∀ k p (y : DiagonalSpec.Level (U.obj A) k p) s t,
    view (w (k+1)) (advance L y s) t = rotatePoint (finRotate (k+1))
      (combine m (view (w k) y t) (insertPoint m b (A.val.act (circle 0 (time s t)) m.one)))

def interpret {A : Sp.{0}} {k : ℕ} (w : BasedMap (topLevel (U.obj A) k) (space A k))
    (y : topLevel (U.obj A) k) : DiagramPoint A k :=
  fun s => run (k*3) (A.val.level (k+k)) (w y)
    (fun i => s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

def RealizedStep {A : Sp.{0}} (m : OrthRing A) (b : CubeClass A)
    (L : DiagonalSpec.Data (U.obj A))
    (w : ∀ k, BasedMap (topLevel (U.obj A) k) (space A k)) : Prop :=
  ∀ k, ∃ g : BasedMap (suspension (topLevel (U.obj A) k)) (topLevel (U.obj A) (k+1)),
    (∀ p (y : (diagonalLevel (U.obj A) k).obj.obj p) (t : PermutationSpec.D p) (s : Edge p),
      g (suspMk _ (time s t) (realizationChart y t)) =
        realizationChart (X := (diagonalLevel (U.obj A) (k+1)).obj) (advance L y s) t) ∧
    ∀ y s, interpret (w (k+1)) (g (suspMk _ s y)) =
      rotatePoint (finRotate (k+1)) (combine m (interpret (w k) y)
        (insertPoint m b (A.val.act (circle 0 s) m.one)))

def pointwise : Prop :=
  ∀ A : Sp.{0}, ∃ w : ∀ k, BasedMap (topLevel (U.obj A) k) (space A k),
    (∀ k, P202Specs.Topology.IsWeakHomotopyEquivalence (w k).hom) ∧
    ∀ m r b x, agrees m r b x → ∀ L, Laws r x L → Formula (A := A) m b L w ∧ RealizedStep m b L w
end IndexGeometry.TOP05.CentralSpec

namespace IndexGeometry.TOP05.CentralSpec
open ConvolutionSpec OrthogonalSpec ConfigurationSpec PermutationSpec SymmetricSpec DiagonalSpec ConnectiveSpec

def kuStages : Prop :=
  ∃ (a : Action) (v : IsSpectrum (diagram a)) (B : Test),
    let A : Sp.{0} := ⟨diagram a,v⟩
    ∃ (m : OrthRing A) (r : SymRing (U.obj A)) (u : PiK a v 2)
      (w : ∀ k, BasedMap (topLevel (U.obj A) k) (space A k)),
      AssemblySpec.Models a ∧ Comparison B ∧ Polynomial a v m.toPairing B ∧
      (∀ i j x y, atLabel (m.pair i j x y) = productAt x y) ∧
      (∃ g : C(BottSpec.S2,ConnectiveSpec.D), B _ BottSpec.beta g ∧ g ∞ = ConnectiveSpec.D.point ∧
        ∃ b : Rep 2, Lift a v 2 b u ∧ ∀ s, b s = asPath (g (square (s 0) (s 1))) (s 2)) ∧
      (∀ z, z = u ∨ z = -u →
        ∃ (b : Rep 2) (x : ClassMap (U.obj A)) (L : DiagonalSpec.Data (U.obj A)),
          Represents r z b x ∧ Laws r x L ∧ agrees m r (fun t => b t) x ∧
          Formula m (fun t => b t) L w ∧ RealizedStep m (fun t => b t) L w) ∧
      ∀ k, 0 < k → Computes A k (w k) ∧
        ∀ d : ℕ, ∃ c : Additive (Spaces.pi (d+2) (topLevel (U.obj A) k)) →+ ℤ,
          Function.Injective c ∧ ∀ z, z ∈ Set.range c ↔ Even (d+k+2) ∨ z = 0
end IndexGeometry.TOP05.CentralSpec

namespace IndexGeometry.TOP05.CentralSpec
open ConvolutionSpec OrthogonalSpec ConfigurationSpec PermutationSpec SymmetricSpec DiagonalSpec ConnectiveSpec
open CategoryTheory.Limits Opposite KTheoryFoundations.Topology
open scoped Simplicial
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- On the actual realization of the diagonal, every positive stage computes
stable homotopy in the range of the stable group diagram. -/
def Stabilizes {R : Sim} (L : DiagonalSpec.Data R) : Prop :=
  ∃ (Z : Seq.{0}) (u : ∀ k, SSet.toTop.obj (diagonalLevel R k).obj ≃ₜ Z.obj.stage k),
    (∀ k, u k (vertex ((diagonalLevel R k).pt (op ⦋0⦌))) = (Z.obj.stage k).point) ∧
    (∀ k q (y : (diagonalLevel R k).obj.obj q) (t : PermutationSpec.D q) (s : Edge q),
      asPath (adjoint (Z.obj.structureMap k) (u k (realizationChart y t))) (time s t) =
        u (k+1) (realizationChart (X := (diagonalLevel R (k+1)).obj) (advance L y s) t)) ∧
    (∀ k d : ℕ, 0 < k → Function.Bijective
      ((piMap (Z.obj.structureMap k) (d+1)).comp (suspendPi (Z.obj.stage k) d))) ∧
    (∀ j i, 0 < tailStart j + i → IsIso (colimit.ι (stablePiDiagram Z.obj j) i)) ∧
    ∀ j, ∃ c : ↥(Sequential.stableGroup Z j) →+ ℤ, Function.Injective c ∧
      ∀ z, z ∈ Set.range c ↔ Even j ∨ z = 0

def stableDiagonal : Prop :=
  ∃ (a : Action) (v : IsSpectrum (diagram a)) (B : Test),
    let A : Sp.{0} := ⟨diagram a,v⟩
    ∃ (m : OrthRing A) (r : SymRing (U.obj A)) (u : PiK a v 2)
      (g : C(BottSpec.S2,ConnectiveSpec.D)) (b d : Rep 2),
      AssemblySpec.Models a ∧ Comparison B ∧ Polynomial a v m.toPairing B ∧
      (∀ i j x y, atLabel (m.pair i j x y) = productAt x y) ∧
      B _ BottSpec.beta g ∧ g ∞ = ConnectiveSpec.D.point ∧
      (∀ s, b s = asPath (g (square (s 0) (s 1))) (s 2)) ∧
      Lift a v 2 b u ∧ Lift a v 2 d (-u) ∧
      ∀ f : Rep 2, f = b ∨ f = d →
        ∃ (x : ClassMap (U.obj A)) (L : DiagonalSpec.Data (U.obj A)),
          agrees m r (fun t => f t) x ∧ Laws r x L ∧ Stabilizes L
end IndexGeometry.TOP05.CentralSpec

namespace IndexGeometry.TOP05.CentralSpec.Periodic
open CategoryTheory.Limits Opposite KTheoryFoundations.Topology
open ConvolutionSpec OrthogonalSpec ConfigurationSpec PermutationSpec SymmetricSpec DiagonalSpec ConnectiveSpec
open JointGeometry.StableModels.SuspensionGeometry.Specs
open TriangleSpec
open TelescopeSpec (H J Tel step next)
open scoped Simplicial
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

abbrev π := Sequential.stableGroupFunctor.{0}
abbrev GroupAt (X : Seq.{0}) (d : ℤ) := ↥((π d).obj X)
abbrev StageCube (X : Seq.{0}) (k n : ℕ) := CubicalLoop (n+2) (X.obj.stage k)
abbrev Classes := ∀ (X : Seq.{0}) (d : ℤ) {k n : ℕ}, d + k = n + (2 : ℤ) →
  StageCube X k n → GroupAt X d

/-- Fix the meaning of a stable class at every level in the defining tail. -/
def Canonical (cl : Classes) : Prop :=
  ∀ X d i (x : StageCube X (tailStart d+i) (excessDegree d+i)),
    cl X d (by have := tail_degree d i; omega) x =
      colimit.ι (stablePiDiagram X.obj d) i (Additive.ofMul (Quotient.mk' x))

/-- All choices on the connective side are shared by the two inversions. -/
structure Connective where
  a : Action
  v : IsSpectrum (diagram a)
  m : OrthRing (⟨diagram a,v⟩ : Sp.{0})
  r : SymRing (model a v)
  B : Test
  assembly : AssemblySpec.Models a
  comparison : Comparison B
  tensor : ∃ t : Products.Binary.{0}, Products.TensorRing t ∧ External a v m.toPairing B t
  labels : ∀ i j x y, atLabel (m.pair i j x y) = productAt x y
  positiveSim : positive (model a v)
  pos : ∀ i, 0 < i → P202Specs.Topology.IsWeakHomotopyEquivalence
    (adjoint ((spectrum a v).obj.structureMap i)).hom
  negative : ∀ j : ℤ, j < 0 → Subsingleton (PiK a v j)
  c : ∀ n : ℕ, PiK a v n →+ ℤ
  coeff : ∀ n, Function.Injective (c n) ∧ ∀ z, z ∈ Set.range (c n) ↔ Even n ∨ z = 0
  sur : ∀ n z, ∃ g, Lift a v n g z
  unique : ∀ n g, ∃! z, Lift a v n g z
  g : C(BottSpec.S2,ConnectiveSpec.D)
  beta : B _ BottSpec.beta g
  based : g ∞ = ConnectiveSpec.D.point
  u : PiK a v 2
  b : Rep 2
  lift : Lift a v 2 b u
  norm : c 2 u = 1
  form : ∀ w, b w = asPath (g (square (w 0) (w 1))) (w 2)
  product : ∀ i j g k x y, Lift a v i g x → Lift a v j k y →
    ∃ (b : CubicalLoop (i+j+2) (level 2)), ∃ z, Stage a v (i+j) b z ∧
      c (i+j) z = c i x * c j y ∧
      ∀ w : Fin (i+j) → I, ∀ s t : I,
        b (Fin.snoc (Fin.snoc w t) s) = m.pair 1 1
          (g (Fin.snoc (fun r => w (Fin.castAdd j r)) s))
          (k (Fin.snoc (fun r => w (Fin.natAdd i r)) t))
  F : Sim ⥤ Seq.{0}
  realizes : realizesLevels F
  e : ∀ k, SSet.toTop.obj ((model a v).level k).obj ≃ₜ (F.obj (model a v)).obj.stage k
  ept : ∀ k, e k (vertex (((model a v).level k).pt (op ⦋0⦌))) =
    ((F.obj (model a v)).obj.stage k).point
  estep : ∀ k q (y : ((model a v).level k).obj.obj q) (t : PermutationSpec.D q) (s : Edge q),
    asPath (adjoint ((F.obj (model a v)).obj.structureMap k) (e k (realizationChart y t))) (time s t) =
      e (k+1) (realizationChart ((model a v).act ⟨_,.susp s⟩ y) t)

abbrev Connective.Y (K : Connective) := K.F.obj (model K.a K.v)
abbrev Connective.A (K : Connective) : Sp.{0} := ⟨diagram K.a,K.v⟩
abbrev Connective.R (K : Connective) := model K.a K.v

def Evaluation (K : Connective) (h : K.Y ⟶ spectrum K.a K.v) : Prop :=
  ∀ k q (y : (K.R.level k).obj.obj q) (t : PermutationSpec.D q),
    h.hom.level k (K.e k (realizationChart y t)) = ev (A := level k) y t

/-- The localization, its geometric charts, and homogeneous operations. -/
structure Inversion (K : Connective) where
  f : Rep 2
  x : ClassMap K.R
  D : DiagonalSpec.Data K.R
  w : ∀ k, BasedMap (topLevel K.R k) (space K.A k)
  Z : Seq.{0}
  j : K.Y ⟶ Z
  chart : ∀ k, SSet.toTop.obj (diagonalLevel K.R k).obj ≃ₜ Z.obj.stage k
  pt : ∀ k, chart k (vertex ((diagonalLevel K.R k).pt (op ⦋0⦌))) = (Z.obj.stage k).point
  c : ∀ d, GroupAt Z d →+ ℤ
  mul : ∀ d e, GroupAt Z d → GroupAt Z e → GroupAt Z (d+e)

variable {K : Connective} (U : Inversion K)

abbrev S := suspensionFunctor.{0}
abbrev T := forwardShiftFunctor.{0}

/-- Semistability in the suspension-to-shift definition (Schwede I.3.14).
Our ordinary structure map prepends the new coordinate. The shift reserves
the last coordinate and the comparison appends the unit without rotating. -/
def Semistable : Prop :=
  (∀ k, SSet.KanComplex (diagonalLevel K.R k).obj) ∧
  ∃ l : S.obj U.Z ⟶ T.obj U.Z,
    (∀ k q (y : (diagonalLevel K.R k).obj.obj q) (t : PermutationSpec.D q) (s : Edge q),
      l.hom.level k (suspMk _ (time s t) (U.chart k (realizationChart y t))) =
        U.chart (k+1) (realizationChart (X := (diagonalLevel K.R (k+1)).obj)
          (U.D.mul y (U.D.unit q s)) t)) ∧
    ∀ d, IsIso ((π d).map l)

def Geometry (ε : ℤ) : Prop :=
  Represents K.r (ε • K.u) U.f U.x ∧ Laws K.r U.x U.D ∧
  agrees K.m K.r (fun t => U.f t) U.x ∧ Formula K.m (fun t => U.f t) U.D U.w ∧
  (∀ k, 0 < k → Computes K.A k (U.w k)) ∧
  (∀ k q (y : (diagonalLevel K.R k).obj.obj q) (t : PermutationSpec.D q) (s : Edge q),
    asPath (adjoint (U.Z.obj.structureMap k) (U.chart k (realizationChart y t))) (time s t) =
      U.chart (k+1) (realizationChart (X := (diagonalLevel K.R (k+1)).obj) (advance U.D y s) t)) ∧
  (∀ k q (y : (K.R.level k).obj.obj q) (t : PermutationSpec.D q),
    U.j.hom.level k (K.e k (realizationChart y t)) =
      U.chart k (realizationChart (X := (diagonalLevel K.R k).obj) (U.D.loc y) t)) ∧
  Semistable U

def Inclusion : Prop :=
  (∀ d : ℤ, d < 0 → Subsingleton ((π d).obj K.Y) ∧ (π d).map U.j = 0) ∧
  (∀ n : ℕ, IsIso ((π n).map U.j)) ∧
  ∃ h : K.Y ⟶ spectrum K.a K.v, Evaluation K h ∧ (∀ d, IsIso ((π d).map h)) ∧
    ∀ n : ℕ, ∀ y, U.c n ((π n).map U.j y) = K.c n ((π n).map h y)

abbrev PairingOn (Z : Seq.{0}) := ∀ i j, Z.obj.stage i → Z.obj.stage j → Z.obj.stage (i+j)

def OnCharts (p : PairingOn U.Z) : Prop :=
  ∀ i j q (y : (diagonalLevel K.R i).obj.obj q)
    (z : (diagonalLevel K.R j).obj.obj q) (t : PermutationSpec.D q),
    p i j (U.chart i (realizationChart y t)) (U.chart j (realizationChart z t)) =
      U.chart (i+j) (realizationChart (X := (diagonalLevel K.R (i+j)).obj) (U.D.mul y z) t)

def StageProduct (cl : Classes) : Prop :=
  ∃ p : PairingOn U.Z, OnCharts U p ∧
  ∀ (d e : ℤ) (i j n m : ℕ) (h : d + i = n + (2 : ℤ)) (l : e + j = m + (2 : ℤ))
    (x : StageCube U.Z i n) (y : StageCube U.Z j m),
    ∃ z : StageCube U.Z (i+j) (n+2+m),
      (∀ (s : Fin (n+2) → I) (t : Fin (m+2) → I),
        z (show Fin ((n+2)+(m+2)) → I from Fin.append s t) = p i j (x s) (y t)) ∧
      U.mul d e (cl U.Z d h x) (cl U.Z e l y) =
        ((-1 : ℤ)^(i*j)) • cl U.Z (d+e) (by omega) z

/-- Reversing the triples in the loop adjunction accounts for the extra
factor (-1)^k in the expanded-cube numerator. -/
def StageFraction (cl : Classes) (ε : ℤ) : Prop :=
  ∀ d k n (h : d + (k : ℕ) = (n : ℕ) + (2 : ℤ)) (x : StageCube U.Z k n),
    let back : BasedMap (U.Z.obj.stage k) (topLevel K.R k) :=
      ⟨⟨_, (U.chart k).symm.continuous⟩,(U.chart k).symm_apply_eq.mpr (U.pt k).symm⟩
    U.c d (cl U.Z d h x) = (-ε)^k *
      K.c (n+k+2) (cl (spectrum K.a K.v) (n+k+2 : ℕ) (k := k+k) (n := n+k*3)
        (by omega) (expandCube n (k*3) (level (k+k)) (mapLoop (U.w k) (mapLoop back x))))

def Laurent (cl : Classes) (ε : ℤ) : Prop :=
  Geometry U ε ∧ Inclusion U ∧ StageProduct U cl ∧ StageFraction U cl ε ∧
  (∀ d, Function.Injective (U.c d) ∧ ∀ z, z ∈ Set.range (U.c d) ↔ Even d ∨ z = 0) ∧
  (∀ d e x y, U.c _ (U.mul d e x y) = U.c d x * U.c e y) ∧
  (∀ d e x y z, U.mul d e (x+y) z = U.mul d e x z + U.mul d e y z) ∧
  (∀ d e x y z, U.mul d e x (y+z) = U.mul d e x y + U.mul d e x z) ∧
  (∀ d e f x y z, HEq (U.mul (d+e) f (U.mul d e x y) z) (U.mul d (e+f) x (U.mul e f y z))) ∧
  (∀ d e x y, HEq (U.mul d e x y) (((-1 : ℤ)^(d*e).natAbs) • U.mul e d y x)) ∧
  ∃ (one : GroupAt U.Z 0) (u : GroupAt U.Z 2) (v : GroupAt U.Z (-2)),
    U.c 0 one = 1 ∧ U.c 2 u = ε ∧ U.c (-2) v = ε ∧
    (∀ d x, HEq (U.mul 0 d one x) x ∧ HEq (U.mul d 0 x one) x) ∧
    HEq (U.mul 2 (-2) u v) one ∧ HEq (U.mul (-2) 2 v u) one ∧
    ∀ d, Function.Bijective (U.mul 2 d u) ∧ Function.Bijective (U.mul (-2) d v)

end IndexGeometry.TOP05.CentralSpec.Periodic

namespace IndexGeometry.TOP05.CentralSpec.Periodic
open CategoryTheory.Limits KTheoryFoundations.Topology
open OrthogonalSpec PermutationSpec ConnectiveSpec TriangleSpec
open TelescopeSpec (H J Tel step next)
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

abbrev Cat := H.{0}
abbrev Idx := TelescopeSpec.J.{0}
abbrev Fourth := S ⋙ S ⋙ S ⋙ S
abbrev Second := T ⋙ T

/-- Resolve multiplication by a representative at level two as a map
from four suspensions to a forward shift by two. -/
structure Period where
  Q : ℤ → Cat ⥤ AddCommGrpCat.{0}
  e : ∀ d, L ⋙ Q d ≅ π d
  A : Cat ≌ Cat
  R : Cat ≌ Cat
  α : Fourth ⋙ L ≅ L ⋙ A.functor
  β : Second ⋙ L ≅ L ⋙ R.functor ⋙ A.functor
  desusp : Nonempty (S ⋙ S ⋙ L ≅ L ⋙ R.inverse)
  V : ℕ → Cat ⥤ Cat
  zero : V 0 = 𝟭 Cat
  succ : ∀ n, V (n+1) = R.functor ⋙ V n

def Suspended (P : Period) {X : Seq.{0}} (f : Fourth.obj X ⟶ Second.obj X)
    (a : L.obj X ⟶ P.R.functor.obj (L.obj X)) : Prop :=
  P.A.functor.map a = P.α.inv.app X ≫ L.map f ≫ P.β.hom.app X

def suspend4 (X : BasedSpace.{0}) (t : Fin 4 → I) (x : X) :=
  suspMk _ (t 0) (suspMk _ (t 1) (suspMk _ (t 2) (suspMk X (t 3) x)))

variable {K : Connective}

def Bott (P : Period) (cl : Classes) (y : StageCube K.Y 2 2)
    (f : Fourth.obj K.Y ⟶ Second.obj K.Y) (a : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y)) : Prop :=
  (∀ h, Evaluation K h → (π 2).map h (cl K.Y 2 (by decide) y) = K.u) ∧
  Suspended P f a ∧
  ∃ p : ∀ i, K.Y.obj.stage i → K.Y.obj.stage 2 → K.Y.obj.stage (i+2),
    (∀ i q (z : (K.R.level i).obj.obj q) (w : (K.R.level 2).obj.obj q) (t : PermutationSpec.D q),
      p i (K.e i (realizationChart z t)) (K.e 2 (realizationChart w t)) =
        K.e (i+2) (realizationChart (K.r.pair q i 2 z w) t)) ∧
    ∀ i t x, f.hom.level i (suspend4 _ t x) = p i x (y t)

def coeff (P : Period) (U : Inversion K) (d : ℤ) :
    (P.Q d).obj (L.obj U.Z) →+ ℤ :=
  (U.c d).comp ((P.e d).hom.app U.Z).hom

variable [Preadditive Cat]


/-- Identify the element inverted in the homogeneous ring and compute
both actions in a common two-degree shift. The iterated shift measures
every stage image in its connective degree. -/
def PeriodicAction (P : Period) (U : Inversion K) (cl : Classes) (ε : ℤ)
    (y : StageCube K.Y 2 2) (a : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y))
    (b : L.obj U.Z ≅ P.R.functor.obj (L.obj U.Z))
    (v : ∀ n, (P.V n).obj (L.obj U.Z) ⟶ L.obj U.Z) : Prop :=
  let u := (π 2).map U.j (ε • cl K.Y 2 (by decide) y)
  let j := L.map U.j
  U.c 2 u = ε ∧
  (∃ (one : GroupAt U.Z 0) (z : GroupAt U.Z (-2)),
    U.c 0 one = 1 ∧ U.c (-2) z = ε ∧ HEq (U.mul 2 (-2) u z) one ∧
    HEq (U.mul (-2) 2 z u) one ∧
    ∀ d, Function.Bijective (U.mul 2 d u) ∧ Function.Bijective (U.mul (-2) d z)) ∧
  (∀ d, ∃ t : P.R.functor ⋙ P.Q d ≅ P.Q (d+2),
    (∀ x, coeff P U _ (t.hom.app _ ((P.Q d).map b.hom x)) = ε * coeff P U d x) ∧
    (∀ x, (P.e (d+2)).hom.app U.Z (t.hom.app _ ((P.Q d).map b.hom x)) =
      U.mul d 2 ((P.e d).hom.app U.Z x) u) ∧
    ∀ x, coeff P U _ ((P.Q (d+2)).map j (t.hom.app _ ((P.Q d).map (ε • a) x))) =
      ε * coeff P U d ((P.Q d).map j x)) ∧
  ∀ d n, ∃ l : P.V n ⋙ P.Q d ≅ P.Q (d+2*n),
    (∀ x, coeff P U d ((P.Q d).map (v n) x) =
      ε^n * coeff P U _ (l.hom.app (L.obj U.Z) x)) ∧
    ∀ x, coeff P U d ((P.Q d).map ((P.V n).map j ≫ v n) x) =
      ε^n * coeff P U _ ((P.Q (d+2*n)).map j (l.hom.app (L.obj K.Y) x))

/-- The comparison for an actual desuspended sequence. The maps to the
diagonal factor as the shifted localization followed by iterated inverses.
Every cofiber presentation receives the resulting stable isomorphism. -/
def Comparison (P : Period) (U : Inversion K) (cl : Classes) (ε : ℤ)
    (y : StageCube K.Y 2 2) (f : Fourth.obj K.Y ⟶ Second.obj K.Y)
    (a : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y))
    (D : Idx ⥤ Cat) (w : ∀ i, D.obj i ⟶ L.obj U.Z) : Prop :=
  let R := P.R.functor
  let j := L.map U.j
  ∃ (g : Fourth.obj U.Z ⟶ Second.obj U.Z) (b₀ : L.obj U.Z ⟶ R.obj (L.obj U.Z))
    (b : L.obj U.Z ≅ R.obj (L.obj U.Z)) (v : ∀ n, (P.V n).obj (L.obj U.Z) ⟶ L.obj U.Z),
    (∃ p : PairingOn U.Z, OnCharts U p ∧
      ∀ i t x, g.hom.level i (suspend4 _ t x) = p i 2 x (U.j.hom.level 2 (y t))) ∧
    f ≫ Second.map U.j = Fourth.map U.j ≫ g ∧ Suspended P g b₀ ∧ b.hom = ε • b₀ ∧
    ((ε • a) ≫ R.map j = j ≫ b.hom) ∧
    PeriodicAction P U cl ε y a b v ∧
    HEq (v 0) (𝟙 (L.obj U.Z)) ∧ (∀ n, HEq (v (n+1)) ((P.V n).map b.inv ≫ v n)) ∧
    (∀ i, D.obj i = (P.V i.down).obj (L.obj K.Y)) ∧
    (∀ i, HEq (D.map (step i)) ((P.V i.down).map (ε • a))) ∧
    (∀ i, HEq (w i) ((P.V i.down).map j ≫ v i.down)) ∧
    (∀ i, D.map (step i) ≫ w (next i) = w i) ∧
    (∀ d, ∃ u : ∀ i, (P.Q d).obj (D.obj i) →+ ℤ,
      (∀ i, Function.Injective (u i) ∧ ∀ x, x ∈ Set.range (u i) ↔ numerator d i.down x) ∧
      ∀ i x, coeff P U d ((P.Q d).map (w i) x) = ε ^ i.down * u i x) ∧
    (∃ c, Tel D c) ∧
    ∀ c, Tel D c → ∃ e : c.pt ≅ L.obj U.Z, ∀ i, c.ι.app i ≫ e.hom = w i

/-- Both signs use the same connective class, product and comparison with
bundles. The change of sign is the alternating isomorphism on stages and
preserves the original Laurent coordinates in every degree. -/
def Both : Prop :=
  ∃ (K : Connective) (cl : Classes) (P : Period) (y : StageCube K.Y 2 2)
    (f : Fourth.obj K.Y ⟶ Second.obj K.Y) (a : L.obj K.Y ⟶ P.R.functor.obj (L.obj K.Y))
    (U V : Inversion K) (D E : Idx ⥤ Cat) (w : ∀ i, D.obj i ⟶ L.obj U.Z)
    (v : ∀ i, E.obj i ⟶ L.obj V.Z),
    Canonical cl ∧ Bott (K := K) P cl y f a ∧ U.f = K.b ∧
    Laurent U cl 1 ∧ Laurent V cl (-1) ∧
    Comparison P U cl 1 y f a D w ∧ Comparison P V cl (-1) y f a E v ∧
    ∃ (t : D ≅ E) (q : L.obj U.Z ≅ L.obj V.Z),
      (∀ i, HEq (t.hom.app i) (((-1 : ℤ)^i.down) • 𝟙 ((P.V i.down).obj (L.obj K.Y)))) ∧
      (∀ i, w i ≫ q.hom = t.hom.app i ≫ v i) ∧
      L.map U.j ≫ q.hom = L.map V.j ∧
      ∀ d x, coeff P V d ((P.Q d).map q.hom x) = coeff P U d x

def result : Prop :=
  Nonempty (Preadditive Cat) ∧ ∀ [_p : Preadditive Cat], Both

end IndexGeometry.TOP05.CentralSpec.Periodic
