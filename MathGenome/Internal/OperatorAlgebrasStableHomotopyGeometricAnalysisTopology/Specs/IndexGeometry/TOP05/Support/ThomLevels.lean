import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Grassmann
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Sequential
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSpace
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MO
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.ThomLevels
universe u

open JointGeometry.MO.Specs in
def realModel : Prop :=
  (∃ (maps : StructureMaps) (E : Sequential.SequentialSpectrum.{0}),
    UsesLineStabilization maps ∧ E.obj = thomSpectrum maps) ∧
  Specs.JointGeometry.GEO13_Grassmann.compatibleSchubertThomCWType ∧
  Specs.JointGeometry.GEO13_Grassmann.finiteStageThomType ∧
  Expected.finiteSuspensionModel ∧ Expected.suspensionIdentification ∧
  Expected.finiteProductSmash ∧ Expected.continuousBlockProduct ∧
  Expected.blockAmbientCompatibility ∧ Expected.blockSuspensionCompatibility ∧
  Expected.blockAssociativity ∧ Expected.blockUnit ∧ EmbeddingCoherence

/-- The diagram starts at tailStart, so choose the matching parity in its index. -/
def evenIndex (j : ℤ) : ℕ ⥤ ℕ where
  obj n := tailStart j % 2 + 2*n
  map f := homOfLE (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (leOfHom f)) _)

def evenComparison : Prop :=
  ∀ (E : Sequential.SequentialSpectrum.{u}) (j : ℤ),
    (∀ n, Even (tailStart j + (evenIndex j).obj n)) ∧
    IsIso (colimit.pre (stablePiDiagram E.obj j) (evenIndex j))

/-- Insert the suspension after every level of a double suspension sequence.
The comparison uses literal equalities of based spaces. -/
def interleaves (X : ℕ → BasedSpace.{u})
    (d : ∀ n, BasedMap (suspension (suspension (X n))) (X (n+1)))
    (E : Sequential.SequentialSpectrum.{u}) : Prop :=
  ∀ n, E.obj.stage (2*n) = X n ∧ E.obj.stage (2*n+1) = suspension (X n) ∧
    HEq (E.obj.structureMap (2*n)) (BasedMap.id (suspension (X n))) ∧
    HEq (E.obj.structureMap (2*n+1)) (d n)

def interpolation : Prop :=
  ∀ (X : ℕ → BasedSpace.{u}), (∀ n, IsCGWH (X n)) →
    ∀ d, ∃ E, interleaves X d E

abbrev compactify (A : Type) [TopologicalSpace A] : BasedSpace.{0} :=
  based (OnePoint A) ∞

def pairClass {X Y : BasedSpace.{0}} (x : X) (y : Y) : smash X Y :=
  Quot.mk _ (x,y)

def exterior (A B : Type) [TopologicalSpace A] [TopologicalSpace B] : Prop :=
  ∃ h : smash (compactify A) (compactify B) ≃ₜ OnePoint (A × B),
    h (smash (compactify A) (compactify B)).point = ∞ ∧
    ∀ a b, h (pairClass (X := compactify A) (Y := compactify B)
      (OnePoint.some a) (OnePoint.some b)) = OnePoint.some (a,b)

open JointGeometry.UniversalBundle in
def productDisks : Prop :=
  ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
    (s : A → Prop) (t : B → Prop), IsClosed {x | s x} → IsClosed {y | t y} →
    let X := based (BasedCollapse s) (basepoint s)
    let Y := based (BasedCollapse t) (basepoint t)
    let f := fun p : A × B => s p.1 ∨ t p.2
    ∃ h : BasedCollapse f ≃ₜ smash X Y, h (basepoint f) = (smash X Y).point ∧
      ∀ a b, h (diskClass f (a,b)) = pairClass (X := X) (Y := Y)
        (diskClass s a) (diskClass t b)

open P202.Cellular
variable {K : Type} [RCLike K]
abbrev Frame (K : Type) [RCLike K] (r N : ℕ) := Stiefel K r ↑N

/-- Use actual finite tautological total spaces and their frame evaluations. -/
structure Tower (K : Type) [RCLike K] (T : ℕ → ℕ → Type)
    [∀ r N, TopologicalSpace (T r N)]
    (ev : ∀ r N, Frame K r N × Std K r → T r N) where
  U : ∀ r, GrassSpec.Union (fun N => OnePoint (T r N))
  pt : ∀ r, (U r).space
  basedInc : ∀ r N, (U r).inc N ∞ = pt r
  vertex : ∀ r, letI := (U r).cw
                ∃ c : Cell (U r).space 0, openCell _ 0 c = {pt r}
  compact : ∀ r N, CompactSpace (OnePoint (T r N))
  haus : ∀ r N, T2Space (OnePoint (T r N))
  cg : ∀ r, IsCGWH (based (U r).space (pt r))
  step : ∀ r N (a : Frame K r N) v,
    (U r).step N (OnePoint.some (ev r N (a,v))) =
      OnePoint.some (ev r (N+1) (extend (by simp) a,v))

variable {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame K r N × Std K r → T r N}

def Tower.level (A : Tower K T ev) (r : ℕ) := based (A.U r).space (A.pt r)

def Tower.finiteReduction (A : Tower K T ev) : Prop :=
  ∀ r, GrassSpec.Factors.{0} _ (A.U r).inc

def Tower.rep (A : Tower K T ev) {r N : ℕ} (a : Frame K r N) (x : Std K r) :
    A.level r := (A.U r).inc N (OnePoint.some (ev r N (a,x)))

/-- Ordered frame concatenation, with the ambient coordinates placed by i. -/
def joined {r s N M L : ℕ} (i : Fin (N+M) ↪ Fin L)
    (a : Frame K r N) (b : Frame K s M) (c : Frame K (r+s) L) : Prop :=
  ∀ (v : Std K r) (w : Std K s) (j : Fin L),
    c.eval (Fin.append v w) j.val =
      Function.extend i (Fin.append (fun k : Fin N => a.eval v k.val)
        (fun k : Fin M => b.eval w k.val)) 0 j

def Tower.blocks (A : Tower K T ev) : Prop :=
  ∀ r s N M,
    let X := smash (compactify (T r N)) (compactify (T s M))
    ∃ p : ∀ L, (Fin (N+M) ↪ Fin L) → BasedMap X (A.level (r+s)),
      (∀ L i (a : Frame K r N) (b : Frame K s M),
        ∃ c : Frame K (r+s) L, joined i a b c ∧ ∀ v w,
          p L i (pairClass (X := compactify (T r N)) (Y := compactify (T s M))
            (OnePoint.some (ev r N (a,v))) (OnePoint.some (ev s M (b,w)))) =
            A.rep c (Fin.append v w)) ∧
      ∀ L L' i i', (p L i).hom.HomotopicRel (p L' i').hom {X.point}

def chart (t : I) : ℝ := (2 * (t : ℝ) - 1) / ((t : ℝ) * (1 - t))

def addsLine {r N : ℕ} (a : Frame K r N) (b : Frame K (r+1) (N+1)) : Prop :=
  ∀ v, b.eval v 0 = v 0 ∧ ∀ j, b.eval v (j+1) = a.eval (fun k => v k.succ) j

abbrev SOtotal (r N : ℕ) := OrientedTautological r ↑N
abbrev Utotal (r N : ℕ) := Tautological ℂ r ↑N
abbrev SOtower := Tower ℝ SOtotal (fun _ _ => evaluateOriented)
abbrev Utower := Tower ℂ Utotal (fun _ _ => evaluate)

/-- Compactified line coordinates on suspended finite total spaces. -/
def lineFormula : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B],
    ∃ e : suspension (compactify B) ≃ₜ OnePoint (ℝ × B),
      e (suspension (compactify B)).point = ∞ ∧
      ∀ (t : I), t ≠ 0 → t ≠ 1 → ∀ b : B,
        e (suspMk (compactify B) t (OnePoint.some b)) = OnePoint.some (chart t,b)

def orientedModel : Prop :=
  ∃ (A : SOtower) (d : ∀ r, BasedMap (suspension (A.level r)) (A.level (r+1)))
    (E : Sequential.SequentialSpectrum.{0}),
    E.obj = ⟨A.level,d⟩ ∧ A.finiteReduction ∧ A.blocks ∧
    (∀ r, Topology.IsEmbedding (d r).hom) ∧
    (∀ r s N M, exterior (SOtotal r N) (SOtotal s M)) ∧
    ∀ r N (a : Frame ℝ r N), ∃ b, addsLine a b ∧
      ∀ (t : I), t ≠ 0 → t ≠ 1 → ∀ v,
        d r (suspMk _ t (A.rep a v)) = A.rep b (Fin.cons (chart t) v)

def complexModel : Prop :=
  ∃ (A : Utower) (d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1)))
    (E : Sequential.SequentialSpectrum.{0}),
    interleaves A.level d E ∧ A.finiteReduction ∧ A.blocks ∧
    (∀ r, Topology.IsEmbedding (d r).hom) ∧
    (∀ r s N M, exterior (Utotal r N) (Utotal s M)) ∧
    ∀ r N (a : Frame ℂ r N), ∃ b, addsLine a b ∧
      ∀ (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ v,
        d r (suspMk _ t (suspMk _ u (A.rep a v))) =
          A.rep b (Fin.cons (⟨chart t, chart u⟩ : ℂ) v)

end IndexGeometry.TOP05.ThomLevels
