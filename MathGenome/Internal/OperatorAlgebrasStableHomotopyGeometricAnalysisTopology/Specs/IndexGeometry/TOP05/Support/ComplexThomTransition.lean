import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexThomModel

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.ComplexThomTransitionSpec
open OrthogonalSpec ThomLevels ThomRingSpec ComplexThomModelSpec

def slots (r : ℕ) : Fin r × Fin 2 ≃ Fin (2*r) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2))

def interleave (r : ℕ) : Fin (r+r) ≃ Fin (2*r) :=
  (finCongr (two_mul r).symm).trans
    (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (slots r)))

def pack (r : ℕ) (v : V (2*r)) (i : Fin r) : ℂ :=
  ⟨v (slots r (i,1)), v (slots r (i,0))⟩

def tr {X Y : BasedSpace.{0}} (h : X = Y) : BasedMap X Y :=
  h ▸ BasedMap.id X

abbrev loops (A : Utower) (n : ℕ) := Spaces.mappingSpace (compactify (V n)) (A.level n)

def ev {A : Utower} {n : ℕ} (g : loops A n) (v : V n) : A.level n :=
  (show BasedMap (compactify (V n)) (A.level n) from g) (OnePoint.some v)

def prepend {n : ℕ} (y : ℝ) (v : V n) : V (n+1) :=
  WithLp.toLp 2 (Fin.cons y v.ofLp)

structure Data where
  A : Utower
  R : ThomRingSpec.Ring A
  d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1))
  E : U
  h : interleaves A.level d E
  hd : ∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
    d r (suspMk _ t (suspMk _ u x)) = shift R r ⟨chart t, chart u⟩ x
  F : U
  e : ∀ n, F.obj.stage n = loops A n
  k : ∀ r, BasedMap (E.obj.stage (2*r)) (F.obj.stage (2*r))
  step : ∀ n (t : I) (ht : 2*t.val-1 ∈ Set.Ioo (-1 : ℝ) 1)
    (g : F.obj.stage n) (y : ℝ) (v : V n),
    ev (tr (e (n+1)) (F.obj.structureMap n (suspMk _ t g))) (prepend y v) =
      shift R n ⟨(orderIsoIooNegOneOne ℝ).symm ⟨_,ht⟩,y⟩ (ev (tr (e n) g) v)
  boundary : ∀ n (t : I), 2*t.val-1 ∉ Set.Ioo (-1 : ℝ) 1 →
    ∀ g, F.obj.structureMap n (suspMk _ t g) = (F.obj.stage (n+1)).point
  eval_k : ∀ r (x : A.level r) (v : V (2*r)),
    ev (tr (e (2*r)) (k r (tr (h r).1.symm x))) v =
      R.act (interleave r) (R.mul r r (R.η r (OnePoint.some (pack r v))) x)

def result : Prop :=
  ∀ D : Data, ∃ f : ∀ n, BasedMap (D.E.obj.stage n) (D.F.obj.stage n),
    (∀ r, f (2*r) = D.k r) ∧ ∀ n,
      ((f (n+1)).comp (D.E.obj.structureMap n)).hom.HomotopicRel
        ((D.F.obj.structureMap n).comp (suspMap (f n))).hom
        {(suspension (D.E.obj.stage n)).point}

end IndexGeometry.TOP05.ComplexThomTransitionSpec
