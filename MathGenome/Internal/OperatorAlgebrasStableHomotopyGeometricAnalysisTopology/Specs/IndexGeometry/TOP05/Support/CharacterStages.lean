import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_6

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.CharacterStagesSpec
open Products ProductSpec PeriodicSpec PeriodicTheory BundleKSpec GluingSpec
set_option maxHeartbeats 1800000

def Stage (t : Binary.{0}) (e : Compare.{0}) (r : ProductSpec.Pull.{0}) (m : Product.{0}) : Prop :=
  ∀ (P Q : Pair.{0}), FiniteBased (space P) → FiniteBased (space Q) →
    FiniteBased (space (prod P Q)) → ∀ i j : ℕ, i ≤ 1 → j ≤ 1 →
    let X := suspended i (space P)
    let Y := suspended j (space Q)
    let Z := suspended (i+j) (space (prod P Q))
    ∃ F : C(X × Y,Z),
      (∀ x, F (x,Y.point) = Z.point) ∧ (∀ y, F (X.point,y) = Z.point) ∧
      (∀ v w x y, F (Products.insert (space P) i v (collapse P.sub P.closed x),
        Products.insert (space Q) j w (collapse Q.sub Q.closed y)) =
        Products.insert (space (prod P Q)) (i+j) (Fin.append v w)
          (collapse (prod P Q).sub (prod P Q).closed (x,y))) ∧
      ∀ [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
        [CompactSpace Z] [T2Space Z] a b d,
        BundleGroup.Pulls (ContinuousMap.fst : C(X × Y,X)) a →
        BundleGroup.Pulls (ContinuousMap.snd : C(X × Y,Y)) b →
        BundleGroup.Pulls F d → ∀ x y,
          d (Products.ext e r m P Q i j x y).val =
            Products.sign i j • t _ (a x.val) (b y.val)

def result : Prop :=
  (∀ P : Pair.{0}, FiniteBased (space P) → FiniteBased (space (prod P P))) ∧
  ∃ t b c p s,
    TensorRing t ∧ Extension t b c p s ∧ Pairs p s ∧ Spheres b ∧ Realized t ∧ Periodic c p s ∧
    ∃ (h : PairNice) (e : Compare.{0}) (r : ProductSpec.Pull.{0}) (m : Product.{0}) (d : Internal) (w : Exterior),
      Laws m r ∧ Graded e r m t ∧ PairMaps p h e r ∧ Coefficients c h d ∧
      Stage t e r m ∧
      (∀ P Q' q v i j (l : Valid q i) (k : Valid v j) (o : Valid (q+v) (i+j)) x y,
        w P Q' q v (c _ (h P) q i l x) (c _ (h Q') v j k y) =
          c _ (h (prod P Q')) _ _ o (Products.ext e r m P Q' i j x y)) ∧
      ∀ P q v i j (l : Valid q i) (k : Valid v j) (o : Valid (q+v) (i+j)) x y,
        d P q v (c _ (h P) q i l x) (c _ (h P) v j k y) =
          c _ (h P) _ _ o (Products.cup e r m P i j x y)
end IndexGeometry.TOP05.CharacterStagesSpec
