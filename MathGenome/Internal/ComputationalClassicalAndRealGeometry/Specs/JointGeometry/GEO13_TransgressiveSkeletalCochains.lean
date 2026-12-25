import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveBasis

noncomputable section

open CategoryTheory HomologicalComplex Opposite

universe u

namespace JointGeometry.TransgressiveSkeletalCochains.Specs

open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs (endpoint fiber skeletonBelow)
open JointGeometry.PathSerre.Specs (cochainRestriction)
open JointGeometry.TransgressiveBasis.Specs (Cohomology PairTransgression basePair pathPair toLoop)
open P202Specs.CohomologyPairs (cochainSequence relativeToAbsolute)
open P202Specs.RelativeFundamentalClass.Triple (tripleProjection)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The base paired with the union of cells of dimension strictly below `m`. -/
abbrev baseSkeletonPair (B : BasedCW.{u}) (m : ℕ) : Pair.{u} :=
  ⟨B.space, skeletonBelow B m⟩

theorem basepoint_mem_skeleton (B : BasedCW.{u}) {m : ℕ} (hm : 0 < m) :
    B.point ∈ skeletonBelow B m := by
  let := B.hausdorff
  let := B.cells
  obtain ⟨i, hi⟩ := B.pointCell
  apply Topology.CWComplex.mem_skeletonLT_iff.mpr
  exact ⟨0, by exact_mod_cast hm, i, hi⟩

namespace Expected

abbrev baseSkeletonPair_type := BasedCW.{u} → ℕ → Pair.{u}

/-- A class relative to the basepoint lifts to a class relative to the d-skeleton
in degree d+1 for d positive. -/
def skeletalRelativeLift : Prop :=
  ∀ (B : BasedCW.{u}) (d : ℕ) (_hd : 0 < d)
    (a : HCR F₂ (basePair B) ((d+1 : ℕ) : ℤ)),
    ∃ b : HCR F₂ (baseSkeletonPair B (d+1)) ((d+1 : ℕ) : ℤ),
      (relativeCohomologyFunctor F₂ ((d+1 : ℕ) : ℤ)).map
        (tripleProjection (Set.singleton_subset_iff.mpr (basepoint_mem_skeleton B
          (m := d+1) (Nat.succ_pos d)))).op b = a

/-- The pair transgression has a skeletal relative representative of the chosen
base class and a corrected extension of a cocycle representing the fiber class. -/
def skeletalPairCochainRepresentative : Prop :=
  ∀ {B : BasedCW.{u}} {d : ℕ} (_hd : 0 < d)
    {x : Cohomology (fiber B) d} {y : Cohomology B.space (d+1)}
    (_h : PairTransgression B d x y),
    let T := cochainSequence F₂ F₂ (pathPair B)
    let K := (relativeCochains F₂).obj (op (baseSkeletonPair B (d+1)))
    let n := ((d+1 : ℕ) : ℤ)
    let β := relativeToAbsolute F₂ F₂ (baseSkeletonPair B (d+1))
    ∃ (b : K.cycles n) (z : T.X₃.cycles (d : ℤ)) (c : T.X₂.X (d : ℤ)),
      homologyMap β n (K.homologyπ n b) = y ∧
      T.X₃.homologyπ _ z = (cohomologyFunctor F₂ (d : ℤ)).map
        (toLoop B).op x ∧
      T.g.f _ c = T.X₃.iCycles _ z ∧
      T.X₂.d (d : ℤ) n c = (β ≫ (cochains F₂).map (endpoint B).op).f n (K.iCycles n b) ∧
      (cochainRestriction (endpoint B) n).f n (T.X₂.d (d : ℤ) n c) = 0

end Expected
end JointGeometry.TransgressiveSkeletalCochains.Specs
