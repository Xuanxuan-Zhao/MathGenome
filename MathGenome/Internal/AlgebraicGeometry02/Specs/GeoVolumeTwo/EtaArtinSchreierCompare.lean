import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaArtinSchreierExact
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaStructureDerivedPull

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.QC
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def Specs.GeoVolumeTwo.EtaArtinSchreierCompare.comparison : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
      (π : X ⟶ Spec (.of k)) [ConnectedSpace X], IsSmoothProjectiveCurve π →
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
        (l : ℕ), l.Prime → CharP k l →
        let f := pullback.fst π (QC.specMap (k := k) K)
        let q := pullback.snd π (QC.specMap (k := k) K)
        (∀ n : ℕ, ∃ (M : Model π n) (N : Model q n)
          (a : (et X n).obj (sheaf X M.h) ⟶ (et _ n).obj (sheaf _ N.h))
          (t : sheaf X M.h ⟶ sheaf X M.h) (r : sheaf _ N.h ⟶ sheaf _ N.h),
          etPull f M.h N.h n a ∧ Frob M l t ∧ Frob N l r ∧
          Function.Surjective (fun x => (et X n).map t x - x) ∧
          Function.Surjective (fun x => (et _ n).map r x - x) ∧
          Set.BijOn a {x | (et X n).map t x = x} {y | (et _ n).map r y = y}) →
        ∀ n : ℕ,
        let A := (constantAb X).obj (AddCommGrpCat.of (cyclicCoefficients X l))
        ∀ {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
          (hf : IsIso (Derived.comparison (Slice.sectionsIso AddCommGrpCat.{u} c f))),
          IsIso (Slice.pullCohomology s f hf (M := A) (𝟙 _) n)
