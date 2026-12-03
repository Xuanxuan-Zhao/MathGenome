import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.SpectrumDetection
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory
open scoped Topology

universe u

namespace KTheoryFoundations.Waldhausen

open ConnectiveSpectrumSpec TopologyModelSpec
open QuillenKSpace (positiveAdjunctionIso positiveAdjunction_natural)
open private basedMap_ext piSuccMap_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace
open private higherInduced_bijective_along_path from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
open private constPoint pointFiberLoops mapFiberAt mapFiberAt_weakEquivalence
  composeWeakEquivalences weakEquivalence_of_comp homeomorphWeakEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BarDelooping

private theorem basedBijectiveOfWeak {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : BasedMap x y) (hf : IsWeakEquivalence f.map) (n : ℕ) :
    Function.Bijective (piSuccMap n f) := by
  rcases f with ⟨f, rfl⟩
  exact hf.2 n x

private theorem weakOfPathConnected {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] {x : X} {y : Y} (f : BasedMap x y)
    (hf : ∀ n : ℕ, Function.Bijective (piSuccMap n f)) : IsWeakEquivalence f.map := by
  rcases f with ⟨f, rfl⟩
  refine ⟨Function.bijective_of_subsingleton' _, ?_⟩
  intro n x'
  have hop (z : X) :
      Function.Bijective (piSuccMap n (⟨f, rfl⟩ : BasedMap z (f z))) ↔
        Function.Bijective (P202Specs.Topology.higherInduced n (⟨f, rfl⟩ : BasedMap z (f z))) := by
    let g := piSuccMap n (⟨f, rfl⟩ : BasedMap z (f z))
    change Function.Bijective (g : _ → _) ↔
      Function.Bijective ((MulOpposite.op ∘ g) ∘ MulOpposite.unop)
    exact (MulOpposite.op_bijective.of_comp_iff' g).symm.trans
      (Function.Bijective.of_comp_iff _ MulOpposite.unop_bijective).symm
  exact (hop x').mpr (higherInduced_bijective_along_path f n
    (PathConnectedSpace.somePath x x') ((hop x).mp (hf n)))

private theorem loopMapWeak {X Y : TopCat.{u}} {x : X} {y : Y}
    (f : BasedMap x y) (hf : IsWeakEquivalence f.map) :
    IsWeakEquivalence (loopMap f).map := by
  let P := TopCat.of PUnit.{u + 1}
  let b := TopCat.ofHom f.map
  have h : constPoint X x ≫ b = (𝟙 P) ≫ constPoint Y y := by
    ext p
    exact f.point
  let m := mapFiberAt (𝟙 P) b h x y f.point
  have hm : IsWeakEquivalence m :=
    mapFiberAt_weakEquivalence (𝟙 P) b h x y f.point
      (homeomorphWeakEquivalence (Homeomorph.refl P)) hf
  have hc : (pointFiberLoops Y y : C(_, _)).comp (loopMap f).map =
      m.comp (pointFiberLoops X x : C(_, _)) := by
    apply ContinuousMap.ext
    intro p
    rfl
  apply weakEquivalence_of_comp _ _ (homeomorphWeakEquivalence (pointFiberLoops Y y))
  rw [hc]
  exact composeWeakEquivalences _ _ (homeomorphWeakEquivalence (pointFiberLoops X x)) hm

variable [RelativeSModels.{u}]

private theorem spectrumBijectiveOfSuccessor (S : WaldhausenSpectrumStructure.{u})
    {C D : WaldhausenCat.{u}} (f : C ⟶ D) (r n : ℕ)
    (hf : Function.Bijective (piSuccMap (n + 1) (spectrumMap f (r + 1)))) :
    Function.Bijective (piSuccMap n (spectrumMap f r)) := by
  let g := spectrumMap f (r + 1)
  let eC := positiveAdjunctionIso (spectrumBasepoint C (r + 1)) n
  let eD := positiveAdjunctionIso (spectrumBasepoint D (r + 1)) n
  have hLoop : Function.Bijective (piSuccMap n (loopMap g)) := by
    apply (eD.bijective.of_comp_iff' _).mp
    change Function.Bijective (eD.toMonoidHom.comp (piSuccMap n (loopMap g)))
    rw [positiveAdjunction_natural]
    exact hf.comp eC.bijective
  have h : (loopMap g).comp (S.adjoint C r) = (S.adjoint D r).comp (spectrumMap f r) :=
    basedMap_ext (ContinuousMap.ext (S.natural f r))
  have hπ : (piSuccMap n (loopMap g)).comp (piSuccMap n (S.adjoint C r)) =
      (piSuccMap n (S.adjoint D r)).comp (piSuccMap n (spectrumMap f r)) :=
    (piSuccMap_comp _ _ n).symm.trans
      ((congrArg (piSuccMap n) h).trans (piSuccMap_comp _ _ n))
  have hComp : Function.Bijective ((piSuccMap n (loopMap g)).comp (piSuccMap n (S.adjoint C r))) :=
    hLoop.comp (basedBijectiveOfWeak _ (S.weak C r) n)
  rw [hπ] at hComp
  exact ((basedBijectiveOfWeak _ (S.weak D r) n).of_comp_iff' _).mp hComp

/-- Positive-level bijections in degrees at least three detect weak
equivalences of the Waldhausen omega spectra. -/
theorem waldhausenSpectrumMap_weak_of_highHomotopy (S : WaldhausenSpectrumStructure.{u})
    {C D : WaldhausenCat.{u}} (f : C ⟶ D)
    (hC : ∀ r : ℕ, PathConnectedSpace (spectrumSpace C (r + 1)))
    (hD : ∀ r : ℕ, PathConnectedSpace (spectrumSpace D (r + 1)))
    (h : ∀ r n : ℕ, Function.Bijective (piSuccMap (n + 2) (spectrumMap f (r + 1)))) :
    spectrumWeakEquivalences (waldhausenSpectrumMap S f) := by
  have hPos (r : ℕ) : IsWeakEquivalence (spectrumMap f (r + 1)).map := by
    let := hC r
    let := hD r
    apply weakOfPathConnected
    intro n
    exact spectrumBijectiveOfSuccessor S f (r + 1) n
      (spectrumBijectiveOfSuccessor S f (r + 2) (n + 1) (h (r + 2) n))
  intro r
  cases r with
  | zero =>
    change IsWeakEquivalence (spectrumMap f 0).map
    have he : (loopMap (spectrumMap f 1)).map = (spectrumMap f 0).map := by
      apply ContinuousMap.ext
      intro x
      have hx := S.natural f 0 x
      rw [S.zero C, S.zero D] at hx
      exact hx
    rw [← he]
    exact loopMapWeak _ (hPos 0)
  | succ r => exact hPos r

end KTheoryFoundations.Waldhausen
