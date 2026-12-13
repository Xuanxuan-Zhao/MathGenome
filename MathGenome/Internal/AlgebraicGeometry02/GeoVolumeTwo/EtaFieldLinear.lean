import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFieldLinear
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZFlat
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Batteries.Tactic.OpenPrivate

open CategoryTheory Limits AlgebraicGeometry
open SchemeFoundations.LineBundleSpecs (unit)
open scoped TensorProduct
open private unit_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFieldLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem tensor_eq_extend {k K : Type u} [Field k] [Field K] [Algebra k K]
    (V : ModuleCat.{u} k) :
    ModuleCat.of K (K ⊗[k] V) = (ModuleCat.extendScalars (algebraMap k K)).obj V := by
  exact congrArg (fun (_ : Algebra k K) => ModuleCat.of K (K ⊗[k] V))
    (toAlgebra_algebraMap (R := k) (S := K)).symm

theorem equivalence : Specs.GeoVolumeTwo.EtaFieldLinear.equivalence.{u} := by
  intro k K _ _ _ X hX p hp n
  let : CompactSpace (Over.mk p).left := hX
  let : IsSeparated (Over.mk p).hom := hp
  let f := Spec.map (CommRingCat.ofHom (algebraMap k K))
  obtain ⟨e, _⟩ := ZFlat.field (k := k) (R := K) (Over.mk p) (unit X)
    (unit_isQuasicoherent X) n
  exact ⟨(eqToIso (tensor_eq_extend (K := K) ((baseCohomology p ⊤ n).obj (unit X))) ≪≫ e ≪≫ (baseCohomology (pullback.snd p f) ⊤ n).mapIso
    (SchemeFoundations.LineBundles.pullbackUnitIso (pullback.fst p f))).toLinearEquiv⟩

/-- Recover a tensor from finitely many projections of its image. The support
bound may depend on the tensor, so the extension need not be finite. -/
theorem extendWithProjections {k K V W : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup W] [Module K W]
    (e : (K ⊗[k] V) ≃ₗ[K] W) (A : V →+ W)
    (hA : ∀ (a : k) (x : V), A (a • x) = algebraMap k K a • A x)
    (hR : ∀ l : K →ₗ[k] k, ∃ R : W →+ V, ∀ (b : K) (x : V), R (b • A x) = l b • x) :
    ∃ d : (K ⊗[k] V) ≃ₗ[K] W, ∀ x : V, d (1 ⊗ₜ[k] x) = A x := by
  classical
  let : Module k W := Module.compHom W (algebraMap k K)
  let : IsScalarTower k K W := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let a : V →ₗ[k] W := { A with map_smul' := hA }
  let f := a.liftBaseChange K
  let B := Module.Free.chooseBasis k K
  choose R h using fun i => hR (B.coord i)
  have recover (z : K ⊗[k] V) : ∃ s : Finset (Module.Free.ChooseBasisIndex k K),
      ∀ t : Finset _, s ⊆ t → (∑ i ∈ t, B i ⊗ₜ[k] R i (f z)) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      refine ⟨(B.repr b).support, fun t ht => ?_⟩
      have hb : ∑ i ∈ t, B.coord i b • B i = b := by
        refine Eq.trans (Finset.sum_subset ht ?_).symm ?_
        · intro i _ hi
          have hi' : B.repr b i = 0 := by simpa using hi
          change B.repr b i • B i = 0
          rw [hi', zero_smul]
        · exact B.linearCombination_repr b
      change (∑ i ∈ t, B i ⊗ₜ[k] R i (b • A x)) = _
      simp only [h, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, hb]
    | add x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      refine ⟨s ∪ t, fun u hu => ?_⟩
      obtain ⟨h₁, h₂⟩ := Finset.union_subset_iff.mp hu
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hs u h₁, ht u h₂]
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun z hz => ?_
    obtain ⟨s, hs⟩ := recover z
    simpa [hz] using (hs s (le_refl _)).symm
  let : Module.Finite K (K ⊗[k] V) := Module.Finite.of_basis ((Module.finBasis k V).baseChange K)
  let : FiniteDimensional K W := e.finiteDimensional
  refine ⟨f.linearEquivOfInjective inj e.finrank_eq, fun x => ?_⟩
  exact a.liftBaseChange_one_tmul K x

theorem normalized : Specs.GeoVolumeTwo.EtaFieldLinear.normalized.{u} := by
  intro k K _ _ _ X _ p _ n q V W hV A hA hR
  obtain ⟨e⟩ := equivalence (K := K) p n
  exact extendWithProjections e A hA hR

end GeoVolumeTwo.EtaFieldLinear
