import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathLayerDualDifferential
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import Mathlib.Algebra.Field.ZMod

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open P202Specs.ChainLES

universe u

namespace JointGeometry.PathLayers
open JointGeometry.PathLayers.Specs

theorem tripleChains_shortExact : Expected.tripleChains_shortExact.{u} := by
  intro B X f p
  exact P202.RelativeFundamentalClass.Triple.ordinary_triple_degreewiseShortExact F₂ _

theorem tripleCochains_shortExact : Expected.tripleCochains_shortExact.{u} := by
  intro B X f p k
  let T := (tripleChains f p).map (HomologicalComplex.eval _ _ k)
  have hT : T.ShortExact := tripleChains_shortExact f p k
  have hinj : Function.Injective T.f.hom := (ModuleCat.mono_iff_injective T.f).mp hT.mono_f
  obtain ⟨r, hr⟩ := T.f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hs : T.f ≫ ModuleCat.ofHom r = 𝟙 _ := ModuleCat.hom_ext hr
  exact P202.CohomologyPairs.dual_shortExact F₂ F₂ T hT ⟨ModuleCat.ofHom r, hs⟩

abbrev pathLayerBoundary : Expected.pathLayerBoundaryType.{u} :=
  Expected.pathLayerBoundary

section Duality

open P202Specs.UniversalCoefficientsCohomology (dualChain evaluation)
open P202.UniversalCoefficientsCohomology (cycleClass_eq cycleClass_surjective evaluation_formula)
open P103.Specs.Ch10.Complexes (cycles)

private theorem representedCycle {c : ComplexShape ℤ}
    (K : HomologicalComplex (ModuleCat.{u} F₂) c) (n j : ℤ) (hj : c.next n = j)
    (z : cycles K n) (hz : K.d n j z.val = 0) :
    P202Specs.ChainLES.cycleClass K j hj z.val hz =
      P202Specs.UniversalCoefficientsCohomology.cycleClass F₂ K n z := by
  rw [cycleClass_eq]
  have h : K.cyclesMk z.val j hj hz = (K.sc n).moduleCatCyclesIso.inv z := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    have he := congrArg (fun f => f z) (K.sc n).moduleCatCyclesIso_inv_iCycles
    change K.iCycles n ((K.sc n).moduleCatCyclesIso.inv z) = z.val at he
    rw [he]
    exact K.i_cyclesMk z.val j hj hz
  change K.homologyπ n (K.cyclesMk z.val j hj hz) = _
  rw [h]

/-- A lift of the cocycle and a lift of the cycle evaluate identically on
the two boundaries, since the dual differential is precomposition. -/
private theorem evaluation_connecting
    (S : ShortComplex (ChainComplex (ModuleCat.{u} F₂) ℤ))
    (h : DegreewiseShortExact S)
    (he : DegreewiseShortExact
      (S.op.map (P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ))))
    (m n : ℤ) (hmn : (ComplexShape.down ℤ).Rel m n)
    (x : (dualChain F₂ F₂ S.X₁).homology n) (y : S.X₃.homology m) :
    evaluation F₂ F₂ S.X₃ m (connecting he n m hmn x) y =
      evaluation F₂ F₂ S.X₁ n x (connecting h m n hmn y) := by
  let E := S.op.map (P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ))
  have hnm : (ComplexShape.up ℤ).Rel n m := hmn
  obtain ⟨z, rfl⟩ := cycleClass_surjective F₂ S.X₃ m y
  obtain ⟨a, rfl⟩ := cycleClass_surjective F₂ E.X₃ n x
  have hz : S.X₃.d m n z.val = 0 := by
    rw [← (ComplexShape.down ℤ).next_eq' hmn]
    exact z.property
  have ha : E.X₃.d n m a.val = 0 := by
    rw [← (ComplexShape.up ℤ).next_eq' hnm]
    exact a.property
  obtain ⟨c, hc, b, ⟨hb, hbc⟩, _⟩ := (P202.ChainLES.module_lift S h).1 m n hmn z.val hz
  obtain ⟨v, hv, w, ⟨hw, hwc⟩, _⟩ := (P202.ChainLES.module_lift E he).1 n m hnm a.val ha
  let bc : cycles S.X₁ n := ⟨b, hbc _⟩
  let wc : cycles E.X₁ m := ⟨w, hwc _⟩
  have hchain := (P202.ChainLES.module_lift S h).2.1 m n hmn z.val hz c hc b hb (hbc _)
  have hcochain := (P202.ChainLES.module_lift E he).2.1 n m hnm a.val ha v hv w hw (hwc _)
  rw [representedCycle S.X₃ m n ((ComplexShape.down ℤ).next_eq' hmn) z hz,
    representedCycle S.X₁ n _ rfl bc (hbc _)] at hchain
  rw [representedCycle E.X₃ n m ((ComplexShape.up ℤ).next_eq' hnm) a ha,
    representedCycle E.X₁ m _ rfl wc (hwc _)] at hcochain
  change connecting h m n hmn _ = _ at hchain
  change connecting he n m hnm _ = _ at hcochain
  have heval₁ := evaluation_formula F₂ F₂ S.X₃ m wc z
  have heval₂ := evaluation_formula F₂ F₂ S.X₁ n a bc
  change evaluation F₂ F₂ S.X₃ m (connecting he n m hnm _) _ =
    evaluation F₂ F₂ S.X₁ n _ (connecting h m n hmn _)
  rw [hchain, hcochain]
  refine heval₁.trans (Eq.trans ?_ heval₂.symm)
  let w' : S.X₃.X m →ₗ[F₂] F₂ := w
  let v' : S.X₂.X n →ₗ[F₂] F₂ := v
  let a' : S.X₁.X n →ₗ[F₂] F₂ := a.val
  change w' z.val = a' b
  change S.g.f m c = z.val at hc
  change S.f.f n b = S.X₂.d m n c at hb
  have hv' : v' (S.f.f n b) = a' b :=
    LinearMap.congr_fun hv b
  have hw' : w' (S.g.f m c) = v' (S.X₂.d m n c) :=
    LinearMap.congr_fun hw c
  rw [← hc, hw', ← hb, hv']

end Duality

theorem layerCoboundary_evaluation : Expected.layerCoboundary_evaluation.{u} := by
  intro B X f p q hb he x y
  let n : ℤ := ((p + q : ℕ) : ℤ)
  let m : ℤ := (((p + 1) + q : ℕ) : ℤ)
  have hmn : (ComplexShape.down ℤ).Rel m n := by
    simp [m, n, Nat.cast_add]
    omega
  let pull := (relativeCohomologyFunctor F₂ n).map (tripleLowerMap f p).op
  let push := (relativeHomologyFunctor F₂ n).map (tripleLowerMap f p)
  change layerEval (layer f (p + 1)) m (connecting he n m hmn (pull x)) y =
    layerEval (layer f p) n x (push (connecting hb m n hmn y))
  calc
    _ = layerEval (tripleLower f p) n (pull x) (connecting hb m n hmn y) :=
      evaluation_connecting (tripleChains f p) hb he m n hmn (pull x) y
    _ = _ := by
      have hn := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
        ((P202Specs.RelativeSingularChains.relativeFunctor (chains F₂)).map (tripleLowerMap f p))
        LinearMap.id n x (connecting hb m n hmn y)
      rw [P202.UniversalCoefficientsCohomology.dualMap_id, LinearMap.id_apply] at hn
      exact hn

theorem cellularCoboundary_of_probeBoundary :
    Expected.cellularCoboundary_of_probeBoundary.{u} := by
  intro B p q hb he g l e normalized i a boundary x
  classical
  apply (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj (fiber B)) q).1
  apply LinearMap.ext
  intro z
  let ev : HC F₂ (fiber B) q →ₗ[F₂] F₂ :=
    (LinearMap.applyₗ (R := F₂) (M₂ := F₂) z).comp (fiberEval B q)
  let evLayer : HR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ) →ₗ[F₂] F₂ :=
    layerEval (layer (endpoint B) p) ((p + q : ℕ) : ℤ) x
  change fiberEval B q (e (p + 1) q (layerCoboundary (endpoint B) p q he x) i) z =
    ev (a.sum fun j c => c • e p q x j)
  let y := cellProbe B (p + 1) q (g (p + 1)) (l (p + 1) i) z
  calc
    _ = layerEval (layer (endpoint B) (p + 1)) (((p + 1) + q : ℕ) : ℤ)
          (layerCoboundary (endpoint B) p q he x) y :=
      normalized (p + 1) q (layerCoboundary (endpoint B) p q he x) i z
    _ = evLayer (pathLayerBoundary (endpoint B) p q hb y) :=
      layerCoboundary_evaluation (endpoint B) p q hb he x y
    _ = evLayer (a.sum fun j c => c • cellProbe B p q (g p) (l p j) z) :=
      congrArg (fun w => evLayer w) (boundary z)
    _ = _ := by
      simp only [Finsupp.sum, map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun k : F₂ => a j • k) (normalized p q x j z).symm

end JointGeometry.PathLayers
