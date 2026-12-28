import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveLineTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSimplex
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSmooth

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory P202Specs P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.LocalOrientation P202Specs.ComplexProjectiveRing
open P202.ComplexProjectiveRing P202.ComplexProjective
namespace JointTopology.ProjectiveLineTransport
open Bundles.Projective ProjectiveRingSpec DiskSpec

private def swap : projectiveSpace 1 ⟶ projectiveSpace 1 :=
  TopCat.ofHom ⟨coordinatePermutation 1 (Equiv.swap 0 1),
    (coordinatePermutation 1 (Equiv.swap 0 1)).continuous⟩

private def toLine : projectiveSpace 1 ⟶ X ℂ 1 := swap ≫ forward (complexEquiv 1)

private lemma toLine_affine (z : Fin 1 → ℂ) :
    (toLine (affineChart 1 1 le_rfl z) : Lines ℂ 1).space =
      Submodule.span ℂ {pad (n := 1) (LineValueSpec.affineVector (z 0))} := by
  let v := coordinateVector 1 1 z 1
  let e := LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
  have hn : e v ≠ 0 := fun h => coordinateVector_nonzero 1 1 le_rfl z
    (e.injective (h.trans e.map_zero.symm))
  have hv : e v = LineValueSpec.affineVector (z 0) := by
    funext i
    change v (Equiv.swap 0 1 i) = LineValueSpec.affineVector (z 0) i
    fin_cases i <;> simp [v,coordinateVector,LineValueSpec.affineVector]
  change (line (n := 1) ⟨e v,hn⟩).space = _
  rw [line_span]
  exact congrArg (fun w => Submodule.span ℂ {pad (n := 1) w}) hv

private lemma inc_square {n : ℕ} (h : 1 ≤ n) (e : Space n ≃ₜ Lines ℂ n)
    (he : ComplexMap n e) (i : C(Lines ℂ 1, Lines ℂ n))
    (hi : ∀ x, i x = Bundles.Projective.inclusion h x) :
    forward (complexEquiv 1) ≫ TopCat.ofHom i = standardInclusion n 1 h ≫ forward e := by
  ext x
  obtain ⟨v,rfl⟩ := (quotientMap_quotient 1).surjective x
  let w := inclusionVector n 1 h v.val
  have hn : w ≠ 0 := fun hz => v.property ((inclusionVector_injective n 1 h)
    (hz.trans (map_zero _).symm))
  change i (line v) = e (quotientMap n ⟨w,hn⟩)
  rw [hi]
  apply line_ext
  change (line v).space = (e (quotientMap n ⟨w,hn⟩)).space
  rw [line_span,he]
  have hp : pad v.val = pad w := by
    funext j
    by_cases h1 : j ≤ 1
    · have h2 : j < n+1 := by omega
      have h3 : j < 2 := by omega
      simp [pad,h1,h2,h3,w,inclusionVector]
    · have h3 : ¬ j < 2 := by omega
      by_cases h2 : j < n+1 <;> simp [pad,h1,h2,h3,w,inclusionVector]
  rw [hp]

private lemma local_value (p : Lines ℂ 1)
    (L : localPair (Space 1) (projectiveOrigin 1) ⟶ localPair (Lines ℂ 1) p)
    (F : ComplexFundamentalData 1) :
    absoluteToRelative (localPair (Lines ℂ 1) p) 2
      ((homologyFunctor ℤ ℤ 2).map L.map F.fundamental) =
    (relativeHomologyFunctor ℤ ℤ 2).map L (F.orientation.val (projectiveOrigin 1)) := by
  rw [← fundamental_toLocal]
  have h := congrArg (fun g => HomologicalComplex.homologyMap g (2 : ℤ))
    (projection_map (ordinaryFunctor ℤ ℤ) L)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h.symm F.fundamental

theorem transport : ProjectiveLineTransportSpec.transportType := by
  intro n h e he F i hi p hp A hA
  obtain ⟨B,hB,g,hg,hlocal⟩ := ProjectiveSimplex.positive 1 F
  have horigin : toLine (projectiveOrigin 1) = p :=
    line_ext ((toLine_affine 0).trans hp.symm)
  have hinj : Function.Injective toLine :=
    (complexEquiv 1).injective.comp (coordinatePermutation 1 (Equiv.swap 0 1)).injective
  let L : localPair (Space 1) (projectiveOrigin 1) ⟶ localPair (Lines ℂ 1) p :=
    ⟨toLine, fun _ hx eq => hx (hinj (eq.trans horigin.symm))⟩
  have chart : B ≫ L = A := by
    apply PairMap.ext
    ext z
    change toLine (B.map z) = A.map z
    rw [hB]
    apply line_ext
    rw [toLine_affine, hA]
    rfl
  refine ⟨(homologyFunctor ℤ ℤ 2).map toLine F.fundamental, g, hg, ?_, ?_⟩
  · refine (local_value p L F).trans ?_
    rw [← chart, CategoryTheory.Functor.map_comp, ModuleCat.comp_apply]
    exact congrArg ((relativeHomologyFunctor ℤ ℤ 2).map L) hlocal.symm
  · have hs : (homologyFunctor ℤ ℤ 2).map swap = 𝟙 _ := by
      have hs := (P202.PrismHomotopy.homology ℤ ℤ (coordinateSwapHomotopy 1 0 1) 2).1
      rw [(homologyFunctor ℤ ℤ 2).map_id] at hs
      exact hs.symm
    rw [← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp, toLine,
      Category.assoc, inc_square h e he i hi, CategoryTheory.Functor.map_comp,
      hs, Category.id_comp]

end JointTopology.ProjectiveLineTransport
