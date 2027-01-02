import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomHomologyLineSign
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexProjective
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Chern

noncomputable section
open JointTopology JointTopology.Bundles Projective LineSpaces Characteristic
open P202Specs.CupProduct P202.Cellular
namespace IndexGeometry.TOP05.ThomHomologyLineSign
open ComplexProjectiveSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

private lemma normalized {x y : H ℤ limitSpace 2}
    (hx : ThomHomologySpec.Positive x) (hy : ThomHomologySpec.Positive y) : x = y := by
  obtain ⟨i,g,hg,j,_⟩ := complexRestriction
  obtain ⟨F⟩ := P202.ComplexProjectiveRing.fundamentalClasses 1
  have value (v : H ℤ limitSpace 2) (hv : ThomHomologySpec.Positive v) :
      eval (res ℂ ℤ 2 v) g = 1 := by
    obtain ⟨u,hu,ev⟩ := hv
    rw [← (ComplexProjective.compareFundamental hu F).symm.trans
      (ComplexProjective.compareFundamental hg F)]
    exact ev
  exact i.1 (j.1 ((value x hx).trans (value y hy).symm))

private lemma transport {B : Type} [TopologicalSpace B] (V W : JointTopology.VBundle ℂ B)
    (a : ∀ z, V.E z →ₗ[ℂ] (ℕ → ℂ)) (b : ∀ z, W.E z →ₗ[ℂ] (ℕ → ℂ))
    (ha : ∀ z, Function.Injective (a z)) (hb : ∀ z, Function.Injective (b z))
    (hr : ∀ z (v : ℕ → ℂ), v ∈ LinearMap.range (a z) ↔ star v ∈ LinearMap.range (b z))
    (ca : ∀ (D : Type) [TopologicalSpace D] (p : D → B), Continuous p →
      ∀ u : ∀ d, V.E (p d), Continuous (fun d => (⟨p d,u d⟩ : V.Total)) ↔
        Continuous (fun d => a (p d) (u d)))
    (cb : ∀ (D : Type) [TopologicalSpace D] (p : D → B), Continuous p →
      ∀ u : ∀ d, W.E (p d), Continuous (fun d => (⟨p d,u d⟩ : W.Total)) ↔
        Continuous (fun d => b (p d) (u d))) :
    LineEuler.Conjugate V W := by
  have ex (z : B) (v : V.E z) : ∃ w, b z w = star (a z v) :=
    (hr z _).mp ⟨v,rfl⟩
  choose f hf using ex
  have anti (z : B) (c : ℂ) (v : V.E z) : f z (c • v) = star c • f z v := by
    apply hb z
    rw [hf,map_smul,map_smul,hf,star_smul]
  have bij (z : B) : Function.Bijective (f z) := by
    constructor
    · intro v w h
      apply ha z
      apply star_injective
      rw [← hf,← hf,h]
    · intro w
      obtain ⟨v,hv⟩ := (hr z (star (b z w))).mpr (by rw [star_star]; exact ⟨w,rfl⟩)
      exact ⟨v,hb z (by rw [hf,hv,star_star])⟩
  let l (z : B) : V.underlyingReal.E z →ₗ[ℝ] W.underlyingReal.E z :=
    { toFun := f z
      map_add' := by
        intro u v
        change f z (u + v) = f z u + f z v
        apply hb z
        rw [hf,map_add,map_add,hf,hf,star_add]
      map_smul' := by
        intro c v
        change f z ((c : ℂ) • (show V.E z from v)) = (c : ℂ) • f z v
        rw [anti, Complex.star_def, Complex.conj_ofReal] }
  let e := fun z => LinearEquiv.ofBijective (l z) (bij z)
  have rev (z : B) (w : W.E z) : a z ((e z).symm w) = star (b z w) := by
    have h : f z ((e z).symm w) = w := (e z).apply_symm_apply w
    apply star_injective
    rw [← hf,h,star_star]
  refine ⟨⟨e,?_,?_⟩,anti⟩
  · have cp : Continuous V.proj := FiberBundle.continuous_proj _ _
    have c := (ca V.Total V.proj cp (fun t => t.2)).mp continuous_id
    apply (cb V.Total V.proj cp (fun t => f t.1 t.2)).mpr
    exact c.star.congr (fun t => (hf t.1 t.2).symm)
  · have cp : Continuous W.proj := FiberBundle.continuous_proj _ _
    have c := (cb W.Total W.proj cp (fun t => t.2)).mp continuous_id
    apply (ca W.Total W.proj cp (fun t => (e t.1).symm t.2)).mpr
    exact c.star.congr (fun t => (rev t.1 t.2).symm)

theorem first : ThomHomologyLineSignSpec.first := by
  intro μ x hx n T ht hT B V W hW a b ha hb ra rb ca cb
  have hc := transport V W a b ha hb (by intro z v; rw [ra]; exact rb z v) ca cb
  obtain ⟨E,laws,y,cls,_,g,hg,ev,_⟩ := Characteristic.complexLine
  have hxy : x = -y := by
    apply normalized hx
    refine ⟨g,hg,?_⟩
    change eval (res ℂ ℤ 2 (-y)) g = 1
    rw [map_neg,map_neg,LinearMap.neg_apply,ev,neg_neg]
  obtain ⟨cw,_⟩ := ProjectiveRing.cells ℂ
  let _ : CWStructure (Lines ℂ n) := cw n
  have hV : V.rank = 1 := hT
  have hv : E V hV = ComplexProjectiveSpec.restrict n 2 y :=
    (cls.2.2 V hV).2.2 T ht (stage n)
      ⟨⟨fun _ => LinearEquiv.refl ℂ _,continuous_id,continuous_id⟩⟩
  exact ((laws W hW).2.1 μ).trans (((laws V hV).2.2.2.1 W hW hc).trans (by
    rw [hv,hxy,map_neg]))

end IndexGeometry.TOP05.ThomHomologyLineSign
