import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereSum
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HDiskClass
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
namespace JointTopology.Homotopy.C2_6
open P202Specs.Topology C1_1.Spec Submodule
set_option maxHeartbeats 800000

private theorem existsPresentation (n : ℕ) (p : Sphere (n+2)) :
    ∃ q : CubeMap (n+2) p, Spec.presentation q := by
  obtain ⟨x,q,hq,hb,hf,_⟩ := C1_1.spheres.{0} (n+1)
  let R := (ℝ ∙ (x.val - p.val))ᗮ.reflection
  let e : Sphere (n+2) ≃ₜ Sphere (n+2) :=
    R.toHomeomorph.subtype fun z => by
      change z ∈ Metric.sphere 0 1 ↔ R z ∈ Metric.sphere 0 1
      simp
  have hx : e x = p := Subtype.ext (reflection_sub
    ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere p).symm))
  have h (t) : e (q t) = p ↔ t ∈ CubeBoundary (n+2) := by
    rw [← hx, e.injective.eq_iff, hb]
  refine ⟨⟨⟨e ∘ q, e.continuous.comp q.continuous⟩, fun t ht => (h t).mpr ht⟩,
    .of_surjective_continuous (e.surjective.comp hq.surjective)
      (e.continuous.comp q.continuous), h, ?_⟩
  intro s t he
  exact (hf s t (e.injective he)).imp_right fun hs => (congrArg e hs).trans hx

private theorem bijectiveOfGenerator {A : Type} [AddCommGroup A] (a : A)
    (gen : ∀ b : A, ∃ k : ℤ, b = k • a) (d : A →+ ℤ) (ha : d a = 1) :
    Function.Bijective d := by
  have right (k : ℤ) : d (k • a) = k := by simp [map_zsmul, ha]
  have left (b : A) : d b • a = b := by
    obtain ⟨k,rfl⟩ := gen b
    rw [right]
  exact ⟨fun b c h => (left b).symm.trans ((congrArg (fun k : ℤ => k • a) h).trans (left c)),
    fun k => ⟨k • a, right k⟩⟩

theorem degree : Spec.degree := by
  intro n p
  refine ⟨existsPresentation n p, ?_⟩
  rintro q ⟨hq,hb,hf⟩
  obtain ⟨e,d,hd,formula⟩ := HDiskClass.degree n p q hq hb hf
  obtain ⟨F,hF,_,surj,_⟩ := HCubeSphere.descent (n+1) p q.val hq hb hf _ p
  have gen (b : HPi.Spec.additivePi (n+1) _ p) :
      ∃ k : ℤ, b = k • Additive.ofMul (cubeClass q) := by
    obtain ⟨g,hg⟩ := surj b.toMul
    change cubeClass (F g) = b.toMul at hg
    have eq : F g = cubeMap g q := Subtype.ext (hF g)
    obtain ⟨k,hk⟩ := (HSphereSum.generation n p q hq hb hf g).1
    refine ⟨k, ?_⟩
    change Additive.ofMul b.toMul = _
    rw [← hg, eq, hk, ofMul_zpow]
  exact ⟨e, AddEquiv.ofBijective d (bijectiveOfGenerator _ gen d hd), hd,
    fun g => formula g (cubeMap g q) rfl⟩

end JointTopology.Homotopy.C2_6
