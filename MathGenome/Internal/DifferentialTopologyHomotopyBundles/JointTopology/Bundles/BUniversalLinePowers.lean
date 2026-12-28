import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BUniversalLinePowers
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTorusLines
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14

noncomputable section
namespace JointTopology.Bundles.UniversalLinePowers
open P202Specs.CupProduct LineSpaces ProjectiveProducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Evaluate the classification law on the identity pullback, comparing
it with naturality for the same pullback. -/
private lemma tautValue {K R : Type} [RCLike K] [CommRing R] {q : ℤ}
    {a : LineClass.H R q (LineSpaces.Infinite K)} {c : LineClass.Classifier K R q}
    (hc : LineClass.Classifies a c) [P202.Cellular.CWStructure (LineSpaces.Infinite K)]
    (W : VBundle K (LineSpaces.Infinite K)) (t : LineClass.Taut W) (h : W.rank = 1) :
    c W h = a := by
  let f := ContinuousMap.id (LineSpaces.Infinite K)
  have hn := (hc.2.2 W h).2.1 f
  have ht := (hc.2.2 (W.pullback f) h).2.2 W t f
    ⟨⟨fun _ => LinearEquiv.refl K _, continuous_id, continuous_id⟩⟩
  exact (LineClass.pullId _).symm.trans (hn.symm.trans (ht.trans (LineClass.pullId _)))

theorem real : realType := by
  intro μ
  obtain ⟨E,law,a,ha,hc,_⟩ := Characteristic.realLine
  obtain ⟨W,t,h⟩ := hc.1
  letI := ((Grass.Schubert.ordinary ℝ).choose 1).cw
  have eq : Characteristic.sw μ W 1 = a := ((law W h).2.1 μ).trans (tautValue hc W t h)
  refine ⟨W,t,h,?_⟩
  rw [eq]
  apply allPowers μ a (by decide) (by decide) (eventuallyStable ℝ (ZMod 2))
  intro n
  obtain ⟨v,hv,hgen⟩ := realFinite μ n
  have e : hPullback (ZMod 2) (stage ℝ n) 1 a = v := by
    refine ProjectiveRing.real_detection n _ v ?_ hgen
    intro hn hz
    have az : a = 0 := (oneRange ℝ (ZMod 2) n 1 (by simp [hn])).1
      (hz.trans (map_zero _).symm)
    exact ha (az ▸ map_zero _)
  rwa [e]

/-- A class pairing to minus one generates a group isomorphic to ℤ,
even when the isomorphism uses a different evaluation. -/
private lemma spans {M : Type} [AddCommGroup M] (e l : M →ₗ[ℤ] ℤ)
    (he : Function.Bijective e) (a : M) (ha : l a = -1) (x : M) :
    ∃ k : ℤ, k • a = x := by
  obtain ⟨b,hb⟩ := he.2 1
  have repr (y : M) : e y • b = y := he.1 (by
    rw [map_zsmul,hb,zsmul_eq_mul,Int.cast_id,mul_one])
  have mul := congrArg l (repr a)
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id,ha] at mul
  refine ⟨-(e x * l b),he.1 ?_⟩
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id,neg_mul,mul_assoc,mul_comm (l b),mul]
  simp

theorem complex : complexType := by
  intro μ
  obtain ⟨E,law,a,hc,_,g,_,hg,_⟩ := Characteristic.complexLine
  obtain ⟨W,t,h⟩ := hc.1
  letI := ((Grass.Schubert.ordinary ℂ).choose 1).cw
  have eq : Characteristic.chern μ W 1 = a := ((law W h).2.1 μ).trans (tautValue hc W t h)
  refine ⟨W,t,h,?_⟩
  rw [eq]
  obtain ⟨hr,u,_,hu,_⟩ := complexRestriction
  let pairing := fun z => (LinearMap.applyₗ (R := ℤ) z).comp (eval.comp (res ℂ ℤ 2))
  have gen := spans (pairing u) (pairing g) (hu.comp hr) a hg
  apply allPowers μ a (by decide) (by norm_num) (eventuallyStable ℂ ℤ)
  intro n
  obtain ⟨v,_,hv,_⟩ := complexFinite ℤ μ n
  apply replaceGenerator μ v (by decide) hv
  intro hn y
  have bound : 2+1 < Module.finrank ℝ ℂ * (n+1) := by
    rw [Complex.finrank_real_complex]
    omega
  obtain ⟨x,rfl⟩ := (oneRange ℂ ℤ n 2 (by omega)).2 bound y
  obtain ⟨k,rfl⟩ := gen x
  refine ⟨Int.cast (R := ℤ) k,?_⟩
  dsimp only
  rw [Int.cast_smul_eq_zsmul,map_zsmul]

end JointTopology.Bundles.UniversalLinePowers
