import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_7
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.CohomologyPairs P202Specs.RelativeSingularChains
namespace JointTopology.Bundles
open Indices BDiagonalSpec PoincareHopfSpec ThomClass
open BundleOrientationSpec (coords cycleValue)
open BundleOrientation (project coords_project)
open P202Specs.SingularChains (Chains)
open private repCycle from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiagonalVertical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
attribute [-instance] AddCommGroup.toIntModule

variable {M : Type} [TopologicalSpace M]

/-- Evaluate the ordinary representative on the very cycle used for 4.6. -/
lemma realizesEvaluation {n : ℕ} (hn : 0 < n) (a : BDiagonalSpec.coc ℤ M n)
    (C : relativeCohomology ℤ ℤ (supportedPair M Set.univ) n)
    (hc : Realizes (Submodule.Quotient.mk a) C)
    (z : Chains ℤ (TopCat.of M) n) (u : SupportedGroup ℤ M Set.univ n)
    (hz : DiskSpec.Represents ℤ (supportedPair M Set.univ) z u) :
    JointTopology.Chains.relativePairing_value ℤ ℤ _ _ C u = ev (R := ℤ) a.val.val z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨w,b,hw,hb,hb'⟩ := hc
  let P := supportedPair M Set.univ
  let v := JointTopology.Chains.relativePairing_value ℤ ℤ P (k+1 : ℕ) C
  obtain ⟨y,hy,ey⟩ := repCycle hz
  let w' : constC P ZZ (k+1) :=
    ⟨w.val.val,fun _ h => (h (Classical.arbitrary _) (Set.mem_univ _)).elim⟩
  have hval := (value_iff P ZZ (k+1) w' v (map_zero v)).mp
    ⟨b,hb',fun x => by rw [hb]⟩ y
  have eq : project P z = y.val :=
    (coords P (k+1)).injective ((coords_project P _ z).trans hy.symm)
  rw [← eq, functional_project, ey] at hval
  refine hval.symm.trans ?_
  have hzero : (Submodule.Quotient.mk (w-a) : EulerSpec.ordinary ℤ M (k+1)) = 0 :=
    sub_eq_zero.mpr hw
  have h := eval_zero k (w-a) hzero z (fundamentalCycle z u hz)
  change Compare.evaluate (TopCat.of M) ZZ _ (w.val.val-a.val.val) z = 0 at h
  rw [map_sub,LinearMap.sub_apply] at h
  exact sub_eq_zero.mp h

lemma finiteZeros [CompactSpace M] (V : VBundle ℝ M) (s : ∀ x, V.E x)
    (hs : Continuous (fun x => (⟨x,s x⟩ : V.Total))) (hi : IsDiscrete (zeros V s)) :
    (zeros V s).Finite := by
  have h : IsOpen (zeros V s)ᶜ := (ThomSum.openPunctured V).preimage hs
  exact (isOpen_compl_iff.mp h).isCompact.finite hi

theorem poincareHopf : poincareHopfType := by
  intro d M _ _ S o hd
  obtain ⟨fin,c,q,V,O,g,t,hp,hr,hs,hq,hV,hg,ht,a,z,u,ha,hz,hu,hev⟩ :=
    tangentEuler S o hd
  subst d
  obtain ⟨e,U,he,hU,C,hC,hpair,count⟩ := positiveTheorem V O hp t
  refine ⟨fin,c,q,V,O,g,t,hp,q.val,u,U,C,rfl,hs,hq,hV,hg,ht,HEq.rfl,hu,
    ⟨e,he,?_⟩,hC,hpair,?_,?_⟩
  · have h : (fun x => e x ((O.fiber x).symm (t.hom.app ⟨x⟩ (1 : ℤ)))) =
        (fun x => e x (g x)) := by
      funext x
      rw [ht,LinearEquiv.symm_apply_apply]
    rwa [h] at hU
  · rw [← hpair]
    rw [← eq_of_heq ha] at hC
    exact (realizesEvaluation hp a C hC z u hz).trans hev
  intro s hcont hi
  have hf := finiteZeros V s hcont hi
  refine ⟨hf,?_,?_,fun z L => transverseDisk L⟩
  · let := hf.fintype
    exact (count _ q isCompact_univ s hcont).1
  · intro inst L
    obtain ⟨μ,⟨hμ,hsum⟩,_⟩ := (count _ q isCompact_univ s hcont).2 L
    have eq := (Orientation.compact ℤ V.rank M _ q Set.univ isCompact_univ).unique hμ hu
    rw [eq,hpair] at hsum
    exact hsum.symm

end JointTopology.Bundles
