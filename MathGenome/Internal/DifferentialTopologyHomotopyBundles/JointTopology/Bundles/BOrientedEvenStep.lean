import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEvenRing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSphereRank
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOrientedEvenStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEuler
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs

noncomputable section
open CategoryTheory P202Specs.CupProduct P202Specs.CohomologyPairs
namespace JointTopology.OrientedRings
open scoped Bundles.Frames
open SphereRank Characteristic OddRing ProjectiveFormula EulerSpec BundleOrientationSpec
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

variable {K : Type} [CommRing K] (ν : NaturalCohomologyRing.{0,0} K)
variable (μ : NaturalCohomologyRing.{0,0} ℤ)

/-- A single common integral cocycle suffices, since changing coefficients
preserves cohomologous cocycles. -/
private lemma squareChange {Y : TopCat.{0}} {n d : ℕ} (hd : n+n = d) (hn : 0 < d)
    {b : H ℤ Y n} {e : H K Y n} {f} (hb : Rep b f)
    (he : Rep e (fun s => (f s : K))) :
    ∀ g, Rep (S := ℤ) (Y := Y) (n := d) (hd ▸ (μ.ring Y).product n n b b) g →
      Rep (S := K) (Y := Y) (n := d) (hd ▸ (ν.ring Y).product n n e e) (fun s => (g s : K)) := by
  subst d
  obtain ⟨u,rfl,hu⟩ := hb
  obtain ⟨v,rfl,hv⟩ := he
  obtain ⟨a,ha,ea⟩ := (μ.ring Y).represents n n u u
  obtain ⟨c,hc,ec⟩ := (ν.ring Y).represents n n v v
  have change (k : ℕ) (h : 0 < k) (z : H ℤ Y k) :
      ∃ w : H K Y k, ∀ g, Rep z g → Rep w (fun s => (g s : K)) := by
    cases k with
    | zero => omega
    | succ k => exact change_exists K z
  obtain ⟨w,hw⟩ := change _ hn ((ordinaryCochains ℤ ℤ Y).homologyπ ((n+n : ℕ) : ℤ) a)
  rw [ea,ec]
  have eq : (ordinaryCochains K K Y).homologyπ ((n+n : ℕ) : ℤ) c = w := by
    refine rep_unique ?_ (hw _ ⟨a,rfl,fun _ => rfl⟩)
    refine ⟨c,rfl,fun s => ?_⟩
    simp only [hc,ha,P202.CupProduct.cup_single,
      one_mul,hu,hv,Int.cast_mul]
  rw [eq]
  exact hw

private lemma topSquare {Y : Type} [TopologicalSpace Y]
    (U : Plane Y) (C : Complexification U.V) (m : ℕ) (r : U.V.rank = 2*m)
    (h : 0 < U.V.rank) (e : H K (TopCat.of Y) U.V.rank)
    (he : ∀ c : SphereGysinSpec.Z (constLine K Y) U.V.rank,
      SphereGysinSpec.cl c = orientedEuler U.V U.O K h U.t → Rep e c.val.val) :
    letI := (ν.ring (TopCat.of Y)).gradedRing
    IsP μ C m ((DirectSum.of _ _ e : HStar K (TopCat.of Y)) ^ 2) := by
  letI := (ν.ring (TopCat.of Y)).gradedRing
  obtain ⟨a,ha,b,hb,ep⟩ := (Characteristic.pontryaginTop μ C m r).1 h U.O U.t
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective _ (integralEuler U.V U.O h)
  obtain ⟨l,hl,fl⟩ := (Euler.images U.V U.O ℤ h).2 U.t z hz
  obtain ⟨k,hk,fk⟩ := (Euler.images U.V U.O K h).2 U.t z hz
  obtain ⟨t,ht⟩ := isImage_exists (R := ℤ) (𝟙 (constLine ℤ Y))
    (orientedEuler U.V U.O ℤ h U.t) rfl h
  have bt : b = t := rep_unique hb (ht a ha)
  have bl : Rep b l.val.val := bt.symm ▸ ht l hl
  have ek : Rep e (fun s => (Int.cast (R := K) (l.val.val s))) := by
    have eq : (fun s => (Int.cast (R := K) (l.val.val s))) = k.val.val := by
      funext s
      rw [fl,fk]
      simp [EulerSpec.convert]
      rfl
    rw [eq]
    exact he k hk
  have hd : U.V.rank + U.V.rank = 4*m := by omega
  refine ⟨hd ▸ (ν.ring (TopCat.of Y)).product _ _ e e,?_,?_⟩
  · rw [pow_two,DirectSum.of_mul_of,(ν.ring (TopCat.of Y)).product_eq]
    exact (show ∀ (d : ℕ) (hd : U.V.rank + U.V.rank = d)
        (v : H K (TopCat.of Y) (U.V.rank + U.V.rank)),
        DirectSum.of (H K (TopCat.of Y)) d (hd ▸ v) = DirectSum.of _ _ v from
      by rintro _ rfl v; rfl) _ hd _
  · rw [ep]
    exact squareChange ν μ hd (by omega) bl ek

theorem evenSuccessor_conditional (step : EvenRing.presentationType)
    (sphere : SphereRank.stepType) : evenSuccessorType := by
  intro K _ _ μ ν n prev Y P _ _ _ _ U M C
  have r := M.link.rank
  have h : 0 < U.V.rank := by omega
  have M' : Model U (2*n+1+1) P := (show 2*(n+1) = 2*n+1+1 by omega) ▸ M
  obtain ⟨hs,W,N,F,_⟩ := sphere _ (by omega : 0 < 2*n+1) U M'
  letI : T2Space (Sph U) := hs
  obtain ⟨B⟩ := Characteristic.complexificationExists W.V
  obtain ⟨D,hD⟩ := prev W N B
  letI := (ν.ring (TopCat.of Y)).gradedRing
  letI := (ν.ring (TopCat.of Y)).algebra
  obtain ⟨_,E,e,he,hX,hp,_⟩ := step (n+1) (by omega) U r h W F C B K μ ν
    ⟨D,fun i => by
      obtain ⟨v,hv,rep⟩ := hD i
      exact ⟨v,hv.symm,rep⟩⟩
  refine ⟨E,fun i => ?_,⟨h,e,hX.symm,he⟩,?_⟩
  · obtain ⟨v,hv,rep⟩ := hp i
    exact ⟨v,hv.symm,rep⟩
  · rw [map_pow,hX]
    exact topSquare ν μ U C _ r h e he

end JointTopology.OrientedRings

theorem _root_.«JointTopology».«OrientedRings».«evenSuccessor» : _root_.«JointTopology».«OrientedRings».«evenSuccessorType» :=
  @_root_.«JointTopology».«OrientedRings».«evenSuccessor_conditional» (@_root_.«JointTopology».«EvenRing».«presentation») (@_root_.«JointTopology».«SphereRank».«step»)
