import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelParity
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTopEuler

noncomputable section
namespace JointTopology.Bundles.Stages.Connecting
open CategoryTheory P202Specs.CupProduct P202.Cellular P202Specs.Topology
open EulerCell EulerOb BOrientationSpec Characteristic ProjectiveFormula
open Top03Specs.LocalSingular (vertex postcompose)
open P202Specs.RelativeSingularChains P202Specs.SingularChains
open LocalSystems
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
attribute [-instance] AddCommGroup.toIntModule
variable {X : Type} [TopologicalSpace X] (V : VBundle ℝ X)
local notation "R" => ZMod 2
local notation "M" => ModuleCat.of ℤ (ZMod 2)
local notation "std" => (fun z : DiskSpec.E 1 => z 0)
variable (μ : NaturalCohomologyRing.{0,0} R)


/-- Split a globally framed bundle into pullbacks of the scalar line on a point. -/
private theorem trivialTotal (p : X) {m : ℕ}
    (e : V.Iso (VBundle.trivial ℝ X m)) :
    letI := (μ.ring (TopCat.of X)).gradedRing
    total μ std V = 1 := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  have hm : V.rank = m := by
    rw [← show Module.finrank ℝ (V.E p) = V.rank from
      (VectorBundle.continuousLinearEquivAt ℝ V.F V.E p).toLinearEquiv.finrank_eq,
      (e.equiv p).finrank_eq]
    exact (Module.finrank_pi ℝ (ι := Fin m)).trans (Fintype.card_fin _)
  subst m
  let A := VBundle.scalar ℝ PUnit
  let f : C(X,PUnit) := ContinuousMap.const _ PUnit.unit
  let L := A.pullback f
  have h : LineSplitting V (fun _ => L) := by
    refine ⟨fun _ => Module.finrank_self ℝ, fun x => e.equiv x, ?_⟩
    intro j
    have c := (Bundle.Trivial.isInducing_toProd X (Fin V.rank → ℝ)).continuous.comp e.continuous
    have v := (continuous_apply j).comp c.snd
    exact (inducing_pullbackTotalSpaceEmbedding A.F A.E f).continuous_iff.mpr (c.fst.prodMk (
      (Bundle.Trivial.isInducing_toProd PUnit ℝ).continuous_iff.mpr
        (continuous_const.prodMk v)))
  have hz : classes μ std L 1 = 0 :=
    ((Characteristic.real μ A).2.2.2.2.2 f 1).trans
      (BLerayLocal.const_positive (U := TopCat.of PUnit) PUnit.unit (TopCat.of X) 0 (sw μ A 1))
  rw [total_split μ std V _ (splitReal μ V _ h)]
  simp [hz]

/-- Project the Whitney formula to the summand indexed by the rank. -/
private theorem stableZero (p : X) {m j : ℕ} (hr : 0 < V.rank)
    (e : (V.sum (VBundle.trivial ℝ X j)).Iso (VBundle.trivial ℝ X m)) :
    sw μ V V.rank = 0 := by
  letI := (μ.ring (TopCat.of X)).gradedRing
  let W := VBundle.trivial ℝ X j
  have hw : total μ std W = 1 := trivialTotal W μ p (m := j)
    ⟨fun _ => LinearEquiv.refl _ _,continuous_id,continuous_id⟩
  have he := trivialTotal _ μ p e
  rw [show total μ std (V.sum W) = _ from whitneyReal μ V W,hw,mul_one] at he
  have hs : ∑ j, liftCoeff V (Characteristic.coeff μ std V) j = 0 :=
    add_left_cancel (he.trans (add_zero _).symm)
  let i : Fin V.rank := ⟨0,hr⟩
  have hh := congrArg (fun a : HStar R (TopCat.of X) => a (1*(V.rank-i.val))) hs
  dsimp only at hh
  rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hh
  · change classes μ std V (V.rank-i.val) = 0
    rw [(Characteristic.real μ V).2.2.1 i]
    unfold liftCoeff at hh
    rw [DirectSum.of_eq_same] at hh
    exact hh
  · intro j _ hj
    apply DirectSum.of_eq_of_ne
    have : j.val ≠ i.val := fun h => hj (Fin.ext h)
    omega

/-- Subtract the constant pullback of the primitive. On the subspace the two
terms agree, and the coboundary of the subtracted term vanishes everywhere. -/
private theorem primitive (P Q : P202Specs.RelativeSingularChains.Pair.{0}) (f : P ⟶ Q) (p : Q.space)
    (hp : Q.subspace = {p}) {n : ℕ} (hn : 0 < n)
    (b : Simplex Q.space n → R) (hb : ∀ s, inside Q s → b s = 0)
    (h : Rep (0 : H R Q.space n) b) :
    ∃ a : RelativeCochain P (constant P.space M) n,
      a ∈ ThomSpec.boundaries ℤ P (constant P.space M) n ∧
      ∀ s, a.val s = b (postcompose f.map s) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨z,hz,hb'⟩ := h
    obtain ⟨u,hu⟩ := (P202.CupProduct.homologyπ_eq_zero_iff_positive R _ n _).mp hz
    let g : P.space ⟶ Q.space := TopCat.ofHom (ContinuousMap.const _ p)
    let v (s : Simplex Q.space n) := u (Finsupp.single s 1)
    let w : RelativeCochain P (constant P.space M) n :=
      ⟨fun s => v (postcompose f.map s) - v (postcompose g s), by
        intro s hs
        have he : postcompose f.map s = postcompose g s := by
          apply (simplexEquiv _ _).injective
          ext x
          have hx := f.mapsTo (hs x)
          rw [hp] at hx
          exact hx
        change v _ - v _ = 0
        rw [he,sub_self]⟩
    refine ⟨relativeCoboundary P _ n w, ⟨w,rfl⟩, fun s => ?_⟩
    have aux (t : Simplex Q.space (n+1)) :
        ∑ i : Fin (n+2), (-1 : ℤ)^i.val • v (face i t) = b t := by
      rw [← hb',← hu]
      change _ = u (P202Specs.SingularChains.boundary R R Q.space n _)
      rw [P202.SingularChains.boundary_single,map_sum]
      exact Finset.sum_congr rfl (fun i _ => (map_zsmul u _ _).symm)
    change coboundary (constant P.space M) n w.val s = _
    rw [Compare.coboundary_eval]
    change ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        (v (face i (postcompose f.map s)) - v (face i (postcompose g s))) = _
    simp only [smul_sub, Finset.sum_sub_distrib, aux]
    rw [hb _ (show inside Q (postcompose g s) from fun x => by rw [hp]; exact rfl),sub_zero]

open ThomClass (functional kerAt constC functional_d functional_ext functional_single)
open BundleOrientation (coords_project project)
open BundleOrientationSpec

private lemma exactValue (P : P202Specs.RelativeSingularChains.Pair.{0}) {n : ℕ} (hn : 0 < n)
    (a : constC P M n) (ha : a ∈ ThomSpec.boundaries ℤ P (constant P.space M) n)
    (z : kerAt P n) : functional P M n a z.val = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨w,rfl⟩ := ha
    have hz : (P202Specs.RelativeSingularChains.ordinary ℤ ℤ P).d (k+1 : ℕ) k z.val = 0 := by
      have hh := LinearMap.mem_ker.mp z.property
      change (P202Specs.RelativeSingularChains.ordinary ℤ ℤ P).d (k+1 : ℕ)
        ((ComplexShape.down ℤ).next (k+1 : ℕ)) z.val = 0 at hh
      rwa [show (ComplexShape.down ℤ).next ((k+1 : ℕ) : ℤ) = k from
        (ComplexShape.down ℤ).next_eq' (by simp)] at hh
    rw [functional_d,hz,map_zero]

set_option synthInstance.maxHeartbeats 400000 in
private lemma contract : ∃ y, Nonempty (contraction V y) := by
  refine ⟨⟨0,Metric.mem_closedBall_self zero_le_one⟩, ⟨{
    toFun := fun z => shrink V.rank (unitInterval.symm z.1) z.2
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · unfold shrink
    fun_prop
  · intro z
    apply Subtype.ext
    simp [shrink]
  · intro z
    apply Subtype.ext
    simp [shrink]

private lemma fiberGenerator {B C : Type} [AddCommGroup B] [AddCommGroup C]
    [Module ℤ B] (e : B ≃+ C) (x : B) (h : DiskDegree.Gen (e x)) :
    P202Specs.LocalOrientation.IsGenerator ℤ x := by
  let g := LinearMap.toSpanSingleton ℤ B x
  have eq : (fun d : ℤ => e (g d)) = (fun d : ℤ => d • e x) := by
    funext d
    have h1 : g 1 = x := LinearMap.toSpanSingleton_apply_one ℤ _ _
    have he := map_zsmul (e.toAddMonoidHom.comp g.toAddMonoidHom) d (1 : ℤ)
    rw [zsmul_eq_mul,Int.cast_id,mul_one] at he
    rw [← h1]
    exact he
  unfold DiskDegree.Gen at h
  rw [← eq] at h
  change Function.Bijective g
  exact ⟨fun _ _ ha => h.1 (congrArg e ha), fun b => by
    obtain ⟨d,hd⟩ := h.2 (e b)
    exact ⟨d,e.injective hd⟩⟩

variable [CWStructure X]

/-- On each simplex, naturality removes the transport in the disk reading.
The resulting functional vanishes on cycles and reads the degree modulo two. -/
private lemma diskParity (p : X) (hp : skeletonLT X V.rank = {p})
    (O : Orientation V) (c : Cell X V.rank) (e : Coordinates V (chi V c))
    (k : diskH V.rank) (hk : Transport V O k)
    (b : ThomSpec.cycles ℤ (rel V) O.system V.rank)
    (l : layer V O) (hl : ∀ t, l.val.val t = b.val.val (postcompose (inc V).map t))
    (hr : 0 < V.rank)
    (φ : O.system ⟶ constant (TopCat.of X) M)
    (hφ : ∀ x a, P202Specs.LocalOrientation.IsGenerator ℤ a →
      φ.app ⟨x⟩ (O.fiber x a) = (1 : R))
    (hb : Rep (0 : H R (TopCat.of X) V.rank)
      (fun s => φ.app ⟨vertex s 0⟩ (b.val.val s)))
    (d : ℤ) (hd : ∀ y (T : contraction V y),
      Reads V O l c y T k (d • EulerOb.coeff V O k (e.frame y))) : Even d := by
  let up : small V ⟶ D V := ⟨TopCat.ofHom ⟨ULift.up,continuous_uliftUp⟩,fun _ h => h⟩
  let f := up ≫ diskInclusion V c ≫ inc V
  obtain ⟨a,ha,ea⟩ := primitive (small V) (rel V) f p hp hr
    (fun s => φ.app ⟨vertex s 0⟩ (b.val.val s))
    (fun s hs => by rw [b.val.property s hs,map_zero]) hb
  obtain ⟨y,⟨T⟩⟩ := contract V
  obtain ⟨F,hF,hkF⟩ := hd y T
  let x := center V c y
  have hEq : (φ.app ⟨x⟩).hom.comp F = functional (small V) M V.rank a := by
    apply functional_ext (small V) M V.rank
    intro s
    erw [LinearMap.comp_apply,functional_single,ea]
    have he := hF s
    rw [← coords_project,LinearEquiv.symm_apply_apply,hl] at he
    rw [he]
    let z := upSimplex V s
    let γ := FundamentalGroupoid.fromPath
      (.mk ((T.evalAt (vertex z 0).down).map (chi V c).continuous))
    exact ConcreteCategory.congr_hom (φ.naturality γ)
      (b.val.val (postcompose (inc V).map (postcompose (diskInclusion V c).map z)))
  obtain ⟨z,hz⟩ := ThomClass.cycleValue_surj
    (P202Specs.RelativeSingularChains.ordinary ℤ ℤ (small V)) V.rank k
  have hv := exactValue (small V) hr a ha z
  erw [← hEq,LinearMap.comp_apply,hkF z hz,map_zsmul] at hv
  have h1 : φ.app ⟨x⟩ (EulerOb.coeff V O k (e.frame y)) = (1 : R) :=
    hφ x _ (fiberGenerator (O.fiber x).toAddEquiv _ (hk.1 x (e.frame y)))
  change d • (φ.app ⟨x⟩ (EulerOb.coeff V O k (e.frame y)) : R) = 0 at hv
  rw [h1] at hv
  change d • (1 : R) = (0 : R) at hv
  rw [zsmul_eq_mul,mul_one] at hv
  exact even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d 2).mp hv)

theorem stableParityTheorem : stableParityStatement := by
  intro N j n p f χ A d he
  obtain ⟨cw,E,h,a,hp,_,_,⟨e⟩,c,u,_,_,⟨O⟩,hO⟩ := he
  obtain ⟨k,b,l,_,hk,⟨hr,he⟩,hl,hd⟩ := hO O
  obtain ⟨ν⟩ := P202.CupProduct.cohomologyRing.{0,0} R
  obtain ⟨φ,hφ,hb⟩ := (topReal ν E).2 hr O
  have hz := stableZero E ν p hr e
  specialize hb (ThomSpec.dropCycles ℤ (rel E) O.system E.rank b) he
  rw [hz] at hb
  have zeroCast {i j : ℕ} (h : i = j) :
      (h ▸ (0 : H R (TopCat.of (EulerOb.S (n+3))) i) :
        H R (TopCat.of (EulerOb.S (n+3))) j) = 0 := by
    subst j
    rfl
  rw [zeroCast] at hb
  rw [h] at hp
  exact diskParity E p hp O c u k hk b l hl hr φ hφ hb d hd

end JointTopology.Bundles.Stages.Connecting
