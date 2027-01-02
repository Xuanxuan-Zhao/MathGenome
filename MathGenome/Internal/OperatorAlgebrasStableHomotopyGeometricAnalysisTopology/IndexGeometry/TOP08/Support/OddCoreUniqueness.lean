import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LocalCoefficients
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SmoothPD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CapSection
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleImmersion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddCoreUniqueness
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains

noncomputable section
namespace IndexGeometry.TOP08.OddCoreUniqueness
open IndexGeometry.TOP08.Geometry IntersectionSpec FramedSumSpec OddCoreUniquenessSpec
open scoped unitInterval
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private theorem radial_eq {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    {i j : ℕ} (e : i = j) (r : U → E (i+1)) (s : V → E (j+1))
    (hr : Topology.IsEmbedding r) (hs : Topology.IsEmbedding s)
    (ar : Set.range r = {v | ∑ l, (v l)^2 = 1})
    (as' : Set.range s = {v | ∑ l, (v l)^2 = 1}) :
    ∃ f : U ≃ₜ V, ∀ x, s (f x) = radialTransport e (r x) := by
  subst j
  let g := hr.toHomeomorph.trans (Homeomorph.setCongr (ar.trans as'.symm))
  refine ⟨g.trans hs.toHomeomorph.symm,fun x => ?_⟩
  exact congrArg Subtype.val (hs.toHomeomorph.apply_symm_apply (g x))

private theorem transport_norm {i j : ℕ} (e : i = j) (r : E (i+1))
    (z : Disk i) (hz : z.val = ‖r‖⁻¹ • r) :
    (diskTransport e z).val = ‖radialTransport e r‖⁻¹ • radialTransport e r := by
  subst j
  exact hz

theorem matchParameters {P Q : Space} (S : Sphere P) (T : Sphere Q) (e : P.dim = Q.dim) :
    ∃ f : P ≃ₜ Q, (∀ x, T.radial (f x) = radialTransport e (S.radial x)) ∧
      ∀ x, T.rim (f x) = diskTransport e (S.rim x) := by
  obtain ⟨f,h⟩ := radial_eq e _ _ S.emb T.emb S.onto T.onto
  refine ⟨f,h,fun x => Subtype.ext ?_⟩
  rw [T.coord,h]
  exact (transport_norm e _ _ (S.coord x)).symm

section Relative
open CategoryTheory JointTopology.Homotopy HDiskClass.Spec HRel.Spec C1_2.Spec P202Specs.Topology
open P202Specs.RelativeFundamentalClass P202Specs.ChainLES HomologicalComplex
open P202Specs.RelativeSingularChains P202Specs.SingularChains

def delta (Q : Pair.{0}) (k : ℕ) :=
  connecting (P202.RelativeSingularChains.sequence_shortExact (ordinaryFunctor ℤ ℤ) Q)
    ((k+1 : ℕ) : ℤ) (k : ℤ) (by simp)

theorem delta_injective (Q : Pair.{0}) (k : ℕ)
    (sur : Function.Surjective ((H (k+1)).map Q.inclusion)) :
    Function.Injective (delta Q k) := by
  obtain ⟨s,_,_⟩ := P202.RelativeSingularChains.ordinary_les.{0,0,0} ℤ ℤ
  have sh := (shortExact_iff_degreewise_shortExact _).mpr (s Q)
  have ex := sh.homology_exact₃ ((k+1 : ℕ) : ℤ) (k : ℤ) (by simp)
  have ex' := sh.homology_exact₂ ((k+1 : ℕ) : ℤ)
  intro u v h
  have hzero : delta Q k (u-v) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp ex (u-v) hzero
  obtain ⟨b,hb⟩ := sur a
  apply sub_eq_zero.mp
  rw [← ha, ← hb]
  have zero {C : ShortComplex (ModuleCat ℤ)} (_ : C.Exact) (z : C.X₁) :
      C.g (C.f z) = 0 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom C.zero) z
  exact zero ex' b

/-- Boundary images detect relative homotopy classes for based cubes in
the simply connected pair once inclusion is onto one degree higher. -/
theorem cube_uniqueness {X : Type} [TopologicalSpace X] [CompactlyGeneratedSpace X]
    (A : Set X) [SimplyConnectedSpace A] (x : A) (j : ℕ)
    (hc : relativeConnected (j+1) A)
    (sur : Function.Surjective ((H (j+2)).map (boundaryPair X A).inclusion)) :
    ∃ z : Volume.{0} (j+1), (∃ e : Volume.{0} (j+1) ≃ₗ[ℤ] ℤ, e z = 1) ∧
      ∀ u v : relativeCube (j+1) A x,
      (H (j+1)).map (rep u).restrict (delta (disk (j+1)) (j+1) z) =
      (H (j+1)).map (rep v).restrict (delta (disk (j+1)) (j+1) z) →
      ContinuousMap.HomotopicWith u.val v.val (admissible (j+1) A x) := by
  obtain ⟨z,h,_,gen,form,_,_,_,_,_,rel,_⟩ := C2_8.hurewicz.{0}
  have inj := (rel j X A x (fun a b => PathConnectedSpace.joined a b)
    (fun a => (higherPiOneEquiv a).injective.subsingleton) hc).1.1
  refine ⟨z j,gen j,?_⟩
  intro u v he
  have comm (w : relativeCube (j+1) A x) :
      (H (j+1)).map (rep w).restrict (delta (disk (j+1)) (j+1) (z j)) =
      delta (boundaryPair X A) (j+1) (h j X A x (cls w)) := by
    obtain ⟨_,_,nat⟩ := P202.RelativeSingularChains.ordinary_les.{0,0,0} ℤ ℤ
    rw [form j X A x w]
    have hn := (nat _ _ (rep w)).2.2 ((j+2 : ℕ) : ℤ) ((j+1 : ℕ) : ℤ) (by simp; omega)
    exact congrArg (fun l => l.hom (z j)) hn
  rw [comm u,comm v] at he
  have eq := inj (delta_injective _ (j+1) sur he)
  exact Quotient.exact eq

open HMarkedDisk.Spec
open private collapse from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk

variable {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}

def free (A : Set X) (f : C(Box n,X)) := Set.MapsTo f (J n ∪ T n) A

theorem forget_base {x : A} {f : C(Box n,X)} (h : admissible n A x f) : free A f := by
  rintro z (hz|hz)
  · rw [h.1 z hz]
    exact x.property
  · exact h.2 hz

theorem normalize [PathConnectedSpace A] (x : A) (f : C(Box n,X)) (hf : free A f) :
    ∃ u : relativeCube n A x, ContinuousMap.HomotopicWith f u.val (free A) := by
  obtain ⟨L,h0,_,_,hB,h1⟩ := collapse n
  let y : A := ⟨f 0,hf (Or.inl (Or.inr rfl))⟩
  let u : relativeCube n A y :=
    ⟨⟨fun z => f (L (z,1)),by fun_prop⟩,
      fun z hz => congrArg f (h1 z hz),fun z hz => hf (hB 1 z (Or.inr hz))⟩
  have h : ContinuousMap.HomotopicWith f u.val (free A) := by
    exact ⟨{ toFun := fun p => f (L (p.2,p.1))
             continuous_toFun := by fun_prop
             map_zero_left := fun z => congrArg f (h0 z)
             map_one_left := fun _ => rfl
             prop' := fun t z hz => hf (hB t z hz) }⟩
  let p := PathConnectedSpace.somePath y x
  let m := C1_3.move p u
  exact ⟨C1_3.push p u, h.trans ⟨⟨m.toHomotopy, fun t => forget_base (m.trace t)⟩⟩⟩

def pairMap {f : C(Box n,X)} (hf : free A f) : disk.{0} n ⟶ boundaryPair X A :=
  ⟨TopCat.ofHom ⟨fun p => f p.down, f.continuous.comp continuous_uliftDown⟩,
    fun _ hz => hf hz⟩

theorem pair_invariant {f g : C(Box n,X)} (hf : free A f) (hg : free A g)
    (h : ContinuousMap.HomotopicWith f g (free A)) (i : ℕ) :
    (R i).map (pairMap hf) = (R i).map (pairMap hg) := by
  obtain ⟨F⟩ := h
  apply (JointTopology.Singular.relativeHomology_conditional ℤ ℤ
    (f := pairMap hf) (g := pairMap hg) ?_ (i : ℤ)).1
  refine ⟨{ toFun := fun p => F (p.1,p.2.down)
            continuous_toFun := F.continuous.comp
              (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
            map_zero_left := fun z => F.apply_zero z.down
            map_one_left := fun z => F.apply_one z.down }, ?_⟩
  exact fun t z => F.prop t z.property

theorem boundary_invariant {f g : C(Box n,X)} (hf : free A f) (hg : free A g)
    (h : ContinuousMap.HomotopicWith f g (free A)) (z : Volume.{0} n) :
    (H n).map (pairMap hf).restrict (delta (disk n) n z) =
    (H n).map (pairMap hg).restrict (delta (disk n) n z) := by
  obtain ⟨_,_,nat⟩ := P202.RelativeSingularChains.ordinary_les.{0,0,0} ℤ ℤ
  have comm (w : disk.{0} n ⟶ boundaryPair X A) :
      (H n).map w.restrict (delta (disk n) n z) =
      delta (boundaryPair X A) n ((R (n+1)).map w z) := by
    have hn := (nat _ _ w).2.2 ((n+1 : ℕ) : ℤ) (n : ℤ) (by simp)
    exact congrArg (fun l => l.hom z) hn
  rw [comm,comm,pair_invariant hf hg h]

theorem free_uniqueness [CompactlyGeneratedSpace X] (A : Set X) [SimplyConnectedSpace A]
    (j : ℕ) (hc : relativeConnected (j+1) A)
    (sur : Function.Surjective ((H (j+2)).map (boundaryPair X A).inclusion))
    {f g : C(Box (j+1),X)} (hf : free A f) (hg : free A g)
    (eq : (H (j+1)).map (pairMap hf).restrict = (H (j+1)).map (pairMap hg).restrict) :
    ContinuousMap.HomotopicWith f g (free A) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty A)
  obtain ⟨u,hu⟩ := normalize x f hf
  obtain ⟨v,hv⟩ := normalize x g hg
  obtain ⟨z,_,test⟩ := cube_uniqueness A x j hc sur
  have eu := boundary_invariant hf (forget_base u.property) hu z
  have ev := boundary_invariant hg (forget_base v.property) hv z
  rw [eq] at eu
  obtain ⟨F⟩ := test u v (eu.symm.trans ev)
  exact hu.trans (ContinuousMap.HomotopicWith.trans
    ⟨⟨F.toHomotopy,fun t => forget_base (F.prop t)⟩⟩ hv.symm)

open private joinCube joined from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk

private def affineCube (k : ℕ) : UnitCube (k+1) ≃ₜ Disk k where
  toFun z := ⟨fun i => 2 * (z i).val - 1, by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(z i).property.1,(z i).property.2]⟩
  invFun y i := ⟨(y.val i + 1)/2, by
    have h := norm_le_pi_norm y.val i
    rw [Real.norm_eq_abs] at h
    have b := y.property
    rw [Metric.mem_closedBall,dist_zero_right] at b
    constructor <;> linarith [(abs_le.mp (h.trans b)).1,(abs_le.mp (h.trans b)).2]⟩
  left_inv z := by ext i; simp
  right_inv y := by ext i; simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const _

def boxDisk (k : ℕ) := (joinCube k).trans (affineCube k)

theorem boxDisk_boundary (z : Box n) :
    ‖(boxDisk n z).val‖ = 1 ↔ z ∈ J n ∪ T n := by
  rw [show z ∈ J n ∪ T n ↔ joinCube n z ∈ CubeBoundary (n+1) from (joined z).symm]
  have b := (boxDisk n z).property
  rw [Metric.mem_closedBall,dist_zero_right] at b
  constructor
  · intro h
    by_contra hn
    have lt : ‖(boxDisk n z).val‖ < 1 := by
      rw [pi_norm_lt_iff (by norm_num : (0:ℝ) < 1)]
      intro i
      let t := joinCube n z i
      have h0 : t ≠ 0 := fun e => hn ⟨i,Or.inl e⟩
      have h1 : t ≠ 1 := fun e => hn ⟨i,Or.inr e⟩
      change ‖2 * t.val - 1‖ < 1
      rw [Real.norm_eq_abs,abs_lt]
      have l : (0:ℝ) < t.val := lt_of_le_of_ne t.property.1 (fun e => h0 (Subtype.ext e.symm))
      have u : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e => h1 (Subtype.ext e))
      constructor <;> linarith
    exact lt.ne h
  · rintro ⟨i,hi⟩
    refine le_antisymm b (le_trans ?_ (norm_le_pi_norm _ i))
    change 1 ≤ ‖2 * (joinCube n z i).val - 1‖
    rcases hi with e|e <;> rw [e] <;> norm_num


def boxMap (f : C(Disk n,X)) := f.comp (show C(Box n,Disk n) from ⟨boxDisk n,(boxDisk n).continuous⟩)

theorem box_free {f : C(Disk n,X)} (hf : ∀ z : Disk n, ‖z.val‖ = 1 → f z ∈ A) :
    free A (boxMap f) := fun z hz => hf _ ((boxDisk_boundary z).mpr hz)

theorem disk_uniqueness [CompactlyGeneratedSpace X] (A : Set X) [SimplyConnectedSpace A]
    (hn : 0 < n) (hc : relativeConnected n A)
    (sur : Function.Surjective ((H (n+1)).map (boundaryPair X A).inclusion))
    {f g : C(Disk n,X)} (hf : ∀ z : Disk n, ‖z.val‖ = 1 → f z ∈ A)
    (hg : ∀ z : Disk n, ‖z.val‖ = 1 → g z ∈ A)
    (eq : (H n).map (pairMap (box_free hf)).restrict =
          (H n).map (pairMap (box_free hg)).restrict) :
    ∃ L : f.Homotopy g, ∀ t (z : Disk n), ‖z.val‖ = 1 → L (t,z) ∈ A := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨F⟩ := free_uniqueness A j hc sur (box_free hf) (box_free hg) eq
  let d := boxDisk (j+1)
  refine ⟨{ toFun := fun p => F (p.1,d.symm p.2)
            continuous_toFun := F.continuous.comp
              (continuous_fst.prodMk (d.symm.continuous.comp continuous_snd))
            map_zero_left := fun z => (F.apply_zero _).trans (congrArg f (d.apply_symm_apply z))
            map_one_left := fun z => (F.apply_one _).trans (congrArg g (d.apply_symm_apply z)) },?_⟩
  intro t z hz
  apply F.prop t (x := d.symm z)
  apply (boxDisk_boundary _).mp
  change ‖(d (d.symm z)).val‖ = 1
  rwa [d.apply_symm_apply]

end Relative

open JointTopology.Homotopy.HCover.Spec
section Recovery
variable {X : TopCat.{0}} {O : NormalSpec.Oriented X} {m : ℕ}
    {R : NormalMapSpec.Representative m O} {b : R.M}
    {P Q : Space} {S : Sphere P} {T : Sphere Q}
    {h : P.dim + P.dim = R.M.dim} {h' : Q.dim + Q.dim = R.M.dim}
    {Y : Type} [TopologicalSpace Y] {A : Set Y}

theorem recover (a : Sheet S R b h) (a' : Sheet T R b h')
    (e : P.dim = Q.dim) (j : P ≃ₜ Q)
    (hj : ∀ x, T.radial (j x) = radialTransport e (S.radial x))
    (i : Total b ≃ₜ A) (p : C(Y,X))
    (comm : ∀ u, p (i u).val = R.f (down u))
    {l r : C(Disk P.dim,Y)}
    (left : ∀ x, l (S.rim x) = (i (a.lift x)).val)
    (right : ∀ x, r (S.rim x) = (i (a'.lift (j x))).val)
    (pl : a.fill.Homotopy (p.comp l))
    (pr : (a'.fill.comp (diskTransport e)).Homotopy (p.comp r))
    (fl : ∀ t x, pl (t,S.rim x) = R.f (down (a.lift x)))
    (fr : ∀ t x, pr (t,S.rim x) = R.f (down (a'.lift (j x))))
    (L : l.Homotopy r)
    (wall : ∀ t (z : Disk P.dim), ‖z.val‖ = 1 → L (t,z) ∈ A) :
    SameCore a a' := by
  have unit (x : P) : ‖(S.rim x).val‖ = 1 := by
    have hz : S.rim x ∈ Set.range S.rim := ⟨x,rfl⟩
    rw [S.boundary] at hz
    exact hz
  let w : Time × P → A := fun q => ⟨L (q.1,S.rim q.2),wall _ _ (unit _)⟩
  have cw : Continuous w := (L.continuous.comp
    (continuous_fst.prodMk (S.rim.continuous.comp continuous_snd))).subtype_mk _
  let v := a'.lift.comp (show C(P,Q) from ⟨j,j.continuous⟩)
  let H : a.lift.Homotopy v := {
    toFun := fun q => i.symm (w q)
    continuous_toFun := i.symm.continuous.comp cw
    map_zero_left := fun x => i.symm_apply_eq.mpr (Subtype.ext
      ((L.apply_zero _).trans (left x)))
    map_one_left := fun x => i.symm_apply_eq.mpr (Subtype.ext
      ((L.apply_one _).trans (right x))) }
  let K : (p.comp l).Homotopy (p.comp r) := {
    toFun := fun q => p (L q)
    continuous_toFun := p.continuous.comp L.continuous
    map_zero_left := fun z => congrArg p (L.apply_zero z)
    map_one_left := fun z => congrArg p (L.apply_one z) }
  have mid (t : Time) (x : P) : K (t,S.rim x) = R.f (down (H (t,x))) :=
    (congrArg (fun z : A => p z.val) (i.apply_symm_apply (w (t,x)))).symm.trans
      (comm (i.symm (w (t,x))))
  refine ⟨e,j,hj,((ContinuousMap.Homotopy.refl a.lift).trans H).trans
    (ContinuousMap.Homotopy.refl v),(pl.trans K).trans pr.symm,?_⟩
  intro t x
  rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
  dsimp only
  split
  · rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
    dsimp only
    split
    · exact fl _ x
    · exact mid _ x
  · exact fr _ x

theorem makeCollar (S : Sphere P) (p : C(Y,X))
    (d : C(Disk P.dim,Y)) (side : C(Time × P,Y))
    (seam : ∀ x, d (S.rim x) = side (0,x))
    (fixed : ∀ t x, p (side (t,x)) = p (d (S.rim x))) :
    ∃ l : C(Disk P.dim,Y), (∀ x, l (S.rim x) = side (1,x)) ∧
      ∃ H : (p.comp d).Homotopy (p.comp l), ∀ t x, H (t,S.rim x) = p (d (S.rim x)) := by
  obtain ⟨r,hr⟩ := FramedCollar.retract_wall P.dim
  obtain ⟨F,h0,hw⟩ := FramedCollar.extend_disk S d side seam
  let G := F.comp r
  have start (z : Disk P.dim) : G (0,z) = d z := by
    change F (r (0,z)) = _
    rw [hr ⟨(0,z),Or.inl rfl⟩]
    exact h0 _ rfl
  have rim (t : Time) (x : P) : G (t,S.rim x) = side (t,x) := by
    have hz : S.rim x ∈ Set.range S.rim := ⟨x,rfl⟩
    rw [S.boundary] at hz
    change F (r (t,S.rim x)) = _
    rw [hr ⟨(t,S.rim x),Or.inr hz⟩]
    exact hw _ x rfl
  exact ⟨⟨fun z => G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    rim 1,{ toFun := fun q => p (G q)
            continuous_toFun := p.continuous.comp G.continuous
            map_zero_left := fun z => congrArg p (start z)
            map_one_left := fun _ => rfl },
    fun t x => (congrArg p (rim t x)).trans (fixed t x)⟩


theorem parameterConnected (S : Sphere P) : ConnectedSpace P := by
  let u := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (P.dim+1) => ℝ)).toHomeomorph
  have emb := u.symm.isEmbedding.comp S.emb
  have eq : Set.range (u.symm ∘ S.radial) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (P.dim+1))) 1 := by
    rw [Set.range_comp,S.onto]
    ext z
    rw [Homeomorph.image_symm,Set.mem_preimage,Metric.mem_sphere,dist_zero_right]
    change ∑ i, (z.ofLp i)^2 = 1 ↔ ‖z‖ = 1
    rw [← EuclideanSpace.real_norm_sq_eq]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  have rk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (P.dim+1))) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    have hp := S.pos
    simp
    omega
  rw [emb.toHomeomorph.connectedSpace_iff,← isConnected_iff_connectedSpace,eq]
  exact (isPathConnected_sphere rk _ zero_le_one).isConnected

theorem liftDisk (S : Sphere P) (p : C(Y,X)) (hp : IsCoveringMap p)
    (d : C(Disk P.dim,X)) (u : C(P,Y)) (seam : ∀ x, p (u x) = d (S.rim x)) :
    ∃ l : C(Disk P.dim,Y), p.comp l = d ∧ ∀ x, l (S.rim x) = u x := by
  let := parameterConnected S
  obtain ⟨x⟩ := (inferInstance : Nonempty P)
  have cv := convex_closedBall (0 : E (P.dim+1)) 1
  let := cv.contractibleSpace ⟨_,(S.rim x).property⟩
  let := cv.locallyPathConnectedSpace
  obtain ⟨l,⟨hl,he⟩,_⟩ := hp.existsUnique_continuousMap_lifts d (S.rim x) (u x) (seam x)
  refine ⟨l,ContinuousMap.ext (congrFun he),?_⟩
  have eq := hp.eq_of_comp_eq (l.continuous.comp S.rim.continuous) u.continuous
    (funext fun y => (congrFun he (S.rim y)).trans (seam y).symm) x hl
  exact congrFun eq

open CategoryTheory JointTopology.Homotopy HDiskClass.Spec HRel.Spec
open P202Specs.RelativeFundamentalClass

theorem rimParameter (S : Sphere P) :
    ∃ q : C((disk.{0} P.dim).sub,P), ∀ z, S.rim (q z) = boxDisk P.dim z.val.down := by
  let : CompactSpace P := S.closed.1
  let w : C((disk.{0} P.dim).sub,Set.range S.rim) :=
    ⟨fun z => ⟨boxDisk P.dim z.val.down,by
      rw [S.boundary]
      exact (boxDisk_boundary z.val.down).mpr z.property⟩,
      by apply Continuous.subtype_mk; exact ((boxDisk P.dim).continuous.comp
        (continuous_uliftDown.comp continuous_subtype_val))⟩
  let e := (S.rim.continuous.isClosedEmbedding (FramedCollar.rim_injective S)).isEmbedding.toHomeomorph
  exact ⟨⟨fun z => e.symm (w z),e.symm.continuous.comp w.continuous⟩,
    fun z => congrArg Subtype.val (e.apply_symm_apply (w z))⟩

theorem compareDisks [CompactlyGeneratedSpace Y] [SimplyConnectedSpace A]
    (S : Sphere P) (i : Total b ≃ₜ A)
    (hc : relativeConnected P.dim A)
    (sur : Function.Surjective ((H (P.dim+1)).map (boundaryPair Y A).inclusion))
    {u v : C(P,Total b)}
    (eq : (H P.dim).map (TopCat.ofHom u) = (H P.dim).map (TopCat.ofHom v))
    {l r : C(Disk P.dim,Y)}
    (left : ∀ x, l (S.rim x) = (i (u x)).val)
    (right : ∀ x, r (S.rim x) = (i (v x)).val) :
    ∃ L : l.Homotopy r, ∀ t (z : Disk P.dim), ‖z.val‖ = 1 → L (t,z) ∈ A := by
  obtain ⟨q,hq⟩ := rimParameter S
  have wall (d : C(Disk P.dim,Y)) (w : C(P,Total b))
      (e : ∀ x, d (S.rim x) = (i (w x)).val) :
      ∀ z : Disk P.dim, ‖z.val‖ = 1 → d z ∈ A := by
    intro z hz
    obtain ⟨x,rfl⟩ : z ∈ Set.range S.rim := by rwa [S.boundary]
    rw [e]
    exact (i (w x)).property
  let inclusion : TopCat.of (Total b) ⟶ (boundaryPair Y A).sub :=
    TopCat.ofHom ⟨i,i.continuous⟩
  have factor (d : C(Disk P.dim,Y)) (w : C(P,Total b))
      (e : ∀ x, d (S.rim x) = (i (w x)).val) :
      (pairMap (box_free (wall d w e))).restrict =
        TopCat.ofHom q ≫ TopCat.ofHom w ≫ inclusion := by
    ext z
    exact (congrArg d (hq z)).symm.trans (e (q z))
  refine disk_uniqueness A (by have := S.pos; omega) hc sur
    (wall l u left) (wall r v right) ?_
  rw [factor l u left,factor r v right,Functor.map_comp,Functor.map_comp,
    Functor.map_comp,Functor.map_comp,eq]


open P202.Topology.MappingCylinder
variable {Z : Type} [TopologicalSpace Z]
abbrev Cylinder (R : NormalMapSpec.Representative m O) (q : C(Z,X)) :=
  CoveringSpec.Pull (retract R.f) q

def project (R : NormalMapSpec.Representative m O) (q : C(Z,X)) : C(Cylinder R q,X) :=
  ⟨fun y => q y.val.2,q.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩

theorem encode [ConnectedSpace R.M] (S : Sphere P) (q : C(Z,X)) (hq : IsCoveringMap q)
    (F : C(Total b,Z)) (cov : ∀ z, q (F z) = R.f (down z))
    (u : C(P,Total b)) (d : C(Disk P.dim,X)) (edge : ∀ x, d (S.rim x) = R.f (down (u x))) :
    ∃ l : C(Disk P.dim,Cylinder R q),
      (∀ x, (l (S.rim x)).val = (bottom R.f (down (u x)), F (u x))) ∧
      ∃ K : d.Homotopy ((project R q).comp l),
        ∀ t x, K (t,S.rim x) = R.f (down (u x)) := by
  obtain ⟨v,hv,he⟩ := liftDisk S q hq d (F.comp u)
    (fun x => (cov (u x)).trans (edge x).symm)
  let D : C(Disk P.dim,Cylinder R q) := ⟨fun z => ⟨(top R.f (d z),v z),
    (DFunLike.congr_fun hv z).symm⟩,by
      apply Continuous.subtype_mk
      exact ((top R.f).continuous.comp d.continuous).prodMk v.continuous⟩
  let g : C(Time × P,Cylinder R q) :=
    ⟨fun a => ⟨(cylinder R.f (down (u a.2),unitInterval.symm a.1),F (u a.2)),
      (cov (u a.2)).symm⟩,by
      apply Continuous.subtype_mk
      exact ((cylinder R.f).continuous.comp
        (((FramedCollar.down_cont b).comp (u.continuous.comp continuous_snd)).prodMk
          (unitInterval.continuous_symm.comp continuous_fst))).prodMk
        (F.continuous.comp (u.continuous.comp continuous_snd))⟩
  have seam (x : P) : D (S.rim x) = g (0,x) := by
    apply Subtype.ext
    change (top R.f (d (S.rim x)),v (S.rim x)) =
      (cylinder R.f (down (u x),unitInterval.symm 0),F (u x))
    rw [edge,he,unitInterval.symm_zero,cylinder_one]
    rfl
  have pd : (project R q).comp D = d := hv
  have fixed (t : Time) (x : P) : project R q (g (t,x)) = project R q (D (S.rim x)) :=
    (cov _).trans ((edge x).symm.trans (DFunLike.congr_fun pd _).symm)
  obtain ⟨l,hl,K,hK⟩ := makeCollar S (project R q) D g seam fixed
  refine ⟨l,fun x => ?_,?_⟩
  · rw [hl]
    change (cylinder R.f (down (u x),unitInterval.symm 1),F (u x)) = _
    rw [unitInterval.symm_one]
    rfl
  · have e (x : P) : project R q (D (S.rim x)) = R.f (down (u x)) :=
      (DFunLike.congr_fun pd _).trans (edge x)
    rw [← pd]
    exact ⟨K,fun t x => (hK t x).trans (e x)⟩

/-- Reduction to the homology map on the oriented sphere and
surjectivity in the degree above it in the lifted cylinder. -/
theorem compareSheets [ConnectedSpace R.M] (a : Sheet S R b h) (a' : Sheet T R b h')
    (q : C(Z,X)) (hq : IsCoveringMap q)
    (F : C(Total b,Z)) (cov : ∀ z, q (F z) = R.f (down z))
    [CompactlyGeneratedSpace (Cylinder R q)]
    (B : Set (Cylinder R q)) [SimplyConnectedSpace B]
    (i : Total b ≃ₜ B) (hi : ∀ z, (i z).val.val = (bottom R.f (down z),F z))
    (hc : relativeConnected P.dim B)
    (sur : Function.Surjective ((H (P.dim+1)).map (boundaryPair (Cylinder R q) B).inclusion))
    (eq : ∀ (e : P.dim = Q.dim) (j : P ≃ₜ Q),
      (∀ x, T.radial (j x) = radialTransport e (S.radial x)) →
      (H P.dim).map (TopCat.ofHom a.lift) =
      (H P.dim).map (TopCat.ofHom (a'.lift.comp ⟨j,j.continuous⟩))) :
    SameCore a a' := by
  have e : P.dim = Q.dim := by omega
  obtain ⟨j,hj,rim⟩ := matchParameters S T e
  let v : C(P,Total b) := a'.lift.comp ⟨j,j.continuous⟩
  let d := a'.fill.comp (diskTransport e)
  have seam (x : P) : d (S.rim x) = R.f (down (v x)) := by
    change a'.fill (diskTransport e (S.rim x)) = _
    rw [← rim]
    exact a'.edge (j x)
  obtain ⟨l,hl,pl,fl⟩ := encode S q hq F cov a.lift a.fill a.edge
  obtain ⟨r,hr,pr,fr⟩ := encode S q hq F cov v d seam
  have left (x : P) : l (S.rim x) = (i (a.lift x)).val :=
    Subtype.ext ((hl x).trans (hi _).symm)
  have right (x : P) : r (S.rim x) = (i (v x)).val :=
    Subtype.ext ((hr x).trans (hi _).symm)
  obtain ⟨L,wall⟩ := compareDisks S i hc sur (u := a.lift) (v := v) (eq e j hj) left right
  refine recover a a' e j hj i (project R q) ?_ left right pl pr fl fr L wall
  intro z
  change q (i z).val.val.2 = _
  rw [hi]
  exact cov z

end Recovery

section Cover
open CategoryTheory JointTopology.Homotopy HDiskClass.Spec P202.Cellular P202Specs.Topology
open P202Specs.RelativeFundamentalClass
variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m k : ℕ}

theorem compactTarget [CWStructure X] (fin : Finite (Σ n, Cell X n)) : CompactSpace X := by
  let C (s : Σ n, Cell X n) := closedCell X s.1 s.2
  have hc : IsCompact (⋃ s, C s) := isCompact_iUnion fun s =>
    isCompact_range (characteristic X s.1 s.2).continuous
  have eq : (⋃ s, C s) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ n, ⋃ c, openCell X n c := by rw [CWStructure.cover]; trivial
    obtain ⟨n,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨c,z,rfl⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨n,c⟩,interiorInclusion n z,rfl⟩
  exact ⟨eq ▸ hc⟩

open HRel.Spec P202.Topology.MappingCylinder
open private loops from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRelWeak

theorem piOne {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    {f : C(U,V)} (hk : 3 ≤ k) (hc : relativeConnected k (Set.range (bottom f))) (u : U) :
    Function.Bijective (DeckSpec.inducedAt f u) := by
  let e := (bottom_closedEmbedding f).isEmbedding.toHomeomorph.toHomotopyEquiv
  let a := e u
  let j := C1_4.Spec.incl a
  have hi := MiddleImmersion.inclBij a (by omega) hc
  have hb : Function.Bijective (DeckSpec.inducedAt (bottom f) u) := by
    have he := loops e.toFun (HWeakLaws.ofHomotopyInverse ⟨e.invFun,e.left_inv,e.right_inv⟩) u
    have h := hi.comp he
    have eq := P202.Topology.induced_comp (⟨e.toFun,rfl⟩ : PointedMap U _ u a) j
    exact (congrArg (fun l => Function.Bijective (DFunLike.coe l)) eq).mpr h
  let r := retractEquivalence f
  have hr := loops r.toFun (HWeakLaws.ofHomotopyInverse ⟨r.invFun,r.left_inv,r.right_inv⟩) (bottom f u)
  have eq := P202.Topology.induced_comp
    (⟨bottom f,rfl⟩ : PointedMap U _ u (bottom f u))
    (⟨retract f,rfl⟩ : PointedMap _ V (bottom f u) (f u))
  change Function.Bijective (DeckSpec.inducedAt ((retract f).comp (bottom f)) u)
  rw [show DeckSpec.inducedAt ((retract f).comp (bottom f)) u =
    (DeckSpec.inducedAt (retract f) (bottom f u)).comp (DeckSpec.inducedAt (bottom f) u) from eq]
  exact hr.comp hb

variable (R : NormalMapSpec.Representative m A) (b : R.M) [ConnectedSpace R.M]
    [CWStructure X] [ConnectedSpace X]

def projection : C(Total (R.f b),X) :=
  ⟨SubgroupCover.endpoint ⊥,
    (P202.Topology.covering_to_library ((Covering.cw X).2.2.2 (R.f b)).2.1.1).continuous⟩

abbrev Pull := CoveringSpec.Pull R.f (projection R b)
def second : C(Pull R b,Total (R.f b)) :=
  ⟨fun q => q.val.2,continuous_snd.comp continuous_subtype_val⟩

variable {R b}
variable {F : C(Total b,Total (R.f b))} 
def intoPull (cov : ∀ z, (F z).1 = R.f z.1) : C(Total b, Pull R b) :=
  ⟨fun z => ⟨(z.1,F z),(cov z).symm⟩,by
    apply Continuous.subtype_mk
    exact (P202.Topology.covering_to_library
      ((Covering.manifold R.M.model R.M).2.2.2 b).2.1.1).continuous.prodMk F.continuous⟩

theorem pull_equivalence (hk : 3 ≤ k) (conn : relativeConnected k (Set.range (bottom R.f)))
    (cov : ∀ z, (F z).1 = R.f z.1)
    (eq : ∀ g z, F (prepend g z) = prepend (DeckSpec.inducedAt R.f b g) (F z)) :
    ∃ e : Total b ≃ₜ Pull R b, ∀ z, e z = intoPull cov z := by
  have src := ((Covering.manifold R.M.model R.M).2.2.2 b).2.1.1
  have tgt := ((Covering.cw X).2.2.2 (R.f b)).2.1.1
  have loc : IsLocalHomeomorph (intoPull cov) :=
    IsLocalHomeomorph.of_comp (g := fun z : Pull R b => z.val.1)
      (P202.Topology.covering_to_library src).isLocalHomeomorph
      (P202.Topology.covering_to_library (Covering.pullCovering R.f tgt)).isLocalHomeomorph
      (intoPull cov).continuous
  have bij := piOne hk conn b
  have inj : Function.Injective (intoPull cov) := by
    intro z w e
    have sub := congrArg (fun t : Pull R b => t.val.1) e
    have fe : F z = F w := congrArg (second R b) e
    obtain ⟨g,hg,_⟩ := HCover.simplyTransitive z w sub
    have on : DeckSpec.inducedAt R.f b g = 1 :=
      (HCover.simplyTransitive (F z) (F z) rfl).unique
        ((eq g z).symm.trans ((congrArg F hg).trans fe.symm))
        ((HCover.action (b := R.f b)).1 _)
    rw [bij.1 (on.trans (map_one _).symm),(HCover.action (b := b)).1] at hg
    exact hg
  have sur : Function.Surjective (intoPull cov) := by
    intro w
    obtain ⟨z,hz⟩ := src.1 w.val.1
    have he : (F z).1 = w.val.2.1 := (cov z).trans ((congrArg R.f hz).trans w.property)
    obtain ⟨g,hg,_⟩ := HCover.simplyTransitive (F z) w.val.2 he
    obtain ⟨a,ha⟩ := bij.2 g
    exact ⟨prepend a z,Subtype.ext (Prod.ext hz
      ((eq a z).trans ((congrArg (fun t => prepend t (F z)) ha).trans hg)))⟩
  exact ⟨loc.toHomeomorphOfBijective ⟨inj,sur⟩,fun _ => rfl⟩

theorem surjective_inclusion {U V W : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] (B : Set V) (e : U ≃ₜ B)
    (r : ContinuousMap.HomotopyEquiv V W)
    (g : C(U,W)) (h : ∀ x, r (e x).val = g x)
    (sur : Function.Surjective ((H k).map (TopCat.ofHom g))) :
    Function.Surjective ((H k).map (boundaryPair V B).inclusion) := by
  let t := TopCat.ofHom r.toFun
  obtain ⟨l⟩ := r.left_inv
  obtain ⟨s⟩ := r.right_inv
  have : IsIso ((H k).map t) := (P202.PrismHomotopy.equivalence ℤ ℤ t
    (TopCat.ofHom r.invFun) l s _).1
  let i : TopCat.of U ⟶ (boundaryPair V B).sub := TopCat.ofHom ⟨e,e.continuous⟩
  have he : TopCat.ofHom g = i ≫ (boundaryPair V B).inclusion ≫ t :=
    TopCat.hom_ext (ContinuousMap.ext fun x => (h x).symm)
  intro y
  obtain ⟨z,hz⟩ := sur ((H k).map t y)
  rw [he,Functor.map_comp,Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply] at hz
  exact ⟨(H k).map i z,(ModuleCat.mono_iff_injective ((H k).map t)).mp inferInstance hz⟩

variable {P Q : Geometry.Space} {S : Sphere P} {T : Sphere Q}
    {h : P.dim + P.dim = R.M.dim} {h' : Q.dim + Q.dim = R.M.dim}

theorem compareCover (a : Sheet S R b h) (a' : Sheet T R b h')
    (fin : Finite (Σ n, Cell X n))
    (conn : relativeConnected P.dim (Set.range (bottom R.f)))
    (cov : ∀ z, (F z).1 = R.f z.1)
    (eqv : ∀ g z, F (prepend g z) = prepend (DeckSpec.inducedAt R.f b g) (F z))
    (sur : Function.Surjective ((H (P.dim+1)).map (TopCat.ofHom (second R b))))
    (eq : ∀ (e : P.dim = Q.dim) (j : P ≃ₜ Q),
      (∀ x, T.radial (j x) = radialTransport e (S.radial x)) →
      (H P.dim).map (TopCat.ofHom a.lift) =
      (H P.dim).map (TopCat.ofHom (a'.lift.comp ⟨j,j.continuous⟩))) :
    SameCore a a' := by
  let := R.compact
  let := compactTarget fin
  let q := projection R b
  have tgt := (Covering.cw X).2.2.2 (R.f b)
  let : SimplyConnectedSpace (Total (R.f b)) := tgt.1
  have hq : IsCoveringMap q := P202.Topology.covering_to_library tgt.2.1.1
  obtain ⟨emb,sc,_,hc,r,hr⟩ := MiddleImmersion.liftProperties R.f q S.pos conn hq
  let B := Set.range (MiddleImmersion.liftedBottom R.f q)
  let : SimplyConnectedSpace B := emb.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  let : CompactSpace (P202.Topology.MappingCylinder.Space R.f) :=
    (projection_quotient R.f).surjective.compactSpace (P202.Topology.MappingCylinder.projection R.f).continuous
  let : CompactlyGeneratedSpace (Cylinder R q) :=
    MiddleImmersion.generatedCover (P202.Topology.covering_to_library
      (Covering.pullCovering (retract R.f) tgt.2.1.1))
  obtain ⟨e,he⟩ := pull_equivalence S.pos conn cov eqv
  refine compareSheets a a' q hq F cov B (e.trans emb.toHomeomorph) ?_ hc
    (surjective_inclusion B emb.toHomeomorph r (second R b) (fun x => hr _) sur) eq
  intro z
  change (MiddleImmersion.liftedBottom R.f q (e z)).val = _
  rw [he]
  rfl

end Cover

namespace Cap
open CategoryTheory HomologicalComplex CapSection CapSection.Reversed
open JointTopology.CellComparison P202.Cellular P202Specs.Topology
open SimpleMaps SimpleMaps.Transport DeckSpec CapSectionSpec
open KTheoryFoundations.EquivariantPrismChainsSpec

abbrev Complex := ChainComplex (ModuleCat.{0} ℤ) ℕ

def ontoCycles {C D : Complex} (f : C ⟶ D) (i : ℕ) : Prop :=
  ∀ y : D.X i, closedAt D i y → ∃ x : C.X i, closedAt C i x ∧
    ∃ w : D.X (i+1), D.d (i+1) i w = y - f.f i x

theorem onto_of_comparison {C D U V : Complex} (f : C ⟶ D)
    (p : HomotopyEquiv U C) (q : HomotopyEquiv V D) (i : ℕ)
    (h : ontoCycles (p.hom ≫ f ≫ q.inv) i) : ontoCycles f i := by
  intro y hy
  obtain ⟨x,hx,w,hw⟩ := h (q.inv.f i y) (closed_map q.inv y hy)
  refine ⟨_,closed_map p.hom x hx,?_⟩
  have hc := closed_map f _ (closed_map p.hom x hx)
  have hz : closedAt D i (y - f.f i (p.hom.f i x)) := by
    unfold closedAt at *
    rw [map_sub,hy,hc,sub_zero]
  apply reflectBoundary q.symm _ hz w
  rw [hw,map_sub]
  rfl

variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y] [ConnectedSpace Y]
    {n : ℕ} {b : Y} {f : X ⟶ Y} {U : Subcomplex X} {V : Subcomplex Y}
    {ω : ∀ k, DiskOrientation.{0} k} {l : Choices f.hom b U} {r : Choices (ContinuousMap.id Y) b V}
    [CWStructure (DeckSpec.Space f.hom b)] [CWStructure (DeckSpec.Space (ContinuousMap.id Y) b)]
    (P : Frame f.hom b U ω l) (Q : Frame (ContinuousMap.id Y) b V ω r)
    {C D : Chains (Pi1 Y b)} (a : Enumeration P C) (d : Enumeration Q D)
    (F : C(DeckSpec.Space f.hom b, DeckSpec.Space (ContinuousMap.id Y) b))
    (hF : Set.MapsTo F P.B.carrier Q.B.carrier)
    (hf : ∀ z, (F z).val = (f z.val.1,z.val.2))

include hf a d in
theorem capOnto {A : Set X} {W : Set Y}
    (c : PDSpec.cycles (X := X) A n) (h : Set.MapsTo f.hom A W)
    (pd : PDSpec.capDuality (LocalSpec.regular b) W V.carrier
      (((P202Specs.SingularChains.chainMap ℤ ℤ f).f n).hom c.val)) (i : ℕ) :
    ontoCycles (continuousPush P.B Q.B F hF) (i+1) := by
  have eq (g : Pi1 Y b) (x) :
      F ((P.action.act g).map x) = (Q.action.act g).map (F x) := by
    rw [P.acts,Q.acts]
    apply Subtype.ext
    rw [hf]
    exact (congrArg (fun z : Y × JointTopology.Homotopy.HCover.Spec.Total b =>
      (z.1,JointTopology.Homotopy.HCover.Spec.prepend g z.2)) (hf x)).symm
  let R := P.cmp.e.hom ≫ continuousPush P.B Q.B F hF ≫ Q.cmp.e.inv
  obtain ⟨hr,L,hL⟩ := transportPush P.cmp Q.cmp F hF eq
  choose t ht using fun q => coordLinear a d q q (R.f q) (fun g => hr g q)
  let v : ∀ j, C.V j →ₗ[MonoidAlgebra ℤ (Pi1 Y b)] D.V j
    | .ofNat q => t q
    | .negSucc _ => 0
  have hv : ∀ j x, D.d j (v (j+1) x) = v j (C.d j x) := by
    rintro (q|q) x
    · obtain ⟨u,rfl⟩ := (coord a (q+1)).surjective x
      change D.d q (t (q+1) _) = t q (C.d q _)
      rw [ht,coord_boundary,coord_boundary,ht]
      exact congrArg (coord d q) (congrArg (fun j => j u) (R.comm (q+1) q))
    · exact negative_zero Q d (by omega) _ _
  let p : SimpleMaps.Map C D := ⟨v,hv⟩
  let k := lifts f.hom b n
  let j₀ := lifts (ContinuousMap.id Y) b n
  let j : Lifts (ContinuousMap.id Y) b n := ⟨j₀.s,j₀.s,j₀.hs,fun _ _ => rfl⟩
  apply onto_of_comparison _ P.cmp.e Q.cmp.e
  intro y hy
  obtain ⟨x,w,hx,hw⟩ := targetSurNat Q d j.s j.hs pd (i+1) y hy
  have dx := diff_zero_all (i := (i : ℤ)) (x := x) hx
  have hc := capComm P a k c.val c.property (Or.inl h) i x
  rw [dx,map_zero] at hc
  have nat := capNatural P Q a d F hF hf k j p R ht L hL c.val c.property (Or.inl h) i x
  rw [dx,map_zero,add_zero] at nat
  let u := capMap P a W c.val k.s k.t (i+1 : ℕ) x
  obtain ⟨z,hz⟩ := (coord a (i+1)).surjective u
  refine ⟨z,?_,?_⟩
  · apply (coord a i).injective
    change coord a i ((CCell P.B).d (i+1) i z) = _
    rw [← coord_boundary,hz,map_zero]
    exact hc
  · let m := CapSection.Reversed.hom P Q d F hF k R L c.val W (i+1 : ℕ) x
    obtain ⟨t',ht'⟩ := (coord d (i+2)).surjective (m+w)
    refine ⟨t', (coord d (i+1)).injective ?_⟩
    change coord d (i+1) ((CCell Q.B).d (i+2) (i+1) _) = coord d (i+1) (y - R.f (i+1) z)
    rw [← coord_boundary,ht',map_add,map_sub,← hw]
    have hz' : coord d (i+1) (R.f (i+1) z) = p.app ((i:ℤ)+1) u :=
      (ht (i+1) z).symm.trans (congrArg (t (i+1)) hz)
    rw [hz']
    erw [nat]
    change D.d (i+1 : ℕ) m + D.d (i+1 : ℕ) w = p.app (i+1 : ℕ) u + D.d (i+1 : ℕ) m + D.d (i+1 : ℕ) w - p.app (i+1 : ℕ) u
    abel


section Absolute
open LocalSpec.Singular P202Specs.SingularChains JointTopology.Homotopy.HDiskClass.Spec
open P202Specs.RelativeSingularChains MiddleImmersion

theorem singularSurjective {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    [CWStructure U] [CWStructure V] (B : Subcomplex U) (D : Subcomplex V)
    (g : C(U,V)) (hg : Set.MapsTo g B.carrier D.carrier)
    (hb : B.carrier = ∅) (hd : D.carrier = ∅)
    (i : ℕ) (hs : ontoCycles (continuousPush B D g hg) (i+1)) :
    Function.Surjective ((H (i+1)).map (TopCat.ofHom g)) := by
  let M := TopCat.of U
  let N := TopCat.of V
  let G := TopCat.ofHom g
  have lift (b : Set M) (d : Set N) (h : Set.MapsTo G b d)
      (hb' : b = ∅) (hd' : d = ∅)
      (h' : ontoCycles (relativeMap (chainFunctor ℤ ℤ)
        (show (⟨M,b⟩ : Pair) ⟶ (⟨N,d⟩ : Pair) from ⟨G,h⟩)) (i+1)) :
      Function.Surjective ((H (i+1)).map G) := by
    subst b d
    intro y
    obtain ⟨v,rfl⟩ := (compareAbsolute N i).surjective y
    obtain ⟨t,rfl⟩ := (PDSpec.nullCycles (X := N) ∅ (i+1)).mkQ_surjective v
    have ht : closedAt (nonnegative ℤ ℤ ⟨N,∅⟩) (i+1) (π N ∅ (i+1) t.val) := by
      change diff N ∅ i (π N ∅ (i+1) t.val) = 0
      rw [LocalCoefficients.Singular.diff_π]
      exact t.property
    obtain ⟨x,hx,w,hw⟩ := h' _ ht
    obtain ⟨z,rfl⟩ := (emptyProjection M (i+1)).2 x
    change diff M ∅ i (π M ∅ (i+1) z) = 0 at hx
    rw [LocalCoefficients.Singular.diff_π] at hx
    let s : Cy M i := ⟨z,hx⟩
    let u := ((chainMap ℤ ℤ G).f (i+1)).hom z
    have hu : u ∈ PDSpec.cycles (X := N) ∅ (i+1) := by
      change π N ∅ i (boundary ℤ ℤ N i u) = 0
      have e := congrArg (fun l => l.hom z) ((chainMap ℤ ℤ G).comm (i+1) i).symm
      change ((chainMap ℤ ℤ G).f i).hom (boundary ℤ ℤ M i s.val) = boundary ℤ ℤ N i u at e
      rw [← e,absoluteCycle,map_zero,map_zero]
    let a : Cy N i := ⟨u,hu⟩
    refine ⟨compareAbsolute M i (PDSpec.cls s),?_⟩
    rw [compareNatural G s a rfl]
    apply congrArg (compareAbsolute N i)
    symm
    apply (Submodule.Quotient.eq _).mpr
    change diff N ∅ (i+1) w = π N ∅ (i+1) t.val - push G h (i+1) (π M ∅ (i+1) z) at hw
    rw [LocalCoefficients.Singular.push_π] at hw
    exact ⟨w,hw.trans (map_sub (π N ∅ (i+1)) t.val u).symm⟩
  exact lift _ _ hg hb hd hs
end Absolute

open JointTopology.Homotopy.HDiskClass.Spec SimpleMaps.GeometryRows

def emptySub (Z : Type) [TopologicalSpace Z] [CWStructure Z] : Subcomplex Z :=
  ⟨fun _ => ∅,fun _ _ hx => False.elim hx⟩

theorem emptySub_carrier (Z : Type) [TopologicalSpace Z] [CWStructure Z] :
    (emptySub Z).carrier = ∅ := by
  ext z
  simp [Subcomplex.carrier,emptySub]

theorem pullSurjective [Finite (Σ n, Cell X n)]
    {A : Set X} (B : Subcomplex Y) {z : PDSpec.H (X := X) A n}
    {w : PDSpec.H (X := Y) B.carrier n}
    (pd : PDSpec.finitePair.{0,0} (X := Y) B n w)
    (deg : PDSpec.pairDegreeOne f z w) (b : Y) (i : ℕ) :
    Function.Surjective ((H (i+1)).map (TopCat.ofHom
      (⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩ :
        C(DeckSpec.Space f.hom b,Total b)))) := by
  let := pd.1
  let U := emptySub X
  let V := emptySub Y
  have hp := ((Covering.cw Y).2.2.2 b).2.1.1
  obtain ⟨ω,_⟩ := DeckChains.coneCoordinates.{0}
  obtain ⟨W,l,⟨P⟩⟩ := frameExists f.hom b U hp ω
  obtain ⟨W',r,⟨Q⟩⟩ := frameExists (ContinuousMap.id Y) b V hp ω
  obtain ⟨C,⟨a⟩⟩ := enumerate P
  obtain ⟨D,⟨d⟩⟩ := enumerate Q
  have hP : P.B.carrier = ∅ := by rw [P.carrier,emptySub_carrier]; rfl
  have hQ : Q.B.carrier = ∅ := by rw [Q.carrier,emptySub_carrier]; rfl
  let G : C(DeckSpec.Space f.hom b,DeckSpec.Space (ContinuousMap.id Y) b) :=
    ⟨fun x => ⟨(f x.val.1,x.val.2),x.property⟩,by
      apply Continuous.subtype_mk
      exact (f.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)⟩
  have hG : Set.MapsTo G P.B.carrier Q.B.carrier := by rw [hP]; exact Set.mapsTo_empty _ _
  obtain ⟨hf,c,t,_,ht,he⟩ := deg
  have dual : PDSpec.capDuality (LocalSpec.regular b) B.carrier V.carrier
      (((P202Specs.SingularChains.chainMap ℤ ℤ f).f n).hom c.val) := by
    rw [he,emptySub_carrier]
    exact (pd.2.1 t ht (LocalSpec.regular b)).1
  have s := singularSurjective P.B Q.B G hG hP hQ i
    (capOnto P Q a d G hG (fun _ => rfl) c hf dual i)
  let q : C(DeckSpec.Space (ContinuousMap.id Y) b,Total b) :=
    ⟨fun x => x.val.2,continuous_snd.comp continuous_subtype_val⟩
  let j : C(Total b,DeckSpec.Space (ContinuousMap.id Y) b) :=
    ⟨fun x => ⟨(x.1,x),rfl⟩,by
      apply Continuous.subtype_mk
      exact (P202.Topology.covering_to_library hp).continuous.prodMk continuous_id⟩
  intro y
  obtain ⟨x,hx⟩ := s ((H (i+1)).map (TopCat.ofHom j) y)
  refine ⟨x,?_⟩
  change (H (i+1)).map (TopCat.ofHom G ≫ TopCat.ofHom q) x = y
  rw [Functor.map_comp,ModuleCat.comp_apply,hx,← ModuleCat.comp_apply,← Functor.map_comp,
    show TopCat.ofHom j ≫ TopCat.ofHom q = 𝟙 _ from rfl,CategoryTheory.Functor.map_id]
  rfl
end Cap

open CategoryTheory JointTopology.Homotopy HDiskClass.Spec P202.Cellular P202Specs.Topology
open P202.Topology.MappingCylinder HRel.Spec

theorem fromHomology {k : ℕ} {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X]
    (T : Subcomplex X) (w : PDSpec.H (X := X) T.carrier (2*k))
    (pd : SmoothPDSpec.simplePair T (2*k) w)
    (f : NormalMapSpec.PairMap (X := X) T.carrier (2*k) w) [ConnectedSpace f.rep.M]
    (pair : SimpleSpec.SmoothPair f.rep.M (f.rep.M.model.boundary f.rep.M))
    (conn : relativeConnected k (Set.range (bottom f.rep.f)))
    (b : f.rep.M) (F : C(Total b,Total (f.rep.f b)))
    (cov : ∀ z, (F z).1 = f.rep.f z.1)
    (eqv : ∀ g z, F (prepend g z) = prepend (DeckSpec.inducedAt f.rep.f b g) (F z))
    {P Q : Geometry.Space} (d : P.dim = k)
    {S : Sphere P} {S' : Sphere Q}
    {h : P.dim+P.dim=f.rep.M.dim} {h' : Q.dim+Q.dim=f.rep.M.dim}
    (a : Sheet S f.rep b h) (a' : Sheet S' f.rep b h')
    (eq : ∀ (e : P.dim = Q.dim) (j : P ≃ₜ Q),
      (∀ x, S'.radial (j x) = radialTransport e (S.radial x)) →
      (H P.dim).map (TopCat.ofHom a.lift) =
      (H P.dim).map (TopCat.ofHom (a'.lift.comp ⟨j,j.continuous⟩))) :
    SameCore a a' := by
  let := pair.cw
  let := SmoothPD.finite_smooth f.rep.M pair
  apply compareCover a a' pd.1.1 (d.symm ▸ conn) cov eqv _ eq
  exact Cap.pullSurjective T pd.1 f.degree (f.rep.f b) P.dim

end IndexGeometry.TOP08.OddCoreUniqueness

namespace IndexGeometry.TOP08.OddCoreUniqueness.North
open OddCoreUniquenessSpec
open IntersectionSpec IndexGeometry.TOP08.Geometry FramedSumSpec
open CategoryTheory Filter Topology Set
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {P : Space} {S : Sphere P}
    {X : TopCat.{0}} {O : NormalSpec.Oriented X} {m : ℕ}
    {R : NormalMapSpec.Representative m O} {b : R.M}
    {h : P.dim + P.dim = R.M.dim} {n : ℕ}

def tail (n : ℕ) : E (n+1) →L[ℝ] E n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

def pole (n : ℕ) : E (n+1) := Pi.single 0 1

def tangent (S : Sphere P) (x : P) : E P.dim →L[ℝ] E P.dim :=
  (tail P.dim).comp (mfderiv P.model 𝓘(ℝ,E (P.dim+1)) S.radial x)

theorem bijective (a : Sheet S R b h) (x : P) (hx : S.radial x = pole P.dim) :
    Function.Bijective (tangent S x) := by
  have inj : Function.Injective (tangent S x) := by
    intro v w eq
    let D := NormalSpec.derivative P S.radial x
    have e : FramedCollar.polar S x (v,D w 0) = FramedCollar.polar S x (w,D v 0) := by
      change D v + D w 0 • S.radial x = D w + D v 0 • S.radial x
      rw [hx]
      funext i
      induction i using Fin.cases with
      | zero => simp [pole,add_comm]
      | succ i =>
        have hi : D v i.succ = D w i.succ := congrFun eq i
        simp [pole,hi]
    exact congrArg Prod.fst ((FramedCollar.polar_bij a x).1 e)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (tangent S x).toLinearMap) rfl).mp inj⟩

theorem sign_pole (x : P) (hx : S.radial x = pole P.dim) :
    chartSign S.u x = sign (tangent S x).toLinearMap.det := by
  let D := NormalSpec.derivative P S.radial x
  let B := Pi.basisFun ℝ (Fin P.dim)
  let M := Matrix.of fun i j : Fin (P.dim+1) =>
    (Fin.cons (α := fun _ : Fin (P.dim+1) => E (P.dim+1)) (S.radial x)
      (fun l => D (B l)) j) i
  have col (i : Fin (P.dim+1)) : M i 0 = pole P.dim i := by
    simp only [M,Matrix.of_apply,Fin.cons_zero,hx]
  have sub : M.submatrix (0 : Fin (P.dim+1)).succAbove Fin.succ =
      LinearMap.toMatrix' (tangent S x).toLinearMap := by
    ext i j
    simp only [M,Matrix.submatrix_apply,Matrix.of_apply,Fin.cons_succ,Fin.succAbove_zero]
    rw [LinearMap.toMatrix'_apply]
    simp only [B,Pi.basisFun_apply]
    rfl
  have det : M.det = (tangent S x).toLinearMap.det := by
    rw [Matrix.det_succ_column_zero,Finset.sum_eq_single (0 : Fin (P.dim+1))]
    · rw [sub,col,LinearMap.det_toMatrix']
      simp [pole]
    · intro i _ hi
      simp [col,pole,hi]
    · simp
  unfold chartSign
  rw [S.positive]
  change (if 0 < NormalSpec.polarity M.det then (1:ℤ) else -1) = _
  rw [det]
  unfold sign NormalSpec.polarity
  split <;> norm_num

open private interior_of_closed from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections

theorem transition (a : Sheet S R b h) (x : P) (hx : S.radial x = pole P.dim)
    (e : OpenPartialHomeomorph P (E P.dim))
    (he : ∀ᶠ y in 𝓝 x, e y = extChartAt P.model x y) :
    ∃ (f : E P.dim → E P.dim) (A : E P.dim ≃L[ℝ] E P.dim),
      ContDiffAt ℝ 1 f (e x) ∧ HasFDerivAt f A.toContinuousLinearMap (e x) ∧
      chartSign S.u x = sign A.toLinearEquiv.toLinearMap.det ∧
      ∀ᶠ y in 𝓝 x, f (e y) = tail P.dim (S.radial y) := by
  let g := writtenInExtChartAt P.model 𝓘(ℝ,E (P.dim+1)) x S.radial
  have c : ContMDiffAt P.model 𝓘(ℝ,E (P.dim+1)) 1 S.radial x := (S.smooth x).of_le (by simp)
  have nh := range_mem_nhds_isInteriorPoint (interior_of_closed S.closed x)
  have cg : ContDiffAt ℝ 1 g (e x) := by
    rw [he.self_of_nhds]
    exact (contMDiffAt_iff.mp c).2.contDiffAt nh
  have dg : fderiv ℝ g (e x) = mfderiv P.model 𝓘(ℝ,E (P.dim+1)) S.radial x := by
    have eq := (c.mdifferentiableAt one_ne_zero).mfderiv_abuse
    rw [fderivWithin_of_mem_nhds nh] at eq
    rw [he.self_of_nhds]
    exact eq.symm
  let A := (LinearEquiv.ofBijective (tangent S x).toLinearMap (bijective a x hx)).toContinuousLinearEquiv
  refine ⟨tail P.dim ∘ g,A,(tail P.dim).contDiff.contDiffAt.comp _ cg,?_,sign_pole x hx,?_⟩
  · have dh := (cg.differentiableAt one_ne_zero).hasFDerivAt
    rw [dg] at dh
    exact (tail P.dim).hasFDerivAt.comp _ dh
  · filter_upwards [he,extChartAt_source_mem_nhds (I := P.model) x] with y hy hy'
    rw [hy]
    exact congrArg (tail P.dim ∘ S.radial) ((extChartAt P.model x).left_inv hy')


open P202Specs.LocalOrientation P202.LocalOrientation JointTopology.OrientationSpec
open JointTopology.Orientation (domain chartIso inverseChart)
open IntersectionFundamental (asChart H liftGen centered_lift value weight_iff)
open P202Specs.RelativeSingularChains

theorem compareValue (x : P) (e d : OpenPartialHomeomorph P (E n))
    (he : x ∈ e.source) (hd : x ∈ d.source)
    (f : E n → E n) (A : E n ≃L[ℝ] E n) (hf : ContDiffAt ℝ 1 f (e x))
    (ha : HasFDerivAt f A.toContinuousLinearMap (e x))
    (eq : ∀ᶠ y in 𝓝 x, f (e y) = d y) :
    value (asChart e) ⟨x,he⟩ =
      sign A.toLinearEquiv.toLinearMap.det • value (asChart d) ⟨x,hd⟩ := by
  let g := fun z : E n => f (z + e x) - d x
  have germ : JointTopology.ChartSignSpec.Germ g A := by
    have h0 : ContDiffAt ℝ 1 f (0 + e x) := by rwa [zero_add]
    refine ⟨by simp [g,eq.self_of_nhds],(h0.comp 0 (contDiffAt_id.add contDiffAt_const)).sub
      contDiffAt_const,?_⟩
    have ha' : HasFDerivAt f A.toContinuousLinearMap (0 + e x) := by rwa [zero_add]
    have h := (ha'.comp (0 : E n) ((hasFDerivAt_id _).add_const (e x))).sub_const (d x)
    simp only [ContinuousLinearMap.comp_id] at h
    exact h
  have htend : Tendsto (fun v => e.symm (v + e x)) (𝓝 0) (𝓝 x) := by
    have t := (e.continuousAt_symm (e.map_source he)).tendsto
    rw [e.left_inv he] at t
    have h : Tendsto (fun v : E n => v + e x) (𝓝 0) (𝓝 (0 + e x)) :=
      tendsto_id.add tendsto_const_nhds
    rw [zero_add] at h
    exact t.comp h
  have oriented (l : Chart n P) (w : l.source) :
      JointTopology.LinearSignSpec.Oriented ℤ (frame n) 1
        ((H n).map (domain l w).cut.inclusion ((H n).map (chartIso l w).hom (liftGen l w))) := by
    rw [← ModuleCat.comp_apply,← Functor.map_comp]
    change JointTopology.LinearSignSpec.Oriented ℤ _ _ ((H n).map (centered l w) _)
    rw [centered_lift]
    simpa using JointTopology.DLinearSign.oriented ℤ (frame n) 1
  let a : (asChart e).source := ⟨x,he⟩
  let b : (asChart d).source := ⟨x,hd⟩
  have tr := (JointTopology.DChartSign.transition ℤ n _ _ g A germ
    (domain (asChart e) a) (domain (asChart d) b) P x
    (inverseChart (asChart e) a) (inverseChart (asChart d) b) (by
      have add : ContinuousAt (fun v : E n => v + e x) 0 := by fun_prop
      filter_upwards [htend (d.open_source.mem_nhds hd),htend.eventually eq,
        add.preimage_mem_nhds (e.open_target.mem_nhds (by simp [e.map_source he]))] with v hv hq ht
      intro p hp q hq'
      change e.symm (id (α:=E n) p.val + e x) = d.symm (id (α:=E n) q.val + d x)
      rw [hp,hq']
      simp only [id_eq,g]
      change f (e (e.symm (id (α:=E n) v + e x))) = d (e.symm (id (α:=E n) v + e x)) at hq
      change id (α:=E n) v + e x ∈ e.target at ht
      rw [e.right_inv ht] at hq
      simp only [id_eq] at hq
      rw [sub_add_cancel,hq,d.left_inv hv])
    (frame n) (frame n) 1 1 _ _ (oriented _ a) (oriented _ b)).1
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,← Functor.map_comp] at tr
  simp only [inverseChart,Iso.hom_inv_id_assoc,Units.val_one,one_mul] at tr
  unfold JointTopology.LinearSignSpec.sign at tr
  rw [show LinearEquiv.det (((frame n).trans A).trans (frame n).symm).toLinearEquiv =
    LinearEquiv.det A.toLinearEquiv from LinearEquiv.det_conj _ (frame n).toLinearEquiv.symm,
    LinearEquiv.coe_det] at tr
  exact tr

theorem northChart (a : Sheet S R b h) (x : P) (hx : S.radial x = pole P.dim)
    {c : Cn P P.dim} (hc : OddMiddleSpec.Fundamental P S c) :
    ∃ d : OpenPartialHomeomorph P (E P.dim), x ∈ d.source ∧
      ∀ᶠ y in 𝓝 x, d y = tail P.dim (S.radial y) := by
  obtain ⟨e,he,hw⟩ := hc.2 x
  obtain ⟨f,A,hf,ha,_,hg⟩ := transition a x hx e he
  have hs := hf.hasStrictFDerivAt' ha one_ne_zero
  exact ⟨e.trans (hs.toOpenPartialHomeomorph f),⟨hw.choose,hs.mem_toOpenPartialHomeomorph_source⟩,hg⟩

theorem northWeight (a : Sheet S R b h) (x : P) (hx : S.radial x = pole P.dim)
    {c : Cn P P.dim} (hc : OddMiddleSpec.Fundamental P S c)
    (d : OpenPartialHomeomorph P (E P.dim)) (hd : x ∈ d.source)
    (hs : ∀ᶠ y in 𝓝 x, d y = tail P.dim (S.radial y)) : Weight c x d 1 := by
  obtain ⟨e,he,hw⟩ := hc.2 x
  obtain ⟨f,A,hf,ha,hsg,hg⟩ := transition a x hx e he
  have he' : x ∈ e.source := hw.choose
  have hv := compareValue x e d he' hd f A hf ha (by
    filter_upwards [hg,hs] with y hy hy' using hy.trans hy'.symm)
  have rep := (weight_iff e he' _ _).mp hw
  rw [hv,hsg,smul_smul,show sign A.toLinearEquiv.toLinearMap.det *
    sign A.toLinearEquiv.toLinearMap.det = 1 by unfold sign; split <;> norm_num] at rep
  exact (weight_iff d hd _ _).mpr rep

def round (S : Sphere P) : P ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (P.dim+1))) 1) := by
  let u := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (P.dim+1) => ℝ)).toHomeomorph
  refine S.emb.toHomeomorph.trans (Homeomorph.symm (Homeomorph.subtype
    (p := fun z => z ∈ Metric.sphere 0 1) (q := fun y => y ∈ Set.range S.radial) u ?_))
  intro z
  rw [S.onto,Metric.mem_sphere,dist_zero_right]
  change ‖z‖ = 1 ↔ ∑ i, (z.ofLp i)^2 = 1
  rw [← EuclideanSpace.real_norm_sq_eq]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

open JointTopology.Homotopy
theorem cyclic (S : Sphere P) (hn : P.dim = n+1) :
    Nonempty (PDSpec.Absolute (TopCat.of P) (n+1) ≃ₗ[ℤ] ℤ) := by
  have h : Nonempty (PDSpec.Absolute (TopCat.of P) P.dim ≃ₗ[ℤ] ℤ) := by
    let q := P.dim
    let e := (round S).trans ((MiddleImmersion.Model.round q).symm.trans
      (MiddleImmersion.Model.boundaryEquiv q))
    let Z := (HDiskClass.Spec.H q).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of P) (Y := (HDiskClass.Spec.disk q).sub) e)
    have := MiddleImmersion.boundaryGenerator q (by have := S.pos; unfold q; omega)
    let B := asIso (MiddleImmersion.delta (HDiskClass.Spec.disk q) q)
    obtain ⟨v⟩ := HDiskClass.volumeEquiv.{0} q
    have cmp : Nonempty (PDSpec.Absolute (TopCat.of P) q ≃ₗ[ℤ]
        (HDiskClass.Spec.H q).obj (TopCat.of P)) := by
      unfold q
      rw [hn]
      exact ⟨MiddleImmersion.compareAbsolute _ n⟩
    exact ⟨cmp.some.trans (Z.toLinearEquiv.trans (B.toLinearEquiv.symm.trans v))⟩
  rwa [hn] at h

open P202Specs.SingularChains (chainMap boundary)
def absCycle {Y : Type} [TopologicalSpace Y] {y : Cn Y n} (hy : cycle y) :
    PDSpec.cycles (X := TopCat.of Y) ∅ n := by
  refine ⟨y,?_⟩
  cases n with
  | zero => exact Submodule.mem_top
  | succ i =>
    change LocalSpec.Singular.π _ ∅ i (boundary ℤ ℤ (TopCat.of Y) i y) = 0
    rw [show boundary ℤ ℤ (TopCat.of Y) i y = 0 from hy i,map_zero]
theorem same_class {Y : Type} [TopologicalSpace Y]
    {c d : PDSpec.cycles (X := TopCat.of Y) ∅ n}
    (eq : PDSpec.cls c = PDSpec.cls d) : homologous c.val d.val := by
  have h : c - d ∈ PDSpec.nullCycles (X := TopCat.of Y) ∅ n := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change PDSpec.cls (c - d) = 0
    unfold PDSpec.cls at *
    rw [map_sub,eq,sub_self]
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,rfl⟩ := LocalCoefficients.Singular.π_surj _ _ _ v
  rw [LocalCoefficients.Singular.diff_π] at hv
  refine ⟨w,?_⟩
  exact (MiddleImmersion.emptyProjection (TopCat.of Y) n).1 hv
theorem cycle_abs {Y : Type} [TopologicalSpace Y]
    (a : PDSpec.cycles (X := TopCat.of Y) ∅ n) : cycle a.val := by
  intro j
  by_cases h : (ComplexShape.down ℕ).Rel n j
  · change j + 1 = n at h
    subst n
    apply (MiddleImmersion.emptyProjection (TopCat.of Y) j).1
    rw [map_zero]
    exact a.property
  · rw [(P202Specs.SingularChains.complex ℤ ℤ (TopCat.of Y)).shape _ _ h]
    rfl

open JointTopology.DiskProduct
open private modBd mod_rep mod_boundary from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

theorem fundamentalBasis (S : Sphere P) {c : Cn P P.dim} (hc : OddMiddleSpec.Fundamental P S c)
    (x : P) (e : OpenPartialHomeomorph P (E P.dim)) (h : Weight c x e 1) :
    (∀ z : PDSpec.Absolute (TopCat.of P) P.dim, ∃ r : ℤ, r • PDSpec.cls (absCycle hc.1) = z) ∧
    ∀ d : Cn P P.dim, cycle d → Weight d x e 1 → homologous d c := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show P.dim ≠ 0 by have := S.pos; omega)
  have cyc := cyclic S hi
  change P.dim = i+1 at hi
  rw [← hi] at cyc
  obtain ⟨l⟩ := cyc
  obtain ⟨a,ha⟩ := (PDSpec.nullCycles (X := TopCat.of P) ∅ P.dim).mkQ_surjective (l.symm 1)
  have scale (z : PDSpec.Absolute (TopCat.of P) P.dim) : z = l z • PDSpec.cls a := by
    apply l.injective
    rw [map_smul,show PDSpec.cls a = l.symm 1 from ha,l.apply_symm_apply,smul_eq_mul,mul_one]
  have M : Manifold P.dim P := by
    refine ⟨inferInstance,inferInstance,Set.univ,fun y => ?_⟩
    obtain ⟨w,_,hw⟩ := hc.2 y
    exact ⟨asChart w,Set.mem_univ _,hw.choose⟩
  have he : x ∈ e.source := h.choose
  let g := value (asChart e) ⟨x,he⟩
  have gen : Function.Bijective (fun r : ℤ => r • g) := by
    simp_rw [← Int.cast_smul_eq_zsmul ℤ,Int.cast_id]
    exact IntersectionFundamental.value_gen M (asChart e) ⟨x,he⟩
  obtain ⟨u,hu⟩ := SheetTransfer.image_rep Set.univ (ContinuousMap.id P) (cycle_abs a)
  unfold imageChain at hu
  rw [show TopCat.ofHom (ContinuousMap.id P) = 𝟙 (TopCat.of P) from rfl,
    P202.SingularChains.chainMap_id] at hu
  have hv := IntersectionFundamental.restrict_rep (Set.mem_univ x) hu
  obtain ⟨m,hm⟩ := gen.2 (restrictPoint ℤ (Set.mem_univ x) P.dim u)
  have test (d : Cn P P.dim) (hd : cycle d) (wd : Weight d x e 1) :
      1 = l (PDSpec.cls (absCycle hd)) * m := by
    let r := l (PDSpec.cls (absCycle hd))
    obtain ⟨t,ht⟩ := same_class (c := absCycle hd) (d := r • a) (by
      unfold PDSpec.cls
      rw [map_smul]
      exact scale _)
    have rep := (weight_iff e he 1 d).mp wd
    apply gen.1
    dsimp only at hm ⊢
    rw [mul_smul,hm]
    apply (ModuleCat.mono_iff_injective
      ((ordinary ℤ ℤ (localPair P x)).homologyι P.dim)).mp inferInstance
    erw [map_zsmul ((ordinary ℤ ℤ (localPair P x)).homologyι P.dim).hom r,
      (mod_rep ℤ).mp rep,(mod_rep ℤ).mp hv]
    have b := mod_boundary ℤ (localPair P x) P.dim t
    erw [ht,map_sub,sub_eq_zero] at b
    exact b.trans (map_zsmul (modBd ℤ (localPair P x) P.dim) r a.val)
  have eq := test c hc.1 h
  constructor
  · intro z
    refine ⟨l z * m,l.injective ?_⟩
    rw [map_smul,smul_eq_mul,mul_assoc,mul_comm m,← eq,mul_one]
  · intro d hd wd
    have ne : m ≠ 0 := by intro hm; rw [hm,mul_zero] at eq; contradiction
    exact same_class (c := absCycle hd) (d := absCycle hc.1)
      (l.injective (mul_right_cancel₀ ne ((test d hd wd).symm.trans eq)))


theorem transfer {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {i j : ℕ}
    (e : i = j) (f : U ≃ₜ V) (r : U → E (i+1)) (s : V → E (j+1))
    (hf : ∀ x, s (f x) = radialTransport e (r x))
    (x : U) (hx : r x = pole i)
    (d : OpenPartialHomeomorph U (E i)) (_hd : x ∈ d.source)
    (hs : ∀ᶠ y in 𝓝 x, d y = tail i (r y)) {c : Cn U i}
    (hc : cycle c) (hw : Weight c x d 1) :
    let z := changeDegree e (imageChain (⟨f,f.continuous⟩ : C(U,V)) c)
    cycle z ∧ s (f x) = pole j ∧ ∃ d' : OpenPartialHomeomorph V (E j),
      f x ∈ d'.source ∧ (∀ᶠ y in 𝓝 (f x), d' y = tail j (s y)) ∧ Weight z (f x) d' 1 := by
  subst j
  change ∀ x, s (f x) = r x at hf
  have w := Intersections.weight_map f hw
  refine ⟨Intersections.cycle_image _ hc,(hf x).trans hx,_,w.choose,?_,w⟩
  have ht : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
    simpa using (f.symm.continuous.tendsto (f x))
  filter_upwards [ht.eventually hs] with y hy
  change d (f.symm y) = _
  rw [hy,← hf,f.apply_symm_apply]

private theorem scale_eq {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℤ U] [Module ℤ V] [Module ℤ W]
    (l : U ≃ₗ[ℤ] V) (a b : V →ₗ[ℤ] W) (x : U) (r : ℤ)
    (h : a (l x) = b (l x)) : a (l (r • x)) = b (l (r • x)) := by
  rw [map_zsmul,map_zsmul,map_zsmul,h]

theorem mapsEqual {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    {c : Cn U n} (hc : cycle c) (hn : 0 < n)
    (gen : ∀ z : PDSpec.Absolute (TopCat.of U) n, ∃ r : ℤ, r • PDSpec.cls (absCycle hc) = z)
    (f g : C(U,V)) (eq : homologous (imageChain f c) (imageChain g c)) :
    (HDiskClass.Spec.H n).map (TopCat.ofHom f) =
    (HDiskClass.Spec.H n).map (TopCat.ofHom g) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let u := absCycle (Intersections.cycle_image f hc)
  let v := absCycle (Intersections.cycle_image g hc)
  have uv : PDSpec.cls u = PDSpec.cls v := by
    obtain ⟨w,hw⟩ := eq
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨LocalSpec.Singular.π (TopCat.of V) ∅ (j+2) w,?_⟩
    rw [LocalCoefficients.Singular.diff_π,hw]
    rfl
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨a,rfl⟩ := (MiddleImmersion.compareAbsolute (TopCat.of U) j).surjective z
  obtain ⟨r,rfl⟩ := gen a
  have h1 := MiddleImmersion.compareNatural (TopCat.ofHom f) (absCycle hc) u rfl
  have h2 := MiddleImmersion.compareNatural (TopCat.ofHom g) (absCycle hc) v rfl
  rw [uv] at h1
  exact scale_eq (MiddleImmersion.compareAbsolute (TopCat.of U) j)
    ((HDiskClass.Spec.H (j+1)).map (TopCat.ofHom f)).hom
    ((HDiskClass.Spec.H (j+1)).map (TopCat.ofHom g)).hom
    (PDSpec.cls (absCycle hc)) r (h1.trans h2.symm)

theorem map_boundary {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y,Z)) {u v : Cn Y n} (h : homologous u v) :
    homologous (imageChain f u) (imageChain f v) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨imageChain f w,?_⟩
  have e : boundary ℤ ℤ _ n (imageChain f w) = imageChain f (boundary ℤ ℤ _ n w) :=
    congrArg (fun t => ModuleCat.Hom.hom t w) ((chainMap ℤ ℤ (TopCat.ofHom f)).comm (n+1) n)
  rw [e,hw]
  exact map_sub ((chainMap ℤ ℤ (TopCat.ofHom f)).f n).hom u v


theorem common {U V W : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    {i j k : ℕ} (d : i = k) (d' : j = k) (e : i = j)
    (f : C(U,W)) (g : C(V,W)) (p : C(U,V))
    (c : Cn U i) (c' : Cn V j) (x : Cn W k)
    (hx : homologous x (changeDegree d (imageChain f c)))
    (hy : homologous x (changeDegree d' (imageChain g c')))
    (hz : homologous (changeDegree e (imageChain p c)) c') :
    homologous (imageChain f c) (imageChain (g.comp p) c) := by
  subst i j
  change homologous (imageChain p c) c' at hz
  change homologous x (imageChain f c) at hx
  change homologous x (imageChain g c') at hy
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨w,hw⟩ := map_boundary g hz
  have he : imageChain (g.comp p) c = imageChain g (imageChain p c) := by
    unfold imageChain
    rw [show TopCat.ofHom (g.comp p) = TopCat.ofHom p ≫ TopCat.ofHom g from rfl,
      P202.SingularChains.chainMap_comp]
    rfl
  have cancel {L : Type} [AddCommGroup L] (a b c d : L) :
      (a-b) - (a-c) - (d-b) = c-d := by abel
  exact ⟨v-u-w,by rw [map_sub,map_sub,hu,hv,hw,he]; exact cancel _ _ _ _⟩

end IndexGeometry.TOP08.OddCoreUniqueness.North

namespace IndexGeometry.TOP08.OddCoreUniqueness
open North IntersectionSpec OddCoreUniquenessSpec
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem uniqueCore : OddCoreUniquenessSpec.statement := by
  intro k _ _ X _ _ T w pd f _ pair conn b F cov eqv P Q d d' S S' h h' a a' c c' hc hc' x _ hx hy
  obtain ⟨pair,_⟩ := pair
  apply fromHomology T w pd f pair conn b F cov eqv d a a'
  intro e j hj
  have mem : pole P.dim ∈ Set.range S.radial := by
    rw [S.onto]
    simp [pole,Pi.single_apply]
  obtain ⟨y,hy'⟩ := mem
  obtain ⟨u,hu,hs⟩ := northChart a y hy' hc
  have hw := northWeight a y hy' hc u hu hs
  have gen := (fundamentalBasis S hc y u hw).1
  obtain ⟨hz,hp,v,hv,ht,hz'⟩ := transfer e j S.radial S'.radial hj y hy' u hu hs hc.1 hw
  have hw' := northWeight a' (j y) hp hc' v hv ht
  have matched := (fundamentalBasis S' hc' (j y) v hw').2 _ hz hz'
  exact mapsEqual hc.1 (by have := S.pos; omega) gen _ _
    (common d d' e a.lift a'.lift ⟨j,j.continuous⟩ c c' x hx hy matched)

end IndexGeometry.TOP08.OddCoreUniqueness
