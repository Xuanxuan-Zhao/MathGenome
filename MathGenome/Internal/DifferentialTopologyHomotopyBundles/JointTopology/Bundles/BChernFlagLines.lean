import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernFlagLines
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSmoothFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPrincipal
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

noncomputable section
namespace JointTopology.Bundles.ChernFlagLines
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.BundleData
open Frames FrameEquivalence SmoothFrames ChernForm
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Geo0702.PrincipalGluing
open private coords point_act point_transition smooth_coords smooth_pair smooth_comp
  smooth_open_inclusion smooth_pullback_bundle from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {r n t k : ℕ} {X Y P Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Z] {S : Manifold n .euclidean X}
  {T : Manifold t .euclidean Y} {R : Manifold k .euclidean Z}
  {C : ChernForm.Model r} {M : ChernForm.Model 1}

lemma component {g : U r} (h : Diagonal g) (a : Fin r) (v : Std ℂ r) :
    g.val v a = entry a a g * v a := by
  have hv : ∑ b, v b • Pi.single b (1 : ℂ) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [← hv, map_sum]
  simp [Finset.sum_apply, map_smul, show ∀ b, g.val (Pi.single b 1) = entry b b g • Pi.single b 1 from h, Pi.single_apply, mul_comm]

def scalar {g : U r} (h : Diagonal g) (a : Fin r) : U 1 := by
  have he := g.property (Pi.single a 1) (Pi.single a 1)
  rw [h a] at he
  have hu : star (entry a a g) * entry a a g = 1 := by
    simpa [pairing,Pi.single_apply] using he
  let c := entry a a g
  have hu' : c * star c = 1 := (mul_comm _ _).trans hu
  refine ⟨{ toFun := fun v => c • v
            invFun := fun v => star c • v
            left_inv := fun v => by dsimp only; rw [smul_smul, show star c * c = 1 from hu, one_smul]
            right_inv := fun v => by dsimp only; rw [smul_smul, hu', one_smul]
            map_add' := smul_add c
            map_smul' := fun x v => smul_comm c x v }, ?_⟩
  intro v w
  change pairing (c • v) (c • w) = _
  simp only [pairing, Pi.smul_apply, smul_eq_mul, star_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, mul_assoc (star (v i)), show star c * c = 1 from hu, mul_one]

lemma scalar_apply {g : U r} (h : Diagonal g) (a : Fin r) (v : Std ℂ 1) (b : Fin 1) :
    (scalar h a).val v b = entry a a g * v b := rfl

lemma scalar_smooth (M : ChernForm.Model 1) {g : Z → U r} (hg : IsSmooth R C.L g)
    (h : ∀ z, Diagonal (g z)) (a : Fin r) :
    IsSmooth R M.L (fun z => scalar (h z) a) := by
  apply (M.test R _).mpr
  intro v
  let w : Std ℂ r := fun _ => v 0
  have e : (fun z => (scalar (h z) a).val v) =
      (fun z (_ : Fin 1) => (g z).val w a) := by
    funext z i
    rw [scalar_apply, component (h z), Subsingleton.elim i 0]
  change SmoothOnBase R (fun z => (scalar (h z) a).val v) _
  rw [e]
  intro z hz
  obtain ⟨hc,hd⟩ := (C.test R g).mp hg w z hz
  refine ⟨continuousAt_pi.mpr fun _ => (continuous_apply a).continuousAt.comp hc, ?_⟩
  intro c hc' hcz
  obtain ⟨W,o,hm,F,hF,he⟩ := hd c hc' hcz
  refine ⟨W,o,hm,fun x (_ : Fin 1) => F x a, contDiffOn_pi.mpr fun _ =>
    (ContinuousLinearMap.proj a : Std ℂ r →L[ℝ] ℂ).contDiff.comp_contDiffOn hF, ?_⟩
  filter_upwards [he] with x hx
  exact congrArg (fun u : Std ℂ r => fun _ : Fin 1 => u a) hx

abbrev dom (D : Domains Y) : Cover Y Y := ⟨D.U,D.op,D.covers⟩
abbrev Over (D : Domains Y) (i j : Y) := ↥(D.U i ∩ D.U j)

variable {D : Domains Y} {q : ∀ i, D.U i → P} {B : Principal C S P}

structure Changes (B : Principal C S P) (T : Manifold t .euclidean Y)
    (D : Domains Y) (q : ∀ i, D.U i → P) where
  g : ∀ i j, Over D i j → U r
  act : ∀ i j (z : Over D i j), B.action.act (q i ⟨z.val,z.property.1⟩) (g i j z) = q j ⟨z.val,z.property.2⟩
  diag : ∀ i j z, Diagonal (g i j z)
  sm : ∀ i j, IsSmooth (openManifold T _ ((D.op i).inter (D.op j))) C.L (g i j)

variable (F : Changes B T D q)
include F in
lemma unique (i j : Y) (z : Over D i j) (g : U r)
    (h : B.action.act (q i ⟨z.val,z.property.1⟩) g = q j ⟨z.val,z.property.2⟩) :
    g = F.g i j z :=
  (API.uniqueAction B.toPrincipalBundle _ _ (by rw [← h, B.proj_act])).unique h (F.act i j z)

def lineCocycle (M : ChernForm.Model 1) (a : Fin r) (F : Changes B T D q) :
    Cocycle (dom D) (U 1) where
  g i j z := scalar (F.diag i j z) a
  one := by
    intro i x hi
    have e := unique F i i ⟨x,hi,hi⟩ 1 (B.action.act_one _)
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    funext b
    rw [scalar_apply, ← e]
    change (Pi.single a 1 : Std ℂ r) a * v b = v b
    simp
  mul := by
    intro i j k x hi hj hk
    let z : Over D i j := ⟨x,hi,hj⟩
    let w : Over D j k := ⟨x,hj,hk⟩
    have e := unique F i k ⟨x,hi,hk⟩ (F.g i j z * F.g j k w) (by
      rw [← B.action.act_mul, F.act i j z, F.act j k w])
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    funext b
    change (scalar (F.diag i j z) a).val ((scalar (F.diag j k w) a).val v) b = _
    rw [scalar_apply, scalar_apply, scalar_apply, ← e, ← mul_assoc]
    congr 1
    exact (component (F.diag i j z) a ((F.g j k w).val (Pi.single a 1))).symm
  continuous_g i j := continuous_iff_continuousAt.mpr fun z =>
    (scalar_smooth M (C := C) (F.sm i j) (F.diag i j) a z).1

def chartSections (D : Domains Y) {Q : Type} [TopologicalSpace Q]
    (L : Principal M T Q) (A : Charts (dom D) L.toPrincipalBundle) : Sections L D := by
  intro i
  refine ⟨fun x => A.point i x 1, fun x => A.proj_point i x 1, ?_⟩
  obtain ⟨W,_,hW⟩ := smooth_coords L A i
  let N := openManifold T _ (D.op i)
  have hp : IsSmooth N W.manifold (fun x => (x,1)) :=
    smooth_pair W id (fun _ => 1) (manifoldContDiff_id _ _ N.smoothStructure.property.1)
      (LieBrackets.constant_smooth N 1)
  have hi : IsSmooth (openManifold L.totalManifold _ ((D.op i).preimage L.continuous_proj))
      L.totalManifold Subtype.val :=
    (exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
  exact smooth_comp (g := fun z : D.U i × U 1 => ((coords A i).symm z).val) hp
    (smooth_comp (f := (coords A i).symm) (g := Subtype.val) hW hi)

def Related (F : Changes B T D q) (a : Fin r) (l : Line T D M) : Prop :=
  ∀ i j (z : Over D i j), (l.s j).toFun ⟨z.val,z.property.2⟩ =
    l.B.action.act ((l.s i).toFun ⟨z.val,z.property.1⟩) (scalar (F.diag i j z) a)

lemma makeLine (F : Changes B T D q) (hM : SmoothFrames.Equivalence M true) (a : Fin r) :
    ∃ l : Line T D M, Related F a l := by
  let c := lineCocycle M a F
  have hc : c.IsSmooth T M.L := fun i j => scalar_smooth M (C := C) (F.sm i j) (F.diag i j) a
  obtain ⟨Q,top,L,A,hA⟩ := smoothGluing M.H c hc
  let := top
  obtain ⟨V,E,m,hm,J,hJ⟩ := (hM L).1
  cases m with
  | none => contradiction
  | some m =>
    refine ⟨⟨V,E,m,Q,L,J,hJ,chartSections D L A⟩,?_⟩
    intro i j z
    change A.point j ⟨z.val,z.property.2⟩ 1 =
      L.action.act (A.point i ⟨z.val,z.property.1⟩ 1) (c.g i j z)
    rw [point_act, one_mul, point_transition A c hA i j z.val z.property.1 z.property.2, mul_one]

lemma matchLine {a : Fin r} {l : Line T D M} (hl : Related F a l)
    {f : C(Y,X)} (E : SmoothPrincipalPullback B T f f.continuous)
    (s : Sections E.bundle D) (hs : ∀ i y, ((s i).toFun y).val = (y.val,q i y)) :
    Matches E.bundle D s l a := by
  intro i j k Z _ R x y g _ _ hg he
  have e (z : Z) : ((y z).val,q j (y z)) =
      ((x z).val,B.action.act (q i (x z)) (g z)) := by
    have h := congrArg Subtype.val (he z)
    rw [hs] at h
    have ha : E.bundle.action.act = (Specs.Geo0702.Core.Principal.pullback B.toPrincipalBundle f f.continuous).action.act :=
      congrArg (fun b => b.action.act) E.underlying
    rw [ha] at h
    change _ = (((s i).toFun (x z)).val.1,B.action.act (((s i).toFun (x z)).val.2) (g z)) at h
    rwa [hs] at h
  have aux (x : D.U i) (y : D.U j) (g : U r)
      (e : (y.val,q j y) = (x.val,B.action.act (q i x) g)) :
      ∃ h : Diagonal g, (l.s j).toFun y = l.B.action.act ((l.s i).toFun x) (scalar h a) := by
    rcases x with ⟨x,hx⟩
    rcases y with ⟨y,hy⟩
    obtain ⟨rfl,e'⟩ := Prod.mk.inj e
    rw [unique F i j ⟨y,hx,hy⟩ g e'.symm]
    exact ⟨_, hl i j ⟨y,hx,hy⟩⟩
  choose h hh using fun z => aux _ _ _ (e z)
  exact ⟨_,scalar_smooth M (C := C) hg h a,hh,fun z v => component (h z) a v⟩

section Splitting
variable {V : VBundle ℂ X} {C' : ChernForm.Model V.rank} {B' : Principal C' S P}
  {m : V.Metric} (J : Link (U V.rank).subtype B'.toPrincipalBundle V (some m))
  (f : C(Y,X)) (hp : ∀ i (y : D.U i), B'.proj (q i y) = f y.val)
  (hq : ∀ i, IsSmooth (openManifold T _ (D.op i)) B'.totalManifold (q i))

include J hp hq in
lemma splitting (F : Changes B' T D q) (l : Fin V.rank → Line T D M)
    (hl : ∀ a, Related F a (l a)) :
    Nonempty (Characteristic.LineSplitting (V.pullback f) (fun a => (l a).V)) := by
  choose e he _ using fun i (y : D.U i) => J.linear (f y.val) (q i y) (hp i y)
  choose b hb _ using fun a i (y : D.U i) =>
    (l a).J.linear y.val _ (((l a).s i).projects y)
  let c (i : Y) (y : D.U i) : V.E (f y.val) ≃ₗ[ℂ] (∀ a, (l a).V.E y.val) :=
    (e i y).symm.trans (LinearEquiv.piCongrRight fun a =>
      (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.trans (b a i y))
  have formula (i : Y) (y : D.U i) (v : V.E (f y.val)) (a : Fin V.rank) :
      (⟨y.val,c i y v a⟩ : (l a).V.Total) =
      (l a).J.ev (((l a).s i).toFun y) (fun _ => (e i y).symm v a) :=
    (hb a i y _).symm
  have agree (i j : Y) (y : Y) (hi : y ∈ D.U i) (hj : y ∈ D.U j)
      (v : V.E (f y)) (a : Fin V.rank) :
      (⟨y,c j ⟨y,hj⟩ v a⟩ : (l a).V.Total) = ⟨y,c i ⟨y,hi⟩ v a⟩ := by
    let z : Over D i j := ⟨y,hi,hj⟩
    let w := (e j ⟨y,hj⟩).symm v
    have eq : (e i ⟨y,hi⟩).symm v = (F.g i j z).val w := by
      apply (e i ⟨y,hi⟩).injective
      rw [LinearEquiv.apply_symm_apply]
      have h := J.act (q i ⟨y,hi⟩) (F.g i j z) w
      rw [F.act i j z, he, he] at h
      exact (LinearEquiv.apply_symm_apply (e j ⟨y,hj⟩) v).symm.trans
        (Bundle.TotalSpace.mk_inj.mp h)
    refine (formula j ⟨y,hj⟩ v a).trans (Eq.trans ?_ (formula i ⟨y,hi⟩ v a).symm)
    rw [hl a i j z, (l a).J.act, eq]
    apply congrArg ((l a).J.ev _)
    funext u
    exact (component (F.diag i j z) a w).symm
  choose I hI using D.covers
  refine ⟨⟨fun a => (l a).J.rank,fun y => c (I y) ⟨y,hI y⟩,?_⟩⟩
  intro a
  apply localCont
  intro p
  let i := I p.1
  let W := (V.pullback f).proj ⁻¹' D.U i
  have hbase := Operations.base_cont V f
  refine ⟨W,(D.op i).preimage hbase,hI p.1,?_⟩
  let y : W → D.U i := fun z => ⟨z.val.1,z.property⟩
  have hy : Continuous y := (hbase.comp continuous_subtype_val).subtype_mk _
  have hqi : Continuous (q i) := continuous_iff_continuousAt.mpr fun x => (hq i x).1
  have hw : Continuous (fun z : W => (e i (y z)).symm z.val.2) := by
    apply inverse_cont (V := V) (fun z : W => f (y z).val)
      (f.continuous.comp (continuous_subtype_val.comp hy)) (fun z => e i (y z)) _
      (fun z => z.val.2) ((Operations.lift_cont V f).comp continuous_subtype_val)
    intro v
    exact (J.cont.comp ((hqi.comp hy).prodMk (continuous_const (y := v)))).congr
      fun z => he i (y z) v
  have hs : Continuous ((l a).s i).toFun :=
    continuous_iff_continuousAt.mpr fun x => (((l a).s i).smooth x).1
  have hv : Continuous (fun z : W => fun _ : Fin 1 => (e i (y z)).symm z.val.2 a) :=
    continuous_pi fun _ => (continuous_apply a).comp hw
  apply ((l a).J.cont.comp ((hs.comp hy).prodMk hv)).congr
  intro z
  exact (formula i (y z) z.val.2 a).symm.trans
    (agree i (I z.val.1) z.val.1 z.property (hI _) z.val.2 a).symm

end Splitting

open private principalLift from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSmoothFrames

lemma liftSections (B : Principal C S P) (f : C(Y,X)) (hf : IsSmooth T S f)
    (D : Domains Y) (q : ∀ i, D.U i → P)
    (hq : ∀ i, IsSmooth (openManifold T _ (D.op i)) B.totalManifold (q i))
    (hp : ∀ i y, B.proj (q i y) = f y.val) :
    ∃ (E : SmoothPrincipalPullback B T f f.continuous) (s : Sections E.bundle D),
      ∀ i y, ((s i).toFun y).val = (y.val,q i y) := by
  let E := smooth_pullback_bundle B f f.continuous hf
  let p (i : Y) (x : D.U i) : PullbackTotal B.toPrincipalBundle f :=
    ⟨(x.val,q i x),(hp i x).symm⟩
  have proj : E.bundle.proj = fun x => x.val.1 :=
    congrArg (fun b => b.proj) E.underlying
  refine ⟨E,fun i => ⟨p i,fun x => congrFun proj (p i x),?_⟩,fun _ _ => rfl⟩
  exact principalLift (B := B) f hf (p i)
    (exists_openSubset_smoothManifold T _ (D.op i)).choose_spec.2.2 (hq i)

theorem result : resultType := by
  intro n t X Y P _ _ _ S T V C A m B J hJ f hf D q hq hp hd
  have ex (i j : Y) (z : Over D i j) :=
    API.uniqueAction B.toPrincipalBundle (q i ⟨z.val,z.property.1⟩)
      (q j ⟨z.val,z.property.2⟩) (by rw [hp,hp])
  choose g hg using fun i j z => (ex i j z).exists
  have sm (i j : Y) : IsSmooth (openManifold T _ ((D.op i).inter (D.op j))) C.L (g i j) := by
    let R := openManifold T _ ((D.op i).inter (D.op j))
    let p : Over D i j → P := fun z => q i ⟨z.val,z.property.1⟩
    let u : Over D i j → P := fun z => q j ⟨z.val,z.property.2⟩
    have h1 : IsSmooth R B.totalManifold p :=
      smooth_comp (smooth_open_inclusion (SX := T) ((D.op i).inter (D.op j))
        (D.op i) Set.inter_subset_left) (hq i)
    have h2 : IsSmooth R B.totalManifold u :=
      smooth_comp (smooth_open_inclusion (SX := T) ((D.op i).inter (D.op j))
        (D.op j) Set.inter_subset_right) (hq j)
    exact SmoothFrames.smoothChange (A := A) C J p u ((hJ.2 R p).1.mp h1)
      ((hJ.2 R u).1.mp h2) (g i j) (hg i j)
  let F : Changes B T D q :=
    ⟨g,hg,fun i j z => hd i j ⟨z.val,z.property.1⟩ ⟨z.val,z.property.2⟩ _ rfl
      (hg i j z).symm,sm⟩
  obtain ⟨E,s,hs⟩ := liftSections B f hf D q hq hp
  obtain ⟨M,hM⟩ := (SmoothFrames.frames ℂ 1).2
  choose l hl using makeLine F hM
  exact ⟨E,s,hs,M,l,splitting (B' := B) J f hp hq F l hl,
    fun a => matchLine F (hl a) E s hs⟩

end JointTopology.Bundles.ChernFlagLines
