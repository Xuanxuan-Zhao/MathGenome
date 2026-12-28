import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameTwisted
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFramePull
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameCone
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BObNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMetric
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_10
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy

noncomputable section
namespace JointTopology.Bundles.FrameNatural
open P202.Cellular P202Specs.Topology Stages.FirstGroup Loop CategoryTheory
open Loop.Obstruction hiding assemble
open JointTopology.Homotopy.HSphereConn.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u

private def move {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (n : ℕ) (h : A ≃ₜ B) (a : A) :
    HigherPi (n+1) _ a ≃* HigherPi (n+1) _ (h a) := by
  let f : PointedMap A B a (h a) := ⟨⟨h,h.continuous⟩,rfl⟩
  let g : PointedMap B A (h a) a := ⟨⟨h.symm,h.symm.continuous⟩,h.symm_apply_apply a⟩
  refine MulEquiv.ofBijective (higherInduced n f) (Function.bijective_iff_has_inverse.mpr
    ⟨higherInduced n g,?_,?_⟩)
  · intro z
    obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective z
    exact congrArg cubeClass (show cubeMap g (cubeMap f b) = b from
      Subtype.ext (ContinuousMap.ext fun _ => h.symm_apply_apply _))
  · intro z
    obtain ⟨b,rfl⟩ := P202.Topology.cubeClass_surjective z
    exact congrArg cubeClass (show cubeMap f (cubeMap g b) = b from
      Subtype.ext (ContinuousMap.ext fun _ => h.apply_symm_apply _))

variable {N j n : ℕ} {A : Type} [AddCommGroup A]

private lemma spans {a : Frames N j} (d : DegreeCoord n a)
    (sur : Function.Surjective (inclusion n a))
    (e : GroupAt n a ≃* Multiplicative A) :
    ∀ b : A, ∃ k : ℤ, k • (e (inclusion n a (d.symm (Multiplicative.ofAdd 1)))).toAdd = b := by
  intro b
  obtain ⟨w,hw⟩ := sur (e.symm (Multiplicative.ofAdd b))
  let t := (e.toMonoidHom.comp ((inclusion n a).comp d.symm.toMonoidHom)).toAdditiveLeft
  refine ⟨(d w).toAdd, ?_⟩
  change (d w).toAdd • t (Additive.ofMul (Multiplicative.ofAdd 1)) = b
  rw [← map_zsmul]
  have h : (d w).toAdd • Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)) =
      Additive.ofMul (d w) := by
    change Additive.ofMul ((Multiplicative.ofAdd (1 : ℤ)) ^ (d w).toAdd) = _
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  rw [h]
  change (e (inclusion n a (d.symm (d w)))).toAdd = b
  rw [d.symm_apply_apply, hw, e.apply_symm_apply]
  rfl

variable [Module ℤ A]

private lemma nonzero_value {b : A} (h : ∀ a : A, ∃ k : ℤ, k • b = a)
    (l : A →ₗ[ℤ] ZMod 2) (hl : l ≠ 0) : l b = 1 := by
  have ne : l b ≠ 0 := by
    intro he
    apply hl
    ext a
    obtain ⟨k,rfl⟩ := h a
    rw [map_zsmul,he,smul_zero]
    rfl
  exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ ne

private lemma unique_map {b : A} (h : ∀ a : A, ∃ k : ℤ, k • b = a)
    (l m : A →ₗ[ℤ] ZMod 2) (hl : l ≠ 0) (hm : m ≠ 0) : l = m := by
  ext a
  obtain ⟨k,rfl⟩ := h a
  rw [map_zsmul,map_zsmul,nonzero_value h l hl,nonzero_value h m hm]

private lemma has_map {a : Frames N j} (d : DegreeCoord n a)
    (e : GroupAt n a ≃* Multiplicative A) (l : Character n a)
    (hl : ∀ w, (l (inclusion n a w)).toAdd = ((d w).toAdd : ZMod 2)) :
    ∃ m : A →ₗ[ℤ] ZMod 2, m ≠ 0 := by
  let m : A →+ ZMod 2 :=
    { toFun := fun x => (l (e.symm (Multiplicative.ofAdd x))).toAdd
      map_zero' := by simp
      map_add' := by intros; simp }
  let f : A →ₗ[ℤ] ZMod 2 :=
    { m with map_smul' := fun k x =>
        (congrArg m (int_smul_eq_zsmul (inferInstance : Module ℤ A) k x)).trans (map_zsmul m k x) }
  refine ⟨f,fun h => ?_⟩
  let w := d.symm (Multiplicative.ofAdd 1)
  have he := DFunLike.congr_fun h (e (inclusion n a w)).toAdd
  change (l (e.symm (e (inclusion n a w)))).toAdd = 0 at he
  rw [e.symm_apply_apply,hl] at he
  simp [w] at he

variable {X : Type u} [TopologicalSpace X] (V : VBundle ℝ X) (m : V.Metric)

private lemma reduction (st : statement) (hr : V.rank = j + (n+2))
    (coord : ∀ x, Nonempty (Frames V.rank j ≃ₜ D V m j x))
    (L : LocalSystems.integral.{0,u} X)
    (e : ∀ x (a : D V m j x), HigherPi (n+1) _ a ≃* Multiplicative (Coeff L x)) :
    ∃! l : L ⟶ F X, Normal V m j n L e l := by
  classical
  obtain ⟨conn,_,data,l,hl,_⟩ := st _ _ _ hr
  let a := conn.1.some
  let d := (data a).1.some
  let h (x : X) := (coord x).some
  let E (x : X) := (move n (h x) a).trans (e x _)
  have exist (x : X) := has_map d (E x) (l a) (hl a d)
  choose t ht using exist
  have uniq (x : X) := unique_map (spans d (data a).2.1 (E x))
  let η : L ⟶ F X := {
    app := fun x => ModuleCat.ofHom (t x.as)
    naturality := by
      intro x y p
      apply ModuleCat.hom_ext
      change (t y.as).comp (L.map p).hom = t x.as
      apply uniq x.as _ _ _ (ht x.as)
      intro he
      apply ht y.as
      ext z
      obtain ⟨w,rfl⟩ := (L.mapIso (asIso p)).toLinearEquiv.surjective z
      exact DFunLike.congr_fun he w }
  refine ⟨η,?_,?_⟩
  · rintro x H b _ ⟨c,rfl⟩
    exact nonzero_value (spans c (data b).2.1 ((move n H b).trans (e x _))) (t x) (ht x)
  · intro k hk
    ext x : 2
    apply ModuleCat.hom_ext
    apply uniq x.as _ _ _ (ht x.as)
    intro he
    have v := hk x.as (h x.as) a _ ⟨d,rfl⟩
    change (k.app x).hom _ = (1 : ZMod 2) at v
    rw [he] at v
    exact (zero_ne_one : (0 : ZMod 2) ≠ 1) v

private lemma coords (j : ℕ) (x : X) (c : V.E x ≃ₜ (Fin V.rank → ℝ))
    (hc : ∀ v w, m.inner x v w = ∑ i, c v i * c w i) :
    Nonempty (Frames V.rank j ≃ₜ D V m j x) := by
  let b := c.trans (PiLp.homeomorph 2 (fun _ : Fin V.rank => ℝ)).symm
  refine ⟨Homeomorph.symm ((Homeomorph.piCongrRight (fun _ : Fin (j+1) => b)).subtype ?_)⟩
  intro v
  change (∀ i k, m.inner x (v i) (v k) = if i = k then 1 else 0) ↔
    Orthonormal ℝ (fun i => b (v i))
  rw [orthonormal_iff_ite]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro k
  rw [hc,EuclideanSpace.inner_eq_star_dotProduct]
  suffices (∑ l, c (v i) l * c (v k) l) = (b (v k)).ofLp ⬝ᵥ star (b (v i)).ofLp by rw [this]
  apply Finset.sum_congr rfl
  intro l _
  change c (v i) l * c (v k) l = c (v k) l * star (c (v i) l)
  simp [mul_comm]

private lemma transferConn {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    (h : B ≃ₜ C) (hc : ConnectedBelow (n+1) B) : ConnectedBelow (n+1) C := by
  let := hc.2.1 (Nat.succ_pos _)
  refine ⟨hc.1.map h, fun _ => h.pathConnectedSpace, fun i hi x => ?_⟩
  exact ⟨fun a b => (move i h.symm x).injective ((hc.2.2 i hi _).elim _ _)⟩

private lemma fibers (st : statement)
    (atlas : ∀ {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (W : VBundle ℝ Y)
      (g : W.Metric) (y : Y), ∃ c : W.E y ≃ₜ (Fin W.rank → ℝ),
        ∀ v w, g.inner y v w = ∑ i, c v i * c w i) : fiberType.{u} := by
  intro Y _ _ W g k i hr
  have coord (x : Y) := (atlas W g x).elim (coords W g k x)
  exact ⟨fun x => ⟨coord x,transferConn (coord x).some (st _ _ _ hr).1⟩,
    reduction W g st hr coord⟩

private lemma image (maps : Compare.mapsType.{0,0,u}) {i : ℕ}
    {L : LocalSystems.integral.{0,u} X} (l : L ⟶ F X) (z : Z L i) :
    ∃ b, ImageOf l z b := by
  let f := 𝟙 (TopCat.of X)
  let g := (Compare.unitIso (X := TopCat.of X) L).inv ≫ l
  refine ⟨⟨LocalSystems.pull f g i z.val,?_⟩,fun a => rfl⟩
  change LocalSystems.coboundary (X := TopCat.of X) (F X) i _ = 0
  rw [((maps (K := L) (L := F X) f i).2 g).1.2]
  have hz : LocalSystems.coboundary (X := TopCat.of X) L i z.val = 0 := z.property
  rw [hz,map_zero]

private lemma two (st : statement) (ft : fiberType.{u}) (maps : Compare.mapsType.{0,0,u})
    (base : Loop.framesType.{u}) (nat : Naturality.framesType.{u}) :
    degreeTwoType.{u} := by
  intro Y _ _ W g k hr
  obtain ⟨models,red⟩ := ft W g k 0 hr
  have hs : Simple (D W g k) := by
    intro x
    refine ⟨(models x).2.2.1 (by decide),?_⟩
    intro a u v
    let H := (models x).1.some.symm
    let e := ((move 0 H a).symm.trans (higherPiOneEquiv a))
    obtain ⟨u',hu⟩ := e.surjective (MulOpposite.op u)
    obtain ⟨v',hv⟩ := e.surjective (MulOpposite.op v)
    have h := congrArg e (((st _ k 0 hr).2.2.1 (H a)).2.2.2.1 v' u')
    rw [map_mul,map_mul,hu,hv] at h
    exact congrArg MulOpposite.unop h
  have hn := nat W g (k+1) hs
  refine ⟨(base W g (k+1) hs).1,hn,?_⟩
  obtain ⟨M⟩ := hn.1
  obtain ⟨h,hc,_⟩ := hn.2 M
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective h
  obtain ⟨l,hl,_⟩ := red M.L (loopEquiv M)
  obtain ⟨b,hb⟩ := image maps l z
  exact ⟨b,M,z,l,hc,hl,hb⟩

theorem fiber_conditional (st : statement) : fiberType.{u} := by
  apply fibers st
  intro Y _ _ W g y
  let c := Ortho.atPoint W g y
  exact ⟨c.e y c.mem,c.metric y c.mem⟩

section Pull
open Top03Specs.LocalSingular
variable {Y : Type u} [TopologicalSpace Y] (f : C(Y,X))

abbrev restrictSystem (L : LocalSystems.integral.{0,u} X) :=
  LocalSystems.pullback (TopCat.ofHom f) L

def restrictMap {L : LocalSystems.integral.{0,u} X} (l : L ⟶ F X) :
    restrictSystem f L ⟶ F Y where
  app y := l.app ⟨f y.as⟩
  naturality _ _ p := l.naturality ((FundamentalGroupoid.map f).map p)

private lemma pull_cycle (maps : Compare.mapsType.{0,0,u}) {i : ℕ}
    {L : LocalSystems.integral.{0,u} X} (z : Z L i) :
    ∃ b : Z (restrictSystem f L) i,
      ∀ a, b.val a = z.val (postcompose (TopCat.ofHom f) a) := by
  let g := TopCat.ofHom f
  let e := 𝟙 (restrictSystem f L)
  refine ⟨⟨LocalSystems.pull g (K := L) e i z.val,?_⟩,fun a => rfl⟩
  change LocalSystems.coboundary (X := TopCat.of Y) (restrictSystem f L) i _ = 0
  rw [((maps (K := L) (L := restrictSystem f L) g i).2 e).1.2]
  have hz : LocalSystems.coboundary (X := TopCat.of X) L i z.val = 0 := z.property
  rw [hz,map_zero]

private lemma image_same (maps : Compare.mapsType.{0,0,u}) {i : ℕ}
    {L : LocalSystems.integral.{0,u} X} (l : L ⟶ F X)
    {z w : Z L (i+1)} {a b : Z (F X) (i+1)}
    (ha : ImageOf l z a) (hb : ImageOf l w b)
    (h : Same L z.val w.val) : Same (F X) a.val b.val := by
  obtain ⟨v,hv⟩ := h
  let idX := 𝟙 (TopCat.of X)
  let g := (Compare.unitIso (X := TopCat.of X) L).inv ≫ l
  refine ⟨LocalSystems.pull idX g i v,?_⟩
  change LocalSystems.coboundary (X := TopCat.of X) (F X) i _ = _
  rw [((maps (K := L) (L := F X) idX i).2 g).1.2]
  change LocalSystems.pull idX g _ (δ L i v) = _
  rw [hv,map_sub]
  funext t
  exact congrArg₂ (· - ·) (ha t).symm (hb t).symm

variable [CWStructure X] [CWStructure Y]

/-- Arbitrary base maps, in the pulled-back family of frame spaces. -/
private lemma pull_two (maps : Compare.mapsType.{0,0,u})
    (charts : ∀ i (d : C(Disk i,X)), Nonempty (Chart (inc V m j) d))
    (nat : Naturality.Natural (inc V m j))
    {b : Z (F X) 2} (hb : Primary V m j 0 b) :
    ∃ (M : Coefficients (inc V m j)) (l : M.L ⟶ F X)
      (z : Z (Naturality.pull M f).L 2) (a : Z (F Y) 2),
      Normal V m j 0 M.L (loopEquiv M) l ∧
      Naturality.ClassOf (Naturality.pull M f) (QuotientAddGroup.mk z) ∧
      ImageOf (restrictMap f l) z a ∧
      ∀ t, a.val t = b.val (postcompose (TopCat.ofHom f) t) := by
  obtain ⟨M,w,l,hc,hl,hi⟩ := hb
  obtain ⟨k,hk,hn⟩ := nat.2 M
  -- The two cochains for the same section are literally equal in every cell.
  obtain ⟨s⟩ := hc.1
  obtain ⟨v,hv,ev⟩ := hc.2 s
  obtain ⟨u,hu,eu⟩ := hk.2 s
  have eq : v = u := by
    funext c
    let T := (charts 2 (characteristic X 2 c)).some
    exact (hv c T).trans (hu c T).symm
  have hw : (QuotientAddGroup.mk w : H2 M.L) = k := by
    rw [eq] at ev
    exact (eu _).mp ((ev _).mpr rfl)
  obtain ⟨z,hz,ez⟩ := (hn f).1 w hw
  obtain ⟨a,ha⟩ := pull_cycle f maps b
  refine ⟨M,l,z,a,hl,ez,?_,ha⟩
  intro t
  rw [ha,hi,hz]
  rfl
end Pull

/-- In degrees above two the loop group is trivial. This gives access to
the same normalized disk charts used by the loop construction. -/
private lemma higher_charts (st : statement) (base : Loop.framesType.{u})
    [CWStructure X] (hr : V.rank = j + (n+3)) :
    ∀ i (d : C(Disk i,X)), Nonempty (Chart (inc V m j) d) := by
  have h := (fiber_conditional st V m j (n+1) hr).1
  refine (base V m (j+1) ?_).1
  intro x
  have hc := (h x).2
  refine ⟨hc.2.1 (by omega),?_⟩
  intro a g k
  have h1 := hc.2.2 0 (by omega) a
  apply MulOpposite.op_injective
  exact (higherPiOneEquiv a).symm.injective (h1.elim _ _)

/-- Once the local class is constructed, reduction is independent of
which representative of that class is used. -/
private lemma higher_image (st : statement) (maps : Compare.mapsType.{0,0,u})
    [CWStructure X] (hr : V.rank = j + (n+3)) (M : Higher V m j n)
    (z : Z M.L (n+3)) (hz : Realizes M z) :
    ∃ b, Primary V m j (n+1) b ∧
      ∀ (w : Z M.L (n+3)), Same M.L w.val z.val →
      ∀ (l : M.L ⟶ F X), Normal V m j (n+1) M.L M.e l →
      ∀ a, ImageOf l w a → Same (F X) a.val b.val := by
  obtain ⟨l,hl,unique⟩ := (fiber_conditional st V m j (n+1) hr).2 M.L M.e
  obtain ⟨b,hb⟩ := image maps l z
  refine ⟨b,⟨M,z,l,hz,hl,hb⟩,?_⟩
  intro w hw k hk a ha
  rw [unique k hk] at ha
  exact image_same maps l ha hb hw

section Values
open Difference P202Specs.SingularChains Top03Specs.LocalSingular
variable {L : LocalSystems.integral.{0,u} X}

private lemma lifted_map (l : L ⟶ F X) {x y : X}
    (p : Path.Homotopic.Quotient x y) (v : Coeff L y) :
    lifted (F X) p (l.app ⟨y⟩ v) = l.app ⟨x⟩ (lifted L p v) := by
  let a := (Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
    (FundamentalGroupoid.mk y)).symm (FundamentalGroupoid.fromPath p)
  exact (congrArg (fun k : L.obj ⟨y⟩ ⟶ (F X).obj ⟨x⟩ => k v) (l.naturality a.inv)).symm

variable [CWStructure X]

private lemma change_rep (maps : Compare.mapsType.{0,0,u}) (l : L ⟶ F X)
    {w : Cells L 2} {z : Z L 2} {b : Z (F X) 2} (hb : ImageOf l z b)
    (rep : Represents w (QuotientAddGroup.mk z)) :
    Represents (L := F X) (fun c => l.app ⟨_⟩ (w c)) (QuotientAddGroup.mk b) := by
  obtain ⟨t,ht,h0,hc⟩ := rep
  obtain ⟨a,ha⟩ := image maps l t
  have he : Same L t.val z.val := by
    rw [← sub_eq_zero] at ht
    exact (QuotientAddGroup.eq_zero_iff (t-z)).mp ht
  refine ⟨a,?_,?_,?_⟩
  · rw [← sub_eq_zero]
    exact (QuotientAddGroup.eq_zero_iff (a-b)).mpr (image_same maps l ha hb he)
  · intro s hs
    rw [ha,h0 s hs,map_zero]
  · intro c s hs
    dsimp only
    rw [← hc c s hs]
    unfold evaluate
    rw [ha]
    exact lifted_map l _ _

private lemma same_rep
    (detect : ∀ h : H2 (F X), Represents (0 : Cells (F X) 2) h → h = 0)
    {w : Cells (F X) 2} {a b : Z (F X) 2}
    (ha : Represents w (QuotientAddGroup.mk a)) (hb : Represents w (QuotientAddGroup.mk b)) :
    Same (F X) a.val b.val := by
  obtain ⟨v,hv,hv0,hvc⟩ := ha
  obtain ⟨u,hu,hu0,huc⟩ := hb
  have zero : Represents (0 : Cells (F X) 2)
      ((QuotientAddGroup.mk a : H2 (F X)) - QuotientAddGroup.mk b) := by
    rw [← hv,← hu]
    refine ⟨v-u,rfl,?_,?_⟩
    · intro s hs
      change v.val s - u.val s = 0
      rw [hv0 s hs,hu0 s hs,sub_zero]
    · intro c s hs
      change evaluate (v-u) c s = 0
      have eq : evaluate (v-u) c s = evaluate v c s - evaluate u c s := by
        unfold evaluate lifted
        exact map_sub _ _ _
      rw [eq,hvc c s hs,huc c s hs,sub_self]
  exact (QuotientAddGroup.eq_zero_iff (a-b)).mp (detect _ zero)
end Values

section Compare
omit [Module ℤ A] in
private lemma same_generator {a : Frames N j} {B : Type} [AddCommGroup B]
    (d : DegreeCoord n a) (sur : Function.Surjective (inclusion n a))
    (e : GroupAt n a ≃* Multiplicative A) (e' : GroupAt n a ≃* Multiplicative B)
    (l : A →+ ZMod 2) (l' : B →+ ZMod 2)
    (hl : l (e (inclusion n a (d.symm (Multiplicative.ofAdd 1)))).toAdd = 1)
    (hl' : l' (e' (inclusion n a (d.symm (Multiplicative.ofAdd 1)))).toAdd = 1)
    (g : GroupAt n a) : l (e g).toAdd = l' (e' g).toAdd := by
  obtain ⟨k,hk⟩ := spans d sur e (e g).toAdd
  let T := (e.symm.trans e').toMonoidHom
  have h : ∀ w, T (e w) = e' w := fun w => congrArg e' (e.symm_apply_apply w)
  have hk' : k • (e' (inclusion n a (d.symm (Multiplicative.ofAdd 1)))).toAdd = (e' g).toAdd := by
    rw [← h,← h g]
    refine Eq.trans ?_ (congrArg (fun z : A => (T (Multiplicative.ofAdd z)).toAdd) hk)
    exact (congrArg Multiplicative.toAdd (map_zpow T (e (inclusion n a
        (d.symm (Multiplicative.ofAdd 1)))) k)).symm
  rw [← hk,← hk',map_zsmul,map_zsmul,hl,hl']

private lemma move_loop {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
    (h : B ≃ₜ C) (b : B) (g : HigherPi 1 B b) :
    (higherPiOneEquiv (h b) (move 0 h b g)).unop =
      FundamentalGroup.map ⟨h,h.continuous⟩ b (higherPiOneEquiv b g).unop := by
  obtain ⟨q,rfl⟩ := P202.Topology.cubeClass_surjective g
  rfl
end Compare

section LoopComparison
variable {Y : Type u} [TopologicalSpace Y] (W : VBundle ℝ Y) (g : W.Metric)

private lemma compare_loop (st : statement) [CWStructure Y]
    (hr : W.rank = j+2) (he : V.rank = W.rank)
    (M : Coefficients (inc W g j)) (l : M.L ⟶ F Y) (hl : Normal W g j 0 M.L (loopEquiv M) l)
    (P : Coefficients (inc V m j)) (k : P.L ⟶ F X) (hk : Normal V m j 0 P.L (loopEquiv P) k)
    (y : Y) (x : X) (h : D W g j y ≃ₜ D V m j x) (b : D W g j y)
    (p : Path b b) :
    l.app ⟨y⟩ (M.identify y b (cls p)).toAdd =
      k.app ⟨x⟩ (P.identify x (h b) (cls (p.map h.continuous))).toAdd := by
  let J := ((fiber_conditional st W g j 0 hr).1 y).1.some
  have hk' : ∀ H : Frames W.rank j ≃ₜ D V m j x, ∀ a (t : GroupAt 0 a),
      Generator 0 a t → k.app ⟨x⟩ (loopEquiv P x (H a) (move 0 H a t)).toAdd = (1 : ZMod 2) := by
    rw [← he]
    exact hk x
  obtain ⟨a,rfl⟩ := J.surjective b
  obtain ⟨⟨d⟩,sur,_⟩ := (st _ j 0 hr).2.2.1 a
  let e := (move 0 J a).trans (loopEquiv M y _)
  let e' := (move 0 (J.trans h) a).trans (loopEquiv P x _)
  obtain ⟨v,hv⟩ := ((move 0 J a).trans (higherPiOneEquiv (J a))).surjective
    (MulOpposite.op (cls p))
  have eq := same_generator d sur e e' (l.app ⟨y⟩).hom.toAddMonoidHom
    (k.app ⟨x⟩).hom.toAddMonoidHom (hl y J a _ ⟨d,rfl⟩)
    (hk' (J.trans h) a _ ⟨d,rfl⟩) v
  have ht : move 0 (J.trans h) a v = move 0 h (J a) (move 0 J a v) := by
    obtain ⟨q,rfl⟩ := P202.Topology.cubeClass_surjective v
    rfl
  change higherPiOneEquiv _ (move 0 J a v) = _ at hv
  change l.app ⟨y⟩ (M.identify _ _ (higherPiOneEquiv _ (move 0 J a v)).unop).toAdd =
    k.app ⟨x⟩ (P.identify _ _ (higherPiOneEquiv _ (move 0 (J.trans h) a v)).unop).toAdd at eq
  rw [ht] at eq
  simp only [Homeomorph.trans_apply] at eq
  rw [move_loop h,hv] at eq
  exact eq
end LoopComparison

section Carry
open Naturality
variable {Y : Type u} [TopologicalSpace Y] (W : VBundle ℝ Y) (g : W.Metric)
  (f : C(Y,X))

structure FrameChange (j : ℕ) where
  h : ∀ y, D W g j y ≃ₜ D V m j (f y)
  forward : ∀ {Z : Type u} [TopologicalSpace Z] (y : Z → Y) (a : ∀ z, D W g j (y z)),
    Continuous (fun z => inc W g j _ (a z)) →
    Continuous (fun z => pullInc (inc V m j) f _ (h _ (a z)))
  disk : ∀ {Z : Type} [TopologicalSpace Z] (y : Z → Y) (a : ∀ z, D W g j (y z)),
    Continuous (fun z => inc W g j _ (a z)) ↔
    Continuous (fun z => pullInc (inc V m j) f _ (h _ (a z)))

variable {V m W g f}
def FrameChange.chart (H : FrameChange V m W g f j) {i : ℕ} {d : C(Disk i,Y)}
    (T : Chart (inc W g j) d) : Chart (pullInc (inc V m j) f) d where
  e t := (H.h (d t)).symm.trans ((T.e t).trans (H.h _))
  normalized a := by simp [T.normalized]
  forward z a ha := by
    apply (H.h _).continuous.comp
    refine T.forward z (fun t => (H.h _).symm (a t)) ((H.disk _ _).mpr ?_)
    simpa using ha
  backward z a := by
    let b := (H.h (d (center i))).symm
    exact (H.disk _ _).mp (T.backward z ⟨b ∘ a,b.continuous.comp a.continuous⟩)

variable [CWStructure Y]
def FrameChange.push (H : FrameChange V m W g f j) {i : ℕ} (s : Section (inc W g j) i) :
    Section (pullInc (inc V m j) f) i where
  val y := H.h _ (s.val y)
  cont := H.forward Subtype.val s.val s.cont

def asHomeoMap {B C : Type*} [TopologicalSpace B] [TopologicalSpace C] (h : B ≃ₜ C) : C(B,C) := ⟨h,h.continuous⟩

lemma FrameChange.around_eq (H : FrameChange V m W g f j) (s : Section (inc W g j) 1)
    (c : Cell Y 2) (T : Chart (inc W g j) (characteristic Y 2 c)) :
    edge (H.push s) c (H.chart T) =
      (asHomeoMap (H.h _)).comp (edge s c T) := by
  ext z : 1
  simp [edge,FrameChange.chart,FrameChange.push,asHomeoMap]
  exact (H.h _).symm_apply_apply _
end Carry

section CompareTwo
open Naturality Difference
variable {Y : Type u} [TopologicalSpace Y] (W : VBundle ℝ Y) (g : W.Metric)
  (f : C(Y,X)) [CWStructure X] [CWStructure Y]

private lemma natural_two (st : statement) (maps : Compare.mapsType.{0,0,u})
    (detect : ∀ h : H2 (F Y), Represents (0 : Cells (F Y) 2) h → h = 0)
    (dt : degreeTwoType.{u}) (hr : W.rank = j+2) (he : V.rank = W.rank)
    (H : FrameChange V m W g f j) {a : Z (F Y) 2} {b : Z (F X) 2}
    (ha : Primary W g j 0 a) (hb : Primary V m j 0 b) :
    Same (F Y) a.val (fun t => b.val (Top03Specs.LocalSingular.postcompose (TopCat.ofHom f) t)) := by
  obtain ⟨charts,nat,_⟩ := dt V m j (he.trans hr)
  obtain ⟨P,k,z,b',hk,hc,hi,hb'⟩ := pull_two V m f maps charts nat hb
  have eqb : (fun t => b.val (Top03Specs.LocalSingular.postcompose (TopCat.ofHom f) t)) =
      b'.val := (funext hb').symm
  rw [eqb]
  obtain ⟨M,w,l,hm,hl,hw⟩ := ha
  obtain ⟨s⟩ := hm.1
  obtain ⟨u,hu,eu⟩ := hm.2 s
  obtain ⟨v,hv,ev⟩ := hc.2 (H.push s)
  have ru := change_rep maps l hw ((eu _).mpr rfl)
  have rv := change_rep maps (restrictMap f k) hi ((ev _).mpr rfl)
  have eq : (fun c => (restrictMap f k).app ⟨_⟩ (v c)) =
      (fun c => l.app ⟨_⟩ (u c) : Cells (F Y) 2) := by
    funext c
    let T := ((dt W g j hr).1 2 (characteristic Y 2 c)).some
    dsimp only
    rw [hu c T,hv c (H.chart T)]
    unfold value
    rw [H.around_eq]
    exact (compare_loop V m W g st hr he M l hl P k hk _ _ (H.h _)
      _ (around (edge s c T))).symm
  rw [eq] at rv
  exact same_rep detect ru rv
end CompareTwo

section Metrics
open unitInterval Grid
open private assemble from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGridTransport
variable {Y : Type u} [TopologicalSpace Y] (W : VBundle ℝ Y) (g : W.Metric)
  (f : C(Y,X))

private abbrev fstMap (Y : Type u) [TopologicalSpace Y] : C(Y × I,Y) := ⟨Prod.fst,continuous_fst⟩
private abbrev cyl := W.pullback (fstMap Y)

private def interpolate (e : W.Iso (V.pullback f)) : (cyl W).Metric where
  inner y v w := (1-y.2.val) * g.inner y.1 v w +
    y.2.val * m.inner (f y.1) (e.equiv y.1 v) (e.equiv y.1 w)
  symm y v w := by rw [← g.symm y.1 v w, ← m.symm (f y.1) (e.equiv y.1 v) (e.equiv y.1 w)]; simp
  add y v w z := by
    rw [map_add,g.add,m.add]
    ring
  smul y v c w := by
    change (1-y.2.val) * g.inner y.1 v (c • w) +
      y.2.val * m.inner _ (e.equiv y.1 v) (e.equiv y.1 (c • w)) = _
    rw [map_smul,g.smul,m.smul]
    ring
  pos y v h := by
    have p : 0 < g.inner y.1 v v := g.pos _ v h
    have q : 0 < m.inner (f y.1) (e.equiv y.1 v) (e.equiv y.1 v) :=
      m.pos _ _ (fun he => h ((e.equiv y.1).injective (he.trans (map_zero _).symm)))
    change 0 < (1-y.2.val) * g.inner y.1 v v + y.2.val * _
    rcases lt_or_eq_of_le y.2.property.2 with ht | ht
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) p)
        (mul_nonneg y.2.property.1 q.le)
    · simpa [ht] using q
  continuous := by
    let U := cyl W
    let A := (U.sum U).Total
    have h := (FiberBundle.Prod.isInducing_diag U.F U.E U.F U.E).continuous
    have k := Pullback.continuous_lift W.F W.E (fstMap Y)
    have a := k.comp h.fst
    have b := k.comp h.snd
    have h₁ : Continuous (fun p : A => g.inner p.1.1 p.2.1 p.2.2) :=
      g.continuous.comp (f := fun p : A => (⟨p.1.1,(p.2.1,p.2.2)⟩ : (W.sum W).Total))
        ((FiberBundle.Prod.isInducing_diag W.F W.E W.F W.E).continuous_iff.mpr (a.prodMk b))
    have r := (Pullback.continuous_lift V.F V.E f).comp e.continuous
    have h₂ : Continuous (fun p : A => m.inner (f p.1.1) (e.equiv _ p.2.1) (e.equiv _ p.2.2)) :=
      m.continuous.comp (f := fun p : A => (⟨f p.1.1,(e.equiv _ p.2.1,e.equiv _ p.2.2)⟩ : (V.sum V).Total))
        ((FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff.mpr
          ((r.comp a).prodMk (r.comp b)))
    have t : Continuous (fun p : A => p.1.2.val) :=
      continuous_subtype_val.comp (FiberBundle.continuous_proj (U.sum U).F (U.sum U).E).snd
    exact ((continuous_const.sub t).mul h₁).add (t.mul h₂)

private lemma moves [ParacompactSpace Y] [T2Space Y] (m' : (cyl W).Metric) (j : ℕ) :
    Nonempty (Grid.Transport (ContinuousMap.id (Y × I)) (inc (cyl W) m' j)
      (emptyOp _)) := by
  let c := Ortho.frameChart (cyl W) m' (j+1)
  apply Covering.glue (Cvr := fun S => ∃ y, S ⊆ (c y).U)
  · exact ⟨_,fun y => (c y).U,paracompactNumerable _ (fun y => (Ortho.atPoint (cyl W) m' y).ho)
      (fun y => ⟨y,(Ortho.atPoint (cyl W) m' y).mem⟩),fun y _ h => ⟨y,h⟩⟩
  · intro Z _ K grid
    refine assemble.{u,0,0} K grid ?_
    rintro S ⟨y,h⟩
    exact ⟨_,inferInstance,c y,h⟩
end Metrics

section Endpoints
open unitInterval
variable {Y : Type u} [TopologicalSpace Y] (W : VBundle ℝ Y) (g : W.Metric)
  (f : C(Y,X)) (e : W.Iso (V.pullback f))
include e

private def start (j : ℕ) (y : Y) :
    D W g j y ≃ₜ D (cyl W) (interpolate V m W g f e) j (y,0) := by
  refine (Homeomorph.refl (Fin (j+1) → W.E y)).subtype ?_
  intro a
  change (∀ i k, g.inner y (a i) (a k) = if i = k then 1 else 0) ↔
    (∀ i k, (1-(0 : ℝ)) * g.inner y (a i) (a k) +
      0 * m.inner _ (e.equiv y (a i)) (e.equiv y (a k)) = if i = k then 1 else 0)
  simp

private def finish (j : ℕ) (y : Y) :
    D (cyl W) (interpolate V m W g f e) j (y,1) ≃ₜ D V m j (f y) := by
  let b : W.E y ≃ₜ V.E (f y) := (e.equiv y).toContinuousLinearEquiv.toHomeomorph
  refine (Homeomorph.piCongrRight (fun _ : Fin (j+1) => b)).subtype ?_
  intro a
  change (∀ i k, (1-(1 : ℝ)) * g.inner y (a i) (a k) +
    1 * m.inner _ (e.equiv y (a i)) (e.equiv y (a k)) = if i = k then 1 else 0) ↔
    (∀ i k, m.inner _ (e.equiv y (a i)) (e.equiv y (a k)) = if i = k then 1 else 0)
  simp

private lemma start_cont {Z : Type u} [TopologicalSpace Z] (y : Z → Y)
    (a : ∀ z, D W g j (y z)) :
    Continuous (fun z => inc W g j _ (a z)) ↔
    Continuous (fun z => inc (cyl W) (interpolate V m W g f e) j _
      (start V m W g f e j (y z) (a z))) := by
  constructor
  · intro h
    refine (h.fst.prodMk continuous_const).prodMk (continuous_pi fun i => ?_)
    exact (inducing_pullbackTotalSpaceEmbedding W.F W.E (fstMap Y)).continuous_iff.mpr
      ((h.fst.prodMk continuous_const).prodMk ((continuous_apply i).comp h.snd))
  · intro h
    exact h.fst.fst.prodMk (continuous_pi fun i =>
      (Pullback.continuous_lift W.F W.E (fstMap Y)).comp ((continuous_apply i).comp h.snd))

private lemma finish_cont {Z : Type u} [TopologicalSpace Z] (y : Z → Y)
    (a : ∀ z, D (cyl W) (interpolate V m W g f e) j (y z,1)) :
    Continuous (fun z => inc (cyl W) (interpolate V m W g f e) j _ (a z)) ↔
    Continuous (fun z => Naturality.pullInc (inc V m j) f _
      (finish V m W g f e j (y z) (a z))) := by
  constructor
  · intro h
    refine h.fst.fst.prodMk ((f.continuous.comp h.fst.fst).prodMk (continuous_pi fun i => ?_))
    exact (Pullback.continuous_lift V.F V.E f).comp (e.continuous.comp
      ((Pullback.continuous_lift W.F W.E (fstMap Y)).comp ((continuous_apply i).comp h.snd)))
  · intro h
    refine (h.fst.prodMk continuous_const).prodMk (continuous_pi fun i => ?_)
    apply (inducing_pullbackTotalSpaceEmbedding W.F W.E (fstMap Y)).continuous_iff.mpr
    refine (h.fst.prodMk continuous_const).prodMk ?_
    have k : Continuous (fun z => (⟨y z,e.equiv _ ((a z).val i)⟩ : (V.pullback f).Total)) :=
      (inducing_pullbackTotalSpaceEmbedding V.F V.E f).continuous_iff.mpr
        (h.fst.prodMk ((continuous_apply i).comp h.snd.snd))
    exact (e.continuous_inv.comp k).congr fun z =>
      congrArg (fun w => (⟨y z,w⟩ : W.Total)) ((e.equiv _).symm_apply_apply _)
end Endpoints

section Changes
open unitInterval
variable {Y : Type u} [TopologicalSpace Y] (W : VBundle ℝ Y) (g : W.Metric)
  (f : C(Y,X))

private lemma change_frames [ParacompactSpace Y] [T2Space Y] (e : W.Iso (V.pullback f))
    (j : ℕ) : Nonempty (FrameChange V m W g f j) := by
  let r := interpolate V m W g f e
  obtain ⟨T⟩ := moves W r j
  let h := fun y => ((start V m W g f e j y).trans (T.move y 0 1)).trans
    (finish V m W g f e j y)
  have hh {Z : Type u} [TopologicalSpace Z] (y : Z → Y) (a : ∀ z, D W g j (y z)) :
      Continuous (fun z => inc W g j _ (a z)) ↔
      Continuous (fun z => Naturality.pullInc (inc V m j) f _ (h _ (a z))) := by
    let b := fun z => start V m W g f e j (y z) (a z)
    let c := fun z => T.move (y z) 0 1 (b z)
    refine (start_cont V m W g f e y a).trans (Iff.trans ?_ (finish_cont V m W g f e y c))
    constructor
    · intro hv
      exact T.joint y (fun _ => 0) (fun _ => 1) b hv.fst.fst continuous_const continuous_const hv
    · intro hv
      have hc := T.joint y (fun _ => 1) (fun _ => 0) c hv.fst.fst continuous_const continuous_const hv
      refine hc.congr fun z => congrArg (inc (cyl W) r j (y z,0)) ?_
      change T.move (y z) 1 0 (T.move (y z) 0 1 (b z)) = b z
      rw [← T.reverse,Homeomorph.symm_apply_apply]
  refine ⟨h,fun y a => (hh y a).mp,?_⟩
  intro Z _ y a
  let U : ULift.{u} Z ≃ₜ Z := Homeomorph.ulift
  have p := hh (y ∘ U) (fun z => a (U z))
  exact ⟨fun v => ((p.mp (v.comp U.continuous)).comp U.symm.continuous),
    fun v => ((p.mpr (v.comp U.continuous)).comp U.symm.continuous)⟩
end Changes

section FrameFibration
open private assemble from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGridTransport
open JointTopology.Homotopy HCG HCGMaps unitInterval
variable (j : ℕ)

structure Total where
  base : X
  frame : D V m j base

def forgetFrame (t : Total V m j) := inc V m j t.base t.frame

instance : TopologicalSpace (Total V m j) :=
  TopologicalSpace.induced (forgetFrame V m j) inferInstance

lemma forgetFrame_cont : Continuous (forgetFrame V m j) := continuous_induced_dom

def projection : C(K (Total V m j),X) :=
  ⟨fun t => (forgetK t).base, ((forgetFrame_cont V m j).comp forgetContinuous).fst⟩

def pointIn (x : X) (a : D V m j x) : HTransport.Spec.Fiber (projection V m j) x :=
  forgetK.symm ⟨forgetK.symm ⟨x,a⟩,rfl⟩

private lemma pointIn_bij (x : X) : Function.Bijective (pointIn V m j x) := by
  constructor
  · intro a b h
    have e : (Total.mk x a : Total V m j) = Total.mk x b :=
      congrArg (fun t => forgetK (HTransport.Spec.val (p := projection V m j) (x := x) t)) h
    cases e
    rfl
  · intro z
    rcases z with ⟨⟨y,a⟩,hy⟩
    change y = x at hy
    subst y
    exact ⟨a,rfl⟩

def atFiber (x : X) : D V m j x ≃ₜ HTransport.Spec.Fiber (projection V m j) x where
  toEquiv := Equiv.ofBijective _ (pointIn_bij V m j x)
  continuous_toFun := by
    let c := Ortho.frameChart V m (j+1) x
    let : FirstCountableTopology (D V m j x) :=
      (c.e x (Ortho.atPoint V m x).mem).isInducing.firstCountableTopology
    apply (liftMap _).mpr
    apply Continuous.subtype_mk
    apply (liftMap _).mpr
    apply continuous_induced_rng.mpr
    exact frame_continuous V m (j+1) x
  continuous_invFun := by
    let d := Equiv.ofBijective _ (pointIn_bij V m j x)
    have h : Continuous (fun a => inc V m j x (d.symm a)) := by
      have c := (forgetFrame_cont V m j).comp
        (forgetContinuous.comp (continuous_subtype_val.comp (forgetContinuous
          (X := {t : K (Total V m j) // projection V m j t = x}))))
      exact c.congr fun a => congrArg
        (fun b => forgetFrame V m j (forgetK (HTransport.Spec.val
          (p := projection V m j) (x := x) b))) (d.apply_symm_apply a).symm
    apply continuous_induced_rng.mpr
    exact continuous_pi fun i => (FiberBundle.totalSpaceMk_isInducing V.F V.E x).continuous_iff.mpr
      ((continuous_apply i).comp h.snd)

private lemma family [ParacompactSpace X] [T2Space X]
    {Z : Type u} [TopologicalSpace Z] (H : C(Z × I,X)) :
    Nonempty (Grid.Transport H (inc V m j) (emptyOp _)) := by
  let c := Ortho.frameChart V m (j+1)
  apply Covering.glue (Cvr := fun S => ∃ x, S ⊆ (c x).U)
  · exact ⟨_,fun x => (c x).U,paracompactNumerable _ (fun x => (Ortho.atPoint V m x).ho)
      (fun x => ⟨x,(Ortho.atPoint V m x).mem⟩),fun x _ h => ⟨x,h⟩⟩
  · intro Y _ K grid
    refine assemble.{u,0,0} K grid ?_
    rintro S ⟨x,h⟩
    exact ⟨_,inferInstance,c x,h⟩

theorem fibration [ParacompactSpace X] [T2Space X] [CompactlyGeneratedSpace X] :
    C1_5.Spec.IsHurewiczFibration.{u,u,u} (projection V m j) := by
  intro Z _ _ H s hs
  let F : C(Z × I,X) := ⟨_,H.continuous.comp (HCGMaps.product Z I)⟩
  obtain ⟨T⟩ := family V m j F
  have start (z : Z) : ∃ a : D V m j (F (z,0)),
      (Total.mk (F (z,0)) a : Total V m j) = forgetK (s z) := by
    have e : (forgetK (s z)).base = F (z,0) := hs z
    rw [← e]
    exact ⟨_,rfl⟩
  choose a ha using start
  have hv : Continuous (fun z => inc V m j _ (a z)) :=
    ((forgetFrame_cont V m j).comp (forgetContinuous.comp s.continuous)).congr
      fun z => congrArg (forgetFrame V m j) (ha z).symm
  let t (p : Z × I) : Total V m j := ⟨F p,T.move p.1 0 p.2 (a p.1)⟩
  have ht : Continuous t := continuous_induced_rng.mpr
    (T.joint Prod.fst (fun _ => 0) Prod.snd (fun p => a p.1)
      continuous_fst continuous_const continuous_snd (hv.comp continuous_fst))
  refine ⟨⟨_,liftContinuous (ht.comp (forgetContinuous (X := Z × I)))⟩,?_,fun _ _ => rfl⟩
  intro z
  apply forgetK.injective
  change (Total.mk _ (T.move z 0 0 (a z)) : Total V m j) = _
  rw [T.same]
  exact ha z
end FrameFibration

section PrimaryLift
open JointTopology.Homotopy HObCo.Spec HCG HCGMaps
variable [CWStructure X]

private lemma connectivity (st : statement) (hr : V.rank = j+(n+3)) (x : X) :
    ConnectedThrough (HTransport.Spec.Fiber (projection V m j) x) (n+2) := by
  have h := transferConn (atFiber V m j x)
    (((fiber_conditional st V m j (n+1) hr).1 x).2)
  exact ⟨h.2.1 (by omega),h.2.2⟩

private def emptyPart (X : Type u) [TopologicalSpace X] [CWStructure X] : Subcomplex X :=
  ⟨fun _ => ∅, fun _ _ h => False.elim h⟩

private lemma empty_carrier : (emptyPart X).carrier = ∅ := by
  ext x
  simp [Subcomplex.carrier,emptyPart]

private def lowerSection (t : LiftOn (ContinuousMap.id X) (projection V m j)
    (stage (emptyPart X) (n+3))) : Section (inc V m j) (n+2) := by
  let a : skeletonLT X (n+3) → stage (emptyPart X) (n+3) := fun x => ⟨x.val,Or.inr x.property⟩
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  have b (x : skeletonLT X (n+3)) :
      ∃ v : D V m j x.val, (Total.mk x.val v : Total V m j) = forgetK (t.map (a x)) := by
    have h : (forgetK (t.map (a x))).base = x.val := t.over (a x)
    exact (show ∀ (z : Total V m j) (y : X), z.base = y →
      ∃ w, (Total.mk y w : Total V m j) = z from fun z _ he => by
        subst_vars; exact ⟨z.frame,rfl⟩) _ _ h
  choose v hv using b
  refine ⟨v,?_⟩
  exact ((forgetFrame_cont V m j).comp (forgetContinuous.comp
    (t.map.continuous.comp ha))).congr fun x => congrArg (forgetFrame V m j) (hv x).symm

open HCellularCover C3_10.Spec in
theorem connected_primary (st : statement)
    (hr : V.rank = j+(n+3))
    {Y : Type u} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y] (f : C(Y,X)) :
    let p := projection V m j
    Nonempty (System f p n) ∧ Nonempty (Points f p) ∧
    Nonempty (HObChange.Spec.Orientation (n+2)) ∧ Nonempty (Ori.{u} (n+3)) ∧
    ∀ (L : System f p n) (a : Points f p) (B : Subcomplex Y) (b : Y),
      (∃ _ : CWStructure (HCover.Spec.Total b), Nonempty (Lifted B b)) ∧
      ∀ [CWStructure (HCover.Spec.Total b)] (R : Lifted B b), ∃ W : C3_7.Model R (coeff L a),
        ∀ Q o, C3_10.Spec.Result W Q o := by
  let := C1_6.cwGenerated X
  let := CWParacompact.base X
  exact C3_10.primary f (projection V m j) (fibration V m j) n (connectivity V m st hr)

private lemma hasMetric [ParacompactSpace X] : Nonempty V.Metric := by
  let U (x : X) := (trivializationAt V.F V.E x).baseSet
  apply exists_bundleMetric
  refine ⟨X,U,paracompactNumerable U (fun x => (trivializationAt V.F V.E x).open_baseSet)
    (fun x => ⟨x,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩),?_⟩
  exact fun x => ⟨trivializationAt V.F V.E x,inferInstance,rfl⟩
end PrimaryLift

section Skeletal
open JointTopology.Homotopy HCG HObCo.Spec
variable [CWStructure X]

private lemma emptyLift (j : ℕ) :
    Nonempty (LiftOn (ContinuousMap.id X) (projection V m j) (emptyPart X).carrier) := by
  rw [empty_carrier]
  exact ⟨⟨⟨fun x => False.elim x.property,continuous_of_discreteTopology⟩,
    fun x => False.elim x.property⟩⟩
end Skeletal
section Moving
open JointTopology.Homotopy HObCo.Spec HTransport.Spec HCG HCGMaps unitInterval
variable [ParacompactSpace X] [T2Space X]
abbrev TransportSystem (j n : ℕ) := System (ContinuousMap.id X) (projection V m j) n

private def inFiber {x : X} {a : D V m j x} (q : CubeMap (n+2) a) :=
  cubeMap (⟨asHomeoMap (atFiber V m j x),rfl⟩ :
    PointedMap _ _ a (atFiber V m j x a)) q

private lemma moving (L : TransportSystem V m j n) (p : C(I,X))
    (a : ∀ t, D V m j (p t)) (b : ∀ t, CubeMap (n+2) (a t))
    (hb : Continuous (fun z : I × UnitCube (n+2) => inc V m j _ (b z.1 z.2))) :
    L.T ⟦(⟨p,rfl,rfl⟩ : Path (p 0) (p 1))⟧ (atFiber V m j _ (a 0)) (atFiber V m j _ (a 1))
      (Additive.ofMul (cubeClass (inFiber V m (b 0)))) =
      Additive.ofMul (cubeClass (inFiber V m (b 1))) := by
  let B := ULift.{u} Unit
  let o : B := ⟨()⟩
  obtain ⟨T⟩ := family V m j (⟨fun z => p z.2,p.continuous.comp continuous_snd⟩ : C(B × I,X))
  let E := atFiber V m j
  let k := ((E (p 0)).symm.trans (T.move o 0 1)).trans (E (p 1))
  let γ : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
  have hk : Along (projection V m j) (γ.map (ContinuousMap.id X).continuous) (asHomeoMap k) := by
    let A := HTransport.Spec.Fiber (projection V m j) (p 0)
    let := generatedProduct A I
    let w := fun z : A × I => (E (p 0)).symm z.1
    let f : A × I → Total V m j := fun z => ⟨p z.2,T.move o 0 z.2 (w z)⟩
    have hf : Continuous f := continuous_induced_rng.mpr
      (T.joint (fun _ => o) (fun _ => 0) Prod.snd w continuous_const continuous_const continuous_snd
        ((frame_continuous V m _ _).comp ((E _).symm.continuous.comp continuous_fst)))
    have hf2 : Continuous (forgetK.symm ∘ f) := liftContinuous hf
    refine ⟨⟨_,hf2⟩,?_,fun _ _ => rfl,fun _ => rfl⟩
    intro z
    obtain ⟨d,rfl⟩ := (E (p 0)).surjective z
    apply forgetK.injective
    change (Total.mk _ (T.move o 0 0 ((E (p 0)).symm (E (p 0) d))) : Total V m j) = Total.mk _ d
    rw [Homeomorph.symm_apply_apply,T.same]
    rfl
  let R (t : I) (w : D V m j (p t)) := E (p 1) (T.move o t 1 w)
  have final (w : D V m j (p 1)) : R 1 w = E (p 1) w :=
    congrArg (E (p 1)) (T.same o 1 w)
  have initial (w : D V m j (p 0)) : R 0 w = k (E (p 0) w) := by
    simp [R,k]
  let G := fun z : I × UnitCube (n+2) => R z.1 (b z.1 z.2)
  have hG : Continuous G := by
    let U := ULift.{u} (I × UnitCube (n+2))
    let d : U ≃ₜ I × UnitCube (n+2) := Homeomorph.ulift
    have ht := T.joint (fun _ : U => o) (fun z => (d z).1) (fun _ => 1)
      (fun z => b (d z).1 (d z).2) continuous_const d.continuous.fst continuous_const
      (hb.comp d.continuous)
    have h : Continuous (fun z : U => T.move o (d z).1 1 (b (d z).1 (d z).2)) := by
      apply continuous_induced_rng.mpr
      exact continuous_pi fun i => (FiberBundle.totalSpaceMk_isInducing V.F V.E (p 1)).continuous_iff.mpr
        ((continuous_apply i).comp ht.snd)
    exact ((E (p 1)).continuous.comp h).comp d.symm.continuous
  have ha : Continuous (fun t => R t (a t)) := by
    refine (hG.comp (continuous_id.prodMk (continuous_const (y := (0 : UnitCube (n+2)))))).congr ?_
    intro t
    exact congrArg (R t) (GenLoop.boundary (b t) 0 ⟨0,Or.inl rfl⟩)
  let path : Path (k (E _ (a 0))) (E _ (a 1)) := ⟨⟨_,ha⟩,initial _,final _⟩
  apply L.computes γ (asHomeoMap k) hk _ _ path
  exact ⟨{ toFun := G
           continuous_toFun := hG
           map_zero_left := fun z => initial (b 0 z)
           map_one_left := fun z => final (b 1 z)
           boundary := fun t z hz => congrArg (R t) (GenLoop.boundary (b t) z hz) }⟩
end Moving

section System
open JointTopology.Homotopy HObCo.Spec
variable {V m} (L : TransportSystem V m j n) (a : ∀ x, D V m j x)
local notation "E" => atFiber V m j

def bridge (x : X) (d : D V m j x) :
    M n d ≃+ M n (E x (a x)) :=
  (move (n+1) (E x) d).toAdditive.trans
    (L.T (.refl x) (E x d) (E x (a x)))

private def smallMap {x y : X} (p : PathClass x y) : M n (a x) ≃+ M n (a y) :=
  (bridge L a x (a x)).trans ((L.T p (E x (a x)) (E y (a y))).trans
    (bridge L a y (a y)).symm)

def localSystem : LocalSystems.integral.{0,u} X where
  obj x := ModuleCat.of ℤ (M n (a x.as))
  map p := ModuleCat.ofHom (smallMap L a p).toAddMonoidHom.toIntLinearMap
  map_id x := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change smallMap L a (.refl x.as) z = z
    simp [smallMap,L.unit]
  map_comp {x y z} p q := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change smallMap L a (Path.Homotopic.Quotient.trans p q) t =
      smallMap L a q (smallMap L a p t)
    simp [smallMap,L.comp p q (E x.as (a x.as)) (E y.as (a y.as)) (E z.as (a z.as))]

private def orient (x : X) (d : D V m j x) :
    HigherPi (n+2) _ d ≃* Multiplicative (Coeff (localSystem L a) x) :=
  ((bridge L a x d).trans (bridge L a x (a x)).symm).toMultiplicativeRight

private lemma square {x y : X} (p : PathClass x y) (b : D V m j x) (c : D V m j y)
    (v : M n (E x b)) :
    L.T p (E x (a x)) (E y (a y)) (L.T (.refl x) (E x b) (E x (a x)) v) =
      L.T (.refl y) (E y c) (E y (a y)) (L.T p (E x b) (E y c) v) := by
  have left := DFunLike.congr_fun (L.comp (.refl x) p (E x b) (E x (a x)) (E y (a y))) v
  have right := DFunLike.congr_fun (L.comp p (.refl y) (E x b) (E y c) (E y (a y))) v
  rw [Path.Homotopic.Quotient.refl_trans] at left
  rw [Path.Homotopic.Quotient.trans_refl] at right
  exact left.symm.trans right

def higher [ParacompactSpace X] [T2Space X] : Higher V m j n where
  L := localSystem L a
  e := orient L a
  move p b q hq := by
    let γ := (⟦(⟨p,rfl,rfl⟩ : Path (p 0) (p 1))⟧ : PathClass (p 0) (p 1))
    change smallMap L a γ ((bridge L a _ (a _)).symm
      (bridge L a _ (b 0) (Additive.ofMul (cubeClass (q 0))))) =
        (bridge L a _ (a _)).symm (bridge L a _ (b 1) (Additive.ofMul (cubeClass (q 1))))
    simp only [smallMap,AddEquiv.trans_apply,AddEquiv.apply_symm_apply]
    apply congrArg (bridge L a (p 1) (a (p 1))).symm
    have H := square L a γ (b 0) (b 1) (Additive.ofMul (cubeClass (inFiber V m (q 0))))
    have M := moving V m L p b q hq
    exact H.trans (congrArg (L.T (.refl (p 1)) (E _ (b 1)) (E _ (a _))) M)
end System

theorem degreeTwo_conditional (st : statement) : degreeTwoType.{u} :=
  two st (fiber_conditional st) Compare.maps Loop.frames Naturality.frames

section Consequences
open JointTopology.Homotopy
variable [CWStructure X]

theorem naturalityTwo (st : statement) (hr : V.rank = j+2)
    {b : Z (F X) 2} (hb : Primary V m j 0 b)
    {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (f : C(Y,X))
    (W : VBundle ℝ Y) (he : W.rank = V.rank) (iso : Nonempty (W.Iso (V.pullback f)))
    (g : W.Metric) {a : Z (F Y) 2} (ha : Primary W g j 0 a) :
    Same (F Y) a.val (fun t => b.val (Top03Specs.LocalSingular.postcompose (TopCat.ofHom f) t)) := by
  let := CWParacompact.base Y
  obtain ⟨H⟩ := change_frames V m W g f iso.some j
  exact natural_two V m W g f st Compare.maps
    (Components.all_cases DiskGenerator.geometry (F Y)).2
    (degreeTwo_conditional st) (he.trans hr) he.symm H ha hb

theorem lowerFrames (st : statement) (hr : V.rank = j+(n+3)) :
    Nonempty (Section (inc V m j) (n+2)) := by
  let := CWParacompact.base X
  let := C1_6.cwGenerated X
  obtain ⟨t,_⟩ := HObCo.through (fibration V m j) (connectivity V m st hr)
    (emptyLift V m j).some (n+3) le_rfl
  exact ⟨lowerSection V m t⟩

theorem coefficientSystem (st : statement) (hr : V.rank = j+(n+3)) :
    Nonempty (HObCo.Spec.System (ContinuousMap.id X) (projection V m j) n) := by
  let := CWParacompact.base X
  let := C1_6.cwGenerated X
  exact HObCo.system _ (fibration V m j) (connectivity V m st hr)

theorem higherCoefficients (st : statement) (hr : V.rank = j+(n+3)) :
    ∃ (M : Higher V m j n) (l : M.L ⟶ F X), Normal V m j (n+1) M.L M.e l := by
  let := CWParacompact.base X
  obtain ⟨L⟩ := coefficientSystem V m st hr
  let data := fiber_conditional st V m j (n+1) hr
  let a (x : X) := (data.1 x).2.1.some
  let M := higher L a
  exact ⟨M,(data.2 M.L M.e).exists⟩

end Consequences

section HigherValues
open P202Specs.SingularChains Top03Specs.LocalSingular
open Homotopy.HObChange.Spec (Orientation)
variable {L : LocalSystems.integral.{0,u} X}

lemma read_image {i : ℕ} {z : Z L (i+1)} {b : Z (F X) (i+1)}
    (l : L ⟶ F X) (h : ImageOf l z b) (d : C(Disk (i+1),X))
    (q : C(UnitCube i,Sphere (i+1))) :
    read b.val d q = l.app ⟨d (center _)⟩ (read z.val d q) := by
  unfold read Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [map_zsmul,h]
  exact congrArg (_ • ·) (lifted_map l _ _)

variable [CWStructure X]
def Vanishes {i : ℕ} (w : Co L i) : Prop :=
  ∀ a : Simplex (TopCat.of X) i, (∀ t, simplexEquiv (TopCat.of X) i a t ∈ skeletonLT X i) → w a = 0

def onSphere {B : Type} [TopologicalSpace B] {i : ℕ} (q : Orientation i)
    (b : C(Sphere (i+1),B)) : HigherPi i B (b q.pole) :=
  cubeClass (cubeMap (⟨b,rfl⟩ : PointedMap _ _ q.pole (b q.pole))
    (⟨q.q,fun t h => (q.boundary t).mpr h⟩ : CubeMap i q.pole))

lemma reduced_representative (maps : Compare.mapsType.{0,0,u})
    (M : Higher V m j n) (l : M.L ⟶ F X) {z : Z M.L (n+3)} {b : Z (F X) (n+3)}
    (hz : Realizes M z) (hb : ImageOf l z b) (s : Section (inc V m j) (n+2)) :
    ∃ w : Z (F X) (n+3), Same (F X) w.val b.val ∧ Vanishes w.val ∧
      ∀ c : Cell X (n+3), ∀ T : Chart (inc V m j) (characteristic X (n+3) c),
      ∀ Q : Orientation (n+2),
      read w.val (characteristic X (n+3) c) Q.q =
        l.app ⟨_⟩ (M.e _ _ (onSphere Q (rim s c T))).toAdd := by
  obtain ⟨v,hv,h0,hc⟩ := hz.2.2 s
  obtain ⟨w,hw⟩ := image maps l v
  refine ⟨w,image_same maps l hw hb hv,?_,?_⟩
  · intro a ha
    rw [hw,h0 a ha,map_zero]
  · intro c T Q
    rw [read_image l hw,hc c T Q]
    rfl

variable {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (W : VBundle ℝ Y) (g : W.Metric)
omit [CWStructure X] in
lemma compare_higher (st : statement) (ft : fiberType.{u})
    (hr : W.rank = j+(n+3)) (he : V.rank = W.rank)
    (M : Higher W g j n) (l : M.L ⟶ F Y) (hl : Normal W g j (n+1) M.L M.e l)
    (P : Higher V m j n) (k : P.L ⟶ F X) (hk : Normal V m j (n+1) P.L P.e k)
    (y : Y) (x : X) (h : D W g j y ≃ₜ D V m j x) (Q : Orientation (n+2))
    (p : C(Sphere (n+3),D W g j y)) :
    l.app ⟨y⟩ (M.e y _ (onSphere Q p)).toAdd =
      k.app ⟨x⟩ (P.e x _ (onSphere Q ((asHomeoMap h).comp p))).toAdd := by
  let J := ((ft W g j (n+1) hr).1 y).1.some
  have hk' : ∀ H : Frames W.rank j ≃ₜ D V m j x, ∀ a (t : GroupAt (n+1) a),
      Generator (n+1) a t → k.app ⟨x⟩ (P.e x (H a) (move (n+1) H a t)).toAdd = (1 : ZMod 2) := by
    rw [← he]
    exact hk x
  suffices ∀ b (t : HigherPi (n+2) _ b),
      l.app ⟨y⟩ (M.e y b t).toAdd =
      k.app ⟨x⟩ (P.e x (h b) (move (n+1) h b t)).toAdd from this _ (onSphere Q p)
  intro b t
  obtain ⟨a,rfl⟩ := J.surjective b
  obtain ⟨⟨d⟩,sur,_⟩ := (st _ j (n+1) hr).2.2.1 a
  obtain ⟨v,rfl⟩ := (move (n+1) J a).surjective t
  have ht : move (n+1) h (J a) (move (n+1) J a v) = move (n+1) (J.trans h) a v := by
    obtain ⟨q,rfl⟩ := P202.Topology.cubeClass_surjective v
    rfl
  rw [ht]
  exact same_generator d sur ((move (n+1) J a).trans (M.e y _))
    ((move (n+1) (J.trans h) a).trans (P.e x _))
    (l.app ⟨y⟩).hom.toAddMonoidHom (k.app ⟨x⟩).hom.toAddMonoidHom
    (hl y J a _ ⟨d,rfl⟩) (hk' (J.trans h) a _ ⟨d,rfl⟩) v
end HigherValues

section Test
open Top03Specs.LocalSingular
open Homotopy.HObChange.Spec (Orientation)
open Naturality
variable [CWStructure X]

/-- Detection only needs the zero class test at one fixed orientation. -/
def Detect (X : Type u) [TopologicalSpace X] [CWStructure X] (n : ℕ) : Prop :=
  ∀ Q : Orientation (n+2), ∀ w : Z (F X) (n+3), Vanishes w.val →
    (∀ c : Cell X (n+3), read w.val (characteristic X (n+3) c) Q.q = 0) →
    Same (F X) w.val 0

lemma same_of_read (test : Detect X n) (Q : Orientation (n+2))
    {a b : Co (F X) (n+3)} {v w : Z (F X) (n+3)}
    (ha : Same (F X) v.val a) (hb : Same (F X) w.val b)
    (hv : Vanishes v.val) (hw : Vanishes w.val)
    (h : ∀ c : Cell X (n+3), read v.val (characteristic X (n+3) c) Q.q =
      read w.val (characteristic X (n+3) c) Q.q) : Same (F X) a b := by
  have van : Vanishes (v-w).val := by
    intro t ht
    change v.val t - w.val t = 0
    rw [hv t ht,hw t ht,sub_zero]
  have zero (c : Cell X (n+3)) :
      read (v-w).val (characteristic X (n+3) c) Q.q = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.mpr (h c))
    unfold read Finsupp.sum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [AddSubgroup.coe_sub,Pi.sub_apply,lifted,map_sub,smul_sub]
  obtain ⟨p,hp⟩ := test Q (v-w) van zero
  obtain ⟨q,hq⟩ := ha
  obtain ⟨r,hr⟩ := hb
  refine ⟨p-q+r,?_⟩
  rw [map_add,map_sub,hp,hq,hr,sub_zero]
  change v.val - w.val - (v.val - a) + (w.val - b) = a - b
  abel

variable {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (f : C(Y,X))
def pulledRim {i : ℕ} (s : Section (pullInc (inc V m j) f) i) (c : Cell Y (i+1))
    (T : Chart (pullInc (inc V m j) f) (characteristic Y (i+1) c)) :
    C(Sphere (i+1), D V m j (f (characteristic Y (i+1) c (center _)))) :=
  ⟨fun z => T.e (boundaryInclusion _ z) (s.val (attachingMap _ c z)),
    T.forward ⟨boundaryInclusion _,continuous_subtype_val.subtype_mk _⟩
      (fun z => s.val (attachingMap _ c z)) (s.cont.comp (attachingMap _ c).continuous)⟩

variable (W : VBundle ℝ Y) (g : W.Metric)
omit [CWStructure X] in
lemma push_rim (H : FrameChange V m W g f j) {i : ℕ} (s : Section (inc W g j) i)
    (c : Cell Y (i+1)) (T : Chart (inc W g j) (characteristic Y (i+1) c)) :
    pulledRim V m f (H.push s) c (H.chart T) =
      (asHomeoMap (H.h _)).comp (rim s c T) := by
  ext z : 1
  simp [pulledRim,rim,FrameChange.chart,FrameChange.push,asHomeoMap]
  exact (H.h _).symm_apply_apply _

/-- Singular representative on the domain, computed using the pulled-back family. -/
def PullValues (P : Higher V m j n) (z : Z P.L (n+3)) : Prop :=
  ∀ s : Section (pullInc (inc V m j) f) (n+2),
  ∃ w : Z (restrictSystem f P.L) (n+3),
    Same (restrictSystem f P.L) w.val (fun t => z.val (postcompose (TopCat.ofHom f) t)) ∧
    Vanishes w.val ∧
    ∀ c : Cell Y (n+3), ∀ T : Chart (pullInc (inc V m j) f) (characteristic Y (n+3) c),
    ∀ Q : Orientation (n+2), read w.val (characteristic Y (n+3) c) Q.q =
      (P.e _ _ (onSphere Q (pulledRim V m f s c T))).toAdd

omit [CWStructure X] in
lemma natural_of_values (st : statement) (ft : fiberType.{u}) (maps : Compare.mapsType.{0,0,u})
    (test : Detect Y n) (hr : W.rank = j+(n+3)) (he : V.rank = W.rank)
    (charts : ∀ i (d : C(Disk i,Y)), Nonempty (Chart (inc W g j) d))
    (H : FrameChange V m W g f j)
    {a : Z (F Y) (n+3)} {b : Z (F X) (n+3)} (ha : Primary W g j (n+1) a)
    (P : Higher V m j n) (k : P.L ⟶ F X) (hk : Normal V m j (n+1) P.L P.e k)
    {z : Z P.L (n+3)} (hb : ImageOf k z b) (pull : PullValues V m f P z) :
    Same (F Y) a.val (fun t => b.val (postcompose (TopCat.ofHom f) t)) := by
  obtain ⟨M,u,l,hu,hl,hi⟩ := ha
  obtain ⟨s⟩ := hu.1
  obtain ⟨Q⟩ := hu.2.1
  obtain ⟨v,hv,hv0,ev⟩ := reduced_representative W g maps M l hu hi s
  obtain ⟨w,hw,hw0,ew⟩ := pull (H.push s)
  obtain ⟨t,ht⟩ := image maps (restrictMap f k) w
  obtain ⟨z',hz'⟩ := pull_cycle f maps z
  obtain ⟨b',hb'⟩ := pull_cycle f maps b
  have im : ImageOf (restrictMap f k) z' b' := by
    intro r
    rw [hb',hb,hz']
    rfl
  rw [← funext hz'] at hw
  rw [← funext hb']
  refine same_of_read test Q hv (image_same maps _ ht im hw) hv0 ?_ ?_
  · intro r h
    rw [ht,hw0 r h,map_zero]
  · intro c
    let T := (charts _ (characteristic Y (n+3) c)).some
    rw [ev c T Q,read_image _ ht,ew c (H.chart T) Q,push_rim]
    exact compare_higher V m W g st ft hr he M l hl P k hk _ _ (H.h _) Q _
end Test

namespace Relative
open JointTopology.Homotopy HCellularCover P202.Homology.CellLocalization
open HomologicalComplex
universe v
variable [CWStructure X] {x : X} [CWStructure (HCover.Spec.Total x)]
  {B : Lifted (skeletalSubcomplex X (n+1)) x}
  {L : LocalSystems.integral.{v,u} X} (W : C3_7.Model B L)

private lemma retract {K : CochainComplex (ModuleCat.{v} ℤ) ℕ}
    {g : K ⟶ K} (h : _root_.Homotopy g (𝟙 K)) (z : K.X (n+1))
    (hz : K.d (n+1) (n+2) z = 0) :
    g.f (n+1) z = K.d n (n+1) (h.hom (n+1) n z) + z := by
  rw [h.comm,dNext_eq _ (show (ComplexShape.up ℕ).Rel (n+1) (n+2) from rfl),
    prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)]
  simp [hz]

lemma lift_cycle (z : W.dual.X (n+1)) (hz : W.dual.d (n+1) (n+2) z = 0) :
    ∃ w : W.co.X (n+1), W.co.d (n+1) (n+2) w = 0 ∧ W.hom.hom.f (n+1) w = z := by
  refine ⟨W.hom.inv.f _ z,?_,?_⟩
  · rw [← ModuleCat.comp_apply,W.hom.inv.comm,ModuleCat.comp_apply,hz,map_zero]
  · have trivial (v : W.dual.X n) : v = 0 := by
      have cmp := HCellularCover.comparison B
      obtain ⟨b,_⟩ := cmp.2.2.2 (fun i => (cmp.2.2.1 i).some)
      apply (W.h n).injective
      apply Subtype.ext
      apply (b n).ext
      intro i
      exact (((B.label n).symm i).1.property (show n < n+1 from Nat.lt_succ_self n)).elim
    have h := retract W.hom.homotopyInvHomId z hz
    rw [trivial (W.hom.homotopyInvHomId.hom (n+1) n z),map_zero,zero_add] at h
    exact h

lemma kernel (z : W.co.X (n+1)) (hz : W.co.d (n+1) (n+2) z = 0)
    (zero : W.hom.hom.f (n+1) z = 0) :
    ∃ a, W.co.d n (n+1) a = z := by
  have h := retract W.hom.homotopyHomInvId z hz
  let t := W.hom.homotopyHomInvId.hom (n+1) n z
  change W.hom.inv.f _ (W.hom.hom.f _ z) = W.co.d n (n+1) t + z at h
  rw [zero,map_zero] at h
  exact ⟨-t,by rw [map_neg,neg_eq_iff_add_eq_zero]; exact h.symm⟩

variable {D' : Lifted (skeletalSubcomplex X (n+3)) x} (U : C3_7.Model D' (F X))

lemma detect_of_coordinates
    (coordinates : ∀ Q : HObChange.Spec.Orientation (n+2), ∀ v : U.co.X (n+3),
      U.co.d (n+3) (n+4) v = 0 →
      (∀ c : Cell X (n+3), read (U.z _ v).val (characteristic X (n+3) c) Q.q = 0) →
      U.hom.hom.f (n+3) v = 0) : Detect X n := by
  intro Q w hw hc
  let t : LocalSystems.RelativeCochain (CellChains.total (skeletalSubcomplex X (n+3))) (F X)
      (n+3) := ⟨w.val,fun a ha => hw a fun y => by
        have h := ha y
        change P202Specs.SingularChains.simplexEquiv (TopCat.of X) _ a y ∈
          (skeletalSubcomplex X (n+3)).carrier at h
        rwa [skeletalSubcomplex_carrier] at h⟩
  let v := (U.z _).symm t
  have e : U.z _ v = t := (U.z _).apply_symm_apply t
  have hv : U.co.d (n+3) (n+4) v = 0 := by
    apply (U.z _).injective
    rw [U.dz,e,map_zero]
    exact Subtype.ext w.property
  obtain ⟨a,ha⟩ := kernel U v hv (coordinates Q v hv (by rw [e]; exact hc))
  refine ⟨(U.z _ a).val,?_⟩
  rw [sub_zero]
  have h := U.dz (n+2) a
  rw [ha,e] at h
  exact congrArg Subtype.val h.symm
end Relative

section RelativeObstruction
open JointTopology.Homotopy HCellularCover P202.Homology.CellLocalization
open HObCo.Spec C3_10.Spec
variable [CWStructure X] {Y E : Type u} [TopologicalSpace Y] [TopologicalSpace E]
    {f : C(X,Y)} {p : C(E,Y)} {L : System f p n} {a : Points f p}
    {x : X} [CWStructure (HCover.Spec.Total x)]
    {B : Lifted (skeletalSubcomplex X (n+3)) x}
    (W : C3_7.Model B (coeff L a))

/-- The relative singular cocycle associated to a given lift. Its cellular
coordinates agree exactly before passage to cohomology. -/
lemma relative_obstruction (Q : HObChange.Spec.Orientation (n+2)) (e : Ori.{u} (n+3))
    (h : Result W Q e)
    (s : LiftOn f p (stage (skeletalSubcomplex X (n+3)) (n+3))) :
    ∃ w : W.co.X (n+3), W.co.d (n+3) (n+4) w = 0 ∧
      C3_10.Spec.Realizes W Q e s (W.hom.hom.f _ w) ∧
      (∀ t : P202Specs.SingularChains.Simplex (TopCat.of X) (n+3),
        (∀ y, P202Specs.SingularChains.simplexEquiv (TopCat.of X) _ t y ∈ skeletonLT X (n+3)) →
        (W.z _ w).val t = 0) ∧
      ∀ u : W.co.X (n+3), W.co.d (n+3) (n+4) u = 0 →
        W.hom.hom.f _ u = W.hom.hom.f _ w →
        ∃ b, W.co.d (n+2) (n+3) b = u - w := by
  obtain ⟨z,hz⟩ := h.2.1 s
  obtain ⟨w,hw,eq⟩ := Relative.lift_cycle W z (h.2.2.1 s z hz).1
  refine ⟨w,hw,eq.symm ▸ hz,?_,?_⟩
  · intro t ht
    apply (W.z _ w).property t
    intro y
    change P202Specs.SingularChains.simplexEquiv (TopCat.of X) _ t y ∈
      (skeletalSubcomplex X (n+3)).carrier
    rw [skeletalSubcomplex_carrier]
    exact ht y
  · intro u hu he
    exact Relative.kernel W (u-w) (by rw [map_sub,hu,hw,sub_zero])
      (by rw [map_sub,he,sub_self])
end RelativeObstruction

namespace Relative
open JointTopology.Homotopy HCellularCover P202.Homology.CellLocalization
open JointTopology.CellComparison JointTopology.CellQuotients
variable [CWStructure X]

/-- Only the reference lifts need to be compared to the cone chain. -/
def ReferenceValues (n : ℕ) (x : X) [CWStructure (HCover.Spec.Total x)]
    {B : Lifted (skeletalSubcomplex X (n+3)) x} (U : C3_7.Model B (F X)) : Prop :=
  ∀ Q : HObChange.Spec.Orientation (n+2), ∃ e : Orientation.{u} (n+3),
    ∀ v : U.co.X (n+3), U.co.d (n+3) (n+4) v = 0 →
    ∀ i : Index (skeletalSubcomplex X (n+3)) (n+3),
    (U.h _ (U.hom.hom.f _ v)).val
      ((Incidence.H (n+3)).map (diskMap B.sub _ (B.label _ (i,1))) (e 1)) =
    read (U.z _ v).val (characteristic X (n+3) i.val) Q.q

lemma detect_reference {x : X} [CWStructure (HCover.Spec.Total x)]
    {B : Lifted (skeletalSubcomplex X (n+3)) x} (U : C3_7.Model B (F X))
    (ref : ReferenceValues n x U) : Detect X n := by
  apply detect_of_coordinates U
  intro Q v hv hv0
  obtain ⟨e,he⟩ := ref Q
  have cmp := HCellularCover.comparison B
  let o := Function.update (fun r => (cmp.2.2.1 r).some) (n+3) e
  obtain ⟨b,hb,act,_⟩ := cmp.2.2.2 o
  apply (U.h _).injective
  rw [map_zero]
  apply Subtype.ext
  apply (b (n+3)).ext
  intro j
  obtain ⟨⟨i,g⟩,rfl⟩ := (B.label _).surjective j
  have ht := act _ i g 1
  rw [mul_one] at ht
  rw [← ht,(U.h _ _).property g,hb]
  simp only [o,Function.update_self]
  rw [he v hv i,hv0,map_zero]
  rfl
end Relative

section Parts
open Components JointTopology.Homotopy HCellularCover P202.Homology.CellLocalization
attribute [local instance] Components.cw Components.conn
variable [CWStructure X]

lemma detect_parts (h : ∀ i : Components.Part X, Detect (part i) n) : Detect X n := by
  intro Q w hw hc
  have localZero (i : Components.Part X) : ∃ t, δ (Components.coeff (F X) i) (n+2) t = res w.val i := by
    have hz : δ (Components.coeff (F X) i) (n+3) (res w.val i) = 0 := by
      rw [← res_d,show δ (F X) _ w.val = 0 from w.property]
      rfl
    let v : Z (F (part i)) (n+3) := ⟨res w.val i,hz⟩
    have hv : Vanishes v.val := by
      intro a ha
      apply hw
      intro t
      have ht := ha t
      rw [Components.skeleton] at ht
      exact ht
    obtain ⟨t,ht⟩ := h i Q v hv (fun c => hc c.val)
    rw [sub_zero] at ht
    exact ⟨t,ht⟩
  choose t ht using localZero
  obtain ⟨u,hu⟩ := glue_co (L := F X) t
  refine ⟨u,?_⟩
  rw [sub_zero]
  apply res_ext
  intro i
  rw [res_d,hu,ht]

def ConeComparison (n : ℕ) : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [CWStructure Y] [ConnectedSpace Y]
    (x : Y) [CWStructure (HCover.Spec.Total x)]
    {B : Lifted (skeletalSubcomplex Y (n+3)) x} (U : C3_7.Model B (F Y)),
    Relative.ReferenceValues n x U

lemma detect_all (h : ConeComparison.{u} n) : Detect X n := by
  apply detect_parts
  intro i
  let x : part i := Classical.arbitrary _
  obtain ⟨⟨S,⟨B⟩⟩,model⟩ := C3_7.prove_comparison
    (skeletalSubcomplex (part i) (n+3)) x (F (part i))
  obtain ⟨U,_⟩ := model B
  exact Relative.detect_reference U (h x U)
end Parts

/-- Separate the geometric comparison with disk generators and the
construction and pullback of the twisted cocycle from mod-two reduction. -/
theorem natural_of_comparison (st : statement)
    (cmp : ∀ n, ConeComparison.{u} n)
    (existence : ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
      (V : VBundle ℝ X) (m : V.Metric) (j n : ℕ), V.rank = j+(n+3) →
      ∃ (M : Higher V m j n) (z : Z M.L (n+3)), Realizes M z)
    (pull : ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
      (V : VBundle ℝ X) (m : V.Metric) (j n : ℕ), V.rank = j+(n+3) →
      ∀ (M : Higher V m j n) (z : Z M.L (n+3)), Realizes M z →
      ∀ {Y : Type u} [TopologicalSpace Y] [CWStructure Y] (f : C(Y,X)),
        PullValues V m f M z) : naturalType.{u} := by
  intro X _ _ V j n hr
  let := CWParacompact.base X
  refine ⟨hasMetric V,?_⟩
  intro m
  cases n with
  | zero =>
    obtain ⟨hc,_,hb⟩ := degreeTwo_conditional st V m j hr
    refine ⟨hc,hb,?_⟩
    intro b h Y _ _ f W he iso g a ha
    exact naturalityTwo V m st hr h f W he iso g ha
  | succ r =>
    refine ⟨higher_charts V m st Loop.frames hr,?_,?_⟩
    · obtain ⟨M,z,hz⟩ := existence V m j r hr
      obtain ⟨b,hb,_⟩ := higher_image V m st Compare.maps hr M z hz
      exact ⟨b,hb⟩
    · intro b h Y _ _ f W he iso g a ha
      obtain ⟨P,z,k,hz,hk,hb⟩ := h
      let := CWParacompact.base Y
      obtain ⟨H⟩ := change_frames V m W g f iso.some j
      exact natural_of_values V m f W g st (fiber_conditional st) Compare.maps
        (detect_all (cmp r)) (he.trans hr) he.symm
        (higher_charts W g st Loop.frames (he.trans hr)) H ha P k hk hb
        (pull V m j r hr P z hz f)

theorem fiberBase : fiberType.{u} := fiber_conditional stiefel

theorem degreeTwoBase : degreeTwoType.{u} := degreeTwo_conditional stiefel

theorem coneComparisonForFrames (n : ℕ) : ConeComparison.{u} n := by
  intro X _ _ _ x _ B U Q
  obtain ⟨e,he⟩ := ConeGeometry.comparison.{u} n Q
  exact ⟨e,(he x (B := B)).2 U⟩

theorem natural_from_two
    (realization : Twisted.existenceType.{u}) (pullback : PullGeometry.pullType.{u}) :
    naturalType.{u} :=
  natural_of_comparison stiefel coneComparisonForFrames realization pullback

end JointTopology.Bundles.FrameNatural
end
