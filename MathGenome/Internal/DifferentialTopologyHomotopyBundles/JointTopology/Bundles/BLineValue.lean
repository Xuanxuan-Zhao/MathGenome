import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLineValue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BProjectiveSmooth

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open Top03Specs.LocalSingular (vertex postcompose)
open P202Specs.PrismHomotopy
namespace JointTopology.LineValue
open Bundles.Projective LinearSignSpec BundleOrientationSpec EulerSpec LocalSystems
  LineValueSpec ThomSpec ThomClassSpec
attribute [-instance] AddCommGroup.toIntModule
variable {K : Type} [RCLike K] {V : VBundle ℝ (Lines K 1)}
  (std : DiskSpec.E V.rank ≃L[ℝ] K) (D : Dual V)
  {p : Lines K 1} (A : DiskSpec.punctured V.rank ⟶ localPair (Lines K 1) p)
  (h0 : A.map (0 : DiskSpec.E V.rank) = p)
  (ha : ∀ z, (A.map z : Lines K 1).space =
    Submodule.span K {pad (n := 1) (affineVector (std z))})

lemma coordZero (i : Fin 2) (x : Lines K 1) : D.coord i x 0 = 0 := by
  apply (D.identify x).injective
  rw [map_zero]
  ext v
  rw [D.formula, zero_mul]
  rfl

include ha in
lemma affine (z : DiskSpec.E V.rank) :
    D.coord 1 (A.map z) 1 = D.coord 0 (A.map z) (std z) := by
  apply (D.identify _).injective
  ext v
  rw [D.formula, D.formula]
  obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp ((ha z) ▸ v.property :
    v.val ∈ Submodule.span K {pad (n := 1) (affineVector (std z))})
  rw [← h, Pi.smul_apply, Pi.smul_apply, pad_apply, pad_apply]
  change 1 * (a * std z) = std z * (a * 1)
  ring

include ha in
lemma nz (z : DiskSpec.E V.rank) (t : K) (ht : t ≠ 0) :
    D.coord 0 (A.map z) t ≠ 0 := by
  intro h
  let v : (A.map z : Lines K 1).space :=
    ⟨pad (n := 1) (affineVector (std z)), by rw [ha]; exact Submodule.subset_span rfl⟩
  have e := D.formula 0 (A.map z) t v
  rw [h,map_zero,LinearMap.zero_apply] at e
  exact ht ((mul_one t).symm.trans e.symm)

include ha h0 in
lemma onlyZero (x : Lines K 1) (h : D.coord 1 x 1 = 0) : x = p := by
  let y : NZ K 1 := ⟨affineVector 0,fun e => one_ne_zero (congrFun e 0)⟩
  have hp : line y = p := by
    apply line_ext
    have e := ha (0 : DiskSpec.E V.rank)
    rw [h0,std.map_zero] at e
    exact (line_span y).trans e.symm
  have hv : pad (rep x).val ∈ x.space := by
    have e := line_span (rep x)
    rw [line_rep] at e
    rw [e]
    exact Submodule.subset_span rfl
  have e := D.formula 1 x 1 ⟨_,hv⟩
  rw [h,map_zero,LinearMap.zero_apply,one_mul] at e
  have he : (rep x).val 1 = 0 := e.symm
  refine (line_rep x).symm.trans (Eq.trans ((line_minor _ y).mpr ?_) hp)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [y,affineVector,he]

include h0 ha in
def sec : localPair (Lines K 1) p ⟶ punctured V where
  map := TopCat.ofHom ⟨fun x => ⟨x,D.coord 1 x 1⟩, (D.cont 1).comp
    (continuous_id.prodMk (continuous_const (y := (1 : K))))⟩
  mapsTo := fun x hx h => hx (onlyZero std D A h0 ha x h)

def raise (V : VBundle ℝ (Lines K 1)) (p : Lines K 1) :
    localPair (V.E p) 0 ⟶ fiberPair V p where
  map := TopCat.ofHom ⟨ULift.up, continuous_uliftUp⟩
  mapsTo := fun _ h => h


def zeroMap (V : VBundle ℝ (Lines K 1)) : base (Lines K 1) ⟶ punctured V :=
  ⟨(sectionMap V).map, fun _ h => h.elim⟩

def slide : PairHomotopy (zeroMap V) (localize p ≫ sec std D A h0 ha) where
  homotopy := {
    toFun := fun z => ⟨z.2, D.coord 1 z.2 (RCLike.ofReal z.1.val)⟩
    continuous_toFun := (D.cont 1).comp (continuous_snd.prodMk
      (RCLike.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)))
    map_zero_left := by
      intro x
      change (⟨x,D.coord 1 x (RCLike.ofReal (0 : ℝ))⟩ : V.Total) = ⟨x,0⟩
      rw [RCLike.ofReal_zero,coordZero]
    map_one_left := by
      intro x
      change (⟨x,D.coord 1 x (RCLike.ofReal (1 : ℝ))⟩ : V.Total) = ⟨x,D.coord 1 x 1⟩
      rw [RCLike.ofReal_one] }
  preserves := fun _ x => x.property.elim

def scaleE (V : VBundle ℝ (Lines K 1)) (t : ℝ) (z : DiskSpec.E V.rank) := t • z
def contract (b : BOrientationSpec.Frame V p) (hb : ∀ z, b z = D.coord 0 p (std z)) :
    PairHomotopy (induced b ≫ raise V p ≫ fiberIn V p) (A ≫ sec std D A h0 ha) where
  homotopy := {
    toFun := fun z =>
      let x := A.map (scaleE V z.1.val z.2)
      ⟨x,D.coord 0 x (std z.2)⟩
    continuous_toFun := (D.cont 0).comp ((A.map.hom.continuous.comp
      (show Continuous (fun z : unitInterval × DiskSpec.E V.rank => scaleE V z.1.val z.2) from (continuous_subtype_val.comp continuous_fst).smul continuous_snd)).prodMk
      (std.continuous.comp continuous_snd))
    map_zero_left := by
      intro z
      change (⟨A.map (scaleE V 0 z), D.coord 0 _ (std z)⟩ : V.Total) = ⟨p,b z⟩
      rw [scaleE,zero_smul,h0,hb]
    map_one_left := by
      intro z
      change (⟨A.map (scaleE V 1 z), D.coord 0 _ (std z)⟩ : V.Total) =
        ⟨A.map z,D.coord 1 _ 1⟩
      rw [scaleE,one_smul,affine std D A ha] }
  preserves := fun t z => nz std D A ha _ _ (std.map_ne_zero_iff.mpr z.property)

include ha h0 in
lemma localized (b : BOrientationSpec.Frame V p) (hb : ∀ z, b z = D.coord 0 p (std z))
    (g : relativeHomology ℤ ℤ (DiskSpec.punctured V.rank) V.rank)
    (z : relativeHomology ℤ ℤ (base (Lines K 1)) V.rank)
    (hz : (relativeHomologyFunctor ℤ ℤ V.rank).map (localize p) z =
      (relativeHomologyFunctor ℤ ℤ V.rank).map A g) :
    (relativeHomologyFunctor ℤ ℤ V.rank).map (zeroMap V) z =
    (relativeHomologyFunctor ℤ ℤ V.rank).map (fiberIn V p)
      ((relativeHomologyFunctor ℤ ℤ V.rank).map (raise V p)
        ((relativeHomologyFunctor ℤ ℤ V.rank).map (induced b) g)) := by
  rw [(P202.PrismHomotopy.relativeHomology ℤ ℤ (slide std D A h0 ha) _).1,
    Functor.map_comp,ModuleCat.comp_apply,hz,← ModuleCat.comp_apply,← Functor.map_comp,
    ← (P202.PrismHomotopy.relativeHomology ℤ ℤ (contract std D A h0 ha b hb) _).1,
    Functor.map_comp,Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply]
  rfl

open scoped ChangeOfRings
lemma collapse_one (M : ModuleCat.{0} ℤ) (m : M) :
    collapse.hom.app M (scalarMap ℤ M m) = m := by
  suffices ∀ (f : ℤ →+* ℤ) (h : f = RingHom.id ℤ),
      (eqToIso (congrArg (fun f : ℤ →+* ℤ => ModuleCat.extendScalars.{0} f) h) ≪≫
        ModuleCat.extendScalarsId ℤ).hom.app M (TensorProduct.mk ℤ ((ModuleCat.restrictScalars f).obj (ModuleCat.of ℤ ℤ)) M (1 : ℤ) m) = m from
    this _ (Subsingleton.elim _ _)
  rintro _ rfl
  exact ModuleCat.extendScalarsId_hom_app_one_tmul M m

variable (O : BOrientationSpec.Orientation V) {M : ModuleCat.{0} ℤ}
    (φ : O.system ⟶ constant (TopCat.of (Lines K 1)) M)

def convertTotal : coeff V O ⟶ constant (punctured V).space M where
  app x := collapse.hom.app (O.system.obj ⟨x.as.1⟩) ≫ φ.app ⟨x.as.1⟩
  naturality := by
    intro x y f
    let q := (FundamentalGroupoid.map (projection V).hom).map f
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.app _)
      (collapse.hom.naturality (O.system.map q))).trans
      ((Category.assoc _ _ _).trans ((congrArg (collapse.hom.app _ ≫ ·)
        (φ.naturality q)).trans (Category.assoc _ _ _).symm)))

variable {P : Pair.{0}} {L : System.{0,0,0} ℤ P.space}
def changeCoeff (η : L ⟶ constant P.space M) (n : ℕ) :
    RelativeCochain P L n →ₗ[ℤ] RelativeCochain P (constant P.space M) n where
  toFun a := ⟨fun s => η.app ⟨vertex s 0⟩ (a.val s), fun s hs => by dsimp only; rw [a.property s hs]; exact map_zero (η.app ⟨vertex s 0⟩).hom⟩
  map_add' a b := Subtype.ext (funext fun s => map_add (η.app ⟨vertex s 0⟩).hom (a.val s) (b.val s))
  map_smul' r a := Subtype.ext (funext fun s => (η.app ⟨vertex s 0⟩).hom.map_smul r (a.val s))

lemma change_d (η : L ⟶ constant P.space M) (n : ℕ) (a : RelativeCochain P L n) :
    relativeCoboundary P (constant P.space M) n (changeCoeff (P := P) η n a) =
      changeCoeff (P := P) η (n+1) (relativeCoboundary P L n a) := by
  let t : pullback (𝟙 P.space) L ⟶ constant P.space M :=
    { app := η.app
      naturality := by rintro x y ⟨f⟩; exact η.naturality (FundamentalGroupoid.fromPath (.mk f)) }
  exact (((Compare.pairs P (constant P.space M) n).2 (B := L) (𝟙 P)).2 t).1 a
open ThomClass

open BundleOrientation (project coords_project)

lemma equalCycles (n : ℕ) (a : constC P M n)
    (ha : relativeCoboundary P (constant P.space M) n a = 0)
    (z w : kerAt P n) (e : cycleValue (ordinary ℤ ℤ P) n z = cycleValue _ _ w) :
    functional P M n a z.val = functional P M n a w.val := by
  let C := ordinary ℤ ℤ P
  let T := C.sc (n : ℤ)
  have eq := T.moduleCatHomologyIso.toLinearEquiv.symm.injective e
  obtain ⟨b,hb⟩ := (Submodule.Quotient.eq _).mp eq
  apply sub_eq_zero.mp
  rw [← map_sub]
  change functional P M n a (z-w).val = 0
  rw [← hb]
  suffices ∀ b : C.X ((ComplexShape.down ℤ).prev (n : ℤ)),
      functional P M n a (C.d _ n b) = 0 from this b
  rw [show (ComplexShape.down ℤ).prev (n : ℤ) = ((n+1 : ℕ) : ℤ) from
    (ComplexShape.down ℤ).prev_eq' (by simp)]
  intro v
  rw [← functional_d, ha]
  unfold functional
  rw [map_zero]
  rfl

lemma equalReps (η : L ⟶ constant P.space M) (n : ℕ)
    (a b : cycles ℤ P L n) (he : (Submodule.Quotient.mk a : localH ℤ P L n) =
      Submodule.Quotient.mk b) (z : kerAt P n) :
    functional P M n (changeCoeff (P := P) η n a.val) z.val =
    functional P M n (changeCoeff (P := P) η n b.val) z.val := by
  have h := (Submodule.Quotient.eq _).mp he
  change a.val - b.val ∈ boundaries ℤ P L n at h
  apply sub_eq_zero.mp
  have sub (v w : constC P M n) :
      functional P M n v - functional P M n w = functional P M n (v-w) := by
    apply functional_ext
    intro s
    rw [LinearMap.sub_apply,functional_single,functional_single,functional_single]
    rfl
  rw [← LinearMap.sub_apply,sub,← map_sub]
  cases n with
  | zero =>
    change a.val - b.val = 0 at h
    rw [h,map_zero]
    unfold functional
    rw [map_zero]
    rfl
  | succ n =>
    obtain ⟨c,hc⟩ := h
    rw [← hc,← change_d]
    change functional P M _ (relativeCoboundary _ _ _ _) z.val = 0
    rw [functional_d]
    have hz := LinearMap.mem_ker.mp z.property
    change (ordinary ℤ ℤ P).d (n+1 : ℕ) ((ComplexShape.down ℤ).next (n+1 : ℕ)) z.val = 0 at hz
    rw [show (ComplexShape.down ℤ).next ((n+1 : ℕ) : ℤ) = n by
      apply (ComplexShape.down ℤ).next_eq'
      change ((n+1 : ℕ) : ℤ) = (n : ℤ) + 1
      omega] at hz
    rw [hz,map_zero]

lemma raise_class (x : Lines K 1) (u : BOrientationSpec.H V x) :
    (relativeHomologyFunctor ℤ ℤ V.rank).map (raise V x) u = canonicalLift V x u := by
  obtain ⟨z,rfl⟩ := cycleValue_surj _ _ u
  obtain ⟨c,hc⟩ := Submodule.Quotient.mk_surjective _ (coords (localPair (V.E x) 0) V.rank z.val)
  have he : LiftCompatible V x (canonicalLift V x) := (BundleOrientation.bridge V x).1.choose_spec
  obtain ⟨w,hw,hw'⟩ := he z c hc.symm
  have eq : kerMap (chainPush (raise V x)) V.rank z = w := by
    apply Subtype.ext
    apply (coords (fiberPair V x) V.rank).injective
    unfold kerMap
    dsimp only
    rw [← (coords _ _).injective ((coords_project _ _ c).trans hc),push_project,coords_project,hw]
    rfl
  exact (kerMap_class (chainPush (raise V x)) V.rank z).trans
    ((congrArg (cycleValue _ _) eq).trans hw'.symm)

lemma fiberEval (x : Lines K 1) (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (ha : normalized V O (canonicalLift V) (Submodule.Quotient.mk a))
    (w : kerAt (fiberPair V x) V.rank) :
    functional (punctured V) M V.rank (changeCoeff (P := punctured V) (convertTotal O φ) V.rank a.val)
      ((chainPush (fiberIn V x)).f V.rank w.val) =
    φ.app ⟨x⟩ (O.fiber x ((canonicalLift V x).symm
      (cycleValue (ordinary ℤ ℤ (fiberPair V x)) V.rank w))) := by
  let U := changeCoeff (P := punctured V) (convertTotal O φ) V.rank a.val
  let F := functional (punctured V) M V.rank U
  let G := functional (fiberPair V x) (Mx V O x) V.rank (readFiber V O x V.rank a.val)
  let t := collapse.hom.app (O.system.obj ⟨x⟩) ≫ φ.app ⟨x⟩
  have e : F.comp ((chainPush (fiberIn V x)).f V.rank).hom = t.hom.comp G := by
    apply functional_ext
    intro s
    change F ((chainPush (fiberIn V x)).f _ (project _ (Finsupp.single s 1))) =
      t (G (project _ (Finsupp.single s 1)))
    unfold F G
    rw [push_single,functional_single,functional_single]
    rfl
  have h := (fiberTest_iff V O (canonicalLift V) x a.val).mp
    ((normalized_iff V O (canonicalLift V) a).mp ha x) w
  refine (DFunLike.congr_fun e w.val).trans ?_
  change t (G w.val) = _
  rw [show G w.val = _ from h]
  exact congrArg (φ.app ⟨x⟩) (collapse_one _ _)

lemma compute (R : Type) [CommRing R] : Value V R std := by
  intro D hr O p A h0 ha b hb g _ φ hφ c z hc hz a he
  let M := ModuleCat.of ℤ R
  obtain ⟨u,hu⟩ := Submodule.Quotient.mk_surjective _ (thomClass V O hr)
  have hl : ∀ x, LiftCompatible V x (canonicalLift V x) :=
    fun x => (BundleOrientation.bridge V x).1.choose_spec
  have hn : normalized V O (canonicalLift V) (Submodule.Quotient.mk u) :=
    hu.symm ▸ normalized_thomClass V O hr _ hl
  obtain ⟨a',he',hs⟩ := (Euler.restriction V O hr).1 _ hl _ hn
    (dropCycles ℤ (punctured V) (coeff V O) V.rank u) rfl
  let U := changeCoeff (P := punctured V) (convertTotal O φ) V.rank u.val
  let F := functional (punctured V) M V.rank U
  have ef : functional (base (Lines K 1)) M V.rank
      (changeCoeff (P := base (Lines K 1)) φ V.rank a'.val) =
      F.comp ((chainPush (zeroMap V)).f V.rank).hom := by
    apply functional_ext
    intro s
    rw [functional_single,LinearMap.comp_apply]
    change _ = functional _ _ _ U ((chainPush (zeroMap V)).f _ _)
    rw [push_single,functional_single]
    exact congrArg (φ.app ⟨vertex s 0⟩) (hs s)
  have hc' := (coords _ _).injective ((coords_project (base (Lines K 1)) V.rank c).trans hc.symm)
  let y := (relativeHomologyFunctor ℤ ℤ V.rank).map (induced b) g
  obtain ⟨w,hw⟩ := cycleValue_surj (ordinary ℤ ℤ (fiberPair V p)) V.rank (canonicalLift V p y)
  have eq : cycleValue _ _ (kerMap (chainPush (zeroMap V)) V.rank z) =
      cycleValue _ _ (kerMap (chainPush (fiberIn V p)) V.rank w) := by
    rw [← kerMap_class,← kerMap_class,hw,← raise_class]
    exact localized std D A h0 ha b hb g _ hz
  have hU : relativeCoboundary (punctured V) (constant _ M) V.rank U = 0 := by
    unfold U
    rw [change_d,LinearMap.mem_ker.mp u.property,map_zero]
  refine (functional_project (base (Lines K 1)) M V.rank
    (changeCoeff (P := base (Lines K 1)) φ V.rank a.val) c).symm.trans ?_
  rw [hc',equalReps φ V.rank a a' (he.trans he'.symm),ef,LinearMap.comp_apply]
  refine (equalCycles _ U hU _ _ eq).trans ((fiberEval O φ p u hn w).trans ?_)
  rw [hw,LinearEquiv.symm_apply_apply]
  exact hφ

theorem real_conditional : realType := fun _ std => compute std _
theorem complex_conditional : complexType := fun _ std _ _ => compute std _
end JointTopology.LineValue

theorem _root_.«JointTopology».«LineValue».«complex» : _root_.«JointTopology».«LineValueSpec».«complexType» :=
  @_root_.«JointTopology».«LineValue».«complex_conditional»
theorem _root_.«JointTopology».«LineValue».«real» : _root_.«JointTopology».«LineValueSpec».«realType» :=
  @_root_.«JointTopology».«LineValue».«real_conditional»
