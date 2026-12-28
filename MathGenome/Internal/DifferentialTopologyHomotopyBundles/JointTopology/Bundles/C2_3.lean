import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BThomClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CupCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 350000
open CategoryTheory P202Specs.RelativeSingularChains
open Top03Specs.LocalSingular (postcompose vertex)
namespace JointTopology.ThomIso
open ThomIsoSpec ThomClassSpec ThomSpec LocalSystems BundleOrientationSpec BOrientationSpec
universe u v w
theorem integral : integralType.{w} := ⟨ThomClass.unique, ThomClass.natural, ThomClass.zero⟩


section Pull
variable {R : Type u} [CommRing R] {P Q : Pair.{w}}
  {L : System.{u,v} R P.space} {K : System.{u,v} R Q.space}
  (f : P ⟶ Q) (a : pullback f.map K ⟶ L)

def onCycles (n : ℕ) : cycles R Q K n →ₗ[R] cycles R P L n :=
  (relativePull f a n).restrict (by
    intro c hc
    apply LinearMap.mem_ker.mpr
    rw [(((Compare.pairs P L n).2 f).2 a).1, LinearMap.mem_ker.mp hc, map_zero])

def onH (n : ℕ) : localH R Q K n →ₗ[R] localH R P L n :=
  Submodule.mapQ _ _ (onCycles f a n) (by
    intro c hc
    change c.val ∈ boundaries R Q K n at hc
    change relativePull f a n c.val ∈ boundaries R P L n
    cases n with
    | zero =>
      change c.val = 0 at hc
      rw [hc,map_zero]
      exact Submodule.zero_mem _
    | succ m =>
      obtain ⟨b,hb⟩ := hc
      exact ⟨relativePull f a m b, ((((Compare.pairs P L m).2 f).2 a).1 b).trans
        (congrArg (relativePull f a (m+1)) hb)⟩)
end Pull

lemma depCongr {A : Type*} {B : A → Type*} (f : ∀ x, B x) {x y : A} (h : x = y) :
    HEq (f x) (f y) := by cases h; rfl

theorem zeroProduct : zeroProductType.{u,v,w} := by
  intro X _ V hr R _ M q L
  have he := (ThomClass.zero V hr).1
  let p : punctured V ⟶ ThomIsoSpec.base (X := X) :=
    ⟨projection V, fun _ h => by rw [he] at h; exact h.elim⟩
  let i : ThomIsoSpec.base (X := X) ⟶ punctured V :=
    ⟨TopCat.ofHom ⟨Bundle.zeroSection V.F V.E,
      Bundle.Trivialization.continuous_zeroSection ℝ⟩, fun _ h => h.elim⟩
  let a : pullback p.map M ⟶ L := 𝟙 _
  let b : pullback i.map L ⟶ M := (Compare.compIso i.map p.map M).hom ≫ (Compare.unitIso (X := TopCat.of X) M).inv
  have hi : p.map ≫ i.map = 𝟙 _ := by
    ext z
    have hz : z.2 = 0 := by
      by_contra hn
      have hh : z ∈ (punctured V).subspace := hn
      rw [he] at hh
      exact hh.elim
    exact congrArg (fun t => (⟨z.1,t⟩ : V.Total)) hz.symm
  let E : localH R (ThomIsoSpec.base (X := X)) M q ≃ₗ[R] localH R (punctured V) L q :=
    { onH p a q with
      invFun := onH i b q
      left_inv := by
        intro c
        obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ c
        rfl
      right_inv := by
        intro c
        obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ c
        apply congrArg Submodule.Quotient.mk (show onCycles p a q (onCycles i b q c) = c from ?_)
        apply Subtype.ext
        apply Subtype.ext
        funext s
        change c.val.val (postcompose (p.map ≫ i.map) s) = c.val.val s
        apply eq_of_heq
        apply depCongr c.val.val
        rw [hi]
        rfl }
  exact ⟨E, fun c => ⟨onCycles p a q c,rfl,rfl⟩⟩

section Change
open CupCapSpec
open scoped Simplicial
variable {R : Type u} [CommRing R] {Y : TopCat.{w}}
  {A : System.{0,0} ℤ Y} {B : System.{u,u} R Y}

lemma coMap_d (f : Change A B) (n : ℕ) (c : Cochain A n) :
    coboundary B n (coMap f c) = coMap f (coboundary A n c) := by
  funext s
  rw [Compare.coboundary_eval]
  unfold coMap
  rw [Compare.coboundary_eval, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  apply congrArg (fun z => ((-1 : ℤ)^i.val) • z)
  apply (faceTransport B i s).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = B.map (Top03Specs.LocalSingular.simplexArrow (SimplexCategory.δ i).op s) _
  refine Eq.trans ?_ (f.comm (Top03Specs.LocalSingular.simplexArrow (SimplexCategory.δ i).op s) _)
  change _ = f.app _ (faceTransport A i s ((faceTransport A i s).symm _))
  rw [LinearEquiv.apply_symm_apply]

def changeCycle {P : Pair.{w}} {A : System.{0,0} ℤ P.space}
    {B : System.{u,u} R P.space} (f : Change A B) {n : ℕ} (c : cycles ℤ P A n) :
    cycles R P B n := by
  refine ⟨⟨coMap f c.val.val, ?_⟩, ?_⟩
  · intro s hs
    unfold coMap
    rw [c.val.property s hs, map_zero]
  · apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change coboundary B n (coMap f c.val.val) = 0
    have hc : coboundary A n c.val.val = 0 :=
      by
        have h := c.property
        change relativeCoboundary P A n c.val = 0 at h
        exact congrArg Subtype.val h
    rw [coMap_d, hc]
    funext s
    exact map_zero (f.app _)
end Change

section Reduction
open CupCapSpec
variable {Y : TopCat.{w}} (A : System.{0,0} ℤ Y)
  (R : Type u) [CommRing R]

def unitMap (φ : ℤ →+* R) (M : ModuleCat.{0} ℤ) :
    M →+ (ModuleCat.extendScalars φ).obj M :=
  (TensorProduct.mk ℤ ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R R)) M (1 : R)).toAddMonoidHom

lemma unit_bij (φ : ℤ →+* ℤ) (M : ModuleCat.{0} ℤ) :
    Function.Bijective (unitMap ℤ φ M) := by
  rw [Subsingleton.elim φ (RingHom.id ℤ)]
  exact ((ModuleCat.extendScalarsId ℤ).app M).symm.toLinearEquiv.bijective

def integralEquiv (M : ModuleCat.{0} ℤ) :=
  AddEquiv.ofBijective _ (unit_bij (Int.castRingHom ℤ) M)

def reduce : Change (over ℤ A) (over R A) where
  app x := (unitMap R (Int.castRingHom R) (A.obj x)).comp
    (integralEquiv (A.obj x)).symm.toAddMonoidHom
  comm := by
    intro x y g z
    obtain ⟨m,rfl⟩ := (integralEquiv (A.obj x)).surjective z
    change unitMap R _ _ ((integralEquiv (A.obj y)).symm
      (integralEquiv (A.obj y) (A.map g m))) =
      (over R A).map g (unitMap R _ _ ((integralEquiv (A.obj x)).symm
        (integralEquiv (A.obj x) m)))
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    rfl

variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)

def reduction : Change (coeff V O) (twist V R O.system) :=
  reduce (pullback (projection V) O.system) R

lemma reduces_cycle (a : cycles ℤ (punctured V) (coeff V O) V.rank) :
    reduces V O R a (changeCycle (reduction R V O) a) := by
  intro s
  let x := V.proj (vertex s 0)
  let m := (integralEquiv (O.system.obj ⟨x⟩)).symm (a.val.val s)
  refine ⟨(O.fiber x).symm m, ?_, ?_⟩
  · change a.val.val s = integralEquiv (O.system.obj ⟨x⟩) (O.fiber x ((O.fiber x).symm m))
    rw [LinearEquiv.apply_symm_apply]
    exact ((integralEquiv _).apply_symm_apply _).symm
  · change unitMap R (Int.castRingHom R) (O.system.obj ⟨x⟩) m =
      unitMap R (Int.castRingHom R) (O.system.obj ⟨x⟩) (O.fiber x ((O.fiber x).symm m))
    rw [LinearEquiv.apply_symm_apply]
end Reduction
section Multiply
open CupCapSpec P202Specs.AlexanderWhitney
open P202Specs.SingularChains (Simplex)
open scoped TensorProduct Simplicial
universe t
variable {R : Type u} [CommRing R] {Y : TopCat.{w}}
  {L : System.{u,v} R Y} {K : System.{u,t} R Y} {p r n : ℕ}

/-- Right multiplication with an explicit output index for the shift. -/
def mulAt (h : p+r=n) (b : Cochain K r) :
    Cochain L p →ₗ[R] Cochain (tensor L K) n where
  toFun a s := readFace a (intervalInclusion 0 p n (by omega)) s ⊗ₜ[R]
    readFace b (intervalInclusion p r n h.le) s
  map_add' := by
    intro a c
    funext s
    simp only [readFace, Pi.add_apply, map_add, TensorProduct.add_tmul]
  map_smul' := by
    intro k a
    funext s
    simp only [readFace, Pi.smul_apply, map_smul, RingHom.id_apply]
    rfl

lemma mulAt_face (a : Cochain L p) (b : Cochain K r)
    (g : ⦋p+r⦌ ⟶ ⦋n⦌) (s : Simplex Y n) :
    readFace (mulAt rfl b a) g s =
      readFace a (intervalInclusion 0 p (p+r) (by omega) ≫ g) s ⊗ₜ[R]
      readFace b (intervalInclusion p r (p+r) le_rfl ≫ g) s := by
  rw [← CupCap.read_comp, ← CupCap.read_comp]
  rfl

lemma mulAt_d (a : Cochain L p) (b : Cochain K r) (hb : coboundary K r b = 0) :
    coboundary (tensor L K) (p+r) (mulAt rfl b a) =
      mulAt (by omega) b (coboundary L p a) := by
  funext s
  rw [CupCap.d_read]
  simp only [mulAt_face]
  rw [CupCap.aw_sum p r (fun f g => readFace a f s ⊗ₜ[R] readFace b g s)]
  let g := intervalInclusion p (r+1) (p+r+1) (by omega)
  let f := intervalInclusion 0 p (p+r+1) (by omega)
  have hz : readFace a f s ⊗ₜ[R] readFace (coboundary K r b) g s = 0 := by
    rw [hb]
    simp [readFace]
  rw [CupCap.read_d] at hz
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul] at hz
  rw [hz, smul_zero, add_zero]
  simp only [mulAt, LinearMap.coe_mk, AddHom.coe_mk, CupCap.read_d,
    TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
end Multiply
section Relative
universe t
variable {R : Type u} [CommRing R] {P : Pair.{w}}
  (L : System.{u,v} R P.space) {K : System.{u,t} R P.space} {r : ℕ}
  (b : cycles R P K r)

def relMul {p n : ℕ} (h : p+r=n) :
    RelativeCochain (absolutePair P) L p →ₗ[R] RelativeCochain P (tensor L K) n :=
  ((mulAt h b.val.val).comp (vanishing (absolutePair P) L p).subtype).codRestrict _ (by
    intro a s hs
    simp only [LinearMap.comp_apply, mulAt, LinearMap.coe_mk, AddHom.coe_mk]
    rw [CupCap.read_zero b.val.property _ hs, TensorProduct.tmul_zero])

lemma relMul_d (p : ℕ) (a : RelativeCochain (absolutePair P) L p) :
    relativeCoboundary P (tensor L K) (p+r) (relMul L b rfl a) =
      relMul L b (by omega) (relativeCoboundary (absolutePair P) L p a) := by
  apply Subtype.ext
  exact mulAt_d a.val b.val.val (congrArg Subtype.val (LinearMap.mem_ker.mp b.property))

def mulCycles (p : ℕ) :
    cycles R (absolutePair P) L p →ₗ[R] cycles R P (tensor L K) (p+r) :=
  (relMul L b rfl).restrict (by
    intro a ha
    apply LinearMap.mem_ker.mpr
    rw [relMul_d, LinearMap.mem_ker.mp ha, map_zero])

lemma mul_boundary (p n : ℕ) (h : p+r=n) (a : RelativeCochain (absolutePair P) L p)
    (ha : a ∈ boundaries R (absolutePair P) L p) :
    relMul L b h a ∈ boundaries R P (tensor L K) n := by
  cases p with
  | zero =>
    change a = 0 at ha
    rw [ha,map_zero]
    exact Submodule.zero_mem _
  | succ p =>
    obtain ⟨x,rfl⟩ := ha
    have hn : n = p+r+1 := by omega
    cases hn
    exact ⟨relMul L b rfl x, relMul_d L b p x⟩

def mulH (p : ℕ) :
    localH R (absolutePair P) L p →ₗ[R] localH R P (tensor L K) (p+r) :=
  Submodule.mapQ _ _ (mulCycles L b p) (fun a ha => mul_boundary L b p _ rfl a.val ha)
end Relative

section Global
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  (R : Type u) [CommRing R] (M : System.{u,v} R X)
  (b : cycles R (punctured V) (twist V R O.system) V.rank)

def projPair : absolutePair (punctured V) ⟶ ThomIsoSpec.base (X := X) :=
  ⟨projection V, fun _ h => h⟩

def phi (q : ℕ) :
    localH R (ThomIsoSpec.base (X := X)) M q →ₗ[R]
      localH R (punctured V) (target V O R M) (q+V.rank) :=
  (mulH (P := punctured V) (K := twist V R O.system) (pullback (projection V) M) b q).comp
    (onH (P := absolutePair (punctured V)) (Q := ThomIsoSpec.base (X := X)) (L := pullback (projection V) M) (projPair V) (K := M) (𝟙 _) q)

lemma phi_formula (q : ℕ) (c : cycles R (ThomIsoSpec.base (X := X)) M q) :
    ∃ d : cycles R (punctured V) (target V O R M) (q+V.rank),
      d.val.val = right V O R M q c.val.val b.val.val ∧
      phi V O R M b q (Submodule.Quotient.mk c) = Submodule.Quotient.mk d :=
  ⟨mulCycles (pullback (projection V) M) b q
    (onCycles (P := absolutePair (punctured V)) (Q := ThomIsoSpec.base (X := X)) (L := pullback (projection V) M) (projPair V) (K := M) (𝟙 _) q c),rfl,rfl⟩

end Global
lemma product_of_bijective
    (h : ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V),
      0 < V.rank → ∀ e : Lift V, (∀ x, LiftCompatible V x (e x)) →
      ∀ a : cycles ℤ (punctured V) (coeff V O) V.rank,
      normalized V O e (Submodule.Quotient.mk a) →
      ∀ (R : Type u) [CommRing R] (M : System.{u,v} R X) (q : ℕ),
        Function.Bijective (phi V O R M (changeCycle (reduction R V O) a) q)) :
    productType.{u,v,w} := by
  intro X _ V O hr e he a ha R _
  refine ⟨_, reduces_cycle R V O a, ?_⟩
  intro M q
  exact ⟨LinearEquiv.ofBijective _ (h V O hr e he a ha R M q),
    phi_formula V O R M _ q⟩

section Disk
open ThomClass
attribute [-instance] AddCommGroup.toIntModule
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X)
  (O : Orientation V) (g : V.Metric) (e : Lift V)

lemma disk_forward (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (b : cycles ℤ (diskPair V g) (pullback (diskIn V g).map (coeff V O)) V.rank)
    (hb : b.val.val = CupCapSpec.restrictAlong (diskIn V g).map (A := coeff V O) a.val.val)
    (ha : normalized V O e (Submodule.Quotient.mk a)) :
    twistedDisk V g ℤ O.system (fun x => (e x).symm.trans (O.fiber x))
      (Submodule.Quotient.mk b) := by
  intro x
  let D := fiberDisk V g x
  let F := fiberPair V x
  let j := compareFiber V g x
  let M := Mx V O x
  let c : constC D M V.rank :=
    ⟨fun s => b.val.val (postcompose (diskFiberIn V g x).map s),
      fun _ hs => b.val.property _ (fun t => (diskFiberIn V g x).mapsTo (hs t))⟩
  let v := fun z : relativeHomology ℤ ℤ D V.rank =>
    image V O ℤ x ((e x).symm ((relativeHomologyFunctor ℤ ℤ V.rank).map j z))
  have hv : v 0 = 0 := by simp [v,image]
  have hfun : functional D M V.rank c =
      (functional F M V.rank (readFiber V O x V.rank a.val)).comp
        ((chainPush j).f V.rank).hom := by
    apply functional_ext
    intro s
    rw [LinearMap.comp_apply,push_single,functional_single,functional_single]
    change b.val.val (postcompose (diskFiberIn V g x).map s) = _
    rw [hb]
    rfl
  have ht := (fiberTest_iff V O e x a.val).mp ((normalized_iff V O e a).mp ha x)
  have h := (value_iff D M V.rank c v hv).mpr (by
    intro z
    rw [hfun,LinearMap.comp_apply]
    exact (ht (kerMap (chainPush j) V.rank z)).trans
      (congrArg (fun y => image V O ℤ x ((e x).symm y))
        (kerMap_class (chainPush j) V.rank z).symm))
  obtain ⟨d,hd,hz⟩ := h
  exact ⟨b,d,rfl,hd,hz⟩
end Disk

section Radial
/-- A continuous fiberwise rescaling with a quadratic size function. -/
structure Radial (P : Pair.{w}) where
  size : P.space → ℝ
  act : ℝ → P.space → P.space
  cont : Continuous size
  action : Continuous (fun p : ℝ × P.space => act p.1 p.2)
  one : ∀ y, act 1 y = y
  quad : ∀ t y, size (act t y) = t ^ 2 * size y
  pos : ∀ y, y ∈ P.subspace ↔ 0 < size y

namespace Radial
variable {P : Pair.{w}} (d : Radial P)

abbrev ball := {y : P.space // d.size y ≤ 1}
def pair : Pair.{w} := ⟨TopCat.of d.ball, {y | d.size y.val = 1}⟩
def inc : d.pair ⟶ P where
  map := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  mapsTo := fun y h => (d.pos _).mpr (by change 0 < d.size y.val; rw [show d.size y.val = 1 from h]; norm_num)

def scale (y : P.space) := (max 1 (Real.sqrt (d.size y)))⁻¹
lemma scale_cont : Continuous d.scale :=
  (continuous_const.max d.cont.sqrt).inv₀ (fun y => (lt_of_lt_of_le zero_lt_one
    (le_max_left (1 : ℝ) (Real.sqrt (d.size y)))).ne')

lemma scale_ball (y : d.ball) : d.scale y.val = 1 := by
  unfold scale
  rw [max_eq_left (Real.sqrt_le_one.mpr y.property), inv_one]

lemma clamp_size (y : P.space) : d.size (d.act (d.scale y) y) ≤ 1 := by
    rw [d.quad]
    by_cases h : d.size y ≤ 1
    · rw [d.scale_ball ⟨y,h⟩,one_pow,one_mul]
      exact h
    · have hp := lt_of_not_ge h
      have hq : 1 < Real.sqrt (d.size y) := lt_of_not_ge (fun he => h (Real.sqrt_le_one.mp he))
      unfold scale
      rw [max_eq_right hq.le,inv_pow,Real.sq_sqrt (by linarith : 0 ≤ d.size y),
        inv_mul_cancel₀ (by linarith : d.size y ≠ 0)]

def clamp : P.space ⟶ d.pair.space :=
  TopCat.ofHom ⟨fun y => (⟨d.act (d.scale y) y, d.clamp_size y⟩ : d.ball),
    (d.action.comp (d.scale_cont.prodMk continuous_id)).subtype_mk _⟩

lemma clamp_left : d.inc.map ≫ d.clamp = 𝟙 _ := by
  apply TopCat.ext
  intro y
  apply Subtype.ext
  change d.act (d.scale y.val) y.val = y.val
  rw [d.scale_ball,d.one]

def stretch (s : P.space → ℝ) (t : unitInterval) (y : P.space) :=
  d.act ((1 - (t : ℝ)) * s y + t) y

def hom : TopCat.Homotopy (d.clamp ≫ d.inc.map) (𝟙 _) where
  toFun z := d.stretch d.scale z.1 z.2
  continuous_toFun := d.action.comp (((((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).mul
      (d.scale_cont.comp continuous_snd)).add
        (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
  map_zero_left y := by
    change d.act ((1 - (0 : ℝ)) * d.scale y + 0) y = d.act (d.scale y) y
    simp
  map_one_left y := by
    change d.act ((1 - (1 : ℝ)) * d.scale y + 1) y = y
    simp [d.one]

def invLen (y : P.space) := (Real.sqrt (d.size y))⁻¹
lemma invLen_cont : Continuous (fun y : P.subspace => d.invLen y.val) :=
  (d.cont.sqrt.comp continuous_subtype_val).inv₀
    (fun y => (Real.sqrt_pos.2 ((d.pos _).mp y.property)).ne')

lemma normalized_size (y : P.subspace) : d.size (d.act (d.invLen y.val) y.val) = 1 := by
  have h := (d.pos _).mp y.property
  unfold invLen
  rw [d.quad,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

def normalize : TopCat.of P.subspace ⟶ TopCat.of d.pair.subspace :=
  TopCat.ofHom ⟨fun y => ⟨⟨d.act (d.invLen y.val) y.val,(d.normalized_size y).le⟩,
    d.normalized_size y⟩,
    ((d.action.comp (d.invLen_cont.prodMk continuous_subtype_val)).subtype_mk _).subtype_mk _⟩

lemma normalize_left : d.inc.restrict ≫ d.normalize = 𝟙 _ := by
  apply TopCat.ext
  intro y
  apply Subtype.ext
  apply Subtype.ext
  change d.act (Real.sqrt (d.size y.val.val))⁻¹ y.val.val = y.val.val
  rw [show d.size y.val.val = 1 from y.property, Real.sqrt_one,inv_one,d.one]

def sphereHom : TopCat.Homotopy (d.normalize ≫ d.inc.restrict) (𝟙 _) where
  toFun := fun z : unitInterval × P.subspace => ⟨d.stretch d.invLen z.1 z.2.val, by
    apply (d.pos _).mpr
    unfold stretch
    rw [d.quad]
    have h := (d.pos _).mp z.2.property
    have hp : 0 < d.invLen z.2.val := inv_pos.mpr (Real.sqrt_pos.2 h)
    refine mul_pos (sq_pos_of_pos ?_) h
    rcases z.1.property.2.eq_or_lt with ht|ht
    · rw [ht]; norm_num
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) hp) z.1.property.1⟩
  continuous_toFun := by
    have hc : Continuous (fun z : unitInterval × P.subspace =>
        (1 - (z.1 : ℝ)) * d.invLen z.2.val + z.1) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (d.invLen_cont.comp continuous_snd)).add (continuous_subtype_val.comp continuous_fst)
    exact (d.action.comp (hc.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left y := by
    apply Subtype.ext
    change d.act ((1 - (0 : ℝ)) * d.invLen y.val + 0) y.val = d.act (d.invLen y.val) y.val
    simp
  map_one_left y := by
    apply Subtype.ext
    change d.act ((1 - (1 : ℝ)) * d.invLen y.val + 1) y.val = y.val
    simp [d.one]

lemma homology_iso (n : ℤ) : IsIso ((relativeHomologyFunctor ℤ ℤ n).map d.inc) := by
  apply P202.LocalOrientation.relative_isIso_of_homology_isIso
  · intro i
    have h : TopCat.Homotopy (d.inc.restrict ≫ d.normalize) (𝟙 _) := by
      rw [d.normalize_left]
      exact ContinuousMap.Homotopy.refl _
    exact (P202.PrismHomotopy.homologyIso ℤ ℤ _ _ h d.sphereHom i).1
  · intro i
    have h : TopCat.Homotopy (d.inc.map ≫ d.clamp) (𝟙 _) := by
      rw [d.clamp_left]
      exact ContinuousMap.Homotopy.refl _
    exact (P202.PrismHomotopy.homologyIso ℤ ℤ _ _ h d.hom i).1
end Radial

variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (g : V.Metric)

lemma size_cont : Continuous (fun y : V.Total => g.inner y.1 y.2 y.2) := by
  let diag : V.Total → (V.sum V).Total := fun y => ⟨y.1,y.2,y.2⟩
  have h : Continuous diag := by
    rw [(FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff]
    exact continuous_id.prodMk continuous_id
  exact g.continuous.comp h

lemma quad (x : X) (t : ℝ) (y : V.E x) :
    g.inner x (t • y) (t • y) = t^2 * g.inner x y y := by
  rw [g.smul, ← g.symm x y (t • y),g.smul,star_trivial]
  ring

lemma pos_iff (x : X) (y : V.E x) : y ≠ 0 ↔ 0 < g.inner x y y := by
  refine ⟨fun h => g.pos x y h, ?_⟩
  rintro h rfl
  have h0 := g.smul x 0 0 0
  simp at h0
  exact h.ne h0.symm

def fiberRadial (x : X) : Radial (fiberPair V x) where
  size y := g.inner x y.down y.down
  act t y := ULift.up (t • y.down)
  cont := (size_cont V g).comp (fiberIn V x).map.hom.continuous
  action := continuous_uliftUp.comp (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))
  one y := congrArg ULift.up (one_smul ℝ y.down)
  quad t y := quad V g x t y.down
  pos y := pos_iff V g x y.down

lemma compare_iso (x : X) (n : ℤ) :
    IsIso ((relativeHomologyFunctor ℤ ℤ n).map (compareFiber V g x)) :=
  (fiberRadial V g x).homology_iso n

open Filter Topology Bundle
lemma action_cont :
    Continuous (fun z : ℝ × V.Total => (⟨z.2.1,z.1 • z.2.2⟩ : V.Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have h := (FiberBundle.continuousAt_totalSpace V.F (fun p : ℝ × V.Total => p.2)
    (x₀ := z)).mp continuous_snd.continuousAt
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨h.1, (continuous_fst.continuousAt.smul h.2).congr_of_eventuallyEq ?_⟩
  let e := trivializationAt V.F V.E z.2.1
  filter_upwards [h.1.eventually (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt V.F V.E _))]
    with p hp
  exact (map_smul (e.continuousLinearEquivAt ℝ p.2.1 hp) p.1 p.2.2)

def totalRadial : Radial (punctured V) where
  size y := g.inner y.1 y.2 y.2
  act t y := ⟨y.1,t • y.2⟩
  cont := size_cont V g
  action := action_cont V
  one y := congrArg (fun t => (⟨y.1,t⟩ : V.Total)) (one_smul ℝ y.2)
  quad t y := quad V g y.1 t y.2
  pos y := pos_iff V g y.1 y.2
end Radial

section Tests
open ThomClass
attribute [-instance] AddCommGroup.toIntModule
variable (P : Pair.{w}) (M : ModuleCat.{0} ℤ)

lemma functional_homologous (n : ℕ) (a : constC P M n)
    (ha : relativeCoboundary P (constant P.space M) n a = 0)
    (z y : kerAt P n)
    (hz : cycleValue (ordinary ℤ ℤ P) n z = cycleValue (ordinary ℤ ℤ P) n y) :
    functional P M n a z.val = functional P M n a y.val := by
  let C := ordinary ℤ ℤ P
  have h := (C.sc n).moduleCatHomologyIso.toLinearEquiv.symm.injective hz
  obtain ⟨b,hb⟩ := (Submodule.Quotient.eq (C.sc n).moduleCatToCycles.range).mp h
  have he : C.d ((ComplexShape.down ℤ).prev (n : ℤ)) n b = z.val - y.val :=
    congrArg Subtype.val hb
  apply sub_eq_zero.mp
  rw [← map_sub, ← he]
  clear hb he
  change functional P M n a (C.d ((ComplexShape.down ℤ).prev (n : ℤ)) n b) = 0
  revert b
  change ∀ b : C.X ((ComplexShape.down ℤ).prev (n : ℤ)), functional P M n a (C.d _ n b) = 0
  rw [show (ComplexShape.down ℤ).prev (n : ℤ) = ((n+1 : ℕ) : ℤ) from
    (ComplexShape.down ℤ).prev_eq' (by simp)]
  intro b
  rw [← functional_d,ha]
  unfold functional
  rw [map_zero]
  rfl

lemma functional_cohomologous (n : ℕ) (a b : cycles ℤ P (constant P.space M) n)
    (h : (Submodule.Quotient.mk a : localH ℤ P (constant P.space M) n) =
      Submodule.Quotient.mk b) (z : kerAt P n) :
    functional P M n a.val z.val = functional P M n b.val z.val := by
  have hb :=
    (Submodule.Quotient.eq _).mp h
  change a.val - b.val ∈ boundaries ℤ P (constant P.space M) n at hb
  have hh : functional P M n (a.val - b.val) z.val = 0 := by
    generalize a.val - b.val = c at hb ⊢
    cases n with
    | zero =>
      change c = 0 at hb
      unfold functional
      rw [hb,map_zero]
      rfl
    | succ k =>
      obtain ⟨u,hu⟩ := hb
      rw [← hu,functional_d]
      have hz := LinearMap.mem_ker.mp z.property
      change (ordinary ℤ ℤ P).d (k+1 : ℕ)
        ((ComplexShape.down ℤ).next (k+1 : ℕ)) z.val = 0 at hz
      rw [show (ComplexShape.down ℤ).next ((k+1 : ℕ) : ℤ) = k from
        (ComplexShape.down ℤ).next_eq' (by simp)] at hz
      rw [hz,map_zero]
  unfold functional at *
  rw [map_sub] at hh
  exact sub_eq_zero.mp hh

variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X)
  (O : Orientation V) (g : V.Metric) (x : X)
abbrev diskCoeff := pullback (diskIn V g).map (coeff V O)

def diskAlong : pullback (diskFiberIn V g x).map (diskCoeff V O g) ⟶
    constant (fiberDisk V g x).space (Mx V O x) :=
  (Compare.compIso (diskFiberIn V g x).map (diskIn V g).map (coeff V O)).hom ≫
    (Compare.compIso (compareFiber V g x).map (fiberIn V x).map (coeff V O)).inv ≫
    Functor.whiskerLeft (FundamentalGroupoid.map (compareFiber V g x).map.hom)
      (alongFiber V O x)

def readDisk (n : ℕ) := onCycles (P := fiberDisk V g x) (Q := diskPair V g)
  (L := constant (fiberDisk V g x).space (Mx V O x)) (K := diskCoeff V O g)
  (diskFiberIn V g x) (diskAlong V O g x) n

lemma disk_eval (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (b : cycles ℤ (diskPair V g) (diskCoeff V O g) V.rank)
    (hb : b.val.val = CupCapSpec.restrictAlong (diskIn V g).map (A := coeff V O) a.val.val)
    (z : kerAt (fiberDisk V g x) V.rank) :
    functional (fiberDisk V g x) (Mx V O x) V.rank (readDisk V O g x V.rank b).val z.val =
      functional (fiberPair V x) (Mx V O x) V.rank (readFiber V O x V.rank a.val)
        (kerMap (chainPush (compareFiber V g x)) V.rank z).val := by
  let D := fiberDisk V g x
  let F := fiberPair V x
  let j := compareFiber V g x
  let M := Mx V O x
  have he : functional D M V.rank (readDisk V O g x V.rank b).val =
      (functional F M V.rank (readFiber V O x V.rank a.val)).comp
        ((chainPush j).f V.rank).hom := by
    apply functional_ext
    intro s
    rw [LinearMap.comp_apply,push_single,functional_single,functional_single]
    change b.val.val (postcompose (diskFiberIn V g x).map s) = _
    rw [hb]
    rfl
  exact DFunLike.congr_fun he z.val

theorem disk : ThomIsoSpec.diskType.{w} := by
  intro X _ V O g hr e he a b hb
  refine ⟨disk_forward V O g e a b hb, ?_⟩
  intro h
  apply (normalized_iff V O e a).mpr
  intro x
  apply (fiberTest_iff V O e x a.val).mpr
  intro z
  let D := fiberDisk V g x
  let F := fiberPair V x
  let M := Mx V O x
  let j := compareFiber V g x
  let f := (relativeHomologyFunctor ℤ ℤ V.rank).map j
  have : IsIso f := compare_iso V g x _
  obtain ⟨y,hy⟩ := (ModuleCat.epi_iff_surjective f).mp inferInstance
    (cycleValue (ordinary ℤ ℤ F) V.rank z)
  obtain ⟨u,rfl⟩ := cycleValue_surj (ordinary ℤ ℤ D) V.rank y
  obtain ⟨c,d,hc,hd,hv⟩ := h x
  let v := fun t : relativeHomology ℤ ℤ D V.rank => image V O ℤ x ((e x).symm (f t))
  have ht := (value_iff D M V.rank (readDisk V O g x V.rank c).val v
    (by simp [v,image])).mp ⟨d,hd,hv⟩ u
  have hc' := congrArg (onH (P := D) (Q := diskPair V g)
    (K := diskCoeff V O g) (L := constant D.space M) (diskFiberIn V g x)
    (diskAlong V O g x) V.rank) hc
  have hv' := functional_cohomologous D M V.rank (readDisk V O g x V.rank c)
    (readDisk V O g x V.rank b) hc' u
  have ha : relativeCoboundary F (constant F.space M) V.rank
      (readFiber V O x V.rank a.val) = 0 := by
    rw [← readFiber_d,LinearMap.mem_ker.mp a.property,map_zero]
  exact (functional_homologous F M V.rank _ ha z (kerMap (chainPush j) V.rank u)
      (hy.symm.trans (kerMap_class (chainPush j) V.rank u))).trans
    ((disk_eval V O g x a b hb u).symm.trans (hv'.symm.trans (ht.trans
      (congrArg (fun y => image V O ℤ x ((e x).symm y)) hy))))
end Tests

section Bridge
open LocalHomology HomologicalComplex
variable {R : Type u} [CommRing R] (P : Pair.{w}) (L : System.{u,v} R P.space)
abbrev cx := cochains Compare.pairs P L
abbrev kerC (n : ℕ) := ((cx P L).sc n).g.hom.ker

lemma kerC_eq (n : ℕ) : kerC P L n = cycles R P L n := by
  change ((cx P L).d n ((ComplexShape.up ℕ).next n)).hom.ker = _
  rw [show (ComplexShape.up ℕ).next n = n+1 from (ComplexShape.up ℕ).next_eq' rfl]
  simp only [cochains,CochainComplex.of_d]
  rfl

def toKer (n : ℕ) : cycles R P L n ≃ₗ[R] kerC P L n :=
  LinearEquiv.ofEq _ _ (kerC_eq P L n).symm

lemma range_eq (n : ℕ) (x : RelativeCochain P L n) :
    x ∈ ((cx P L).sc n).f.hom.range ↔ x ∈ boundaries R P L n := by
  change x ∈ ((cx P L).d ((ComplexShape.up ℕ).prev n) n).hom.range ↔ _
  cases n with
  | zero =>
    rw [(cx P L).shape _ _ (by change _ + 1 ≠ 0; omega)]
    simp [boundaries]
  | succ n =>
    rw [show (ComplexShape.up ℕ).prev (n+1) = n from (ComplexShape.up ℕ).prev_eq' rfl]
    simp only [cochains,CochainComplex.of_d]
    rfl

def bridge (n : ℕ) : localH R P L n ≃ₗ[R] (cx P L).homology n :=
  (Submodule.Quotient.equiv _ ((cx P L).sc n).moduleCatToCycles.range (toKer P L n)
    (by
      ext z
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨x,hx⟩ := (range_eq P L n y.val).mpr hy
        exact ⟨x,Subtype.ext hx⟩
      · rintro ⟨x,rfl⟩
        let y := ((cx P L).sc n).moduleCatToCycles x
        refine ⟨(toKer P L n).symm y, ?_, (toKer P L n).apply_symm_apply _⟩
        exact (range_eq P L n _).mp ⟨x,rfl⟩)).trans
    ((cx P L).sc n).moduleCatHomologyIso.toLinearEquiv.symm

def rep (n : ℕ) (a : cycles R P L n) : (cx P L).cycles n :=
  ((cx P L).sc n).moduleCatCyclesIso.inv (toKer P L n a)

lemma rep_val (n : ℕ) (a : cycles R P L n) :
    (cx P L).iCycles n (rep P L n a) = a.val :=
  ConcreteCategory.congr_hom ((cx P L).sc n).moduleCatCyclesIso_inv_iCycles (toKer P L n a)

lemma rep_class (n : ℕ) (a : cycles R P L n) :
    (cx P L).homologyπ n (rep P L n a) = bridge P L n (Submodule.Quotient.mk a) :=
  ConcreteCategory.congr_hom ((cx P L).sc n).moduleCatCyclesIso_inv_π (toKer P L n a)

variable {P L} {Q : Pair.{w}} {K : System.{u,v} R Q.space} (f : P ⟶ Q) (a : pullback f.map K ⟶ L)

lemma bridge_natural (n : ℕ) (c : cycles R Q K n) :
    homologyMap (contra Compare.pairs f a) n (bridge Q K n (Submodule.Quotient.mk c)) =
    bridge P L n (Submodule.Quotient.mk (onCycles f a n c)) := by
  rw [← rep_class,← rep_class,← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective ((cx P L).iCycles n)).mp inferInstance
  rw [← ModuleCat.comp_apply,cyclesMap_i,ModuleCat.comp_apply,rep_val,rep_val]
  rfl
end Bridge
section Comparison
open LocalHomology HomologicalComplex Compare
variable {R : Type u} [CommRing R] {P Q : Pair.{w}}
  {L : System.{u,v} R P.space} {K : System.{u,v} R Q.space}

lemma contra_id_iso (e : pullback (𝟙 P : P ⟶ P).map L ≅ L) :
    IsIso (contra pairs (𝟙 P) (K := L) e.hom) := by
  let a := unitIso L ≪≫ e
  let b : pullback (𝟙 P : P ⟶ P).map L ⟶ L := (unitIso L).inv ≫ a.inv
  refine ⟨contra pairs (𝟙 P) (K := L) b,?_,?_⟩
  · apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    funext s
    exact ConcreteCategory.congr_hom (a.hom_inv_id_app ⟨vertex s 0⟩) (c.val s)
  · apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    funext s
    exact ConcreteCategory.congr_hom (a.inv_hom_id_app ⟨vertex s 0⟩) (c.val s)

lemma quasi_end (hh : homotopyType.{u,v,w}) (f : P ⟶ P)
    (H : ContinuousMap.Homotopy f.map.hom (𝟙 P : P ⟶ P).map.hom)
    (hs : ∀ t (x : P.subspace), H (t,x.val) ∈ P.subspace)
    (e : pullback f.map L ≅ L) :
    QuasiIso (contra pairs f (K := L) e.hom) := by
  let j := homotopyIso H L
  let b : pullback (𝟙 P : P ⟶ P).map L ≅ L := j.symm ≪≫ e
  have := contra_id_iso (P := P) (L := L) b
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (hh pairs L L f (𝟙 P) H hs n).2 b.hom
  have he : (homotopyIso H L).hom ≫ b.hom = e.hom := j.hom_inv_id_assoc _
  rw [he] at h
  rw [h]
  infer_instance

lemma contra_comp_iso {D : Pair.{w}} {N : System.{u,v} R D.space}
    (f : P ⟶ Q) (g : Q ⟶ D) (a : pullback f.map K ≅ L) (b : pullback g.map N ≅ K) :
    ∃ e : pullback (f ≫ g).map N ≅ L,
      contra pairs g (K := N) b.hom ≫ contra pairs f (K := K) a.hom =
        contra pairs (f ≫ g) (K := N) e.hom := by
  refine ⟨(compIso f.map g.map N).symm ≪≫
    Functor.isoWhiskerLeft (FundamentalGroupoid.map f.map.hom) b ≪≫ a, ?_⟩
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  funext s
  rfl

lemma retract_quasi (hh : homotopyType.{u,v,w}) (f : P ⟶ Q) (g : Q ⟶ P)
    (hg : f ≫ g = 𝟙 P)
    (H : ContinuousMap.Homotopy (g ≫ f).map.hom (𝟙 Q : Q ⟶ Q).map.hom)
    (hs : ∀ t (x : Q.subspace), H (t,x.val) ∈ Q.subspace)
    (K : System.{u,v} R Q.space) :
    QuasiIso (contra pairs f (K := K) (𝟙 _)) := by
  let L := pullback f.map K
  let a : pullback g.map L ≅ K :=
    compIso g.map f.map K ≪≫ homotopyIso H K ≪≫ (unitIso K).symm
  let A := contra pairs f (K := K) (𝟙 _)
  let B := contra pairs g (K := L) a.hom
  have hab : QuasiIso (A ≫ B) := by
    obtain ⟨e,h⟩ := contra_comp_iso (L := K) (K := L) (N := K) g f a (Iso.refl L)
    change QuasiIso (contra pairs f (K := K) (Iso.refl L).hom ≫ contra pairs g (K := L) a.hom)
    rw [h]
    exact quasi_end hh _ H hs e
  have hba : QuasiIso (B ≫ A) := by
    obtain ⟨e,h⟩ := contra_comp_iso (L := L) (K := K) (N := L) f g (Iso.refl L) a
    change QuasiIso (contra pairs g (K := L) a.hom ≫ contra pairs f (K := K) (Iso.refl L).hom)
    have hi : ∀ j : P ⟶ P, j = 𝟙 P → ∀ c : pullback j.map L ≅ L,
        QuasiIso (contra pairs j (K := L) c.hom) := by
      rintro _ rfl c
      have := contra_id_iso (P := P) (L := L) c
      infer_instance
    rw [h]
    exact hi _ hg e
  change QuasiIso A
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp hab n)
  have k := (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp hba n)
  rw [homologyMap_comp] at h k
  have := mono_of_mono (homologyMap A n) (homologyMap B n)
  have := epi_of_epi (homologyMap B n) (homologyMap A n)
  exact isIso_of_mono_of_epi _
end Comparison

section Acyclic
open LocalHomology HomologicalComplex Compare Limits
variable {R : Type u} [CommRing R] {P : Pair.{w}}

lemma null_pair (hh : homotopyType.{u,v,w}) (f : P ⟶ P)
    (hf : ∀ x, f.map x ∈ P.subspace)
    (H : ContinuousMap.Homotopy f.map.hom (𝟙 P : P ⟶ P).map.hom)
    (hs : ∀ t (x : P.subspace), H (t,x.val) ∈ P.subspace)
    (L : System.{u,v} R P.space) (n : ℕ) :
    IsZero ((cochains pairs P L).homology n) := by
  let e : pullback f.map L ≅ L := homotopyIso H L ≪≫ (unitIso L).symm
  have h := (quasiIsoAt_iff_isIso_homologyMap _ n).mp
    ((quasiIso_iff _).mp (quasi_end hh f H hs e) n)
  have he : contra pairs f (K := L) e.hom = 0 := by
    apply HomologicalComplex.Hom.ext
    funext k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    funext s
    change e.hom.app ⟨vertex s 0⟩ (c.val (postcompose f.map s)) = 0
    rw [c.property _ (fun t => hf _),map_zero]
  rw [he,homologyMap_zero] at h
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_mono (0 : (cochains pairs P L).homology n ⟶
    (cochains pairs P L).homology n)).mp (by simp)

lemma quasi_of_zero {A B C : CochainComplex (ModuleCat.{v} R) ℕ}
    {f : A ⟶ B} {g : B ⟶ C} (h : longExact f g)
    (hc : ∀ n, IsZero (C.homology n)) : QuasiIso f := by
  obtain ⟨z,e,_,_,hm,_⟩ := h
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Epi (homologyMap f n) := (e.homology_exact₂ n).epi_f ((hc n).eq_of_tgt _ _)
  have : Mono (homologyMap f n) := by
    cases n with
    | zero => exact hm 0 (by intro i; change i+1 ≠ 0; omega)
    | succ i => exact (e.homology_exact₁ i (i+1) rfl).mono_g ((hc i).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

def extendPair (U : Set P.space) (h : P.subspace ⊆ U) : P ⟶ (⟨P.space,U⟩ : Pair.{w}) :=
  ⟨𝟙 _, fun _ hx => h hx⟩

lemma quasi_forget (ht : tripleType.{u,v,w}) (L : System.{u,v} R P.space)
    (U : Set P.space) (h : P.subspace ⊆ U)
    (hc : ∀ n, IsZero ((cochains pairs (cut P U) (res P L U)).homology n)) :
    QuasiIso (contra pairs (P := P) (Q := ⟨P.space,U⟩) (K := L)
      (extendPair U h) (unitIso L).inv) := by
  have hf := quasi_of_zero (ht pairs P L U h).2 hc
  have aux : ∀ (S : Set P.space) (k : P.subspace ⊆ S), S = P.subspace ∪ U →
      QuasiIso (contra pairs (P := P) (Q := ⟨P.space,S⟩) (K := L)
        (extendPair S k) (unitIso L).inv) := by
    rintro _ k rfl
    exact hf
  exact aux U h (Set.union_eq_self_of_subset_left h).symm
end Acyclic

namespace Radial
open LocalHomology HomologicalComplex Compare
variable {P : Pair.{w}} (d : Radial P)
def middle : Pair.{w} := ⟨P.space,{y | d.size y = 1}⟩
lemma subset : d.middle.subspace ⊆ P.subspace := by
  intro y hy
  exact (d.pos y).mpr (by rw [show d.size y = 1 from hy]; norm_num)

def includeDisk : d.pair ⟶ d.middle := ⟨d.inc.map,fun _ h => h⟩

lemma fix (t : unitInterval) (y : P.space) (h : d.size y = 1) :
    d.stretch d.scale t y = y ∧ d.stretch d.invLen t y = y := by
  unfold stretch scale invLen
  simp [h,d.one]

def retract : d.middle ⟶ d.pair where
  map := d.clamp
  mapsTo := by
    intro y hy
    change d.size (d.act (d.scale y) y) = 1
    rw [d.scale_ball ⟨y,le_of_eq hy⟩, d.one]
    exact hy

abbrev shell := cut d.middle P.subspace

def projectSphere : d.shell ⟶ d.shell where
  map := d.normalize ≫ d.inc.restrict
  mapsTo := fun y _ => d.normalized_size y

lemma shell_zero (hh : homotopyType.{u,v,w}) {R : Type u} [CommRing R]
    (L : System.{u,v} R d.shell.space) (n : ℕ) :
    Limits.IsZero ((cochains pairs d.shell L).homology n) := by
  refine null_pair hh d.projectSphere (fun y => d.normalized_size y) d.sphereHom ?_ L n
  intro t x
  change d.size (d.stretch d.invLen t x.val.val) = 1
  rw [(d.fix t x.val.val x.property).2]
  exact x.property

lemma restriction_quasi (hh : homotopyType.{u,v,w}) (ht : tripleType.{u,v,w})
    {R : Type u} [CommRing R] (L : System.{u,v} R P.space) :
    QuasiIso (contra pairs d.inc (K := L) (𝟙 _)) := by
  have ha := quasi_forget (P := d.middle) ht L P.subspace d.subset
    (d.shell_zero hh (res d.middle L P.subspace))
  have hb : QuasiIso (contra pairs (P := d.pair) (Q := d.middle) d.includeDisk (K := L) (𝟙 _)) := by
    refine retract_quasi (P := d.pair) (Q := d.middle) hh d.includeDisk d.retract ?_ d.hom ?_ L
    · apply PairMap.ext
      exact d.clamp_left
    · intro t x
      change d.size (d.stretch d.scale t x.val) = 1
      rw [(d.fix t x.val x.property).1]
      exact x.property
  have he : contra pairs d.inc (K := L) (𝟙 _) =
      contra pairs (P := d.middle) (Q := P) (K := L)
        (extendPair (P := d.middle) P.subspace d.subset) (unitIso L).inv ≫
      contra pairs (P := d.pair) (Q := d.middle) d.includeDisk (K := L) (𝟙 _) := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    funext s
    rfl
  rw [he]
  infer_instance
end Radial

open HomologicalComplex LocalHomology in
lemma restriction_of_quasi {R : Type u} [CommRing R] {P Q : Pair.{w}}
    (f : P ⟶ Q) (L : System.{u,v} R Q.space)
    (h : QuasiIso (contra Compare.pairs f (K := L) (𝟙 _))) (n : ℕ) :
    let K := pullback f.map L
    ∃ E : localH R Q L n ≃ₗ[R] localH R P K n,
      ∀ c : cycles R Q L n, ∃ d : cycles R P K n,
        d.val.val = CupCapSpec.restrictAlong f.map (A := L) c.val.val ∧
        E (Submodule.Quotient.mk c) = Submodule.Quotient.mk d := by
  intro K
  let A := contra Compare.pairs f (K := L) (𝟙 _)
  have hi : IsIso (homologyMap A n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp h n)
  let E := (bridge Q L n).trans ((asIso (homologyMap A n)).toLinearEquiv.trans
    (bridge P K n).symm)
  refine ⟨E, fun c => ⟨onCycles f (K := L) (𝟙 _) n c,rfl,?_⟩⟩
  exact (bridge P K n).symm_apply_eq.mpr (bridge_natural f (K := L) (𝟙 _) n c)

lemma restriction_general (hh : LocalHomology.homotopyType.{u,v,w})
    (ht : LocalHomology.tripleType.{u,v,w}) : restrictionType.{u,v,w} := by
  intro X _ V g R _ M n L K
  exact restriction_of_quasi (diskIn V g) L
    ((totalRadial V g).restriction_quasi hh ht L) n

theorem restriction : restrictionType.{u,v,w} :=
  restriction_general LocalHomology.homotopy LocalHomology.triple

section RightBoundary
universe t
open CupCapSpec P202Specs.AlexanderWhitney
open scoped TensorProduct Simplicial
variable {R : Type u} [CommRing R] {Y : TopCat.{w}}
  {L : System.{u,v} R Y} {K : System.{u,t} R Y} {p r : ℕ}

lemma mulAt_closed_left (a : Cochain L p) (b : Cochain K r) (ha : coboundary L p a = 0) :
    coboundary (tensor L K) (p+r) (mulAt rfl b a) =
      (-1 : ℤ)^p • mulAt (by omega) (coboundary K r b) a := by
  funext s
  rw [CupCap.d_read]
  simp only [mulAt_face]
  rw [CupCap.aw_sum p r (fun f g => readFace a f s ⊗ₜ[R] readFace b g s)]
  let f := intervalInclusion 0 (p+1) (p+r+1) (by omega)
  let g := intervalInclusion (p+1) r (p+r+1) (by omega)
  have hz : readFace (coboundary L p a) f s ⊗ₜ[R] readFace b g s = 0 := by
    rw [ha]
    simp [readFace]
  rw [CupCap.read_d] at hz
  simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul'] at hz
  rw [hz, zero_add]
  simp only [mulAt, LinearMap.coe_mk, AddHom.coe_mk, CupCap.read_d, Pi.smul_apply,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul]

variable {P : Pair.{w}} {A : System.{u,v} R P.space} {B : System.{u,t} R P.space}

lemma mulH_congr (b c : cycles R P B r)
    (h : (Submodule.Quotient.mk b : localH R P B r) = Submodule.Quotient.mk c) (p : ℕ) :
    mulH A b p = mulH A c p := by
  have hb := (Submodule.Quotient.eq _).mp h
  change b.val - c.val ∈ boundaries R P B r at hb
  cases r with
  | zero =>
    change b.val - c.val = 0 at hb
    rw [show b = c from Subtype.ext (sub_eq_zero.mp hb)]
  | succ r =>
    obtain ⟨u,hu⟩ := hb
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply (Submodule.Quotient.eq _).mpr
    let t : RelativeCochain P (tensor A B) (p+r) := ⟨mulAt rfl u.val x.val.val, by
      intro s hs
      simp only [mulAt,LinearMap.coe_mk,AddHom.coe_mk]
      rw [CupCap.read_zero u.property _ hs,TensorProduct.tmul_zero]⟩
    refine ⟨(-1 : ℤ)^p • t, ?_⟩
    rw [map_zsmul]
    apply Subtype.ext
    change (-1 : ℤ)^p • coboundary (tensor A B) (p+r) (mulAt rfl u.val x.val.val) =
      mulAt rfl b.val.val x.val.val - mulAt rfl c.val.val x.val.val
    have hd : coboundary B r u.val = b.val.val - c.val.val := congrArg Subtype.val hu
    rw [mulAt_closed_left x.val.val u.val (congrArg Subtype.val (LinearMap.mem_ker.mp x.property)),hd,
      smul_smul,← pow_add,← two_mul, pow_mul]
    norm_num
    funext s
    simp only [mulAt,LinearMap.coe_mk,AddHom.coe_mk,readFace,Pi.sub_apply,map_sub,
      TensorProduct.tmul_sub]
    rfl
end RightBoundary

section Descent
open BCoverGrid ThomClass
open P202Specs.SmallChainHomology (OpenCover)
universe t z
variable {R : Type u} [CommRing R] {P Q : Pair.{w}} {ι : Type z} [LinearOrder ι]
  {A : System.{u,v} R P.space} {B : System.{u,t} R Q.space}
  {U : OpenCover P.space ι} {W : OpenCover Q.space ι} {k : ℕ}

/-- The two local lifting statements for a comparison with shift k+1.
The first is injectivity on degree zero. The second is exactness of
the mapping cone above the bottom of the shifted source. -/
structure ColumnLifts (A : System.{u,v} R P.space) (U : OpenCover P.space ι)
    (B : System.{u,t} R Q.space) (W : OpenCover Q.space ι) (k : ℕ) where
  F : ∀ p q, C A U p q →ₗ[R] C B W p (k+q+1)
  h : ∀ p q a, horizontal B W p _ (F p q a) = F (p+1) q (horizontal A U p q a)
  v : ∀ p q a, vertical B W p _ (F p q a) = F p (q+1) (vertical A U p q a)
  vanish : Vanishes B W (k+1)
  bottom : ∀ p a b, vertical A U p 0 a = 0 → F p 0 a = vertical B W p k b → a = 0
  lift : ∀ p q a b, vertical A U p (q+1) a = 0 →
    F p (q+1) a = vertical B W p (k+q+1) b →
    ∃ c d, vertical A U p q c = a ∧ F p q c - vertical B W p (k+q) d = b

namespace ColumnLifts
variable (m : ColumnLifts A U B W k)

lemma close (q p : ℕ) (c : C A U p q) (d : C B W p (k+q))
    (hc : horizontal A U p _ (vertical A U p q c) = 0)
    (hd : horizontal B W p _ (m.F p q c - vertical B W p _ d) = 0) :
    ∃ e f, horizontal A U p q e = 0 ∧ horizontal B W p (k+q) f = 0 ∧
      vertical A U p q e = vertical A U p q c ∧
      m.F p q e - vertical B W p (k+q) f = m.F p q c - vertical B W p (k+q) d := by
  induction q generalizing p with
  | zero =>
    rw [map_sub,m.h p 0 c,← ThomClass.comm B W p (k+0) d,sub_eq_zero] at hd
    have h := m.bottom (p+1) _ _ ((ThomClass.comm A U p _ c).trans hc) hd
    rw [h,map_zero] at hd
    obtain ⟨f,hf,hf'⟩ := closePrimitive B W m.vanish k (Nat.lt_succ_self _) p d
      ((ThomClass.comm B W p k d).symm.trans hd.symm)
    exact ⟨c,f,h,hf,rfl,congrArg (m.F p 0 c - ·) hf'⟩
  | succ q ih =>
    rw [map_sub,m.h,← ThomClass.comm,sub_eq_zero] at hd
    obtain ⟨u,v,hu,hv⟩ := m.lift (p+1) q _ _ ((ThomClass.comm A U p _ c).trans hc) hd
    obtain ⟨u',v',h1,h2,h3,h4⟩ := ih (p+1) u v (by
      rw [hu]; exact DFunLike.congr_fun (horizontalSquare A U p _) c) (by
      rw [hv]; exact DFunLike.congr_fun (horizontalSquare B W p _) d)
    obtain ⟨x,hx⟩ := (row A U p q u').mp h1
    obtain ⟨y,hy⟩ := (row B W p (k+q) v').mp h2
    refine ⟨c - vertical A U p q x, d - (m.F p q x - vertical B W p (k+q) y), ?_,?_,?_,?_⟩
    · rw [map_sub,← ThomClass.comm,hx,h3,hu,sub_self]
    · erw [map_sub,map_sub,m.h p q x,← ThomClass.comm B W p (k+q) y,hx,hy,h4,hv,sub_self]
    · have hs : vertical A U p (q+1) (vertical A U p q x) = 0 :=
        DFunLike.congr_fun (verticalSquare A U p q) x
      rw [map_sub,hs,sub_zero]
    · have hs : vertical B W p (k+q+1) (vertical B W p (k+q) y) = 0 :=
        DFunLike.congr_fun (verticalSquare B W p (k+q)) y
      erw [map_sub,map_sub,map_sub,m.v p q x,hs,sub_zero]
      abel

lemma closed_lift (q : ℕ) (a : C A U 0 (q+1)) (b : C B W 0 (k+q+1))
    (ha : vertical A U 0 _ a = 0) (hb : m.F 0 _ a = vertical B W 0 _ b)
    (ha' : horizontal A U 0 _ a = 0) (hb' : horizontal B W 0 _ b = 0) :
    ∃ (c : RelativeCochain P A q) (d : RelativeCochain Q B (k+q)),
      vertical A U 0 q (res A U q c) = a ∧
      m.F 0 q (res A U q c) - vertical B W 0 _ (res B W _ d) = b := by
  obtain ⟨x,y,hx,hy⟩ := m.lift 0 q a b ha hb
  obtain ⟨e,f,he,hf,h1,h2⟩ := m.close q 0 x y (hx.symm ▸ ha') (by rw [hy,hb'])
  obtain ⟨c,hc⟩ := glue A U q e he
  obtain ⟨d,hd⟩ := glue B W _ f hf
  obtain ⟨c,rfl⟩ := Bundles.Cover.restrict_surj A U q c
  obtain ⟨d,rfl⟩ := Bundles.Cover.restrict_surj B W _ d
  change res A U q c = e at hc
  change res B W _ d = f at hd
  exact ⟨c,d,by rw [hc,h1,hx],by rw [hc,hd,h2,hy]⟩

lemma exact_of_restriction (P : Pair.{w}) (A : System.{u,v} R P.space)
    (U : OpenCover P.space ι) (n : ℕ) (a : cycles R P A n)
    (h : res A U n a.val = 0) : a.val ∈ boundaries R P A n := by
  obtain ⟨p,d,_,_,hk,_,h0,hs⟩ := (LocalSmall.comparison P U A).2.2
  have hp := hk n a.val ((res_zero A U n a.val).mp h)
  cases n with
  | zero =>
    have e := h0 a.val
    rw [hp,sub_zero,LinearMap.mem_ker.mp a.property,map_zero] at e
    exact e
  | succ n =>
    have e := hs n a.val
    rw [hp,sub_zero,LinearMap.mem_ker.mp a.property,map_zero,add_zero] at e
    exact ⟨_,e.symm⟩

lemma exact_of_primitive (P : Pair.{w}) (A : System.{u,v} R P.space)
    (U : OpenCover P.space ι) (n : ℕ) (a : cycles R P A (n+1))
    (c : RelativeCochain P A n) (hc : vertical A U 0 _ (res A U n c) = res A U _ a.val) :
    a.val ∈ boundaries R P A (n+1) := by
  let b : cycles R P A (n+1) := ⟨relativeCoboundary P A n c,
    LinearMap.mem_ker.mpr ((Compare.pairs P A n).1.2.2.2.1 c)⟩
  have h : res A U (n+1) (a-b).val = 0 := by
    change res A U (n+1) (a.val - relativeCoboundary P A n c) = 0
    rw [map_sub,res_d,hc,sub_self]
  have he := exact_of_restriction P A U _ (a-b) h
  have hb : b.val ∈ boundaries R P A (n+1) := ⟨c,rfl⟩
  exact (Submodule.sub_mem_iff_left _ hb).mp he

/-- Column comparison on global classes. Compatibility only needs to be
checked on representatives and their restrictions in column zero. -/
lemma bijective (m : ColumnLifts A U B W k) (q : ℕ)
    (E : localH R P A q →ₗ[R] localH R Q B (k+q+1))
    (hE : ∀ a : cycles R P A q, ∃ b : cycles R Q B (k+q+1),
      E (Submodule.Quotient.mk a) = Submodule.Quotient.mk b ∧
      res B W _ b.val = m.F 0 q (res A U _ a.val)) :
    Function.Bijective E := by
  constructor
  · apply (injective_iff_map_eq_zero E).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b,hb,hf⟩ := hE a
    rw [hb] at hx
    have h := (Submodule.Quotient.mk_eq_zero _).mp hx
    change b.val ∈ boundaries R Q B (k+q+1) at h
    obtain ⟨d,hd⟩ := h
    have ha : vertical A U 0 q (res A U _ a.val) = 0 := by
      rw [← res_d,LinearMap.mem_ker.mp a.property,map_zero]
    have hm : m.F 0 q (res A U _ a.val) = vertical B W 0 _ (res B W _ d) := by
      rw [← hf,← res_d,hd]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change a.val ∈ boundaries R P A q
    cases q with
    | zero => exact exact_of_restriction P A U 0 a (m.bottom 0 _ _ ha hm)
    | succ q =>
      obtain ⟨c,_,hc,_⟩ := m.closed_lift q _ _ ha hm (res_h A U _ _) (res_h B W _ _)
      exact exact_of_primitive P A U q a c hc
  · intro y
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hb : m.F 0 (q+1) 0 = vertical B W 0 _ (res B W _ b.val) := by
      rw [map_zero,← res_d,LinearMap.mem_ker.mp b.property,map_zero]
    obtain ⟨c,d,hc,hd⟩ := m.closed_lift q 0 _ (map_zero _) hb (map_zero _) (res_h B W _ _)
    obtain ⟨a,ha⟩ := liftClosed A U q _ (res_h A U _ c) hc
    obtain ⟨z,hz,hf⟩ := hE a
    refine ⟨Submodule.Quotient.mk a, ?_⟩
    rw [hz]
    apply (Submodule.Quotient.eq _).mpr
    apply exact_of_primitive Q B W (k+q) (z-b) d
    change _ = res B W _ (z.val - b.val)
    rw [map_sub,hf,ha,← hd,sub_sub_cancel]
end ColumnLifts
end Descent

section PatchCup
open BCoverGrid ThomClass CupCapSpec
open P202Specs.SmallChainHomology (OpenCover)
open P202Specs.AlexanderWhitney
open Top03Specs.LocalSingular (precompose)
open Geo0702.CoverComplex.Spec (Tuple intersection)
open scoped TensorProduct

def slice {R : Type u} [CommRing R] {P : Pair.{w}} (A : System.{u,v} R P.space)
    (S : Set P.space) (n : ℕ) :
    RelativeCochain P A n →ₗ[R] relative A (patch P S) n where
  toFun a := ⟨fun s => a.val s.val, fun s h => a.property s.val h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma slice_d {R : Type u} [CommRing R] {P : Pair.{w}} (A : System.{u,v} R P.space)
    (S : Set P.space) (n : ℕ) (a : RelativeCochain P A n) :
    differential A (patch P S) n (slice A S n a) =
      slice A S (n+1) (relativeCoboundary P A n a) := by
  apply Subtype.ext
  funext s
  change _ = coboundary A n a.val s.val
  rw [Compare.coboundary_eval]
  simp only [differential,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
    Finset.sum_apply]
  rfl

variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  {R : Type u} [CommRing R] (M : System.{u,v} R X)
  (b : cycles R (punctured V) (twist V R O.system) V.rank)

def baseCover : OpenCover (ThomIsoSpec.base (X := X)).space (Chart V) where
  sets i := i.val.baseSet
  isOpen i := i.val.open_baseSet
  covers x := ⟨BOrientation.center V x,BOrientation.mem V x⟩

abbrev srcPatch (S : Set X) := relative M (patch (ThomIsoSpec.base (X := X)) S)
abbrev dstPatch (T : Set (punctured V).space) :=
  relative (target V O R M) (patch (punctured V) T)

lemma src_surj (S : Set X) (n : ℕ) :
    Function.Surjective (slice (P := ThomIsoSpec.base (X := X)) M S n) := by
  intro a
  let D := patch (ThomIsoSpec.base (X := X)) S
  obtain ⟨c,hc,_⟩ := LocalHomology.extendZero (fun s : Coord D n => s.val)
    Subtype.val_injective (fun s => Fiber (X := TopCat.of X) M s) a.val
  exact ⟨⟨c,fun _ h => (h (Top03Specs.LocalSingular.initial _)).elim⟩,Subtype.ext (funext hc)⟩

def patchCup {S : Set X} {T : Set (punctured V).space} (h : T ⊆ above V S)
    {q n : ℕ} (hn : q+V.rank=n) : srcPatch M S q →ₗ[R] dstPatch V O M T n := by
  let f := intervalInclusion 0 q n (by omega)
  let front (s : Coord (patch (punctured V) T) n) :
      Coord (patch (ThomIsoSpec.base (X := X)) S) q :=
    ⟨postcompose (projection V) (precompose f.op s.val),
      Set.range_subset_iff.mpr (fun x => h (s.property
        ⟨SimplexCategory.toTop₀.map f x,rfl⟩))⟩
  let l (s : Coord (patch (punctured V) T) n) :=
    (along (pullback (projection V) M) f s.val).symm
  let r (s : Coord (patch (punctured V) T) n) :=
    readFace b.val.val (intervalInclusion q V.rank n hn.le) s.val
  refine { toFun := fun a => ⟨fun s => l s (a.val (front s)) ⊗ₜ[R] r s, ?_⟩
           map_add' := ?_
           map_smul' := ?_ }
  · intro s hs
    dsimp only [r]
    rw [CupCap.read_zero b.val.property _ hs,TensorProduct.tmul_zero]
  · intro a c
    apply Subtype.ext
    funext s
    simp only [Submodule.coe_add, Pi.add_apply,map_add,TensorProduct.add_tmul]
  · intro t a
    apply Subtype.ext
    funext s
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,map_smul,RingHom.id_apply]
    rfl

def fullCup {q n : ℕ} (hn : q+V.rank=n) :
    RelativeCochain (ThomIsoSpec.base (X := X)) M q →ₗ[R]
      RelativeCochain (punctured V) (target V O R M) n :=
  (relMul (P := punctured V) (pullback (projection V) M) b hn).comp
    (relativePull (P := absolutePair (punctured V)) (Q := ThomIsoSpec.base (X := X))
      (L := pullback (projection V) M) (K := M) (projPair V) (𝟙 _) q)

lemma fullCup_d {q n : ℕ} (hn : q+V.rank=n) (a : RelativeCochain (ThomIsoSpec.base (X := X)) M q) :
    relativeCoboundary (punctured V) (target V O R M) n (fullCup V O M b hn a) =
      fullCup V O M b (q := q+1) (by omega) (relativeCoboundary (ThomIsoSpec.base (X := X)) M q a) := by
  subst n
  let L := pullback (projection V) M
  let u := relativePull (P := absolutePair (punctured V)) (Q := ThomIsoSpec.base (X := X))
    (L := L) (K := M) (projPair V) (𝟙 _) q a
  have e := (((Compare.pairs (absolutePair (punctured V)) L q).2
    (B := M) (projPair V)).2 (𝟙 _)).1 a
  exact (relMul_d (P := punctured V) L b q u).trans
    (congrArg (relMul (P := punctured V) L b (p := q+1) (n := q+V.rank+1) (by omega)) e)

lemma patchCup_slice {S : Set X} {T : Set (punctured V).space} (h : T ⊆ above V S)
    {q n : ℕ} (hn : q+V.rank=n) (a : RelativeCochain (ThomIsoSpec.base (X := X)) M q) :
    patchCup V O M b h hn (slice (P := ThomIsoSpec.base (X := X)) M S q a) =
      slice (target V O R M) T n (fullCup V O M b hn a) := rfl

lemma patchCup_d {S : Set X} {T : Set (punctured V).space} (h : T ⊆ above V S)
    {q n : ℕ} (hn : q+V.rank=n) (a : srcPatch M S q) :
    differential (target V O R M) (patch (punctured V) T) n (patchCup V O M b h hn a) =
      patchCup V O M b h (by omega) (differential M (patch (ThomIsoSpec.base (X := X)) S) q a) := by
  obtain ⟨c,rfl⟩ := src_surj M S q a
  rw [patchCup_slice,slice_d,slice_d,patchCup_slice,fullCup_d]

abbrev da (S : Set X) := differential M (patch (ThomIsoSpec.base (X := X)) S)
abbrev db (T : Set (punctured V).space) := differential (target V O R M) (patch (punctured V) T)

lemma shiftEq {k : ℕ} (hk : V.rank = k+1) (q : ℕ) : q+V.rank = k+q+1 := by omega

def LocalLift {k : ℕ} (hk : V.rank = k+1) {S : Set X} {T : Set (punctured V).space}
    (h : T ⊆ above V S) : Prop :=
  (∀ a d, da M S 0 a = 0 →
    patchCup V O M b h (shiftEq V hk 0) a = db V O M T k d → a = 0) ∧
  ∀ q a d, da M S (q+1) a = 0 →
    patchCup V O M b h (shiftEq V hk (q+1)) a = db V O M T (k+q+1) d →
    ∃ c f, da M S q c = a ∧
      patchCup V O M b h (shiftEq V hk q) c - db V O M T (k+q) f = d

variable [LinearOrder (Chart V)]

lemma above_inter {p : ℕ} (t : Tuple (Chart V) p) :
    intersection (chartCover V) t = above V (intersection (baseCover V) t) := by
  ext y
  change y ∈ (⋂ j, above V (t j).val.baseSet) ↔ V.proj y ∈ ⋂ j, (t j).val.baseSet
  rw [Set.mem_iInter,Set.mem_iInter]
  rfl

def gridCup {k : ℕ} (hk : V.rank = k+1) (p q : ℕ) :
    C M (baseCover V) p q →ₗ[R] C (target V O R M) (chartCover V) p (k+q+1) :=
  LinearMap.pi fun t => (patchCup V O M b (above_inter V t).le (shiftEq V hk q)).comp
    (LinearMap.proj t)

section
variable {k : ℕ} (hk : V.rank = k+1)
include hk in
lemma gridCup_h (p q : ℕ) (a : C M (baseCover V) p q) :
    horizontal (target V O R M) (chartCover V) p _ (gridCup V O M b hk p q a) =
      gridCup V O M b hk (p+1) q (horizontal M (baseCover V) p q a) := by
  simp only [horizontal,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  rfl

include hk in
lemma gridCup_v (p q : ℕ) (a : C M (baseCover V) p q) :
    vertical (target V O R M) (chartCover V) p _ (gridCup V O M b hk p q a) =
      gridCup V O M b hk p (q+1) (vertical M (baseCover V) p q a) := by
  funext t
  exact patchCup_d V O M b (above_inter V t).le (shiftEq V hk q) (a t)

end
def chartLifts {k : ℕ} (hk : V.rank = k+1)
    (hl : ∀ (i : Chart V) (S : Set X), S ⊆ i.val.baseSet →
      LocalLift V O M b hk (S := S) (T := above V S) (Set.Subset.refl _)) :
    ColumnLifts M (baseCover V) (target V O R M) (chartCover V) k := by
  have lift (p : ℕ) (t : Tuple (Chart V) p) :
      LocalLift V O M b hk (above_inter V t).le := by
    have h : ∀ (T : Set (punctured V).space) (u : T ⊆ above V (intersection (baseCover V) t)),
        T = above V (intersection (baseCover V) t) → LocalLift V O M b hk u := by
      rintro _ u rfl
      exact hl (t 0) _ (Set.iInter_subset _ 0)
    exact h _ _ (above_inter V t)
  refine ⟨gridCup V O M b hk,gridCup_h V O M b hk,gridCup_v V O M b hk,?_,?_,?_⟩
  · rw [← hk]
    exact chartVanishes V (tensor (X := TopCat.of X) M (line V O R)) (by omega)
  · intro p a d ha hd
    funext t
    exact (lift p t).1 (a t) (d t) (congrFun ha t) (congrFun hd t)
  · intro p q a d ha hd
    choose c f h1 h2 using fun t => (lift p t).2 q (a t) (d t) (congrFun ha t) (congrFun hd t)
    exact ⟨c,f,funext h1,funext h2⟩

lemma global_from_charts {k : ℕ} (hk : V.rank = k+1)
    (hl : ∀ (i : Chart V) (S : Set X), S ⊆ i.val.baseSet →
      LocalLift V O M b hk (S := S) (T := above V S) (Set.Subset.refl _))
    (q n : ℕ) (hn : q+V.rank=n)
    (E : localH R (ThomIsoSpec.base (X := X)) M q →ₗ[R]
      localH R (punctured V) (target V O R M) n)
    (hf : ∀ a : cycles R (ThomIsoSpec.base (X := X)) M q,
      ∃ d : cycles R (punctured V) (target V O R M) n,
        d.val = fullCup V O M b hn a.val ∧
        E (Submodule.Quotient.mk a) = Submodule.Quotient.mk d) :
    Function.Bijective E := by
  have hn' : n = k+q+1 := hn.symm.trans (shiftEq V hk q)
  cases hn'
  apply (chartLifts V O M b hk hl).bijective q E
  intro a
  obtain ⟨d,hd,he⟩ := hf a
  refine ⟨d,he,?_⟩
  rw [hd]
  rfl
end PatchCup

lemma product_of_chart_lifts
    (h : ∀ {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
      (k : ℕ) (hk : V.rank = k+1) (e : Lift V), (∀ x, LiftCompatible V x (e x)) →
      ∀ a : cycles ℤ (punctured V) (coeff V O) V.rank,
      normalized V O e (Submodule.Quotient.mk a) →
      ∀ (R : Type u) [CommRing R] (M : System.{u,v} R X) (i : Chart V) (S : Set X),
      S ⊆ i.val.baseSet →
      LocalLift V O M (changeCycle (reduction R V O) a) hk
        (S := S) (T := ThomClass.above V S) (Set.Subset.refl _)) :
    productType.{u,v,w} := by
  apply product_of_bijective
  intro X _ V O hr e he a ha R _ M q
  classical
  let : LinearOrder (Chart V) := linearOrderOfSTO WellOrderingRel
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let b := changeCycle (reduction R V O) a
  apply global_from_charts V O M b hk (h V O k hk e he a ha R M) q _ rfl
  intro c
  obtain ⟨d,hd,hd'⟩ := phi_formula V O R M b q c
  exact ⟨d,Subtype.ext hd,hd'⟩

section Model
open ThomClass BCoverGrid
universe t
variable {R : Type u} [CommRing R] {P Q : Pair.{w}}
  {A : System.{u,v} R P.space} {B : System.{u,t} R Q.space}
  {S : Set P.space} {T : Set Q.space}
  {P' Q' : Pair.{w}} {A' : System.{u,v} R P'.space} {B' : System.{u,t} R Q'.space}

def realizes (m : PatchModel A S P' A') (n : ℕ) (a : relative A (patch P S) n)
    (ha : differential A (patch P S) n a = 0) : cycles R P' A' n :=
  ⟨m.equiv n a,LinearMap.mem_ker.mpr (by rw [← m.commutes,ha,map_zero])⟩

def cclass (m : PatchModel A S P' A') (n : ℕ) (a : relative A (patch P S) n)
    (ha : differential A (patch P S) n a = 0) : localH R P' A' n :=
  Submodule.Quotient.mk (realizes m n a ha)

lemma cclass_surj (m : PatchModel A S P' A') (n : ℕ) (x : localH R P' A' n) :
    ∃ a ha, cclass m n a ha = x := by
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨a,ha⟩ := (m.equiv n).surjective b.val
  refine ⟨a,?_,?_⟩
  · apply (m.equiv (n+1)).injective
    rw [m.commutes,ha,LinearMap.mem_ker.mp b.property,map_zero]
  · exact congrArg Submodule.Quotient.mk (show realizes m n a _ = b from Subtype.ext ha)

lemma cclass_exact (m : PatchModel A S P' A') (n : ℕ) (a b : relative A (patch P S) (n+1))
    (ha hb) (h : cclass m _ a ha = cclass m _ b hb) :
    ∃ d, differential A (patch P S) n d = a-b := by
  have he := (Submodule.Quotient.eq _).mp h
  change m.equiv (n+1) a - m.equiv (n+1) b ∈ boundaries R P' A' (n+1) at he
  obtain ⟨d,hd⟩ := he
  refine ⟨(m.equiv n).symm d,(m.equiv _).injective ?_⟩
  rw [m.commutes,LinearEquiv.apply_symm_apply,hd,map_sub]

variable (m : PatchModel A S P' A') (l : PatchModel B T Q' B') {k : ℕ}
  (f : ∀ q, relative A (patch P S) q →ₗ[R] relative B (patch Q T) (k+q+1))

def chartIso : Prop :=
  ∀ q, ∃ E : localH R P' A' q ≃ₗ[R] localH R Q' B' (k+q+1),
    ∀ a ha, ∃ hb, E (cclass m q a ha) = cclass l _ (f q a) hb

lemma reflect_chart (h : chartIso m l f) (q : ℕ) (a d)
    (ha : differential A (patch P S) q a = 0)
    (hd : f q a = differential B (patch Q T) (k+q) d) :
    m.equiv q a ∈ boundaries R P' A' q := by
  obtain ⟨E,hE⟩ := h q
  obtain ⟨hb,he⟩ := hE a ha
  have hz : cclass m q a ha = 0 := by
    apply E.injective
    rw [he,map_zero]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change l.equiv _ (f q a) ∈ boundaries R Q' B' (k+q+1)
    exact ⟨l.equiv _ d,by rw [hd,l.commutes]⟩
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hz
  exact hm

lemma lift_chart (h : chartIso m l f)
    (hf : ∀ q c, differential B (patch Q T) _ (f q c) =
      f (q+1) (differential A (patch P S) _ c)) (q : ℕ) (a d)
    (ha : differential A (patch P S) (q+1) a = 0)
    (hd : f (q+1) a = differential B (patch Q T) (k+q+1) d) :
    ∃ c y, differential A (patch P S) q c = a ∧
      f q c - differential B (patch Q T) (k+q) y = d := by
  obtain ⟨x,hx⟩ := reflect_chart m l f h _ a d ha hd
  let z := (m.equiv q).symm x
  have hz : differential A (patch P S) q z = a := by
    apply (m.equiv _).injective
    rw [m.commutes,show m.equiv q z = x from LinearEquiv.apply_symm_apply _ _,hx]
  have hc : differential B (patch Q T) _ (d-f q z) = 0 := by
    rw [map_sub,hf,hz,hd,sub_self]
  obtain ⟨E,hE⟩ := h q
  obtain ⟨t,ht,he⟩ := cclass_surj m q (E.symm (cclass l _ _ hc))
  obtain ⟨ht',he'⟩ := hE t ht
  rw [he,LinearEquiv.apply_symm_apply] at he'
  obtain ⟨y,hy⟩ := cclass_exact l (k+q) _ _ ht' hc he'.symm
  refine ⟨z+t,y,by rw [map_add,hz,ht,add_zero],?_⟩
  rw [hy,map_add]
  abel
end Model

section CoeffEquiv
open P202Specs.SingularChains (Simplex face)
open CupCapSpec BundleOrientation
open scoped TensorProduct Simplicial
universe t
variable {R : Type u} [CommRing R] {Y : TopCat.{w}}
  (L : System.{u,v} R Y) (K : System.{u,t} R Y)
  (g : ∀ x, K.obj x) (hg : ∀ x, P202Specs.LocalOrientation.IsGenerator R (g x))
  (hp : ∀ x y (p : x ⟶ y), K.map p (g x) = g y)

def tensorBasis (x : FundamentalGroupoid Y) : L.obj x ≃ₗ[R] (tensor L K).obj x :=
  (TensorProduct.rid R (L.obj x)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl R _) (basisOf (hg x)))

lemma basis_formula (x : FundamentalGroupoid Y) (a : L.obj x) :
    tensorBasis L K g hg x a = a ⊗ₜ[R] g x := by
  simp only [tensorBasis,LinearEquiv.trans_apply,TensorProduct.rid_symm_apply]
  erw [TensorProduct.congr_tmul]
  rw [basis_one]
  rfl

def changeBasis (p : ℕ) : Cochain L p ≃ₗ[R] Cochain (tensor L K) p :=
  LinearEquiv.piCongrRight (fun s => tensorBasis L K g hg ⟨vertex s 0⟩)

include hp in
lemma read_basis {p n : ℕ} (a : Cochain L p) (f : ⦋p⦌ ⟶ ⦋n⦌) (s : Simplex Y n) :
    readFace (changeBasis L K g hg p a) f s =
      readFace a f s ⊗ₜ[R] g ⟨vertex s 0⟩ := by
  apply (along (tensor L K) f s).injective
  rw [readFace,LinearEquiv.apply_symm_apply]
  let t := Top03Specs.LocalSingular.precompose f.op s
  let j := Top03Specs.LocalSingular.simplexArrow f.op s
  change tensorBasis L K g hg ⟨vertex t 0⟩ (a t) =
    TensorProduct.map (L.map j).hom (K.map j).hom _
  rw [basis_formula,TensorProduct.map_tmul]
  change _ = along L f s ((along L f s).symm (a t)) ⊗ₜ[R] K.map j (g _)
  rw [LinearEquiv.apply_symm_apply,hp]
  rfl

include hp in
lemma changeBasis_d (p : ℕ) (a : Cochain L p) :
    coboundary (tensor L K) p (changeBasis L K g hg p a) =
      changeBasis L K g hg (p+1) (coboundary L p a) := by
  funext s
  change _ = tensorBasis L K g hg _ _
  rw [basis_formula,CupCap.d_read,CupCap.d_read]
  simp only [read_basis L K g hg hp,TensorProduct.sum_tmul,← TensorProduct.smul_tmul']

def absBasis (p : ℕ) :
    RelativeCochain (ThomProductSpec.base Y) L p ≃ₗ[R]
    RelativeCochain (ThomProductSpec.base Y) (tensor L K) p :=
  (changeBasis L K g hg p).ofSubmodules _ _ (by
    ext x
    constructor
    · intro _ _ h
      exact (h (Top03Specs.LocalSingular.initial _)).elim
    · intro _
      obtain ⟨y,rfl⟩ := (changeBasis L K g hg p).surjective x
      exact ⟨y,fun _ h => (h (Top03Specs.LocalSingular.initial _)).elim,rfl⟩)

include hp in
lemma abs_d (p : ℕ) (a : RelativeCochain (ThomProductSpec.base Y) L p) :
    relativeCoboundary (ThomProductSpec.base Y) (tensor L K) p (absBasis L K g hg p a) =
      absBasis L K g hg (p+1) (relativeCoboundary (ThomProductSpec.base Y) L p a) :=
  Subtype.ext (changeBasis_d L K g hg hp p a.val)

def cycleBasis (hp : ∀ x y (p : x ⟶ y), K.map p (g x) = g y) (p : ℕ) :
    cycles R (ThomProductSpec.base Y) L p ≃ₗ[R]
    cycles R (ThomProductSpec.base Y) (tensor L K) p :=
  (absBasis L K g hg p).ofSubmodules _ _ (by
    ext x
    obtain ⟨a,rfl⟩ := (absBasis L K g hg p).surjective x
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
    simp only [cycles,LinearMap.mem_ker,abs_d L K g hg hp,map_eq_zero_iff _ (LinearEquiv.injective _) ])

def basisH (hp : ∀ x y (p : x ⟶ y), K.map p (g x) = g y) (p : ℕ) :
    localH R (ThomProductSpec.base Y) L p ≃ₗ[R]
    localH R (ThomProductSpec.base Y) (tensor L K) p :=
  Submodule.Quotient.equiv _ _ (cycleBasis L K g hg hp p) (by
    ext x
    obtain ⟨a,rfl⟩ := (cycleBasis L K g hg hp p).surjective x
    rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
    change a.val ∈ boundaries R (ThomProductSpec.base Y) L p ↔
      absBasis L K g hg p a.val ∈ boundaries R (ThomProductSpec.base Y) (tensor L K) p
    cases p with
    | zero => exact (map_eq_zero_iff _ (absBasis L K g hg 0).injective).symm
    | succ p =>
      constructor
      · rintro ⟨b,hb⟩
        exact ⟨absBasis L K g hg p b,by rw [abs_d L K g hg hp,hb]⟩
      · rintro ⟨b,hb⟩
        obtain ⟨b,rfl⟩ := (absBasis L K g hg p).surjective b
        rw [abs_d L K g hg hp] at hb
        exact ⟨b,(absBasis L K g hg _).injective hb⟩)
end CoeffEquiv

section ModelProduct
open ThomProductSpec P202Specs.AlexanderWhitney CupCapSpec
open P202Specs.SingularChains (Simplex)
open Top03Specs.LocalSingular (precompose)
open scoped TensorProduct
universe t
variable {R : Type u} [CommRing R] {Z : TopCat.{w}} {r : ℕ}
  (L : System.{u,v} R Z) (K : System.{u,t} R Z)
  (g : ∀ x, K.obj x) (hg : ∀ x, P202Specs.LocalOrientation.IsGenerator R (g x))
  (hp : ∀ x y (p : x ⟶ y), K.map p (g x) = g y)
  (d : Split.{w} r)

def dual : Cochain (pulled K r) r := fun s =>
  weight d (postcompose (secondProjection Z (Y r)) s) •
    g ⟨vertex (postcompose (firstProjection Z (Y r)) s) 0⟩

include hp in
lemma read_dual {q : ℕ} (s : Simplex (prod Z r).space (q+r)) :
    readFace (dual K g d) (intervalInclusion q r _ le_rfl) s =
      weight d (interval (postcompose (secondProjection Z (Y r)) s) q r le_rfl) •
        g ⟨vertex (postcompose (firstProjection Z (Y r)) s) 0⟩ := by
  let f := intervalInclusion q r (q+r) le_rfl
  apply (along (pulled K r) f s).injective
  rw [readFace,LinearEquiv.apply_symm_apply,map_zsmul]
  let j := (FundamentalGroupoid.map (firstProjection Z (Y r)).hom).map
    (Top03Specs.LocalSingular.simplexArrow f.op s)
  change _ = _ • K.map j (g _)
  rw [hp]
  rfl

include hp hg in
lemma mul_dual (q : ℕ) (a : Cochain L q) :
    mulAt rfl (dual K g d) (restrictAlong (firstProjection Z (Y r)) (A := L) a) =
      ThomProductSpec.right (tensor L K) d q (changeBasis L K g hg q a) := by
  funext s
  simp only [mulAt,LinearMap.coe_mk,AddHom.coe_mk,ThomProductSpec.right,
    read_basis L K g hg hp,read_dual K g hp d,Int.cast_smul_eq_zsmul,
    TensorProduct.tmul_smul]
  rfl

def fstPair (Z : TopCat.{w}) (r : ℕ) :
    absolutePair (prod Z r) ⟶ ThomProductSpec.base Z :=
  ⟨firstProjection Z (Y r),fun _ h => h⟩

def fstCycle (r q : ℕ) :=
  onCycles (P := absolutePair (prod Z r)) (Q := ThomProductSpec.base Z)
    (L := pulled L r) (K := L) (fstPair Z r) (𝟙 _) q

include hp hg in
lemma model_product (b c : cycles R (prod Z r) (pulled K r) r)
    (hc : c.val.val = dual K g d)
    (he : (Submodule.Quotient.mk b : localH R (prod Z r) (pulled K r) r) =
      Submodule.Quotient.mk c) (q : ℕ) :
    ∃ E : localH R (ThomProductSpec.base Z) L q ≃ₗ[R]
        localH R (prod Z r) (pulled (tensor L K) r) (q+r),
      ∀ a : cycles R (ThomProductSpec.base Z) L q,
        E (Submodule.Quotient.mk a) =
          mulH (P := prod Z r) (pulled L r) b q (Submodule.Quotient.mk (fstCycle L r q a)) := by
  obtain ⟨T,hT⟩ := ThomProduct.product r d R Z (tensor L K) q
  refine ⟨(basisH L K g hg hp q).trans T,?_⟩
  intro a
  obtain ⟨x,hx,hx'⟩ := hT (cycleBasis L K g hg hp q a)
  have ha : x = mulCycles (P := prod Z r) (pulled L r) c q (fstCycle L r q a) := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hx]
    change ThomProductSpec.right (tensor L K) d q (changeBasis L K g hg q a.val.val) =
      mulAt rfl c.val.val (restrictAlong (firstProjection Z (Y r)) (A := L) a.val.val)
    rw [hc,mul_dual L K g hg hp d]
  have hmul := mulH_congr (P := prod Z r) (A := pulled L r) b c he q
  rw [ha] at hx'
  exact hx'.trans (DFunLike.congr_fun hmul.symm (Submodule.Quotient.mk (fstCycle L r q a)))
end ModelProduct

section Coordinates
open ThomClass ThomProductSpec BundleOrientation P202Specs.LocalOrientation
open Bundles.BFreeSplit HomologicalComplex
open CupCapSpec
attribute [-instance] AddCommGroup.toIntModule
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  (e : Lift V) (i : Chart V) (S : Set X) (h : S ⊆ i.val.baseSet)
  (d : Split.{w} V.rank) (R : Type u) [CommRing R]

lemma gen_local (x : S) : IsGenerator ℤ (localGen V e i S h d x) := by
  let f := (singleObjHomologySelfIso (.down ℤ) (V.rank : ℤ) integers.{w}).inv ≫
    homologyMap d.hom (V.rank : ℤ)
  have : IsIso f := (ThomProduct.identity V.rank d).1
  let j := (relativeHomologyFunctor ℤ ℤ V.rank).mapIso (toFiber V i S h x)
  let E := (ULift.moduleEquiv.symm : ℤ ≃ₗ[ℤ] ULift.{w} ℤ).trans
    ((asIso f).toLinearEquiv.trans (j.toLinearEquiv.trans (e x.val).symm))
  exact generates E

abbrev orientLine := pullback (embedBase S) (line V O R)
def localSection (x : FundamentalGroupoid S) : (orientLine V O S R).obj x :=
  image V O R x.as.val (localGen V e i S h d x.as)

lemma gen_section (x : FundamentalGroupoid S) :
    IsGenerator R (localSection V O e i S h d R x) :=
  image_gen V O R _ _ (gen_local V e i S h d x.as)

def lineChange : Change (baseLine V O S) (orientLine V O S R) :=
  reduce (pullback (embedBase S) O.system) R

lemma lineChange_section (x : FundamentalGroupoid S) :
    (lineChange V O S R).app x (sectionValue V O e i S h d x) =
      localSection V O e i S h d R x := by
  let M := O.system.obj ⟨x.as.val⟩
  let y : M := O.fiber x.as.val (localGen V e i S h d x.as)
  change unitMap R (Int.castRingHom R) M ((integralEquiv M).symm (integralEquiv M y)) =
    unitMap R (Int.castRingHom R) M y
  rw [AddEquiv.symm_apply_apply]

lemma parallel_section (he : ∀ y, LiftCompatible V y (e y)) (x y : FundamentalGroupoid S)
    (p : x ⟶ y) :
    (orientLine V O S R).map p (localSection V O e i S h d R x) =
      localSection V O e i S h d R y := by
  rw [← lineChange_section,← lineChange_section,← (lineChange V O S R).comm,
    parallel V O e i S h he d]

abbrev modelZ := pulled (baseLine V O S) V.rank
def restrictedZ (h : S ⊆ i.val.baseSet) (a : cycles ℤ (punctured V) (coeff V O) V.rank) :
    cycles ℤ (localProd V S) (modelZ V O S) V.rank :=
  onCycles (P := localProd V S) (Q := punctured V) (L := modelZ V O S) (K := coeff V O)
    (inclusion V i S h) (modelCoeff V i S (line V O ℤ) h).hom V.rank a
end Coordinates

section Coordinates
open ThomClass ThomProductSpec BundleOrientation P202Specs.LocalOrientation
open Bundles.BFreeSplit HomologicalComplex
open CupCapSpec
attribute [-instance] AddCommGroup.toIntModule
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
  (e : Lift V) (i : Chart V) (S : Set X) (h : S ⊆ i.val.baseSet)
  (d : Split.{w} V.rank) (R : Type u) [CommRing R]

open P202Specs.AlexanderWhitney
set_option maxHeartbeats 1000000
lemma integral_model (he : ∀ y, LiftCompatible V y (e y))
    (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (ha : normalized V O e (Submodule.Quotient.mk a)) :
    ∃ c : cycles ℤ (localProd V S) (modelZ V O S) V.rank,
      c.val.val = dual (baseLine V O S) (sectionValue V O e i S h d) d ∧
      (Submodule.Quotient.mk (restrictedZ V O i S h a) :
        localH ℤ (localProd V S) (modelZ V O S) V.rank) = Submodule.Quotient.mk c := by
  let T := above V S
  let m := cModel V O i S h
  let u := restrictTo V O T V.rank a.val
  obtain ⟨E,hE⟩ := productN (baseLine V O S) d V.rank (Nat.zero_add _)
  obtain ⟨w,hw⟩ := E.surjective (Submodule.Quotient.mk (restrictedZ V O i S h a))
  obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨c,hc,hc'⟩ := hE t
  refine ⟨c,?_,hw.symm.trans hc'⟩
  obtain ⟨b,hb⟩ := (m.equiv V.rank).surjective c.val
  have hu : m.equiv V.rank (u-b) ∈ boundaries ℤ (localProd V S) (modelZ V O S) V.rank := by
    rw [map_sub,hb]
    have hm := (Submodule.Quotient.eq _).mp (hw.symm.trans hc')
    exact hm
  obtain ⟨l,hl,hl'⟩ := modelBoundary V O i S h _ _ hu
  have hg := good_sub V O e T u b (good_of_normalized V O e a ha T) l hl hl'
  have han := (local_right_iff V O e i S h d t.val.val b
    ((congrArg Subtype.val hb).trans hc)).mp hg
  rw [hc]
  funext s
  unfold rightN dual
  rw [P202.AlexanderWhitney.interval_self]
  let z := postcompose (firstProjection (TopCat.of S) (Y V.rank)) s
  let f := intervalInclusion 0 0 V.rank (by omega)
  have hz : readFace t.val.val f z = sectionValue V O e i S h d ⟨vertex z 0⟩ := by
    apply (along (baseLine V O S) f z).injective
    rw [readFace, LinearEquiv.apply_symm_apply, han]
    exact (parallel V O e i S h he d _ _ _).symm
  rw [hz]

lemma change_congr {P : Pair.{w}} {A : System.{0,0} ℤ P.space}
    {B : System.{u,u} R P.space} (f : Change A B) {n : ℕ} (a c : cycles ℤ P A n)
    (he : (Submodule.Quotient.mk a : localH ℤ P A n) = Submodule.Quotient.mk c) :
    (Submodule.Quotient.mk (changeCycle f a) : localH R P B n) =
      Submodule.Quotient.mk (changeCycle f c) := by
  have h := (Submodule.Quotient.eq _).mp he
  change a.val - c.val ∈ boundaries ℤ P A n at h
  cases n with
  | zero =>
    have hz : a.val - c.val = 0 := h
    rw [show a = c from Subtype.ext (sub_eq_zero.mp hz)]
  | succ n =>
    apply (Submodule.Quotient.eq _).mpr
    obtain ⟨y,hy⟩ := h
    refine ⟨⟨coMap f y.val,by intro s hs; unfold coMap; rw [y.property s hs,map_zero]⟩,?_⟩
    apply Subtype.ext
    change coboundary B n (coMap f y.val) = coMap f a.val.val - coMap f c.val.val
    have hy' : coboundary A n y.val = a.val.val - c.val.val := congrArg Subtype.val hy
    rw [coMap_d,hy']
    funext s
    exact map_sub _ _ _

def modelChange : Change (modelZ V O S) (pulled (orientLine V O S R) V.rank) :=
  reduce (pullback (firstProjection (TopCat.of S) (Y V.rank)) (pullback (embedBase S) O.system)) R

lemma reduced_model (he : ∀ y, LiftCompatible V y (e y))
    (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (ha : normalized V O e (Submodule.Quotient.mk a)) :
    ∃ c : cycles R (localProd V S) (pulled (orientLine V O S R) V.rank) V.rank,
      c.val.val = dual (orientLine V O S R) (localSection V O e i S h d R) d ∧
      (Submodule.Quotient.mk (changeCycle (modelChange V O S R) (restrictedZ V O i S h a)) :
        localH R (localProd V S) (pulled (orientLine V O S R) V.rank) V.rank) =
          Submodule.Quotient.mk c := by
  obtain ⟨c,hc,hc'⟩ := integral_model V O e i S h d he a ha
  refine ⟨changeCycle (modelChange V O S R) c,?_,change_congr R _ _ _ hc'⟩
  change coMap (modelChange V O S R) c.val.val = _
  rw [hc]
  funext s
  unfold coMap dual
  rw [map_zsmul,← lineChange_section]
  rfl

variable (M : System.{u,v} R X)
def baseIn (S : Set X) : ThomProductSpec.base (TopCat.of S) ⟶ ThomIsoSpec.base (X := X) :=
  ⟨embedBase S,fun _ h => h.elim⟩

def baseModel : PatchModel (P := ThomIsoSpec.base (X := X)) M S
    (ThomProductSpec.base (TopCat.of S)) (pullback (embedBase S) M) :=
  chartModel M (baseIn S) (Homeomorph.refl S) (fun _ => rfl) (fun _ h => h.elim) (Iso.refl _)

abbrev dstModel (h : S ⊆ i.val.baseSet) :=
  modelOn V i S (tensor (X := TopCat.of X) M (line V O R)) h

include d in
lemma chart_product (he : ∀ y, LiftCompatible V y (e y))
    (a : cycles ℤ (punctured V) (coeff V O) V.rank)
    (ha : normalized V O e (Submodule.Quotient.mk a)) (q n : ℕ) (hn : q+V.rank=n) :
    ∃ E : localH R (ThomProductSpec.base (TopCat.of S)) (pullback (embedBase S) M) q ≃ₗ[R]
      localH R (localProd V S) (pulled (tensor (pullback (embedBase S) M)
        (orientLine V O S R)) V.rank) n,
    ∀ u hu, ∃ hd, E (cclass (baseModel S R M) q u hu) =
      cclass (dstModel V O i S R M h) n
        (patchCup V O M (changeCycle (reduction R V O) a) (S := S) (T := above V S)
          (Set.Subset.refl _) hn u) hd := by
  subst n
  let L := pullback (embedBase S) M
  let b := changeCycle (modelChange V O S R) (restrictedZ V O i S h a)
  obtain ⟨c,hc,hc'⟩ := reduced_model V O e i S h d R he a ha
  obtain ⟨E,hE⟩ := model_product L (orientLine V O S R) (localSection V O e i S h d R)
    (gen_section V O e i S h d R) (parallel_section V O e i S h d R he) d b c hc hc' q
  refine ⟨E,?_⟩
  intro u hu
  let v := patchCup V O M (changeCycle (reduction R V O) a) (S := S) (T := above V S)
    (Set.Subset.refl _) rfl u
  have hd : db V O M (above V S) (q+V.rank) v = 0 := by
    unfold db v
    rw [patchCup_d,hu,map_zero]
  let z := realizes (baseModel S R M) q u hu
  refine ⟨hd,(hE z).trans ?_⟩
  have hz : mulCycles (P := localProd V S) (pulled L V.rank) b q (fstCycle L V.rank q z) =
      realizes (dstModel V O i S R M h) _ v hd := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    rfl
  exact congrArg Submodule.Quotient.mk hz
end Coordinates

open ThomClass in
theorem product : productType.{u,v,w} := by
  apply product_of_chart_lifts
  intro X _ V O k hk e he a ha R _ M i S h
  obtain ⟨d⟩ := ThomProduct.splitting.{w} V.rank
  let b := changeCycle (reduction R V O) a
  let m := baseModel S R M
  let l := dstModel V O i S R M h
  let f := fun q => patchCup V O M b (S := S) (T := above V S)
    (Set.Subset.refl _) (shiftEq V hk q)
  have hi : chartIso (k := k) m l f := fun q =>
    chart_product V O e i S h d R M he a ha q _ (shiftEq V hk q)
  constructor
  · intro u y hu hy
    have hz : m.equiv 0 u = 0 := reflect_chart m l f hi 0 u y hu hy
    exact (m.equiv 0).injective (hz.trans (map_zero _).symm)
  · exact lift_chart m l f hi (fun q u =>
      patchCup_d V O M b (S := S) (T := above V S) (Set.Subset.refl _) (shiftEq V hk q) u)
end JointTopology.ThomIso
