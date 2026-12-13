import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFrameAffine
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import Mathlib.RingTheory.Localization.BaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
import Mathlib.Algebra.Module.Shrink
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OpenDirectImageMate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaHomParam
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaParamChartMaps

open AlgebraicGeometry CategoryTheory
open Specs.GeoVolumeTwo.EtaHomParam
open scoped TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.EtaParamChartMaps
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
variable {R : CommRingCat.{u}} {C : Charts R} {Y : Over (Spec R)}
  {D E G : Test C Y} (A B : System C Y)

/- The iterated tensor source starts at the scalar system. Currying identifies its
linear maps with the specified families, also in arity zero. -/
def tensorEquiv (a : Arrow E D) :
    letI := a.f.appTop.hom.toAlgebra
    E.ring ⊗[D.ring] (A.obj D ⊗[D.ring] B.obj D) ≃ₗ[E.ring]
      (A.obj E ⊗[E.ring] B.obj E) := by
  letI := a.f.appTop.hom.toAlgebra
  letI := Module.compHom (A.obj E) a.f.appTop.hom
  letI := Module.compHom (B.obj E) a.f.appTop.hom
  letI : IsScalarTower D.ring E.ring (A.obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower D.ring E.ring (B.obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (TensorProduct.AlgebraTensorModule.distribBaseChange D.ring E.ring _ _).trans
    (TensorProduct.congr (A.bc a).equiv (B.bc a).equiv)

def tensorTr (a : Arrow E D) :
    letI := a.f.appTop.hom.toAlgebra
    letI := Module.compHom (A.obj E ⊗[E.ring] B.obj E) a.f.appTop.hom
    (A.obj D ⊗[D.ring] B.obj D) →ₗ[D.ring] (A.obj E ⊗[E.ring] B.obj E) := by
  letI := a.f.appTop.hom.toAlgebra
  letI := Module.compHom (A.obj E ⊗[E.ring] B.obj E) a.f.appTop.hom
  letI : IsScalarTower D.ring E.ring (A.obj E ⊗[E.ring] B.obj E) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact ((tensorEquiv A B a).toLinearMap.restrictScalars D.ring).comp
    (TensorProduct.mk D.ring E.ring _ 1)

@[simp] lemma tensorTr_tmul (a : Arrow E D) (x : A.obj D) (y : B.obj D) :
    tensorTr A B a (x ⊗ₜ[D.ring] y) = A.tr a x ⊗ₜ[E.ring] B.tr a y := by
  letI := a.f.appTop.hom.toAlgebra
  change tensorEquiv A B a (1 ⊗ₜ[D.ring] (x ⊗ₜ[D.ring] y)) = _
  simp [tensorEquiv]

attribute [local instance] System.finite System.proj

def tensorSys : System C Y where
  obj D := ModuleCat.of D.ring (A.obj D ⊗[D.ring] B.obj D)
  finite D := by change Module.Finite D.ring (A.obj D ⊗[D.ring] B.obj D); infer_instance
  proj D := by change Module.Projective D.ring (A.obj D ⊗[D.ring] B.obj D); infer_instance
  tr a := tensorTr A B a
  bc {E D} a := by
    letI := a.f.appTop.hom.toAlgebra
    letI := Module.compHom (A.obj E ⊗[E.ring] B.obj E) a.f.appTop.hom
    letI : IsScalarTower D.ring E.ring (A.obj E ⊗[E.ring] B.obj E) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    exact IsBaseChange.of_equiv (f := tensorTr A B a) (tensorEquiv A B a) (fun _ => rfl)
  identity D x := by
    change tensorTr A B (Arrow.id D) x = x
    induction x using TensorProduct.inductionOn with
    | tmul x y => rw [tensorTr_tmul, A.identity, B.identity]
    | add x y hx hy => rw [map_add, hx, hy]
  compose g f x := by
    change tensorTr A B (g.comp f) x = tensorTr A B g (tensorTr A B f x)
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [tensorTr_tmul, A.compose, B.compose]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

def scalarSys (C : Charts R) (Y : Over (Spec R)) : System C Y where
  obj D := ModuleCat.of D.ring D.ring
  finite D := by change Module.Finite D.ring D.ring; infer_instance
  proj D := by change Module.Projective D.ring D.ring; infer_instance
  tr {E D} a := by
    letI := a.f.appTop.hom.toAlgebra
    exact Algebra.linearMap D.ring E.ring
  bc {E D} a := by
    letI := a.f.appTop.hom.toAlgebra
    exact IsBaseChange.linearMap D.ring E.ring
  identity D x := by change (𝟙 D.V : D.V ⟶ D.V).appTop x = x; simp
  compose g f x := by
    change (g.f ≫ f.f).appTop x = g.f.appTop (f.f.appTop x)
    rw [Scheme.Hom.comp_appTop]; rfl

def productSys : List (System C Y) → System C Y
  | [] => scalarSys C Y
  | A :: L => tensorSys A (productSys L)

def curryAt (D : Test C Y) : (L : List (System C Y)) →
    ((productSys L).obj D →ₗ[D.ring] B.obj D) ≃ₗ[D.ring] Curried B D L
  | [] => LinearMap.ringLmapEquivSelf _ _ _
  | A :: L =>
    (TensorProduct.lift.equiv (RingHom.id D.ring) (A.obj D) ((productSys L).obj D) (B.obj D)).symm.trans
      ((LinearEquiv.refl D.ring (A.obj D)).arrowCongr (curryAt D L))

lemma tr_smul (a : Arrow E D) (r : D.ring) (x : B.obj D) :
    B.tr a (r • x) = a.f.appTop r • B.tr a x := by
  letI := Module.compHom (B.obj E) a.f.appTop.hom
  exact (B.tr a).map_smul r x

lemma curry_compat (a : Arrow E D) (L : List (System C Y))
    (x : (productSys L).obj D →ₗ[D.ring] B.obj D)
    (y : (productSys L).obj E →ₗ[E.ring] B.obj E) :
    Compatible B a L (curryAt B D L x) (curryAt B E L y) ↔
    ∀ z, B.tr a (x z) = y ((productSys L).tr a z) := by
  induction L with
  | nil =>
    change B.tr a (x (1 : D.ring)) = y (1 : E.ring) ↔
      ∀ z : D.ring, B.tr a (x z) = y (a.f.appTop z)
    constructor
    · intro h z
      have hx : x z = z • x (1 : D.ring) := by
        rw [← map_smul]; exact congrArg x (mul_one z).symm
      rw [hx, tr_smul, h, ← map_smul]
      exact congrArg y (mul_one (a.f.appTop z))
    · intro h
      simpa only [map_one] using h 1
  | cons A L ih =>
    let x' : A.obj D ⊗[D.ring] (productSys L).obj D →ₗ[D.ring] B.obj D := x
    let y' : A.obj E ⊗[E.ring] (productSys L).obj E →ₗ[E.ring] B.obj E := y
    change (∀ z : A.obj D, Compatible B a L
      (curryAt B D L (TensorProduct.curry x' z))
      (curryAt B E L (TensorProduct.curry y' (A.tr a z)))) ↔
      ∀ z, B.tr a (x' z) = y' (tensorTr A (productSys L) a z)
    simp only [ih, TensorProduct.curry_apply]
    constructor
    · intro h z
      induction z using TensorProduct.inductionOn with
      | tmul u v => rw [tensorTr_tmul]; exact h u v
      | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]
    · intro h u v
      simpa only [tensorTr_tmul] using h (u ⊗ₜ[D.ring] v)

def curryFamily (L : List (System C Y)) (T : Over Y.left) :
    Family (productSys L) B T ≃ Multi B L T where
  toFun m :=
    { val := fun D l => curryAt B D L (m.val D l)
      compat := fun a l k h => (curry_compat B a L _ _).mpr (m.compat a l k h) }
  invFun m :=
    { val := fun D l => (curryAt B D L).symm (m.val D l)
      compat := by
        intro E D a l k h
        apply (curry_compat B a L _ _).mp
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact m.compat a l k h }
  left_inv := by
    rintro ⟨v,h⟩
    simp only [LinearEquiv.symm_apply_apply]
  right_inv := by
    rintro ⟨v,h⟩
    simp only [LinearEquiv.apply_symm_apply]

theorem multiOfLinear (b : System C Y → Bundle Y)
    (h : ∀ A B, Comparison A B (b A) (b B)) (L : List (System C Y)) :
    ∀ B, MultiComparison B L (b (productSys L)) (b B) := by
  intro B
  obtain ⟨e,he⟩ := h (productSys L) B
  refine ⟨fun T => (e T).trans (curryFamily B L T), ?_⟩
  intro T U f m D l
  exact congrArg (curryAt B D L) (he f m D l)

open EtaHomParam CategoryTheory.Limits
/- Descent for morphisms over an arbitrary scheme. The intersections in an
affine cover need not be affine, so equality there is tested on another affine cover. -/
section Descent
variable {X Z : Scheme.{u}} {P Q : X.Modules} {p : Z ⟶ X}

lemma along_ext {ι : Type*} {W : ι → Scheme.{u}} (f : ∀ i, W i ⟶ Z)
    [∀ i, IsOpenImmersion (f i)] (hc : ⊤ ≤ ⨆ i, area (f i))
    {b c : along p P Q} (h : ∀ i, transfer (f i) rfl b = transfer (f i) rfl c) :
    b = c := by
  have ex := glueAlong (P := P) (Q := Q) p f (fun i => f i ≫ p) (fun i => rfl) hc
    (fun i => transfer (f i) rfl b) (by
      intro i j
      let g := pullback.fst (f i) (f j)
      let k := pullback.snd (f i) (f j)
      have e : g ≫ f i = k ≫ f j := pullback.condition
      refine ⟨_,g,k,inferInstance,inferInstance,e, g ≫ f i ≫ p,rfl,?_,
        area_overlap _ _,?_⟩
      · rw [← Category.assoc, ← e, Category.assoc]
      · rw [transfer_comp, transfer_comp]
        exact transfer_congr e b)
  exact ex.unique (fun _ => rfl) (fun i => (h i).symm)

lemma affine_ext {b c : along p P Q}
    (h : ∀ (V : Scheme.{u}) (_ : IsAffine V) (g : V ⟶ Z),
      transfer g rfl b = transfer g rfl c) : b = c := by
  let U := Z.affineOpenCover
  refine along_ext U.openCover.f ?_ ?_
  · simp only [area, Scheme.Hom.image_top_eq_opensRange, U.openCover.iSup_opensRange, le_refl]
  · intro i
    exact h (Spec (U.X i)) inferInstance (U.f i)

/-- A covering sieve of affine tests of Z. -/
structure BasisTests (Z : Scheme.{u}) where
  good {V : Scheme.{u}} : (V ⟶ Z) → Prop
  stable {V W : Scheme.{u}} {g : V ⟶ Z} : good g → ∀ f : W ⟶ V, good (f ≫ g)
  cover (W : Scheme.{u}) (g : W ⟶ Z) :
    ⊤ ≤ ⨆ i : {U : W.affineOpens // good (U.val.ι ≫ g)}, area i.val.val.ι

variable (H : BasisTests Z)

abbrev BasisTests.Index (H : BasisTests Z) {W : Scheme.{u}} (g : W ⟶ Z) :=
  {U : W.affineOpens // H.good (U.val.ι ≫ g)}

abbrev BasisTests.inc {H : BasisTests Z} {W : Scheme.{u}} {g : W ⟶ Z}
    (i : H.Index g) := i.val.val.ι

structure LocalMaps (p : Z ⟶ X) (P Q : X.Modules) where
  val {V : Scheme.{u}} (g : V ⟶ Z) : IsAffine V → H.good g → along (g ≫ p) P Q
  compat {V W : Scheme.{u}} (g : V ⟶ Z) (f : W ⟶ V)
    (hv : IsAffine V) (hw : IsAffine W) (hg : H.good g) :
    transfer f (Category.assoc f g p).symm (val g hv hg) =
      val (f ≫ g) hw (H.stable hg f)

variable {H}
lemma LocalMaps.at_map (m : LocalMaps H p P Q) {V W : Scheme.{u}}
    (g : V ⟶ Z) (f : W ⟶ V) (hv : IsAffine V) (hw : IsAffine W) (hg : H.good g)
    (k : W ⟶ Z) (e : f ≫ g = k) (hk : H.good k) :
    transfer f (show f ≫ g ≫ p = k ≫ p by rw [← Category.assoc,e]) (m.val g hv hg) =
      m.val k hw hk := by
  subst k
  exact m.compat g f hv hw hg

lemma LocalMaps.overlap (m : LocalMaps H p P Q) {V W U : Scheme.{u}}
    (g : V ⟶ Z) (k : W ⟶ Z) (hv : IsAffine V) (hw : IsAffine W)
    (hg : H.good g) (hk : H.good k)
    (i : U ⟶ V) (j : U ⟶ W) (e : i ≫ g = j ≫ k)
    {r : U ⟶ X} (hi : i ≫ g ≫ p = r) (hj : j ≫ k ≫ p = r) :
    transfer i hi (m.val g hv hg) = transfer j hj (m.val k hw hk) := by
  apply affine_ext
  intro L hl f
  rw [transfer_comp, transfer_comp]
  have ef : (f ≫ i) ≫ g = (f ≫ j) ≫ k := by simp only [Category.assoc,e]
  suffices ∀ (s : L ⟶ X) (a : (f ≫ i) ≫ g ≫ p = s) (b : (f ≫ j) ≫ k ≫ p = s),
      transfer (f ≫ i) a (m.val g hv hg) = transfer (f ≫ j) b (m.val k hw hk) by
    apply this
  intro s a b
  have es : s = ((f ≫ j) ≫ k) ≫ p := b.symm.trans (Category.assoc _ _ _).symm
  cases es
  exact (m.at_map g _ hv hl hg _ ef (H.stable hk _)).trans (m.compat k _ hw hl hk).symm

theorem LocalMaps.descend (m : LocalMaps H p P Q) :
    ∃! b : along p P Q, ∀ {V : Scheme.{u}} (g : V ⟶ Z) (hv : IsAffine V) (hg : H.good g),
      transfer g rfl b = m.val g hv hg := by
  let J := H.Index (𝟙 Z)
  let f (i : J) := i.val.val.ι
  have hg (i : J) : H.good (f i) := by
    have h := i.property
    rw [Category.comp_id] at h
    exact h
  obtain ⟨b,hb,hu⟩ := glueAlong (P := P) (Q := Q) p f (fun i => f i ≫ p)
    (fun i => rfl) (H.cover Z (𝟙 Z)) (fun i => m.val (f i) i.val.property (hg i)) (by
      intro i j
      let a := pullback.fst (f i) (f j)
      let d := pullback.snd (f i) (f j)
      have e : a ≫ f i = d ≫ f j := pullback.condition
      have h : d ≫ f j ≫ p = a ≫ f i ≫ p := by rw [← Category.assoc, ← e, Category.assoc]
      exact ⟨_,a,d,inferInstance,inferInstance,e,_,rfl,h,area_overlap _ _,
        m.overlap _ _ _ _ _ _ a d e rfl h⟩)
  refine ⟨b, ?_, fun c hc => hu c (fun i => hc _ _ _)⟩
  intro V g hv hg'
  let u (i : J) := pullback.fst g (f i)
  refine along_ext u ?_ ?_
  · have hc : ⨆ i, area (f i) = ⊤ := top_le_iff.mp (H.cover Z (𝟙 Z))
    simp only [u, area, Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_pullbackFst,
      ← Scheme.Hom.preimage_iSup] at hc ⊢
    rw [hc]
    exact le_rfl
  · intro i
    let d := pullback.snd g (f i)
    have e : u i ≫ g = d ≫ f i := pullback.condition
    have h : d ≫ f i ≫ p = u i ≫ g ≫ p := by rw [← Category.assoc, ← e, Category.assoc]
    rw [m.overlap g (f i) hv i.val.property hg' (hg i) (u i) d e rfl h,
      ← hb i, transfer_comp, transfer_comp]
    exact transfer_congr e b
end Descent

/- The projective line over Y is a pullback. A lift of a chart test to T
therefore specifies a point of the line after base change to T. -/
structure LineSquare (Y : Over (Spec R)) where
  q : (line Y.left).left ⟶ (line (Spec R)).left
  pb : IsPullback q (line Y.left).hom (line (Spec R)).hom Y.hom

lemma square_exists (C : Charts R) (Y : Over (Spec R)) : Nonempty (LineSquare Y) := by
  obtain ⟨C'⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts Y.left 1
  obtain ⟨_,q,_,_,_,_,h,_⟩ := SchemeFoundations.RelativeProjectiveSpace.baseChange Y.hom 1 C C'
  exact ⟨q,h⟩

namespace LineSquare
variable (s : LineSquare Y) {T U : Over Y.left}

def pt (D : Test C Y) := s.pb.lift D.p D.t D.w

lemma pt_map (a : Arrow E D) : a.f ≫ s.pt D = s.pt E := by
  apply s.pb.hom_ext
  · rw [Category.assoc,pt,pt,s.pb.lift_fst,s.pb.lift_fst,a.p]
  · rw [Category.assoc,pt,pt,s.pb.lift_snd,s.pb.lift_snd,a.t]

abbrev Z (T : Over Y.left) := pullback (line Y.left).hom T.hom
abbrev π (T : Over Y.left) := pullback.fst (line Y.left).hom T.hom
abbrev σ (T : Over Y.left) := pullback.snd (line Y.left).hom T.hom

def hit (l : Lift D T) : D.V ⟶ Z T :=
  pullback.lift (s.pt D) l.val ((s.pb.lift_snd _ _ _).trans l.property.symm)

lemma hit_fst (l : Lift D T) : s.hit l ≫ π T = s.pt D := pullback.lift_fst _ _ _
lemma hit_snd (l : Lift D T) : s.hit l ≫ σ T = l.val := pullback.lift_snd _ _ _

lemma hit_map (a : Arrow E D) (l : Lift D T) (k : Lift E T) (e : a.f ≫ l.val = k.val) :
    a.f ≫ s.hit l = s.hit k := by
  apply pullback.hom_ext
  · change (a.f ≫ s.hit l) ≫ π T = _ ≫ π T
    rw [Category.assoc,hit_fst,hit_fst,pt_map]
  · change (a.f ≫ s.hit l) ≫ σ T = _ ≫ σ T
    rw [Category.assoc,hit_snd,hit_snd,e]

lemma hit_post (f : T ⟶ U) (l : Lift D T) :
    s.hit l ≫ onLine f = s.hit (post f l) := by
  apply pullback.hom_ext
  · rw [Category.assoc,onLine,pullback.lift_fst]
    exact (s.hit_fst l).trans (s.hit_fst _).symm
  · rw [Category.assoc,onLine,pullback.lift_snd,← Category.assoc]
    change (s.hit l ≫ σ T) ≫ f.left = s.hit (post f l) ≫ σ U
    rw [hit_snd,hit_snd]; rfl

def tests (C : Charts R) (T : Over Y.left) : BasisTests (Z T) where
  good g := ∃ i, ⊤ ≤ (g ≫ π T ≫ s.q) ⁻¹ᵁ C.opens i
  stable := by
    rintro V W g ⟨i,hi⟩ f
    exact ⟨i, fun x _ => hi (show f x ∈ (⊤ : V.Opens) from trivial)⟩
  cover W g := by
    intro x _
    have hx : (g ≫ π T ≫ s.q) x ∈ ⨆ i, C.opens i := by rw [C.cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V,hV,hxV,hle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens
      (show x ∈ (g ≫ π T ≫ s.q) ⁻¹ᵁ C.opens i from hi)
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨⟨⟨V,hV⟩,i,?_⟩,?_⟩
    · exact fun y _ => hle y.property
    · simpa only [area, Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι] using hxV

def chart {V : Scheme.{u}} (g : V ⟶ Z T) (hv : IsAffine V)
    (h : (s.tests C T).good g) : Test C Y where
  V := V
  affine := hv
  p := g ≫ π T ≫ s.q
  i := Classical.choose h
  inside := Classical.choose_spec h
  t := g ≫ σ T ≫ T.hom
  w := by rw [Category.assoc,Category.assoc,s.pb.w,← Category.assoc (π T),
    show π T ≫ (line Y.left).hom = σ T ≫ T.hom from pullback.condition,Category.assoc,Category.assoc,Category.assoc]

lemma chart_pt {V : Scheme.{u}} (g : V ⟶ Z T) (hv : IsAffine V)
    (h : (s.tests C T).good g) : g ≫ π T = s.pt (s.chart g hv h) := by
  apply s.pb.hom_ext
  · rw [pt,s.pb.lift_fst,Category.assoc]; rfl
  · rw [pt,s.pb.lift_snd,Category.assoc,
      show π T ≫ (line Y.left).hom = σ T ≫ T.hom from pullback.condition]
    rfl

def chartLift {V : Scheme.{u}} (g : V ⟶ Z T) (hv : IsAffine V)
    (h : (s.tests C T).good g) : Lift (s.chart g hv h) T :=
  ⟨g ≫ σ T, Category.assoc _ _ _⟩

lemma chart_hit {V : Scheme.{u}} (g : V ⟶ Z T) (hv : IsAffine V)
    (h : (s.tests C T).good g) : s.hit (s.chartLift g hv h) = g := by
  apply pullback.hom_ext
  · exact (s.hit_fst _).trans (s.chart_pt g hv h).symm
  · exact s.hit_snd _

lemma hit_good (l : Lift D T) : (s.tests C T).good (s.hit l) := by
  refine ⟨D.i,?_⟩
  rw [← Category.assoc,hit_fst,pt,s.pb.lift_fst]
  exact D.inside

variable {A B} {P Q : (line Y.left).left.Modules}

structure Reader (A B : System C Y) (P Q : (line Y.left).left.Modules) where
  read (D : Test C Y) (r : D.V ⟶ (line Y.left).left) :
    r = s.pt D → (A.obj D →ₗ[D.ring] B.obj D) ≃ along r P Q
  natural {E D : Test C Y} (a : Arrow E D)
    {r : D.V ⟶ (line Y.left).left} {r' : E.V ⟶ (line Y.left).left}
    (h : r = s.pt D) (h' : r' = s.pt E) (w : a.f ≫ r = r')
    (x : A.obj D →ₗ[D.ring] B.obj D) (y : A.obj E →ₗ[E.ring] B.obj E) :
    transfer a.f w (read D r h x) = read E r' h' y ↔
      ∀ z, B.tr a (x z) = y (A.tr a z)

variable {s} (d : s.Reader A B P Q)

set_option maxHeartbeats 150000
def Reader.localMaps (m : Family A B T) : LocalMaps (s.tests C T) (π T) P Q where
  val g hv h := d.read (s.chart (C := C) g hv h) (g ≫ π T) (s.chart_pt (C := C) g hv h) (m.val (s.chart (C := C) g hv h) (s.chartLift (C := C) g hv h))
  compat g f hv hw h := by
    let a : Arrow (s.chart (f ≫ g) hw ((s.tests C T).stable h f)) (s.chart g hv h) :=
      ⟨f,(Category.assoc _ _ _).symm,(Category.assoc _ _ _).symm⟩
    let k := s.chartLift (C := C) (f ≫ g) hw ((s.tests C T).stable h f)
    let l := s.chartLift (C := C) g hv h
    exact (d.natural a (s.chart_pt g hv h) (s.chart_pt _ _ _) (Category.assoc f g (π T)).symm (m.val _ l) (m.val _ k)).mpr
      (m.compat a l k (Category.assoc _ _ _).symm)

def Reader.eval (b : Maps P Q T) : Family A B T where
  val D l := (d.read D _ rfl).symm (transfer (s.hit l) (s.hit_fst l) b)
  compat a l k h := by
    apply (d.natural a rfl rfl (s.pt_map a) _ _).mp
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,transfer_comp]
    exact transfer_congr (s.hit_map a l k h) b

lemma Reader.eval_post (f : T ⟶ U) (b : Maps P Q U) (D : Test C Y) (l : Lift D T) :
    (d.eval (specialize f b)).val D l = (d.eval b).val D (post f l) := by
  change (d.read D _ rfl).symm _ = (d.read D _ rfl).symm _
  apply congrArg (d.read D _ rfl).symm
  rw [specializes,transfer_comp]
  exact transfer_congr (s.hit_post f l) b

lemma Reader.local_eval (b : Maps P Q T) {V : Scheme.{u}} (g : V ⟶ Z T) (hv : IsAffine V)
    (h : (s.tests C T).good g) :
    (d.localMaps (d.eval b)).val g hv h = transfer g rfl b := by
  let D := s.chart g hv h
  let l := s.chartLift g hv h
  have w : (Arrow.id D).f ≫ s.pt D = g ≫ π T :=
    (Category.id_comp _).trans (s.chart_pt g hv h).symm
  have he := (d.natural (Arrow.id D) rfl (s.chart_pt g hv h) w
    ((d.eval b).val D l) ((d.eval b).val D l)).mpr (by
      intro z
      rw [B.identity,A.identity])
  change transfer _ _ (d.read D _ rfl ((d.read D _ rfl).symm _)) = _ at he
  rw [Equiv.apply_symm_apply,transfer_comp] at he
  exact he.symm.trans (transfer_congr ((Category.id_comp _).trans (s.chart_hit g hv h)) b)

lemma Reader.eval_inj (T : Over Y.left) : Function.Injective (d.eval (T := T)) := by
  intro b c h
  exact (d.localMaps (d.eval b)).descend.unique
    (fun g hv hg => (d.local_eval b g hv hg).symm)
    (by rw [h]; exact fun g hv hg => (d.local_eval c g hv hg).symm)

lemma Reader.eval_surj (T : Over Y.left) : Function.Surjective (d.eval (T := T)) := by
  intro m
  obtain ⟨b,hb,_⟩ := (d.localMaps m).descend
  refine ⟨b,?_⟩
  suffices (d.eval b).val = m.val by
    generalize d.eval b = n at this ⊢
    cases n; cases m; congr
  funext D l
  let g := s.hit l
  let h := s.hit_good l
  let E := s.chart g D.affine h
  let k := s.chartLift g D.affine h
  have hp : g ≫ π T ≫ s.q = D.p := by rw [← Category.assoc,s.hit_fst l,pt,s.pb.lift_fst]
  have ht : g ≫ σ T ≫ T.hom = D.t := by rw [← Category.assoc,s.hit_snd l,l.property]
  let a : Arrow D E := ⟨𝟙 _,(Category.id_comp _).trans hp,(Category.id_comp _).trans ht⟩
  have ha : a.f ≫ k.val = l.val := (Category.id_comp _).trans (s.hit_snd l)
  have w : a.f ≫ g ≫ π T = s.pt D := (Category.id_comp _).trans (s.hit_fst l)
  have he := (d.natural a (s.chart_pt g D.affine h) rfl w (m.val E k) (m.val D l)).mpr
    (m.compat a k l ha)
  change transfer a.f w ((d.localMaps m).val g D.affine h) = _ at he
  rw [← hb,transfer_comp] at he
  exact (d.read D _ rfl).symm_apply_eq.mpr
    ((transfer_congr (Category.id_comp g).symm b).trans he)

theorem Reader.compare {M N : Bundle Y} (r : s.Reader A B M.val N.val) :
    Comparison A B M N :=
  ⟨fun T => Equiv.ofBijective _ ⟨r.eval_inj T,r.eval_surj T⟩, fun f m D l => r.eval_post f m D l⟩
end LineSquare
open private pullbackEquivalence from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.OpenDirectImageMate
open Specs.SchemeFoundations.AffineModuleOperations (chart sectionsOn)
open Scheme.Modules hiding map_smul
set_option maxHeartbeats 400000

lemma sections_bijective {V : Scheme.{u}} [IsAffine V] (M N : V.Modules)
    [M.IsQuasicoherent] :
    Function.Bijective (fun f : M ⟶ N => (sectionsOn V ⊤).map f) := by
  let h := isAffineOpen_top V
  have : IsIso h.fromSpec := by rw [IsAffineOpen.fromSpec_top]; infer_instance
  let e := pullbackEquivalence (asIso h.fromSpec)
  let i : chart h ≅ e.functor := restrictFunctorIsoPullback h.fromSpec
  obtain ⟨j,_⟩ := SchemeFoundations.AffineModuleOperations.chart_sections h
  let P := (chart h).obj M
  let Q := (chart h).obj N
  let adj := tilde.adjunction (R := Γ(V,⊤))
  have hi : IsIso (adj.counit.app P) := inferInstanceAs
    (IsIso (M.restrict h.fromSpec).fromTildeΓ)
  have hc : Function.Bijective (fun f : M ⟶ N => (chart h).map f) := by
    let t := Iso.homCongr (i.app M) (i.app N)
    apply (t.bijective.of_comp_iff' _).mp
    have ht : (t ∘ (fun f : M ⟶ N => (chart h).map f)) =
        (fun f => e.functor.map f) := by
      funext f
      change i.inv.app M ≫ (chart h).map f ≫ i.hom.app N = _
      rw [i.hom.naturality,Iso.inv_hom_id_app_assoc]
    rw [ht]
    exact e.fullyFaithfulFunctor.homEquiv.bijective
  have hb : Function.Bijective (fun f : P ⟶ Q => moduleSpecΓFunctor.map f) := by
    let t := (Iso.homCongr (asIso (adj.counit.app P)).symm (Iso.refl Q)).trans
      (adj.homEquiv _ _)
    have ht : (fun f : P ⟶ Q => moduleSpecΓFunctor.map f) = t := by
      funext f
      change _ = adj.homEquiv _ _ (adj.counit.app P ≫ f ≫ 𝟙 Q)
      erw [Category.comp_id,adj.homEquiv_naturality_right,← adj.homEquiv_symm_id,
        Equiv.apply_symm_apply, Category.id_comp]
    rw [ht]
    exact t.bijective
  let t := Iso.homCongr (j.app M) (j.app N)
  have ht : (fun f : M ⟶ N => (sectionsOn V ⊤).map f) =
      t ∘ (fun f : P ⟶ Q => moduleSpecΓFunctor.map f) ∘
        (fun f : M ⟶ N => (chart h).map f) := by
    funext f
    change _ = j.inv.app M ≫ (chart h ⋙ moduleSpecΓFunctor).map f ≫ j.hom.app N
    rw [j.hom.naturality, Iso.inv_hom_id_app_assoc]
  rw [ht]
  exact t.bijective.comp (hb.comp hc)

def sectionsEquiv {V : Scheme.{u}} [IsAffine V] (M N : V.Modules)
    (hm : IsFiniteLocallyFree M) :
    (M ⟶ N) ≃ (Γ(M,⊤) →ₗ[Γ(V,⊤)] Γ(N,⊤)) := by
  have := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent M hm
  exact (Equiv.ofBijective _ (sections_bijective M N)).trans ModuleCat.homEquiv

open SchemeFoundations.LineBundles (pullbackSection)
open private pullbackSection_map from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

section
variable {X V W : Scheme.{u}} {p : W ⟶ X} {q : V ⟶ X}

def transportSec (f : W ⟶ V) (w : f ≫ q = p) (P : X.Modules)
    (x : Γ((modulePullback q).obj P,⊤)) : Γ((modulePullback p).obj P,⊤) :=
  ((cmp f w).hom.app P).app ⊤ (pullbackSection f x)

lemma transfer_apply (f : W ⟶ V) (w : f ≫ q = p) {P Q : X.Modules} (a : along q P Q)
    (x : Γ((modulePullback q).obj P,⊤)) :
    (transfer f w a).app ⊤ (transportSec f w P x) = transportSec f w Q (a.app ⊤ x) := by
  unfold transportSec
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, transfer_square, Hom.comp_app,
    ConcreteCategory.comp_apply]
  exact congrArg (((cmp f w).hom.app Q).app ⊤) (pullbackSection_map f a ⊤ x)
end

variable {R : CommRingCat.{u}} {C : Charts R} {Y : Over (Spec R)}
  {D E : Test C Y} {A B : System C Y} {s : LineSquare Y}

/- Identify the prescribed modules with sections on all affine pullbacks,
using the composition constraint of the pullback functor. -/
structure Realization (s : LineSquare Y) (A : System C Y) (M : Bundle Y) where
  e (D : Test C Y) (r : D.V ⟶ (line Y.left).left) :
    r = s.pt D → A.obj D ≃ₗ[D.ring] Γ((modulePullback r).obj M.val,⊤)
  natural {E D : Test C Y} (a : Arrow E D)
    {r : D.V ⟶ (line Y.left).left} {r' : E.V ⟶ (line Y.left).left}
    (h : r = s.pt D) (h' : r' = s.pt E) (w : a.f ≫ r = r') (x : A.obj D) :
    transportSec a.f w M.val (e D r h x) = e E r' h' (A.tr a x)

lemma linear_ext (a : Arrow E D) (x y : A.obj E →ₗ[E.ring] B.obj E)
    (h : ∀ z, x (A.tr a z) = y (A.tr a z)) : x = y := by
  letI := a.f.appTop.hom.toAlgebra
  letI := Module.compHom (A.obj E) a.f.appTop.hom
  letI : IsScalarTower D.ring E.ring (A.obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  ext v
  refine IsTensorProduct.inductionOn (A.bc a) v ?_ (fun _ _ h₁ h₂ => by rw [map_add,map_add,h₁,h₂])
  intro r z
  change x (r • A.tr a z) = y (r • A.tr a z)
  rw [x.map_smul,y.map_smul,h]

namespace Realization
variable {M N : Bundle Y} (m : Realization s A M) (n : Realization s B N)
include m n

def decode (D : Test C Y) (r : D.V ⟶ (line Y.left).left) (h : r = s.pt D) :
    along r M.val N.val ≃ (A.obj D →ₗ[D.ring] B.obj D) := by
  letI := D.affine
  exact (sectionsEquiv _ _ (pullBundle r M.property)).trans
    (((m.e D r h).symm.arrowCongr (n.e D r h).symm).toEquiv)

lemma decode_apply (D : Test C Y) (r : D.V ⟶ (line Y.left).left) (h : r = s.pt D)
    (b : along r M.val N.val) (x : A.obj D) :
    n.e D r h (m.decode n D r h b x) = b.app ⊤ (m.e D r h x) :=
  (n.e D r h).apply_symm_apply _

lemma decode_transfer (a : Arrow E D)
    {r : D.V ⟶ (line Y.left).left} {r' : E.V ⟶ (line Y.left).left}
    (h : r = s.pt D) (h' : r' = s.pt E) (w : a.f ≫ r = r')
    (b : along r M.val N.val) (x : A.obj D) :
    m.decode n E r' h' (transfer a.f w b) (A.tr a x) = B.tr a (m.decode n D r h b x) := by
  apply (n.e E r' h').injective
  rw [decode_apply, ← m.natural a h h' w, transfer_apply, ← n.natural a h h' w, decode_apply]

def reader : s.Reader A B M.val N.val where
  read D r h := (m.decode n D r h).symm
  natural {E D} a {r r'} h h' w x y := by
    rw [Equiv.eq_symm_apply]
    constructor
    · intro e z
      rw [← e,m.decode_transfer n a h h' w,Equiv.apply_symm_apply]
    · intro e
      apply linear_ext a
      intro z
      rw [m.decode_transfer n a h h' w,Equiv.apply_symm_apply,e]
end Realization

theorem comparison_of_realizations (s : LineSquare Y)
    (h : ∀ A : System C Y, ∃ M : Bundle Y, Nonempty (Realization s A M)) :
    ∃ b : System C Y → Bundle Y, (∀ A B, Comparison A B (b A) (b B)) ∧
      ∀ L : List (System C Y), ∃ M : Bundle Y, ∀ B, MultiComparison B L M (b B) := by
  choose b hb using h
  have hl (A B : System C Y) : Comparison A B (b A) (b B) :=
    LineSquare.Reader.compare ((hb A).some.reader (hb B).some)
  exact ⟨b,hl,fun L => ⟨b (productSys L),multiOfLinear b hl L⟩⟩
open CategoryTheory.Limits

/- Descent for elements. Split each finite projective module off a finite free
module and glue its coordinates as morphisms to affine space. -/
section Vectors
variable {Z : Scheme.{u}} {n : ℕ}

def vecPoint {V : Scheme.{u}} (p : V ⟶ Z) (x : Fin n → Γ(V,⊤)) : V ⟶ (space Z n).left :=
  ((points n (Over.mk p)).symm x).left

lemma vecPoint_comp {V W : Scheme.{u}} (p : V ⟶ Z) (x : Fin n → Γ(V,⊤))
    (f : W ⟶ V) :
    f ≫ vecPoint p x = vecPoint (f ≫ p) (fun i => f.appTop (x i)) := by
  let g : Over.mk (f ≫ p) ⟶ Over.mk p := Over.homMk f rfl
  apply congrArg (fun a : Over.mk (f ≫ p) ⟶ space Z n => a.left)
    (show g ≫ (points n (Over.mk p)).symm x = _ from ?_)
  apply (points n _).injective
  funext i
  rw [points_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

lemma vec_ext (U : Z.OpenCover) {x y : Fin n → Γ(Z,⊤)}
    (h : ∀ i k, (U.f i).appTop (x k) = (U.f i).appTop (y k)) : x = y := by
  apply (points n (Over.mk (𝟙 Z))).symm.injective
  apply Over.OverMorphism.ext
  change vecPoint _ x = vecPoint _ y
  apply U.hom_ext
  intro i
  rw [vecPoint_comp,vecPoint_comp,funext (h i)]

lemma vec_glue (U : Z.OpenCover) (x : ∀ i, Fin n → Γ(U.X i,⊤))
    (h : ∀ i j (V : Scheme.{u}) (_ : IsAffine V) (f : V ⟶ U.X i) (g : V ⟶ U.X j),
      f ≫ U.f i = g ≫ U.f j → ∀ k, f.appTop (x i k) = g.appTop (x j k)) :
    ∃ y : Fin n → Γ(Z,⊤), ∀ i k, (U.f i).appTop (y k) = x i k := by
  let a i := vecPoint (U.f i) (x i)
  have ha i j : pullback.fst (U.f i) (U.f j) ≫ a i = pullback.snd (U.f i) (U.f j) ≫ a j := by
    let W := pullback (U.f i) (U.f j)
    apply W.affineCover.hom_ext
    intro l
    let f := W.affineCover.f l ≫ pullback.fst (U.f i) (U.f j)
    let g := W.affineCover.f l ≫ pullback.snd (U.f i) (U.f j)
    have e : f ≫ U.f i = g ≫ U.f j := by simp only [f,g,Category.assoc,pullback.condition]
    rw [← Category.assoc,← Category.assoc]
    change f ≫ vecPoint _ _ = g ≫ vecPoint _ _
    rw [vecPoint_comp,vecPoint_comp,e,funext (h i j _ (inferInstanceAs
      (IsAffine (Spec (W.affineOpenCover.X l)))) f g e)]
  let b := U.glueMorphisms a ha
  have hb (i) : U.f i ≫ b = a i := U.ι_glueMorphisms a ha i
  have w : b ≫ (space Z n).hom = 𝟙 Z := by
    apply U.hom_ext
    intro i
    rw [← Category.assoc,hb,Category.comp_id]
    exact Over.w ((points n (Over.mk (U.f i))).symm (x i))
  let d : Over.mk (𝟙 Z) ⟶ space Z n := Over.homMk b w
  refine ⟨points n _ d, fun i k => ?_⟩
  let g : Over.mk (U.f i) ⟶ Over.mk (𝟙 Z) := Over.homMk (U.f i) (Category.comp_id _)
  have hg : g ≫ d = (points n _).symm (x i) := Over.OverMorphism.ext (hb i)
  exact (points_comp g d k).symm.trans (by rw [hg,Equiv.apply_symm_apply])
end Vectors

section Elements
variable {R : CommRingCat.{u}} {C : Charts R} {Y : Over (Spec R)}
  {D E G : Test C Y} (A : System C Y)

abbrev Split (A : System C Y) (D : Test C Y) := Frame D.ring (A.obj D)

variable {A}
def coord (F : Split A D) (a : Arrow E D) : A.obj E →ₗ[E.ring] (Fin F.rank → E.ring) := by
  letI := a.f.appTop.hom.toAlgebra
  letI := Module.compHom (A.obj E) a.f.appTop.hom
  letI : IsScalarTower D.ring E.ring (A.obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (A.bc a).lift ((Algebra.linearMap D.ring E.ring).compLeft (Fin F.rank) ∘ₗ F.inc)

lemma coord_tr (F : Split A D) (a : Arrow E D) (x : A.obj D) (i : Fin F.rank) :
    coord F a (A.tr a x) i = a.f.appTop (F.inc x i) := by
  letI := a.f.appTop.hom.toAlgebra
  letI := Module.compHom (A.obj E) a.f.appTop.hom
  letI : IsScalarTower D.ring E.ring (A.obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  unfold coord
  rw [IsBaseChange.lift_eq]
  rfl

lemma coord_comp (F : Split A D) (a : Arrow E D) (b : Arrow G E) (x : A.obj E)
    (i : Fin F.rank) :
    coord F (b.comp a) (A.tr b x) i = b.f.appTop (coord F a x i) := by
  letI := a.f.appTop.hom.toAlgebra
  letI := Module.compHom (A.obj E) a.f.appTop.hom
  letI : IsScalarTower D.ring E.ring (A.obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine IsTensorProduct.inductionOn (A.bc a) x ?_ ?_
  · intro r z
    change coord F _ (A.tr b (r • A.tr a z)) i = b.f.appTop (coord F a (r • A.tr a z) i)
    rw [tr_smul, ← A.compose, map_smul, map_smul,Pi.smul_apply,Pi.smul_apply,
      coord_tr,coord_tr,smul_eq_mul,smul_eq_mul,map_mul]
    simp only [Arrow.comp,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply]
  · intro v w hv hw
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,map_add,hv,hw]

def assembleVec (F : Split A D) (a : Arrow E D) (v : Fin F.rank → E.ring) : A.obj E :=
  ∑ i, v i • A.tr a (F.proj (Pi.single i 1))

lemma assemble_coord (F : Split A D) (a : Arrow E D) (x : A.obj E) :
    assembleVec F a (coord F a x) = x := by
  letI := a.f.appTop.hom.toAlgebra
  letI := Module.compHom (A.obj E) a.f.appTop.hom
  letI : IsScalarTower D.ring E.ring (A.obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine IsTensorProduct.inductionOn (A.bc a) x ?_ ?_
  · intro r z
    change assembleVec F a (coord F a (r • A.tr a z)) = r • A.tr a z
    have e : F.proj (F.inc z) = z := LinearMap.congr_fun F.split z
    have h : ∑ i, F.inc z i • Pi.single i (1 : D.ring) = F.inc z := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    unfold assembleVec
    simp only [map_smul,Pi.smul_apply,coord_tr,smul_eq_mul]
    conv_rhs => rw [← e,← h,map_sum,map_sum,Finset.smul_sum]
    simp only [F.proj.map_smul,tr_smul,smul_smul]
  · intro v w hv hw
    simpa only [assembleVec,map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib] using
      congrArg₂ (· + ·) hv hw

def overTest (D : Test C Y) {V : Scheme.{u}} (hv : IsAffine V) (f : V ⟶ D.V) : Test C Y :=
  ⟨V,hv,f ≫ D.p,D.i,fun x _ => D.inside (show f x ∈ (⊤ : D.V.Opens) from trivial),
    f ≫ D.t, by rw [Category.assoc,D.w,Category.assoc]⟩

def overArrow (D : Test C Y) {V : Scheme.{u}} (hv : IsAffine V) (f : V ⟶ D.V) :
    Arrow (overTest D hv f) D := ⟨f,rfl,rfl⟩

lemma arrow_ext {a b : Arrow E D} (h : a.f = b.f) : a = b := by
  cases a; cases b; congr

theorem elementGlue (U : D.V.OpenCover) (hv : ∀ i, IsAffine (U.X i))
    (x : ∀ i, A.obj (overTest D (hv i) (U.f i)))
    (h : ∀ i j (G : Test C Y) (a : Arrow G (overTest D (hv i) (U.f i)))
      (b : Arrow G (overTest D (hv j) (U.f j))), a.f ≫ U.f i = b.f ≫ U.f j →
        A.tr a (x i) = A.tr b (x j)) :
    ∃! y : A.obj D, ∀ i, A.tr (overArrow D (hv i) (U.f i)) y = x i := by
  letI := A.finite D
  letI := A.proj D
  obtain ⟨F⟩ := frame_exists (R := D.ring) (M := A.obj D)
  let a i := overArrow D (hv i) (U.f i)
  obtain ⟨v,hv'⟩ := vec_glue U (fun i => coord F (a i) (x i)) (by
    intro i j V hV f g e k
    let G := overTest D hV (f ≫ U.f i)
    let b : Arrow G (overTest D (hv i) (U.f i)) :=
      ⟨f,(Category.assoc _ _ _).symm,(Category.assoc _ _ _).symm⟩
    let c : Arrow G (overTest D (hv j) (U.f j)) :=
      ⟨g,(Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.p) e.symm),
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.t) e.symm)⟩
    have he : b.comp (a i) = c.comp (a j) := by
      exact arrow_ext e
    exact (coord_comp F (a i) b (x i) k).symm.trans (by
      rw [he,h i j G b c e,coord_comp]; rfl))
  let y := F.proj v
  have hy (i) : A.tr (a i) y = x i := by
    have ev : ∑ k, v k • Pi.single k (1 : D.ring) = v := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      _ = A.tr (a i) (F.proj (∑ k, v k • Pi.single k (1 : D.ring))) := by rw [ev]
      _ = assembleVec F (a i) (coord F (a i) (x i)) := by
        simp only [map_sum,F.proj.map_smul,tr_smul,assembleVec]
        exact Finset.sum_congr rfl (fun k _ => congrArg (· • A.tr (a i)
          (F.proj (Pi.single k 1))) (hv' i k))
      _ = _ := assemble_coord _ _ _
  refine ⟨y,hy,fun z hz => ?_⟩
  have eq : F.inc z = F.inc y := by
    apply vec_ext U
    intro i k
    exact (coord_tr F (a i) z k).symm.trans (by rw [show A.tr (a i) z = _ from hz i,← hy i,coord_tr]; rfl)
  exact (LinearMap.congr_fun F.split z).symm.trans
    ((congrArg F.proj eq).trans (LinearMap.congr_fun F.split y))
end Elements

section LocalElements
variable {R : CommRingCat.{u}} {C : Charts R} {Y : Over (Spec R)}
  {D E G : Test C Y} {A : System C Y}

abbrev nhdCover {V : Scheme.{u}} (U : V → V.affineOpens) (h : ∀ z, z ∈ (U z).val) :
    V.OpenCover where
  I₀ := V
  X z := (U z).val
  f z := (U z).val.ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun z => ⟨z, ⟨z,h z⟩,rfl⟩, inferInstance⟩

abbrev subArrow (D : Test C Y) (U : D.V.affineOpens) :=
  overArrow D U.property U.val.ι

lemma elem_ext {x y : A.obj D} (h : ∀ z : D.V, ∃ U : D.V.affineOpens,
    z ∈ U.val ∧ A.tr (subArrow D U) x = A.tr (subArrow D U) y) : x = y := by
  choose U hu hxy using h
  exact (elementGlue (A := A) (D := D) (nhdCover U hu) (fun z => (U z).property)
    (fun z => A.tr (subArrow D (U z)) y) (by
      intro i j G a b e
      rw [← A.compose,← A.compose,arrow_ext (a := a.comp (subArrow D (U i)))
        (b := b.comp (subArrow D (U j))) e])).unique hxy (fun _ => rfl)

lemma factors_open (a : Arrow E D) (U : D.V.affineOpens) (z : E.V) (hz : a.f z ∈ U.val) :
    ∃ V : E.V.affineOpens, z ∈ V.val ∧ ∃ b : Arrow (overTest E V.property V.val.ι)
      (overTest D U.property U.val.ι), b.comp (subArrow D U) = (subArrow E V).comp a := by
  obtain ⟨V,hV,hzV,le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp E.V.isBasis_affineOpens
    (show z ∈ a.f ⁻¹ᵁ U.val from hz)
  change E.V.Opens at V
  have sub : Set.range (V.ι ≫ a.f) ⊆ Set.range U.val.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v,rfl⟩
    exact le v.property
  let b := IsOpenImmersion.lift U.val.ι (V.ι ≫ a.f) sub
  have hb : b ≫ U.val.ι = V.ι ≫ a.f := IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨V,hV⟩,hzV,⟨b,?_,?_⟩,arrow_ext hb⟩
  · change b ≫ U.val.ι ≫ D.p = V.ι ≫ E.p
    rw [← Category.assoc,hb,Category.assoc,a.p]
  · change b ≫ U.val.ι ≫ D.t = V.ι ≫ E.t
    rw [← Category.assoc,hb,Category.assoc,a.t]

theorem elem_descend (H : Test C Y → Prop)
    (down : ∀ {E D : Test C Y}, Arrow E D → H D → H E)
    (cover : ∀ z : D.V, ∃ U : D.V.affineOpens, z ∈ U.val ∧ H (overTest D U.property U.val.ι))
    (v : ∀ {E : Test C Y}, Arrow E D → H E → A.obj E)
    (nat : ∀ {G E : Test C Y} (b : Arrow G E) (a : Arrow E D) (h : H E),
      A.tr b (v a h) = v (b.comp a) (down b h)) :
    ∃! x : A.obj D, ∀ {E : Test C Y} (a : Arrow E D) (h : H E), A.tr a x = v a h := by
  choose U hu h using cover
  obtain ⟨x,hx,uniq⟩ := elementGlue (A := A) (D := D) (nhdCover U hu) (fun z => (U z).property)
    (fun z => v (subArrow D (U z)) (h z)) (by
      intro i j G a b e
      rw [nat,nat]
      have w : a.comp (subArrow D (U i)) = b.comp (subArrow D (U j)) := arrow_ext e
      congr 1)
  refine ⟨x,?_,fun y hy => uniq y (fun i => hy _ _)⟩
  intro E a ha
  apply elem_ext
  intro z
  let i := a.f z
  obtain ⟨V,hv,b,hb⟩ := factors_open a (U i) z (hu i)
  refine ⟨V,hv,?_⟩
  have e : A.tr (subArrow D (U i)) x = v (subArrow D (U i)) (h i) := hx i
  rw [← A.compose,← hb,A.compose,e,nat,nat]
  congr 1
end LocalElements

/- Sections over an open are compatible elements on every test landing there.
Restriction to affine opens inside charts detects equality and proves smallness. -/
namespace Sections
variable {R : CommRingCat.{u}} {C : Charts R} {Y : Over (Spec R)}
  {D E G : Test C Y} {s : LineSquare Y} {A : System C Y}
abbrev X (Y : Over (Spec R)) := (line Y.left).left
variable {U V W : (X Y).Opens}

def Inside (s : LineSquare Y) (D : Test C Y) (U : (X Y).Opens) := ⊤ ≤ s.pt D ⁻¹ᵁ U

lemma Inside.down (h : Inside s D U) (a : Arrow E D) : Inside s E U := by
  unfold Inside
  rw [← s.pt_map a]
  exact fun x _ => h (show a.f x ∈ (⊤ : D.V.Opens) from trivial)

lemma Inside.mono (h : Inside s D U) (j : U ≤ V) : Inside s D V :=
  fun _ hx => j (h hx)

def scalar (h : Inside s D U) := (s.pt D).appLE U ⊤ h

lemma scalar_down (a : Arrow E D) (h : Inside s D U) :
    scalar h ≫ a.f.appTop = scalar (h.down a) := by
  unfold scalar
  rw [Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
  suffices ∀ (f g : E.V ⟶ X Y) (e : f = g) (h : ⊤ ≤ f ⁻¹ᵁ U) (k : ⊤ ≤ g ⁻¹ᵁ U),
      f.appLE U ⊤ h = g.appLE U ⊤ k by exact this _ _ (s.pt_map a) _ _
  rintro f _ rfl h k; rfl

variable (s A U)
abbrev Index := {D : Test C Y // Inside s D U}
abbrev Values := ∀ i : Index (C := C) s U, A.obj i.val
abbrev sectionModule : Module Γ(X Y,U) (Values s A U) :=
  @Pi.module (Index (C := C) s U) (fun i => ↥(A.obj i.val)) _ _ _
    (fun i => Module.compHom (A.obj i.val) (scalar i.property).hom)
attribute [local instance] sectionModule

def Sec : Submodule Γ(X Y,U) (Values s A U) where
  carrier := {x | ∀ {D E : Test C Y} (a : Arrow E D) (h : Inside s D U),
    A.tr a (x ⟨D,h⟩) = x ⟨E,h.down a⟩}
  zero_mem' := by intro D E a h; exact map_zero (A.tr a)
  add_mem' := by
    intro x y hx hy D E a h
    exact (map_add (A.tr a) _ _).trans (congrArg₂ (· + ·) (hx a h) (hy a h))
  smul_mem' := by
    intro r x hx D E a h
    change A.tr a (scalar h r • x ⟨D,h⟩) = scalar (h.down a) r • x ⟨E,h.down a⟩
    rw [tr_smul,hx a h, ← ConcreteCategory.comp_apply,scalar_down]

variable {s A U}
lemma arrowOfPt (f : E.V ⟶ D.V) (h : f ≫ s.pt D = s.pt E) :
    ∃ a : Arrow E D, a.f = f := by
  refine ⟨⟨f,?_,?_⟩,rfl⟩
  · have e := congrArg (· ≫ s.q) h
    rw [Category.assoc,LineSquare.pt,LineSquare.pt,s.pb.lift_fst,s.pb.lift_fst] at e
    exact e
  · have e := congrArg (· ≫ (line Y.left).hom) h
    rw [Category.assoc,LineSquare.pt,LineSquare.pt,s.pb.lift_snd,s.pb.lift_snd] at e
    exact e

abbrev Good (s : LineSquare Y) (C : Charts R) (W : (X Y).Opens) :=
  ∃ i, W ≤ s.q ⁻¹ᵁ C.opens i

def openTest (W : (X Y).affineOpens) (h : Good s C W.val) : Test C Y :=
  ⟨W.val,W.property,W.val.ι ≫ s.q,h.choose,fun x _ => h.choose_spec x.property,
    W.val.ι ≫ (line Y.left).hom, by rw [Category.assoc,s.pb.w,Category.assoc]⟩

lemma pt_openTest (W : (X Y).affineOpens) (h : Good s C W.val) :
    s.pt (openTest W h) = W.val.ι := by
  apply s.pb.hom_ext
  · exact s.pb.lift_fst _ _ _
  · exact s.pb.lift_snd _ _ _

lemma openInside (W : (X Y).affineOpens) (h : Good s C W.val) (k : W.val ≤ U) :
    Inside s (openTest W h) U := by
  unfold Inside
  rw [pt_openTest]
  exact fun y _ => k y.property

lemma nbhd (C : Charts R) (s : LineSquare Y) {x : X Y} (hx : x ∈ U) :
    ∃ W : (X Y).affineOpens, x ∈ W.val ∧ W.val ≤ U ∧ Good s C W.val := by
  have h : s.q x ∈ ⨆ i, C.opens i := by rw [C.cover]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  obtain ⟨W,hw,hxw,e⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp (X Y).isBasis_affineOpens
    (show x ∈ U ⊓ s.q ⁻¹ᵁ C.opens i from ⟨hx,hi⟩)
  exact ⟨⟨W,hw⟩,hxw,e.trans inf_le_left,i,e.trans inf_le_right⟩

lemma lift_open (h : Inside s D W) (hw : IsAffineOpen W) (hg : Good s C W) :
    ∃ a : Arrow D (openTest ⟨W,hw⟩ hg), a.f ≫ W.ι = s.pt D := by
  have sub : Set.range (s.pt D) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact h (show x ∈ (⊤ : D.V.Opens) from trivial)
  let f := IsOpenImmersion.lift W.ι (s.pt D) sub
  have e : f ≫ W.ι = s.pt D := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨a,ha⟩ := arrowOfPt (s := s) (D := openTest ⟨W,hw⟩ hg) (E := D) f
    (by rw [pt_openTest]; exact e)
  exact ⟨a,ha.symm ▸ e⟩

lemma sub_inside (s : LineSquare Y) (D : Test C Y) (z : D.V) (hz : s.pt D z ∈ U) :
    ∃ V : D.V.affineOpens, z ∈ V.val ∧ Inside s (overTest D V.property V.val.ι) U := by
  obtain ⟨V,hV,hzV,e⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp D.V.isBasis_affineOpens
    (show z ∈ s.pt D ⁻¹ᵁ U from hz)
  refine ⟨⟨V,hV⟩,hzV,?_⟩
  unfold Inside
  rw [← s.pt_map (subArrow D ⟨V,hV⟩)]
  exact fun y _ => e y.property

instance smallSec : Small.{u} (Sec s A U) := by
  let I := {W : (X Y).affineOpens // W.val ≤ U ∧ Good s C W.val}
  let r : Sec s A U → ∀ W : I, A.obj (openTest W.val W.property.2) :=
    fun x W => x.val ⟨_,openInside W.val W.property.2 W.property.1⟩
  apply small_of_injective (f := r)
  intro x y e
  apply Subtype.ext
  funext ⟨D,hD⟩
  apply elem_ext
  intro z
  obtain ⟨W,hw,le,hg⟩ := nbhd C s (show s.pt D z ∈ U from hD (show z ∈ (⊤ : D.V.Opens) from trivial))
  obtain ⟨V,hv,k⟩ := sub_inside s D z hw
  obtain ⟨a,_⟩ := lift_open k W.property hg
  refine ⟨V,hv,?_⟩
  rw [x.property (subArrow D V) hD,y.property (subArrow D V) hD]
  exact (x.property a (openInside W hg le)).symm.trans
    ((congrArg (A.tr a) (congrFun e ⟨W,le,hg⟩)).trans (y.property a (openInside W hg le)))

def res (j : U ≤ V) (x : Sec s A V) : Sec s A U :=
  ⟨fun i => x.val ⟨i.val,i.property.mono j⟩,fun a h => x.property a (h.mono j)⟩

lemma glueSec {ι : Type u} (O : ι → (X Y).Opens) (x : ∀ i, Sec s A (O i))
    (h : ∀ i j, res (inf_le_left (a := O i) (b := O j)) (x i) = res inf_le_right (x j)) :
    ∃! y : Sec s A (⨆ i, O i), ∀ i, res (le_iSup O i) y = x i := by
  let H := fun D : Test C Y => ∃ i, Inside s D (O i)
  have down : ∀ {E D : Test C Y}, Arrow E D → H D → H E :=
    fun a h => ⟨h.choose,h.choose_spec.down a⟩
  let v := fun (D : Test C Y) (h : H D) => (x h.choose).val ⟨D,h.choose_spec⟩
  have hv (D : Test C Y) (hd : H D) (i : ι) (hi : Inside s D (O i)) :
      v D hd = (x i).val ⟨D,hi⟩ := by
    have hw : Inside s D (O hd.choose ⊓ O i) := fun z hz => ⟨hd.choose_spec hz,hi hz⟩
    exact congrArg (fun t : Sec s A (O hd.choose ⊓ O i) => t.val ⟨D,hw⟩) (h hd.choose i)
  have ex (D : Test C Y) (hd : Inside s D (⨆ i, O i)) :
      ∃! y : A.obj D, ∀ {E : Test C Y} (a : Arrow E D) (k : H E), A.tr a y = v E k := by
    refine elem_descend H down ?_ (fun {E} _ k => v E k) ?_
    · intro z
      obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (show s.pt D z ∈ ⨆ i, O i from hd (show z ∈ (⊤ : D.V.Opens) from trivial))
      obtain ⟨V,hV,hv⟩ := sub_inside s D z hi
      exact ⟨V,hV,i,hv⟩
    · intro G E b a k
      exact ((x k.choose).property b k.choose_spec).trans
        (hv G _ k.choose (k.choose_spec.down b)).symm
  choose y hy using fun D h => (ex D h).exists
  let t : Sec s A (⨆ i, O i) := ⟨fun i => y i.val i.property,by
    intro D E a hd
    apply (ex E (hd.down a)).unique _ (hy E _)
    intro G b k
    rw [← A.compose,hy _ _ _ k]⟩
  refine ⟨t,?_,?_⟩
  · intro i
    apply Subtype.ext
    funext ⟨D,hd⟩
    exact (A.identity D _).symm.trans
      ((hy D (hd.mono (le_iSup O i)) (Arrow.id D) ⟨i,hd⟩).trans (hv D _ i hd))
  · intro z hz
    apply Subtype.ext
    funext ⟨D,hd⟩
    refine (ex D hd).unique ?_ (hy D hd)
    intro E a k
    exact (z.property a hd).trans
      (congrArg (fun w : Sec s A (O k.choose) => w.val ⟨E,k.choose_spec⟩) (hz k.choose))

abbrev SmallSec (s : LineSquare Y) (A : System C Y) (U : (X Y).Opens) := Shrink.{u} (Sec s A U)
def unpack (s : LineSquare Y) (A : System C Y) (U : (X Y).Opens) :
    SmallSec s A U ≃ₗ[Γ(X Y,U)] Sec s A U := Shrink.linearEquiv _ _

def presheaf (s : LineSquare Y) (A : System C Y) : (X Y).PresheafOfModules where
  obj U := ModuleCat.of Γ(X Y,U.unop) (SmallSec s A U.unop)
  map {V U} j := ModuleCat.homEquiv.symm {
    toFun := fun z => (unpack s A U.unop).symm (res j.unop.le (unpack s A V.unop z))
    map_add' := by
      intro x y
      rw [map_add]
      exact (unpack s A U.unop).symm.map_add (res j.unop.le (unpack s A V.unop x)) (res j.unop.le (unpack s A V.unop y))
    map_smul' := by
      intro r z
      change _ = (X Y).presheaf.map j r • (show SmallSec s A U.unop from _)
      rw [(unpack s A V.unop).map_smul,← (unpack s A U.unop).symm.map_smul]
      apply congrArg (unpack s A U.unop).symm
      apply Subtype.ext
      funext ⟨D,h⟩
      let v := (unpack s A V.unop z).val ⟨D,h.mono j.unop.le⟩
      change scalar (h.mono j.unop.le) r • v = scalar h ((X Y).presheaf.map j r) • v
      rw [← ConcreteCategory.comp_apply,scalar,scalar,Scheme.Hom.map_appLE] }
  map_id U := by
    ext x
    exact (unpack s A U.unop).symm_apply_apply x
  map_comp {W V U} i j := by
    ext x
    change (unpack s A U.unop).symm _ = (unpack s A U.unop).symm
      (res j.unop.le (unpack s A V.unop ((unpack s A V.unop).symm _)))
    rw [LinearEquiv.apply_symm_apply]
    rfl

def sheaf (s : LineSquare Y) (A : System C Y) : (X Y).Modules where
  val := presheaf s A
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro ι O x h
    let v i := unpack s A (O i) (x i)
    have hv : ∀ i j, res (inf_le_left (a := O i) (b := O j)) (v i) = res inf_le_right (v j) :=
      fun i j => (unpack s A (O i ⊓ O j)).symm.injective (h i j)
    obtain ⟨y,hy,hu⟩ := glueSec O v hv
    refine ⟨(unpack s A _).symm y,?_,?_⟩
    · intro i
      change (unpack s A (O i)).symm (res (le_iSup O i) ((unpack s A _)
        ((unpack s A _).symm y))) = _
      rw [LinearEquiv.apply_symm_apply,hy]
      exact (unpack s A _).symm_apply_apply _
    · intro z hz
      apply (unpack s A _).eq_symm_apply.mpr
      apply hu
      intro i
      exact (unpack s A _).symm_apply_eq.mp (hz i)

def ev (A : System C Y) (h : Inside s D U) :
    Γ(sheaf s A,U) →+ A.obj D where
  toFun x := (unpack s A U x).val ⟨D,h⟩
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

lemma ev_smul (h : Inside s D U) (r : Γ(X Y,U)) (x : Γ(sheaf s A,U)) :
    ev A h (r • x) = scalar h r • ev A h x := by
  change (unpack s A U (r • (show SmallSec s A U from x))).val ⟨D,h⟩ = _
  rw [map_smul]
  rfl

lemma ev_tr (h : Inside s D U) (a : Arrow E D) (x : Γ(sheaf s A,U)) :
    A.tr a (ev A h x) = ev A (h.down a) x := (unpack s A U x).property a h

lemma ev_res (h : Inside s D U) (j : U ⟶ V) (x : Γ(sheaf s A,V)) :
    ev A h ((sheaf s A).presheaf.map j.op x) = ev A (h.mono j.le) x := by
  change (unpack s A U ((unpack s A U).symm (res j.le (unpack s A V x)))).val _ = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

lemma ev_bij (A : System C Y) (h : Inside s D U) [IsOpenImmersion (s.pt D)]
    (he : (s.pt D).opensRange = U) : Function.Bijective (ev A h) := by
  have ex (i : Index (C := C) s U) : Nonempty (Arrow i.val D) := by
    have hs : Set.range (s.pt i.val) ⊆ Set.range (s.pt D) := by
      rintro _ ⟨x,rfl⟩
      change s.pt i.val x ∈ (s.pt D).opensRange
      rw [he]
      exact i.property (show x ∈ (⊤ : i.val.V.Opens) from trivial)
    exact ⟨(arrowOfPt _ (IsOpenImmersion.lift_fac _ _ hs)).choose⟩
  let a (i : Index (C := C) s U) := (ex i).some
  constructor
  · intro x y e
    apply (unpack s A U).injective
    apply Subtype.ext
    funext i
    exact ((unpack s A U x).property (a i) h).symm.trans
      ((congrArg (A.tr (a i)) e).trans ((unpack s A U y).property (a i) h))
  · intro x
    let y : Sec s A U := ⟨fun i => A.tr (a i) x,by
      intro F G b k
      rw [← A.compose]
      have w : b.comp (a ⟨F,k⟩) = a ⟨G,k.down b⟩ := by
        apply arrow_ext
        rw [← cancel_mono (s.pt D),s.pt_map,s.pt_map]
      rw [w]⟩
    refine ⟨(unpack s A U).symm y,?_⟩
    change (unpack s A U ((unpack s A U).symm y)).val ⟨D,h⟩ = _
    rw [LinearEquiv.apply_symm_apply]
    have w : a ⟨D,h⟩ = Arrow.id D := by
      apply arrow_ext
      rw [← cancel_mono (s.pt D),s.pt_map,s.pt_map]
    exact (congrArg (fun f : Arrow D D => A.tr f x) w).trans (A.identity D x)
variable {R : CommRingCat.{u}} {C : Charts R} {Y : Over (Spec R)}
  {D E G : Test C Y} {s : LineSquare Y} {A : System C Y}

def asTest (s : LineSquare Y) {V : Scheme.{u}} (g : V ⟶ X Y) (hv : IsAffine V)
    (h : ∃ i, ⊤ ≤ (g ≫ s.q) ⁻¹ᵁ C.opens i) : Test C Y :=
  ⟨V,hv,g ≫ s.q,h.choose,h.choose_spec,g ≫ (line Y.left).hom,
    by rw [Category.assoc,s.pb.w,Category.assoc]⟩

lemma pt_asTest {V : Scheme.{u}} (g : V ⟶ X Y) (hv : IsAffine V)
    (h : ∃ i, ⊤ ≤ (g ≫ s.q) ⁻¹ᵁ C.opens i) : s.pt (asTest s g hv h) = g := by
  apply s.pb.hom_ext
  · exact s.pb.lift_fst _ _ _
  · exact s.pb.lift_snd _ _ _

lemma inside_range {p : D.V ⟶ X Y} [IsOpenImmersion p] (e : s.pt D = p) :
    Inside s D (p ''ᵁ ⊤) := by
  unfold Inside
  rw [e,Scheme.Hom.preimage_image_eq]

lemma open_ev_bij (A : System C Y) {p : D.V ⟶ X Y} [IsOpenImmersion p] (e : s.pt D = p) :
    Function.Bijective (ev A (inside_range e)) := by
  subst p
  exact ev_bij A _ (Scheme.Hom.image_top_eq_opensRange _).symm

lemma sub_range {p : D.V ⟶ X Y} [IsOpenImmersion p] (e : s.pt D = p) (W : D.V.affineOpens) :
    s.pt (overTest D W.property W.val.ι) = W.val.ι ≫ p := by
  rw [← s.pt_map (subArrow D W),e]
  rfl

lemma sub_inside_range {p : D.V ⟶ X Y} [IsOpenImmersion p] (e : s.pt D = p)
    (W : D.V.affineOpens) : Inside s (overTest D W.property W.val.ι) (p ''ᵁ W.val) := by
  unfold Inside
  rw [sub_range e W]
  exact fun y _ => ⟨y.val,y.property,rfl⟩

lemma sub_ev_bij (A : System C Y) {p : D.V ⟶ X Y} [IsOpenImmersion p] (e : s.pt D = p)
    (W : D.V.affineOpens) :
    Function.Bijective (ev A (sub_inside_range e W)) := by
  letI : IsOpenImmersion (s.pt (overTest D W.property W.val.ι)) := by
    rw [sub_range e W]; infer_instance
  apply ev_bij
  simp only [sub_range e W,Scheme.Hom.opensRange_comp,Scheme.Opens.opensRange_ι]

lemma ev_top_smul {p : D.V ⟶ X Y} [IsOpenImmersion p] (e : s.pt D = p)
    (r : D.ring) (x : Γ((sheaf s A).restrict p,⊤)) :
    ev A (inside_range e) (r • x) = r • ev A (inside_range e) x := by
  subst p
  change ev A _ (((s.pt D).appIso ⊤).inv r • (show Γ(sheaf s A,_) from x)) = _
  rw [ev_smul,← ConcreteCategory.comp_apply,scalar,← Scheme.Hom.appIso_hom',Iso.inv_hom_id]
  rfl

lemma ev_sub_smul {p : D.V ⟶ X Y} [IsOpenImmersion p] (e : s.pt D = p)
    (W : D.V.affineOpens) (r : D.ring) (x : Γ((sheaf s A).restrict p,W.val)) :
    ev A (sub_inside_range e W) (D.V.presheaf.map W.val.leTop.op r • x) =
      W.val.ι.appTop r • ev A (sub_inside_range e W) x := by
  subst p
  let f := s.pt D
  let j := W.val.leTop.op
  let a := subArrow D W
  have w : D.V.presheaf.map j ≫ ((f.appIso W.val).inv ≫ scalar (sub_inside_range (s := s) (D := D) rfl W)) =
      (f.appIso ⊤).inv ≫ scalar (inside_range (s := s) (D := D) rfl) ≫ a.f.appTop := by
    rw [← Category.assoc,Scheme.Hom.appIso_inv_naturality,Category.assoc]
    congr 1
    rw [scalar_down]
    unfold scalar
    rw [Scheme.Hom.map_appLE]
  change ev A _ ((f.appIso W.val).inv (D.V.presheaf.map j r) •
    (show Γ(sheaf s A,_) from x)) = _
  rw [ev_smul,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply]
  rw [w,scalar,← Scheme.Hom.appIso_hom',Iso.inv_hom_id_assoc]
  rfl

lemma ev_sub_res {p : D.V ⟶ X Y} [IsOpenImmersion p] (e : s.pt D = p)
    (W : D.V.affineOpens) (x : Γ((sheaf s A).restrict p,⊤)) :
    ev A (sub_inside_range e W) (((sheaf s A).restrict p).presheaf.map W.val.leTop.op x) =
      A.tr (subArrow D W) (ev A (inside_range e) x) := by
  rw [ev_tr]
  exact ev_res _ (homOfLE (p.image_mono (show W.val ≤ ⊤ from le_top))) _

/- Compute localization on the restricted sheaf via the prescribed base change
along the inclusion of a principal open. -/
theorem denoms (A : System C Y) {p : D.V ⟶ X Y} [IsOpenImmersion p] (e : s.pt D = p)
    (r : D.ring) (W : D.V.affineOpens) (hw : W.val = D.V.basicOpen r) :
    let M := (sheaf s A).restrict p
    let f := M.presheaf.map W.val.leTop.op
    (∀ y : Γ(M,W.val), ∃ (x : Γ(M,⊤)) (n : ℕ),
      D.V.presheaf.map W.val.leTop.op (r ^ n) • y = f x) ∧
    ∀ x y : Γ(M,⊤), f x = f y → ∃ n : ℕ, r ^ n • x = r ^ n • y := by
  let E := overTest D W.property W.val.ι
  let a : Arrow E D := subArrow D W
  letI := a.f.appTop.hom.toAlgebra
  letI := Module.compHom (A.obj E) a.f.appTop.hom
  letI : IsScalarTower D.ring E.ring (A.obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have loc : IsLocalization.Away r E.ring := by
    rcases W with ⟨U,hu⟩
    change U = _ at hw
    subst U
    letI := D.affine
    exact Γ_restrict_isLocalization D.V r
  have hl : IsLocalizedModule (Submonoid.powers r) (A.tr a) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers r) E.ring _).mpr (A.bc a)
  dsimp only
  constructor
  · intro y
    obtain ⟨⟨z,⟨_,n,rfl⟩⟩,hz⟩ := IsLocalizedModule.surj (Submonoid.powers r) (A.tr a)
      (ev A (sub_inside_range e W) y)
    obtain ⟨x,hx⟩ := (open_ev_bij A e).surjective z
    refine ⟨x,n,(sub_ev_bij A e W).injective ?_⟩
    rw [ev_sub_smul e W,ev_sub_res e W,hx]
    exact hz
  · intro x y h
    have hxy : A.tr a (ev A (inside_range e) x) = A.tr a (ev A (inside_range e) y) :=
      (ev_sub_res e W x).symm.trans ((congrArg (ev A (sub_inside_range e W)) h).trans
        (ev_sub_res e W y))
    obtain ⟨⟨_,n,rfl⟩,hn⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers r)
      (f := A.tr a) hxy
    refine ⟨n,(open_ev_bij A e).injective ?_⟩
    rw [ev_top_smul e,ev_top_smul e]
    exact hn

theorem local_tilde (A : System C Y) {B : CommRingCat.{u}} (p : Spec B ⟶ X Y)
    [IsOpenImmersion p] (h : ∃ i, ⊤ ≤ (p ≫ s.q) ⁻¹ᵁ C.opens i) :
    IsIso ((sheaf s A).restrict p).fromTildeΓ := by
  let D := asTest s p inferInstance h
  have e : s.pt D = p := pt_asTest _ _ _
  let M := (sheaf s A).restrict p
  apply (isIso_fromTildeΓ_iff_isLocalizing M).mpr
  intro r
  let W : (Spec B).affineOpens := ⟨PrimeSpectrum.basicOpen r,IsAffineOpen.Spec_basicOpen r⟩
  obtain ⟨hs,hi⟩ := denoms A e ((Scheme.ΓSpecIso B).inv r) W (basicOpen_eq_of_affine r).symm
  constructor
  · rintro ⟨_,n,rfl⟩
    rw [map_pow]
    exact (M.isUnit_algebraMap_end_of_le_basicOpen r le_rfl).pow n
  · intro y
    obtain ⟨x,n,hx⟩ := hs y
    refine ⟨⟨x,⟨r^n,n,rfl⟩⟩,?_⟩
    change (r^n) • (show Γ(M,W.val) from y) = _
    rw [smul_Spec_def,map_pow]
    exact hx
  · intro x y hxy
    obtain ⟨n,hn⟩ := hi x y hxy
    refine ⟨⟨r^n,n,rfl⟩,?_⟩
    change (r^n) • (show Γ(M,⊤) from x) = (r^n) • (show Γ(M,⊤) from y)
    simp only [smul_Spec_def,map_pow,TopologicalSpace.Opens.leTop,homOfLE_refl,
      CategoryTheory.op_id]
    exact hn

attribute [local instance] RingHomInvPair.of_ringEquiv in
theorem local_bundle (A : System C Y) {B : CommRingCat.{u}} (p : Spec B ⟶ X Y)
    [IsOpenImmersion p] (h : ∃ i, ⊤ ≤ (p ≫ s.q) ⁻¹ᵁ C.opens i) :
    IsFiniteLocallyFree ((sheaf s A).restrict p) := by
  let D := asTest s p inferInstance h
  have e : s.pt D = p := pt_asTest _ _ _
  let M := (sheaf s A).restrict p
  let N := moduleSpecΓFunctor.obj M
  let γ := (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv
  letI : RingHomInvPair γ.toRingHom γ.symm.toRingHom := ⟨by ext; simp, by ext; simp⟩
  letI : RingHomInvPair γ.symm.toRingHom γ.toRingHom := ⟨by ext; simp, by ext; simp⟩
  let φ : N ≃ₛₗ[γ.toRingHom] A.obj D :=
    LinearEquiv.ofBijective
      (show N →ₛₗ[γ.toRingHom] A.obj D from
        { toFun := ev A (inside_range e)
          map_add' := map_add _
          map_smul' := by
            intro r x
            change ev A _ (r • (show Γ(M,⊤) from x)) = _
            rw [smul_Spec_def, TopologicalSpace.Opens.leTop, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
              ConcreteCategory.id_apply]
            exact ev_top_smul e _ _ }) (open_ev_bij A e)
  letI : Module.Finite Γ(Spec B,⊤) (A.obj D) := A.finite D
  letI : Module.Projective Γ(Spec B,⊤) (A.obj D) := A.proj D
  have ht := (QCoh.finiteFree B N).mpr
    ⟨Module.Finite.of_surjective φ.symm.toLinearMap φ.symm.surjective,
      Module.Projective.of_equiv φ.symm⟩
  have hi : IsIso M.fromTildeΓ := local_tilde A p h
  intro z
  obtain ⟨W,hw,n,⟨f⟩⟩ := ht z
  exact ⟨W,hw,n,⟨(restrictFunctor W.ι).mapIso (asIso M.fromTildeΓ).symm ≪≫ f⟩⟩

open private shrink from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
theorem bundle (s : LineSquare Y) (A : System C Y) : IsFiniteLocallyFree (sheaf s A) := by
  intro x
  obtain ⟨W,hw,_,i,hi⟩ := nbhd C s (show x ∈ (⊤ : (X Y).Opens) from trivial)
  have hW : IsAffineOpen W.val := W.property
  let p := hW.fromSpec
  obtain ⟨z,hz⟩ := (show x ∈ Set.range p by rw [hW.range_fromSpec]; exact hw)
  have h : ⊤ ≤ (p ≫ s.q) ⁻¹ᵁ C.opens i := by
    intro z _
    exact hi (show p z ∈ (W.val : Set (X Y)) by rw [← hW.range_fromSpec]; exact ⟨_,rfl⟩)
  obtain ⟨V,hv,n,⟨f⟩⟩ := local_bundle A p (s := s) ⟨i,h⟩ z
  let U := p ''ᵁ V
  have hh : Set.range U.ι ⊆ Set.range (V.ι ≫ p) := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨⟨w,hw⟩,rfl⟩
  exact ⟨U,⟨z,hv,hz⟩,n,shrink (E := sheaf s A) (d := n) hh
    ⟨(restrictFunctorComp V.ι p).app _ ≪≫ f⟩⟩
end Sections
open Sections

/- Extend isomorphisms on open chart tests by scalar extension and then
by gluing. Independence of the chosen affine neighbourhood uses common refinements. -/
namespace Extend
variable {R : CommRingCat.{u}} {C : Charts R} {Y : Over (Spec R)}
  {D E G : Test C Y} {s : LineSquare Y} {A B : System C Y}

def GoodAt (s : LineSquare Y) (D : Test C Y) :=
  ∃ W : (X Y).affineOpens, Good s C W.val ∧ Inside s D W.val

lemma down (a : Arrow E D) (h : GoodAt s D) : GoodAt s E := by
  obtain ⟨W,hg,hi⟩ := h
  exact ⟨W,hg,hi.down a⟩

lemma cover (s : LineSquare Y) (D : Test C Y) (z : D.V) :
    ∃ U : D.V.affineOpens, z ∈ U.val ∧ GoodAt s (overTest D U.property U.val.ι) := by
  obtain ⟨W,hw,_,hg⟩ := nbhd C s (show s.pt D z ∈ (⊤ : (X Y).Opens) from trivial)
  obtain ⟨V,hv,k⟩ := sub_inside s D z hw
  exact ⟨V,hv,W,hg,k⟩

lemma ext_local {x y : A.obj D} (s : LineSquare Y)
    (h : ∀ {E : Test C Y} (a : Arrow E D), GoodAt s E → A.tr a x = A.tr a y) : x = y := by
  apply elem_ext
  intro z
  obtain ⟨U,hu,k⟩ := cover s D z
  exact ⟨U,hu,h _ k⟩

structure LocalIso (s : LineSquare Y) (A B : System C Y) where
  e (D : Test C Y) : GoodAt s D → A.obj D ≃ₗ[D.ring] B.obj D
  nat {E D : Test C Y} (a : Arrow E D) (h : GoodAt s D) (x : A.obj D) :
    B.tr a (e D h x) = e E (down a h) (A.tr a x)

namespace LocalIso
variable (l : LocalIso s A B)

def symm : LocalIso s B A where
  e D h := (l.e D h).symm
  nat a h x := by
    apply (l.e _ _).eq_symm_apply.mpr
    rw [← l.nat a h,LinearEquiv.apply_symm_apply]

lemma extend_unique (x : A.obj D) :
    ∃! y : B.obj D, ∀ {E : Test C Y} (a : Arrow E D) (h : GoodAt s E),
      B.tr a y = l.e E h (A.tr a x) := by
  refine elem_descend (GoodAt s) down (cover s D) (fun a h => l.e _ h (A.tr a x)) ?_
  intro G E b a h
  rw [l.nat,A.compose]

def extend (x : A.obj D) : B.obj D := (l.extend_unique x).exists.choose

lemma extend_tr (a : Arrow E D) (h : GoodAt s E) (x : A.obj D) :
    B.tr a (l.extend x) = l.e E h (A.tr a x) := (l.extend_unique x).exists.choose_spec a h

lemma natural (a : Arrow E D) (x : A.obj D) :
    B.tr a (l.extend x) = l.extend (A.tr a x) := by
  apply ext_local s
  intro G b h
  rw [← B.compose,l.extend_tr _ h,l.extend_tr b h,A.compose]

lemma left_inverse (x : A.obj D) : l.symm.extend (l.extend x) = x := by
  apply ext_local s
  intro E a h
  rw [l.symm.extend_tr a h,l.extend_tr a h]
  exact (l.e E h).symm_apply_apply _

def global (D : Test C Y) : A.obj D ≃ₗ[D.ring] B.obj D where
  toFun := l.extend
  invFun := l.symm.extend
  left_inv := l.left_inverse
  right_inv := l.symm.left_inverse
  map_add' := by
    intro x y
    apply ext_local s
    intro E a h
    rw [map_add,l.extend_tr a h,l.extend_tr a h,l.extend_tr a h,map_add,map_add]
  map_smul' := by
    intro r x
    apply ext_local s
    intro E a h
    rw [RingHom.id_apply,tr_smul,l.extend_tr a h,l.extend_tr a h,tr_smul,map_smul]
end LocalIso

def base (a : Arrow E D) (e : A.obj D ≃ₗ[D.ring] B.obj D) :
    A.obj E ≃ₗ[E.ring] B.obj E := by
  letI := a.f.appTop.hom.toAlgebra
  letI := Module.compHom (A.obj E) a.f.appTop.hom
  letI := Module.compHom (B.obj E) a.f.appTop.hom
  letI : IsScalarTower D.ring E.ring (A.obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower D.ring E.ring (B.obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (A.bc a).equiv.symm.trans ((e.baseChange D.ring E.ring).trans (B.bc a).equiv)

lemma base_apply (a : Arrow E D) (e : A.obj D ≃ₗ[D.ring] B.obj D) (x : A.obj D) :
    base (A := A) (B := B) a e (A.tr a x) = B.tr a (e x) := by
  simp [base]

lemma base_comp (a : Arrow E D) (b : Arrow G E) (e : A.obj D ≃ₗ[D.ring] B.obj D)
    (x : A.obj E) :
    B.tr b (base (A := A) (B := B) a e x) = base (A := A) (B := B) (b.comp a) e (A.tr b x) := by
  letI := a.f.appTop.hom.toAlgebra
  letI := Module.compHom (A.obj E) a.f.appTop.hom
  letI : IsScalarTower D.ring E.ring (A.obj E) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine IsTensorProduct.inductionOn (A.bc a) x ?_ ?_
  · intro r z
    change B.tr b (base (A := A) (B := B) a e (r • A.tr a z)) =
      base (A := A) (B := B) (b.comp a) e (A.tr b (r • A.tr a z))
    rw [map_smul,base_apply,tr_smul,tr_smul,← A.compose,map_smul,base_apply,B.compose]
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy]

lemma base_triangle (a : Arrow E D) (b : Arrow G E) (e : A.obj D ≃ₗ[D.ring] B.obj D)
    (d : A.obj E ≃ₗ[E.ring] B.obj E) (h : ∀ x, B.tr a (e x) = d (A.tr a x)) :
    base (A := A) (B := B) (b.comp a) e = base (A := A) (B := B) b d := by
  apply LinearEquiv.toLinearMap_injective
  apply linear_ext b
  intro z
  have he : base (A := A) (B := B) a e = d := by
    apply LinearEquiv.toLinearMap_injective
    apply linear_ext a
    intro x
    exact (base_apply a e x).trans (h x)
  simp only [LinearEquiv.coe_coe,← base_comp,he,base_apply]

structure OpenIso (s : LineSquare Y) (A B : System C Y) where
  e (D : Test C Y) : IsOpenImmersion (s.pt D) → A.obj D ≃ₗ[D.ring] B.obj D
  nat {E D : Test C Y} (a : Arrow E D) (hd : IsOpenImmersion (s.pt D))
    (he : IsOpenImmersion (s.pt E)) (x : A.obj D) :
    B.tr a (e D hd x) = e E he (A.tr a x)

lemma open_chart {W : (X Y).affineOpens} (h : Good s C W.val) :
    IsOpenImmersion (s.pt (openTest W h)) := by rw [pt_openTest]; infer_instance

lemma to_open (s : LineSquare Y) (E D : Test C Y) [IsOpenImmersion (s.pt D)]
    (h : Inside s E (s.pt D).opensRange) : Nonempty (Arrow E D) := by
  have hs : Set.range (s.pt E) ⊆ Set.range (s.pt D) := by
    rintro _ ⟨x,rfl⟩
    exact h (show x ∈ (⊤ : E.V.Opens) from trivial)
  exact ⟨(arrowOfPt _ (IsOpenImmersion.lift_fac _ _ hs)).choose⟩

lemma into_open_eq (s : LineSquare Y) (h : IsOpenImmersion (s.pt D)) (a b : Arrow E D) :
    a = b := by
  apply arrow_ext
  rw [← cancel_mono (s.pt D),s.pt_map,s.pt_map]

namespace OpenIso
variable (l : OpenIso s A B)

lemma independence (a : Arrow G D) (b : Arrow G E) (hd : IsOpenImmersion (s.pt D))
    (he : IsOpenImmersion (s.pt E)) (x : A.obj G) :
    base (A := A) (B := B) a (l.e D hd) x = base (A := A) (B := B) b (l.e E he) x := by
  apply elem_ext
  intro z
  have hz : s.pt G z ∈ (s.pt D).opensRange ⊓ (s.pt E).opensRange :=
    ⟨⟨a.f z,congrArg (fun f : G.V ⟶ X Y => f z) (s.pt_map a)⟩,
     ⟨b.f z,congrArg (fun f : G.V ⟶ X Y => f z) (s.pt_map b)⟩⟩
  obtain ⟨W,hw,le,hg⟩ := nbhd C s hz
  let F := openTest W hg
  have hf : IsOpenImmersion (s.pt F) := open_chart hg
  let i := (to_open s F D (openInside W hg (le.trans inf_le_left))).some
  let j := (to_open s F E (openInside W hg (le.trans inf_le_right))).some
  obtain ⟨V,hv,k⟩ := sub_inside s G z hw
  obtain ⟨c,_⟩ := lift_open k W.property hg
  let d := subArrow G V
  have hi := into_open_eq s hd (d.comp a) (c.comp i)
  have hj := into_open_eq s he (d.comp b) (c.comp j)
  refine ⟨V,hv,?_⟩
  rw [base_comp a d,base_comp b d,hi,hj,
    base_triangle i c _ _ (l.nat i hd hf),base_triangle j c _ _ (l.nat j he hf)]

def atGood (D : Test C Y) (h : GoodAt s D) : A.obj D ≃ₗ[D.ring] B.obj D :=
  let W := h.choose
  let hg := h.choose_spec.1
  let a := (lift_open h.choose_spec.2 W.property hg).choose
  base (A := A) (B := B) a (l.e _ (open_chart hg))

def localIso : LocalIso s A B where
  e := l.atGood
  nat a h x := by
    unfold atGood
    dsimp only
    rw [base_comp]
    exact l.independence _ _ _ _ _
end OpenIso
end Extend
/- The system associated to a bundle by pullback. On open immersions the
comparison is evaluation followed by pullback of sections. -/
namespace Pull
set_option maxHeartbeats 240000
open SchemeFoundations.LineBundles (pullbackSection)
open private pullbackSection_comp_hom from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private affine_pullback_sections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
open private pullSection_id from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

section
variable {X V W Z : Scheme.{u}} {p : W ⟶ X} {q : V ⟶ X} {r : Z ⟶ X}
  (M : X.Modules)
lemma sec_comp (f : W ⟶ V) (g : V ⟶ Z) (hf : f ≫ q = p) (hg : g ≫ r = q)
    (x : Γ((modulePullback r).obj M,⊤)) :
    transportSec f hf M (transportSec g hg M x) =
      transportSec (f ≫ g) (by rw [Category.assoc,hg,hf]) M x := by
  unfold transportSec
  erw [← pullbackSection_map f ((cmp g hg).hom.app M) ⊤,← ConcreteCategory.comp_apply,
    ← Hom.comp_app,cmp_comp f g hf hg,Hom.comp_app,ConcreteCategory.comp_apply]
  exact congrArg (((cmp (f ≫ g) (show (f ≫ g) ≫ r = p by
    rw [Category.assoc,hg,hf])).hom.app M).app ⊤)
    (pullbackSection_comp_hom f g ⊤ x)

lemma sec_id (x : Γ((modulePullback p).obj M,⊤)) :
    transportSec (𝟙 W) (Category.id_comp p) M x = x := by
  have he : (cmp (𝟙 W) (Category.id_comp p)).hom.app M =
      (pullbackId W).hom.app ((modulePullback p).obj M) := by
    have h := congrArg (fun e => NatTrans.app e M) (pseudofunctor_right_unitality p)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
    change (pullbackComp (𝟙 W) p).hom.app M ≫ (pullbackCongr (Category.id_comp p)).hom.app M = _
    rw [show (pullbackCongr (Category.id_comp p)).hom.app M = _ from h.symm]
    rw [Iso.hom_inv_id_app_assoc]
    exact Category.comp_id _
  unfold transportSec
  rw [he]
  exact pullSection_id x

def secTr (f : W ⟶ V) (hf : f ≫ q = p) :
    letI := Module.compHom Γ((modulePullback p).obj M,⊤) f.appTop.hom
    Γ((modulePullback q).obj M,⊤) →ₗ[Γ(V,⊤)] Γ((modulePullback p).obj M,⊤) := by
  letI := Module.compHom Γ((modulePullback p).obj M,⊤) f.appTop.hom
  refine ⟨⟨transportSec f hf M,?_⟩,?_⟩
  · intro x y
    unfold transportSec pullbackSection; simp only [map_add]
  · intro a x
    exact (congrArg (((cmp f hf).hom.app M).app ⊤)
      (((pullbackPushforwardAdjunction f).unit.app ((modulePullback q).obj M)).app_smul a x)).trans
        (((cmp f hf).hom.app M).app_smul (f.appTop a) (pullbackSection f x))

lemma bc (hm : IsFiniteLocallyFree M) [IsAffine V] [IsAffine W] (f : W ⟶ V) (hf : f ≫ q = p) :
    letI := f.appTop.hom.toAlgebra
    letI := Module.compHom Γ((modulePullback p).obj M,⊤) f.appTop.hom
    letI : IsScalarTower Γ(V,⊤) Γ(W,⊤) Γ((modulePullback p).obj M,⊤) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange Γ(W,⊤) (secTr M f hf) := by
  have hqc := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent _
    (pullBundle q hm)
  have ht := affine_pullback_sections f _ hqc (isAffineOpen_top W) (isAffineOpen_top V) le_top
  have eq : f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app
  rw [eq] at ht
  obtain ⟨e,he⟩ := ht
  let c : Γ((modulePullback f).obj ((modulePullback q).obj M),⊤) ≃ₗ[Γ(W,⊤)] Γ((modulePullback p).obj M,⊤) := ((Specs.SchemeFoundations.AffineModuleOperations.sectionsOn W ⊤).mapIso
    ((cmp f hf).app M)).toLinearEquiv
  letI := f.appTop.hom.toAlgebra
  letI := Module.compHom Γ((modulePullback p).obj M,⊤) f.appTop.hom
  letI : IsScalarTower Γ(V,⊤) Γ(W,⊤) Γ((modulePullback p).obj M,⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  apply IsBaseChange.of_equiv (f := secTr M f hf) (e.trans c)
  intro x
  rw [LinearEquiv.trans_apply,he]
  change c (((modulePullback f).obj ((modulePullback q).obj M)).presheaf.map
    (𝟙 _) (pullbackSection f x)) = _
  rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
  rfl
end

variable {R : CommRingCat.{u}} {C : Charts R} {Y : Over (Spec R)}
  {D E G : Test C Y} {s : LineSquare Y} {A : System C Y}

abbrev obj (s : LineSquare Y) (M : Bundle Y) (D : Test C Y) :=
  (Specs.SchemeFoundations.AffineModuleOperations.sectionsOn D.V ⊤).obj
    ((modulePullback (s.pt D)).obj M.val)

lemma fp (s : LineSquare Y) (M : Bundle Y) (D : Test C Y) :
    Module.Finite D.ring (obj s M D) ∧ Module.Projective D.ring (obj s M D) := by
  letI := D.affine
  exact EtaFrameAffine.finiteProjective _ (pullBundle (s.pt D) M.property) (isAffineOpen_top D.V)

def sys (s : LineSquare Y) (M : Bundle Y) (C : Charts R) : System C Y where
  obj := obj s M
  finite D := (fp s M D).1
  proj D := (fp s M D).2
  tr a := secTr M.val a.f (s.pt_map a)
  bc {E D} a := by
    letI := D.affine
    letI := E.affine
    exact bc M.val M.property a.f (s.pt_map a)
  identity D x := sec_id M.val x
  compose g f x := (sec_comp M.val g.f f.f (s.pt_map g) (s.pt_map f) x).symm

section PullLE
variable {X V W : Scheme.{u}} {p : W ⟶ X} {q : V ⟶ X} {M : X.Modules}
  {U U' : X.Opens}
def ple (p : W ⟶ X) (h : ⊤ ≤ p ⁻¹ᵁ U) (x : Γ(M,U)) :
    Γ((modulePullback p).obj M,⊤) :=
  ((modulePullback p).obj M).presheaf.map (homOfLE h).op (pullbackSection p x)

lemma ple_bij (p : W ⟶ X) [IsOpenImmersion p] (h : ⊤ ≤ p ⁻¹ᵁ U) (hu : U ≤ area p) :
    Function.Bijective (ple (M := M) p h) := by
  have := homOfLE_isIso_of_eq h (top_le_iff.mp h).symm
  exact (ConcreteCategory.bijective_of_isIso
    (((modulePullback p).obj M).presheaf.map (homOfLE h).op)).comp (EtaPullHom.open_bij p M U hu)

lemma ple_res (p : W ⟶ X) (h : ⊤ ≤ p ⁻¹ᵁ U) (h' : ⊤ ≤ p ⁻¹ᵁ U')
    (j : U' ⟶ U) (x : Γ(M,U)) :
    ple p h' (M.presheaf.map j.op x) = ple p h x := by
  have hn : pullbackSection p (M.presheaf.map j.op x) =
      ((modulePullback p).obj M).presheaf.map
        ((TopologicalSpace.Opens.map p.base).map j).op (pullbackSection p x) :=
    PresheafOfModules.naturality_apply ((pullbackPushforwardAdjunction p).unit.app M).val j.op x
  unfold ple
  rw [hn,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
  rfl

lemma ple_comp (a : W ⟶ V) (e : a ≫ q = p) (h : ⊤ ≤ q ⁻¹ᵁ U)
    (k : ⊤ ≤ p ⁻¹ᵁ U) (x : Γ(M,U)) :
    transportSec a e M (ple q h x) = ple p k x := by
  subst p
  let L := (modulePullback q).obj M
  let t := pullbackSection q x
  let c := (pullbackComp a q).hom.app M
  have h₁ : pullbackSection a (L.presheaf.map (homOfLE h).op t) =
      ((modulePullback a).obj L).presheaf.map
        ((TopologicalSpace.Opens.map a.base).map (homOfLE h)).op (pullbackSection a t) :=
    PresheafOfModules.naturality_apply ((pullbackPushforwardAdjunction a).unit.app L).val
      (homOfLE h).op t
  have hc : (cmp a (rfl : a ≫ q = a ≫ q)).hom.app M = c := by
    simp only [EtaHomParam.cmp,pullbackCongr,eqToIso_refl,Iso.trans_refl,c]
  unfold transportSec
  rw [hc]
  change c.app ⊤ (pullbackSection a (L.presheaf.map (homOfLE h).op t)) = _
  rw [h₁]
  have hn := PresheafOfModules.naturality_apply c.val (homOfLE k).op (pullbackSection a t)
  exact hn.trans (congrArg (((modulePullback (a ≫ q)).obj M).presheaf.map (homOfLE k).op)
    (pullbackSection_comp_hom a q U x))
end PullLE

abbrev model (s : LineSquare Y) (A : System C Y) : Bundle Y := ⟨sheaf s A,bundle s A⟩

set_option maxHeartbeats 500000
def evEquiv (s : LineSquare Y) (A : System C Y) (D : Test C Y) [IsOpenImmersion (s.pt D)] :
    Γ((sheaf s A).restrict (s.pt D),⊤) ≃ₗ[D.ring] A.obj D :=
  LinearEquiv.ofBijective
    (show Γ((sheaf s A).restrict (s.pt D),⊤) →ₗ[D.ring] A.obj D from
    { toFun := ev A (inside_range (D := D) (s := s) rfl)
      map_add' := map_add _
      map_smul' := ev_top_smul (A := A) (s := s) (D := D) rfl })
    (open_ev_bij A (s := s) (D := D) rfl)

def pullEquiv (s : LineSquare Y) (A : System C Y) (D : Test C Y) [IsOpenImmersion (s.pt D)] :
    Γ((sheaf s A).restrict (s.pt D),⊤) ≃ₗ[D.ring] (sys s (model s A) C).obj D := by
  let p := s.pt D
  let h := inside_range (D := D) (s := s) rfl
  refine LinearEquiv.ofBijective
    (show Γ((sheaf s A).restrict (s.pt D),⊤) →ₗ[D.ring] (sys s (model s A) C).obj D from
    { toFun := ple (M := sheaf s A) p h
      map_add' := ?_
      map_smul' := ?_ }) (ple_bij (M := sheaf s A) p h le_rfl)
  · intro x y
    unfold ple pullbackSection
    simp only [map_add]
  · intro r x
    change ple p h ((p.appIso ⊤).inv r • (show Γ(sheaf s A,_) from x)) =
      r • (show Γ((modulePullback p).obj (sheaf s A),⊤) from ple p h x)
    unfold ple pullbackSection
    rw [Hom.app_smul]
    let M := (modulePullback p).obj (sheaf s A)
    change M.presheaf.map (homOfLE h).op (p.app (area p) ((p.appIso ⊤).inv r) • _) = _
    have he : p.app (area p) ≫ D.V.presheaf.map (homOfLE h).op = (p.appIso ⊤).hom :=
      (p.appIso_hom' ⊤).symm
    rw [M.map_smul,← ConcreteCategory.comp_apply,he,Iso.inv_hom_id_apply]

def openIso (s : LineSquare Y) (A : System C Y) : Extend.OpenIso s A (sys s (model s A) C) where
  e D h := (evEquiv s A D).symm.trans (pullEquiv s A D)
  nat {E D} a hd he x := by
    obtain ⟨t,rfl⟩ := (evEquiv s A D).surjective x
    have le : area (s.pt E) ≤ area (s.pt D) := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨a.f z,trivial,congrArg (fun f : E.V ⟶ X Y => f z) (s.pt_map a)⟩
    let j := homOfLE le
    let u : Γ((sheaf s A).restrict (s.pt E),⊤) := (sheaf s A).presheaf.map j.op t
    have hu : A.tr a (evEquiv s A D t) = evEquiv s A E u :=
      (ev_tr (A := A) (inside_range (s := s) (D := D) rfl) a t).trans
        (ev_res (A := A) (inside_range (s := s) (D := E) rfl) j t).symm
    rw [hu,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
    let h := inside_range (D := D) (s := s) rfl
    let k := inside_range (D := E) (s := s) rfl
    exact (ple_comp (M := sheaf s A) a.f (s.pt_map a) h (h.down a) t).trans
      (ple_res (M := sheaf s A) (s.pt E) (h.down a) k j t).symm

def realize (s : LineSquare Y) (A : System C Y) : Realization s A (model s A) where
  e D r h := by
    subst r
    exact (openIso s A).localIso.global D
  natural {E D} a {r r'} h h' w x := by
    subst h h'
    exact (openIso s A).localIso.natural a x
end Pull

theorem comparison : Specs.GeoVolumeTwo.EtaParamChartMaps.statement.{u} := by
  intro R _ _ C Y _ _
  obtain ⟨s⟩ := square_exists C Y
  exact comparison_of_realizations s fun A => ⟨Pull.model s A,⟨Pull.realize s A⟩⟩

end GeoVolumeTwo.EtaParamChartMaps
