import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result5_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ProjectionK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PointCompact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Clutching

noncomputable section
namespace IndexGeometry.TOP05.Operator
open JointGeometry.Spectra.Specs AN10 AN10.Star.Spec AN10.StableData.Spec
open AN10.D01.Groups AN10.D01.Basics AN10.ProjectionNormal AN10.Suspension.Spec
open ProjectionK BundleKSpec Algebra GrothendieckAddGroup
open scoped unitInterval ZeroAtInfty OnePoint
universe u
set_option maxHeartbeats 1300000
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
set_option linter.style.haveILetI false

abbrev atMat (p : Rep X) (x : X) : Matrix (Fin p.1) (Fin p.1) ℂ :=
  Matrix.of fun i j => p.2.val i j x

lemma pointRank {E : PlaneBundle ℂ Unit} {p : Rep Unit} (h : Represents E p) :
    E.rank () = (atMat p ()).rank := by
  obtain ⟨S,⟨e⟩⟩ := h
  let s (v : E.Fiber ()) : Swan.Γ S :=
    ⟨fun _ => v,(S.mem _).mpr (show Continuous _ from continuous_of_discreteTopology)⟩
  let L : E.Fiber () →ₗ[ℂ] (Fin p.1 → ℂ) := {
    toFun v i := (e (s v)).val i ()
    map_add' v w := by
      change (fun i => (e (s v + s w)).val i ()) = _
      rw [map_add]
      rfl
    map_smul' c v := by
      change (fun i => (e (ContinuousMap.const Unit c • s v)).val i ()) = _
      rw [map_smul]
      rfl }
  have inj : Function.Injective L := by
    intro a b hab
    have eq : s a = s b := e.injective (Subtype.ext (funext fun i =>
      ContinuousMap.ext fun _ => congrFun hab i))
    exact congrArg (fun z : Swan.Γ S => z.val ()) eq
  have range : LinearMap.range L = LinearMap.range (atMat p ()).mulVecLin := by
    have eq (z : Projectives.Columns Unit p.1) :
        (fun i => action p.2.val z i ()) = (atMat p ()).mulVecLin (fun i => z i ()) := by
      funext i
      simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,ContinuousMap.coe_sum,
        Finset.sum_apply,ContinuousMap.mul_apply]
      rfl
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨z,hz⟩ := (e (s a)).property
      exact ⟨_,(eq z).symm.trans (congrArg (fun y : Projectives.Columns Unit p.1 =>
        fun i => y i ()) hz)⟩
    · rintro ⟨z,rfl⟩
      let y := fun i => ContinuousMap.const Unit (z i)
      obtain ⟨a,ha⟩ := e.surjective (ret p y)
      refine ⟨a.val (),?_⟩
      have he : s (a.val ()) = a := Swan.extS S fun _ => rfl
      change (fun i => (e (s (a.val ()))).val i ()) = _
      rw [he,ha]
      exact eq y
  let c := (VectorBundle.continuousLinearEquivAt ℂ (E.part (E.rank ())).F
    (E.part (E.rank ())).E ⟨(),rfl⟩).toLinearEquiv
  unfold Matrix.rank
  rw [← range,LinearMap.finrank_range_of_inj inj]
  exact (E.dimension _).symm.trans c.finrank_eq.symm

lemma fiberRank {E : PlaneBundle ℂ X} {p : Rep X} (h : Represents E p) (x : X) :
    E.rank x = (atMat p x).rank := by
  obtain ⟨_,a⟩ := ProjectionK.pull (ContinuousMap.const Unit x) h
  exact pointRank a

open AN10.StableOperations
abbrev hom {C D : Type u} [CStarAlgebra C] [CStarAlgebra D]
    (a : C ≃⋆ₐ[ℂ] D) := a.toStarAlgHom.toNonUnitalStarAlgHom

lemma roundTrip {C D : Type u} [CStarAlgebra C] [CStarAlgebra D]
    (a : C ≃⋆ₐ[ℂ] D) (z : GV C) : gvMap (hom a.symm) (gvMap (hom a) z) = z := by
  induction z using gv_ind with
  | diff hx hy =>
    rw [map_sub,gv_of,gv_of,map_sub,gv_of,gv_of]
    congr 1 <;> apply congrArg of <;> apply vcongr <;> apply CStarMatrix.ext_iff.mp <;>
      intro i j <;> exact a.symm_apply_apply _

def transportGV {C D : Type u} [CStarAlgebra C] [CStarAlgebra D]
    (a : C ≃⋆ₐ[ℂ] D) : GV C ≃+ GV D where
  toFun := gvMap (hom a)
  invFun := gvMap (hom a.symm)
  left_inv := roundTrip a
  right_inv := roundTrip a.symm
  map_add' := map_add _

variable {B D : BasedSpace.{u}} {A R : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra R]

def total (c : Chart B A) : BundleKSpec.Group ℂ B ≃+ GV (U A) :=
  letI := c.compact
  letI := c.haus
  (ProjectionK.compare B).choose.trans (transportGV c.unit.symm)

lemma totalValue (c : Chart B A) :
    letI := c.compact
    letI := c.haus
    ∀ {E : PlaneBundle ℂ B} {a : Rep B}, Represents E a →
    total c (ofBundle E) = of (v (ampP (hom c.unit.symm) a.2.property)) := by
  let := c.compact
  let := c.haus
  intro E a h
  change gvMap _ ((ProjectionK.compare B).choose _) = _
  rw [(ProjectionK.compare B).choose_spec,classOf h]
  exact gv_of _ _

lemma totalRank (c : Chart B A) (z : BundleKSpec.Group ℂ B) :
    epsilonStar A (total c z) = rankAt ℂ B.point z := by
  letI := c.compact
  letI := c.haus
  have gen (E : PlaneBundle ℂ B) :
      epsilonStar A (total c (ofBundle E)) = rankAt ℂ B.point (ofBundle E) := by
    obtain ⟨a,h⟩ := hasRep E
    rw [totalValue c h,epsilonStar_of A ⟨_,_,ampP (hom c.unit.symm) a.2.property⟩]
    change _ = (E.rank B.point : ℤ) - (↑(0 : ℕ) : ℤ)
    rw [Nat.cast_zero,sub_zero,fiberRank h]
    apply congrArg (fun m : Matrix (Fin a.1) (Fin a.1) ℂ => (m.rank : ℤ))
    ext i j
    exact (c.aug (c.unit.symm (a.2.val i j))).symm.trans
      (congrArg (fun w : C(B,ℂ) => w B.point) (c.unit.apply_symm_apply _))
  obtain ⟨E,F,rfl⟩ := BundleK.exists_difference z
  rw [map_sub,map_sub,map_sub,gen,gen]

lemma kernel (c : Chart B A) (z : BundleKSpec.Group ℂ B) :
    total c z ∈ (epsilonStar A).ker ↔ z ∈ (evaluation ℂ B.point).ker := by
  rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,totalRank]
  exact (BundleK.evaluation_zero_iff _ _).symm

def relativeIso (c : Chart B A) : reduced ℂ B ≃+ D01.Groups.K0 A where
  toFun z := ⟨total c z.val,(kernel c _).mpr z.property⟩
  invFun z := ⟨(total c).symm z.val,(kernel c _).mp (by rw [AddEquiv.apply_symm_apply]; exact z.property)⟩
  left_inv z := Subtype.ext ((total c).symm_apply_apply _)
  right_inv z := Subtype.ext ((total c).apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add (total c) x.val y.val)

lemma algebraPull (c : Chart B A) (d : Chart D R) (f : BasedMap D B) :
    ∃ φ : A →⋆ₙₐ[ℂ] R, ∀ z, d.unit (Unitization.starMap φ z) = (c.unit z).comp f.hom := by
  letI := c.compact
  letI := d.compact
  let L := (hom d.unit.symm).comp ((pre f.hom).comp ((hom c.unit).comp (inclusion A)))
  have h (a : A) : (L a).fst = 0 := by
    rw [← show d.unit (L a) D.point = (L a).fst from d.aug _]
    change d.unit (d.unit.symm ((c.unit (inclusion A a)).comp f.hom)) _ = _
    rw [StarAlgEquiv.apply_symm_apply,ContinuousMap.comp_apply,f.point_eq,c.aug]
    rfl
  have eq (a : A) : inclusion R (L a).snd = L a := by
    have hh := Unitization.inl_fst_add_inr_snd_eq (L a)
    rw [h,Unitization.inl_zero,zero_add] at hh
    exact hh
  have inj : Function.Injective (inclusion R) := Unitization.inr_injective
  let φ : A →⋆ₙₐ[ℂ] R := {
    toFun a := (L a).snd
    map_zero' := inj (by rw [eq,map_zero,map_zero])
    map_add' a b := inj (by rw [eq,map_add,map_add,eq,eq])
    map_mul' a b := inj (by rw [eq,map_mul,map_mul,eq,eq])
    map_smul' a b := inj (by rw [eq,map_smul,map_smul,eq]; rfl)
    map_star' a := inj (by rw [eq,map_star,map_star,eq]) }
  let p : C(B,ℂ) →⋆ₐ[ℂ] C(D,ℂ) :=
    { ContinuousMap.compRightAlgHom ℂ ℂ f.hom with map_star' := fun _ => rfl }
  suffices d.unit.toStarAlgHom.comp (Unitization.starMap φ) =
      p.comp c.unit.toStarAlgHom from ⟨φ,DFunLike.congr_fun this⟩
  apply Unitization.starAlgHom_ext
  apply NonUnitalStarAlgHom.ext
  intro a
  change d.unit (Unitization.starMap φ (Unitization.inr a)) = _
  rw [Unitization.starMap_inr]
  change d.unit (inclusion R (L a).snd) = _
  rw [eq]
  exact d.unit.apply_symm_apply _

lemma naturalChart (c : Chart B A) (d : Chart D R) (f : BasedMap D B)
    (φ : A →⋆ₙₐ[ℂ] R) (h : ∀ z, d.unit (Unitization.starMap φ z) = (c.unit z).comp f.hom) :
    ∃ P : reduced ℂ B →+ reduced ℂ D, pullsReduced f P ∧
      ∀ z, relativeIso d (P z) = kZero φ (relativeIso c z) := by
  letI := c.compact
  letI := d.compact
  letI := c.haus
  letI := d.haus
  obtain ⟨H,hH,_⟩ := BundleGroup.pull f.hom
  have gen (E : PlaneBundle ℂ B) :
      total d (H (ofBundle E)) = gvMap (unitMap φ) (total c (ofBundle E)) := by
    obtain ⟨a,ha⟩ := hasRep E
    obtain ⟨b,hb⟩ := ProjectionK.pull f.hom ha
    rw [hH E,totalValue d hb,totalValue c ha,gv_of]
    apply congrArg of
    apply vcongr
    apply CStarMatrix.ext_iff.mp
    intro i j
    apply d.unit.injective
    change d.unit (d.unit.symm ((a.2.val i j).comp f.hom)) =
      d.unit (Unitization.starMap φ (c.unit.symm (a.2.val i j)))
    rw [h,StarAlgEquiv.apply_symm_apply,StarAlgEquiv.apply_symm_apply]
  have eq (z : BundleKSpec.Group ℂ B) :
      total d (H z) = gvMap (unitMap φ) (total c z) := by
    obtain ⟨E,F,rfl⟩ := BundleK.exists_difference z
    rw [map_sub,map_sub,map_sub,map_sub,gen,gen]
  let P := (relativeIso d).symm.toAddMonoidHom.comp ((kZero φ).comp (relativeIso c).toAddMonoidHom)
  have hp (z) : relativeIso d (P z) = kZero φ (relativeIso c z) :=
    (relativeIso d).apply_symm_apply _
  refine ⟨P,⟨H,hH,fun z => (total d).injective ?_⟩,hp⟩
  rw [eq]
  exact congrArg Subtype.val (hp z)

lemma sends (φ : A →⋆ₙₐ[ℂ] R) : SendsZero projectionMonoid scalarRank φ (kZero φ) := by
  intro z i j x y hx hy h
  refine ⟨ampP (unitMap φ) hx,ampP (unitMap φ) hy,?_⟩
  change gvMap (unitMap φ) z.val = of (v _) - of (v _)
  change z.val = of (v hx) - of (v hy) at h
  rw [h,map_sub,gv_of,gv_of]
  rfl

lemma absIso : absolute.{u} projectionMonoid scalarRank := by
  refine ⟨operatorEquiv,?_,?_⟩
  · intro X _ _ _ E a h
    exact ⟨ampP (inclusion C(X,ℂ)) a.2.property,operatorValue h⟩
  · intro X Y _ _ _ _ _ _ f
    obtain ⟨P,hP,_⟩ := BundleGroup.pull f
    exact ⟨pre f,kZero (pre f),P,fun _ => rfl,sends _,hP,ProjectionK.natural f P hP⟩

open AN10.ClutchMap.Spec in
lemma suspPull (m : Model B A) (n : Model D R) (f : BasedMap D B)
    (φ : A →⋆ₙₐ[ℂ] R) (h : ∀ z, n.base.unit (Unitization.starMap φ z) =
      (m.base.unit z).comp f.hom) (z : U (SA A)) :
    n.susp.unit (Unitization.starMap (mapSA φ) z) = (m.susp.unit z).comp (suspMap f).hom := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep y
  change n.susp.unit _ (suspMk D t x) = m.susp.unit z (suspMk B t (f x))
  rw [n.coord,m.coord]
  have eq : Unitization.starMap (evaluate t) (Unitization.starMap (mapSA φ) z) =
      Unitization.starMap φ (Unitization.starMap (evaluate t) z) := by
    change (Unitization.starMap (evaluate t) |>.comp (Unitization.starMap (mapSA φ))) z =
      (Unitization.starMap φ |>.comp (Unitization.starMap (evaluate t))) z
    rw [← Unitization.starMap_comp,← Unitization.starMap_comp]
    rfl
  rw [eq,h]
  rfl

lemma relIso (hm : pairModels.{u}) : comparison.{u} projectionMonoid scalarRank unitaryGroup := by
  refine ⟨fun c => relativeIso c,D01.Clutching.suspensionIso,?_,?_,?_,?_,?_⟩
  · intro B A _ c
    let := c.compact
    let := c.haus
    exact ⟨total c,fun {_ a} h => ⟨ampP (hom c.unit.symm) a.2.property,totalValue c h⟩,
      totalRank c,fun _ => rfl⟩
  · intro X _ _ _ D h
    obtain ⟨m,_⟩ := hm D h
    exact ⟨m,relativeIso m.base,(relativeIso m.susp).trans (D01.Clutching.suspensionIso _),rfl,rfl⟩
  · intro A _ i x hx
    exact ⟨ClutchMap.existsFrame hx,fun z hP e w hw =>
      ⟨ClutchMap.endRel hx hw,ClutchMap.formula hx z hP e hw⟩⟩
  · intro A _ i j x hx z hP e d w hw a b hab
    exact ClutchMap.diagonal hx z hP e d hw a b hab
  · intro B D A R _ _ m n f
    obtain ⟨φ,h⟩ := algebraPull m.base n.base f
    obtain ⟨P,hP,e⟩ := naturalChart m.base n.base f φ h
    obtain ⟨Q,hQ,k⟩ := naturalChart m.susp n.susp (suspMap f) (mapSA φ) (suspPull m n f φ h)
    refine ⟨φ,kZero φ,kOne φ,P,Q,?_,sends φ,fun hx => ⟨ampU φ hx,rfl⟩,hP,hQ,e,?_⟩
    · intro a
      have t := h (Unitization.inr a)
      rw [Unitization.starMap_inr] at t
      exact t
    · intro z
      change ClutchMap.sigma R (relativeIso n.susp (Q z)) = kOne φ (ClutchMap.sigma A _)
      rw [k,ClutchMap.natural]
      rfl

def suspendHomeo (e : B ≃ₜ D) (h : e B.point = D.point) :
    suspension B ≃ₜ suspension D where
  toFun := (suspMap (X:=B) (Y:=D) ⟨⟨e,e.continuous⟩,h⟩).hom
  invFun := (suspMap (X:=D) (Y:=B) ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr h.symm⟩).hom
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _
  left_inv y := by
    obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep y
    exact congrArg (suspMk B t) (e.symm_apply_apply x)
  right_inv y := by
    obtain ⟨⟨t,x⟩,rfl⟩ := Quot.exists_rep y
    exact congrArg (suspMk D t) (e.apply_symm_apply x)

variable {Y : Type u} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
open ZeroAtInftyContinuousMap
def functions (e : B ≃ₜ OnePoint Y) : U C₀(Y,ℂ) ≃⋆ₐ[ℂ] C(B,ℂ) :=
  (unitizationStarAlgEquiv Y ℂ ℂ).trans {
    toFun a := a.comp ⟨e,e.continuous⟩
    invFun a := a.comp ⟨e.symm,e.symm.continuous⟩
    left_inv a := ContinuousMap.ext fun x => congrArg a (e.apply_symm_apply x)
    right_inv a := ContinuousMap.ext fun x => congrArg a (e.symm_apply_apply x)
    map_mul' _ _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    map_star' _ := rfl }

lemma atInf (e : B ≃ₜ OnePoint Y) (z : U C₀(Y,ℂ)) (x : B) (h : e x = ∞) :
    functions (B:=B) e z x = z.fst := by
  change unitizationEquiv Y ℂ z (e x) = _
  rw [h,unitizationEquiv_apply_infty]

lemma atCoe (e : B ≃ₜ OnePoint Y) (z : U C₀(Y,ℂ)) (x : B) (y : Y) (h : e x = ↑y) :
    functions (B:=B) e z x = z.fst + z.snd y := by
  change unitizationEquiv Y ℂ z (e x) = _
  rw [h,unitizationEquiv_apply_coe]

lemma components (φ : A →⋆ₙₐ[ℂ] R) (z : U A) :
    (Unitization.starMap φ z).fst = z.fst ∧ (Unitization.starMap φ z).snd = φ z.snd := by
  rw [Unitization.starMap_apply,Unitization.algebraMap_eq_inl]
  simp

def liftEquiv (φ : A →⋆ₙₐ[ℂ] R) (h : Function.Bijective φ) : U A ≃⋆ₐ[ℂ] U R :=
  StarAlgEquiv.ofBijective (Unitization.starMap φ)
    ⟨Unitization.starMap_injective (φ:=φ) h.1,Unitization.starMap_surjective (φ:=φ) h.2⟩

lemma chartOf (e : B ≃ₜ OnePoint Y) (h : e B.point = ∞)
    (F : A →⋆ₙₐ[ℂ] C₀(Y,ℂ)) (hf : Function.Bijective F) :
    ∃ d : Chart B A, ∀ z, d.unit z = functions (B:=B) e (Unitization.starMap F z) := by
  let l := liftEquiv F hf
  have eq (z : U A) : l z = Unitization.starMap F z := rfl
  refine ⟨⟨e.symm.compactSpace,e.symm.t2Space,l.trans (functions (B:=B) e),?_⟩,fun z => congrArg (functions (B:=B) e) (eq z)⟩
  · intro z
    change functions (B:=B) e (l z) B.point = z.fst
    rw [eq,atInf (B:=B) e _ _ h,(components F z).1]

open AN10.ClutchMap.Spec in
lemma modelOf (e : B ≃ₜ OnePoint Y) (h : e B.point = ∞) :
    ∃ m : Model B C₀(Y,ℂ), m.base.unit = functions (B:=B) e := by
  obtain ⟨t,_,_,hr,all⟩ := PointCompact.cylinder.{u}
  obtain ⟨⟨a,ha,aj⟩,F,hF,hj⟩ := all Y
  let b := (suspendHomeo (B:=B) (D:=compactification Y) e h).trans a
  have hb : b (suspension B).point = ∞ := by
    change a (suspMk (compactification Y) 0 (e B.point)) = _
    rw [suspMk_eq_point (X:=compactification Y) (t:=0) (x:=e B.point) (.inl rfl),ha]
  let c : Chart B C₀(Y,ℂ) :=
    ⟨e.symm.compactSpace,e.symm.t2Space,functions (B:=B) e,fun z => atInf (B:=B) e z _ h⟩
  obtain ⟨d,hd⟩ := chartOf (B:=suspension B) (Y:=Y × ℝ) (A:=SA C₀(Y,ℂ)) b hb F hF
  refine ⟨⟨c,d,?_⟩,rfl⟩
  intro z i x
  rw [hd]
  change functions (B:=suspension B) b (Unitization.starMap F z) (suspMk B i x) =
    functions (B:=B) e (Unitization.starMap (evaluate i) z) x
  cases hx : e x using OnePoint.rec with
  | infty =>
    have ex : x = B.point := e.injective (hx.trans h.symm)
    rw [atInf (B:=B) e _ x hx,ex,suspMk_eq_point (X:=B) (t:=i) (x:=B.point) (.inr (.inr rfl)),atInf (B:=suspension B) b _ _ hb,
      (components F z).1,(components (evaluate i) z).1]
  | coe y =>
    rw [atCoe (B:=B) e _ x y hx,(components (evaluate i) z).1,(components (evaluate i) z).2]
    change _ = z.fst + z.snd.val i y
    by_cases hi : i ∈ ({0,1} : Set I)
    · rw [suspMk_eq_point (X:=B) (t:=i) (x:=x) (hi.imp_right Or.inl),atInf (B:=suspension B) b _ _ hb,(components F z).1,
        z.snd.property i hi,ZeroAtInftyContinuousMap.zero_apply,add_zero]
    have hi' : i ∈ Set.range t := by
      rw [hr,Set.mem_Ioo,unitInterval.pos_iff_ne_zero,unitInterval.lt_one_iff_ne_one]
      exact ⟨fun k => hi (.inl k),fun k => hi (.inr k)⟩
    obtain ⟨r,rfl⟩ := hi'
    have be : b (suspMk B (t r) x) = ↑(y,r) := by
      change a (suspMk (compactification Y) (t r) (e x)) = _
      rw [hx,aj]
    rw [atCoe (B:=suspension B) b _ _ (y,r) be,(components F z).1,(components F z).2,hj]

lemma models : pairModels.{u} := by
  intro X _ _ _ D h
  let := h.isOpen_compl.locallyCompactSpace
  obtain ⟨e,he,q,hq,hx⟩ := PointCompact.pair D h
  obtain ⟨m,hm⟩ := modelOf (B:=pairSpace D h) e he
  refine ⟨m,q,⟨e,he,hx⟩,hq,fun f x => ?_⟩
  rw [hm,atCoe (B:=pairSpace D h) e _ _ x (hx x)]
  exact zero_add _

theorem commutative : operatorType.{u} :=
  ⟨models,projectionMonoid,scalarRank,unitaryGroup,absIso,relIso models⟩
end IndexGeometry.TOP05.Operator
