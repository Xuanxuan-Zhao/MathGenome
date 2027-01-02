import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Koszul
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_A1
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace IndexGeometry.TOP05.KoszulClass
open KoszulSpec KoszulClassSpec RelativeKSpec Thom
universe u

theorem exactResult : exactType.{u} := by
  intro X _ E x v hv a
  constructor
  · intro ha
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    refine ⟨wedge l a, ?_⟩
    simpa [ha,hl,Koszul.wedge_zero] using Koszul.cartan v l a
  · rintro ⟨b,rfl⟩
    exact Koszul.contract_sq v b

open FamilyLoops.DualLine in
theorem clutchResult : clutchType := by
  refine ⟨⟨frameAt,fun i p hp v => frameGood i p hp v,?_⟩,rfl⟩
  intro w a
  rw [frameRelation,smul_smul]
  have hx : BottSpec.z w * star (BottSpec.z w) = 1 := by
    change (w : ℂ) * (starRingEnd ℂ) (w : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj,Circle.coe_inv,mul_inv_cancel₀ w.coe_ne_zero]
  rw [hx,one_smul]

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {E : PlaneBundle ℂ X} {g : E.Metric}

lemma uniqueTriple (A B : Model E g) :
    RelativeKSpec.mk A.rep = RelativeKSpec.mk B.rep := by
  obtain ⟨e,he,_,hm,a,ha,eq⟩ := Koszul.independent A B
  have hj : (⟨e,e.continuous⟩ : C(Disk E g,Disk E g)) = ContinuousMap.id _ := by
    ext p : 1
    apply Subtype.ext
    change (e p).val = p.val
    rw [he]
    by_cases h : normSq E g p.val = 0
    · have hv := (Koszul.norm_zero g p.val).mp h
      unfold scale
      rw [hv,smul_zero,← hv,Transport.point_vector]
    rw [div_self h,Real.sqrt_one,Koszul.scale_one]
  have t : ∀ f : C(Disk E g,Disk E g), f = ContinuousMap.id _ →
      ∀ h : Set.MapsTo f (boundary E g) (boundary E g), IsRestriction a B.rep f h →
        RelativeKSpec.mk a = RelativeKSpec.mk B.rep := by
    rintro _ rfl _ hi
    exact Quotient.sound (Rel.iso hi)
  exact eq.trans (t _ hj hm ha)

theorem classResult : classType.{u} := by
  refine ⟨Koszul.bundle,?_⟩
  intro X _ _ _ E g h
  let := Koszul.disk_compact E g
  let := Koszul.disk_haus E g
  obtain ⟨A⟩ := Koszul.model_exists g
  obtain ⟨e,_,_,_,_,he⟩ := Gluing.gluing _ h
  refine ⟨e (RelativeKSpec.mk A.rep),fun B => (he _ _).mp ?_,?_⟩
  · rw [uniqueTriple B A]
  · intro y hy
    exact ((he _ _).mpr (hy A)).symm


open ProductSpec in
theorem productResult : KoszulClassSpec.productType.{u} := by
  intro m r laws X _ _ _ E F g h k hk A B C
  obtain ⟨e,he,eb,hm,s,a,b,ha,hb,eq⟩ := Koszul.product A B C hk
  let := Koszul.disk_compact E g
  let := Koszul.disk_haus E g
  let := Koszul.disk_compact F h
  let := Koszul.disk_haus F h
  let := Koszul.disk_compact (E.sum F) k
  let := Koszul.disk_haus (E.sum F) k
  let := Koszul.product_compact E g F h
  let P : Pair := ⟨_,_,Koszul.boundary_closed E g⟩
  let Q : Pair := ⟨_,_,Koszul.boundary_closed F h⟩
  have hd : IsClosed (faces E g F h) := (prod P Q).closed.preimage continuous_subtype_val
  let R : Pair := ⟨_,_,hd⟩
  let S : Pair := ⟨_,_,Koszul.boundary_closed (E.sum F) k⟩
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,P.closed,Q.closed,S.closed,hd,e,he,eb,hm,?_⟩
  have mul := (laws.computes P Q A.rep B.rep A.D B.D (Koszul.model_extends A) (Koszul.model_extends B)).2 s
  dsimp only
  rw [mul]
  exact ((laws.pull R S ⟨e,e.continuous⟩ hm C.rep _).mpr ⟨a,ha,eq⟩).trans
    ((laws.pull R (prod P Q) ⟨Subtype.val,continuous_subtype_val⟩ (fun _ i => i)
      (triple A.D B.D s) _).mpr ⟨b,hb,rfl⟩).symm

open Koszul Module AlternatingMap
open scoped TensorProduct InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

local instance formFinite {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] : FiniteDimensional ℂ (Forms W) := Module.finite_of_finrank_pos (by rw [dimForms]; positivity)

def lineEval : Forms ℂ →ₗ[ℂ] ℂ × ℂ where
  toFun a := (a 0 Fin.elim0, a 1 (fun _ => 1))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma lineEval_inj : Function.Injective lineEval := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  have h0 : a 0 Fin.elim0 = 0 := congrArg Prod.fst h
  have h1 : a 1 (fun _ => 1) = 0 := congrArg Prod.snd h
  funext n
  match n with
  | 0 =>
    apply AlternatingMap.ext; intro v
    rw [Subsingleton.elim v Fin.elim0]
    exact h0
  | 1 =>
    apply AlternatingMap.ext; intro v
    have e : v = fun _ => v 0 • (1 : ℂ) := by
      funext i
      rw [Subsingleton.elim i 0,smul_eq_mul,mul_one]
    change a 1 v = 0
    rw [e,AlternatingMap.map_smul_univ,h1,smul_zero]
  | n+2 => exact high _ _ (by simp)

def lineEquiv : (ℂ × ℂ) ≃ₗ[ℂ] Forms ℂ :=
  (LinearEquiv.ofBijective lineEval ⟨lineEval_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [dimForms,finrank_prod,finrank_self]; rfl)).mp lineEval_inj⟩).symm

lemma lineValue (b : ℂ × ℂ) : lineEval (lineEquiv b) = b :=
  lineEquiv.symm_apply_apply b


lemma lineSign (b : ℂ × ℂ) : sign (lineEquiv b) = lineEquiv (b.1,-b.2) := by
  apply lineEval_inj
  rw [lineValue]; conv => rhs; rw [← lineValue b]
  simp [lineEval,sign]

lemma lineSymbol (z : ℂ) (b : ℂ × ℂ) :
    symbol z (innerₛₗ ℂ z) (lineEquiv b) = lineEquiv (lineOp z b) := by
  apply lineEval_inj
  rw [lineValue]
  generalize ht : lineEquiv b = a
  have he : lineEval a = b := ht ▸ lineValue b
  subst b
  have hh := high 2 (a 2) (by simp)
  apply Prod.ext
  · change (a 1).curryLeft z Fin.elim0 + 0 = z * a 1 (fun _ => 1)
    have hs : z = z • (1 : ℂ) := by simp
    rw [add_zero,curryLeft_apply_apply,hs,map_vecCons_smul]
    have eq : Matrix.vecCons (1 : ℂ) Fin.elim0 = fun _ => 1 := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    rw [eq,smul_eq_mul,smul_eq_mul,mul_one]
  · simp [symbol,contract,wedge,hh,alternatizeUncurryFin_apply,lineOp,lineEval,
      RCLike.inner_apply,Subsingleton.elim (Fin.removeNth 0 (fun _ : Fin 1 => (1 : ℂ))) Fin.elim0]

lemma powerZero (hr : finrank ℂ V = 0) : Power 0 V (fun x => innerₛₗ ℂ x) := by
  let := Module.finrank_zero_iff.mp hr
  let d : Forms V →ₗ[ℂ] ℂ :=
    { toFun := fun a => a 0 Fin.elim0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hd : Function.Surjective d := by
    intro a
    refine ⟨vac V a,?_⟩
    change vac V a 0 Fin.elim0 = a
    rw [vac,mono_eq]
    rfl
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := d) (by rw [dimForms,hr,pow_zero,finrank_self])).mpr hd
  refine ⟨fun v => Subsingleton.elim _ _,(LinearEquiv.ofBijective d ⟨hi,hd⟩).symm,?_⟩
  intro a
  constructor
  · apply hi
    simp [d,grading]
  · apply hi
    simp [d,symbol,contract,wedge]

open scoped ComplexConjugate
lemma splitSpace {n : ℕ} (hr : finrank ℂ V = n+1) :
    ∃ (W : Submodule ℂ V) (s : (W × ℂ) ≃ₗ[ℂ] V), finrank ℂ W = n ∧
    ∀ v w, inner ℂ (s v) (s w) = inner ℂ v.1 w.1 + star v.2 * w.2 := by
  let o := stdOrthonormalBasis ℂ V
  let i : Fin (finrank ℂ V) := ⟨0,by omega⟩
  let u := o i
  have hu : inner ℂ u u = 1 := o.inner_eq_one i
  have hn : u ≠ 0 := fun e => by simp [e] at hu
  let : Fact (finrank ℂ V = n+1) := ⟨hr⟩
  let W := (Submodule.span ℂ {u})ᗮ
  have hw : finrank ℂ W = n := Submodule.finrank_orthogonal_span_singleton hn
  let f : W × ℂ →ₗ[ℂ] V := W.subtype.coprod ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight u)
  have hf (v w : W × ℂ) : inner ℂ (f v) (f w) =
      inner ℂ v.1 w.1 + star v.2 * w.2 := by
    have ha : inner ℂ (v.1 : V) u = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.1.property
    have hb : inner ℂ u (w.1 : V) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.1.property
    change inner ℂ ((v.1 : V) + v.2 • u) ((w.1 : V) + w.2 • u) = _
    rw [inner_add_left,inner_add_right,inner_add_right,inner_smul_right,
      inner_smul_left,inner_smul_left,inner_smul_right,hu,ha,hb]
    simp only [mul_zero,zero_add,add_zero,mul_one]
    rfl
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a h
    have e := hf (0,1) a
    rw [h,inner_zero_right,inner_zero_left,star_one,one_mul,zero_add] at e
    have b := hf a a
    rw [h,inner_zero_right,← e,mul_zero,add_zero] at b
    exact Prod.ext (inner_self_eq_zero.mp b.symm) e.symm
  have hd : finrank ℂ (W × ℂ) = finrank ℂ V := by
    rw [finrank_prod,hw,hr,finrank_self]
  exact ⟨W,LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩,hw,hf⟩

def gradedProduct {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (s : (W × ℂ) ≃ₗ[ℂ] V) :
    (Forms W ⊗[ℂ] (ℂ × ℂ)) ≃ₗ[ℂ] Forms V := by
  let o := stdOrthonormalBasis ℂ V
  let r : Resolution V := ⟨_,o,fun i => innerₛₗ ℂ (o i),o.sum_repr'⟩
  have hs := prod_onto s r
  have hd : finrank ℂ (Forms W ⊗[ℂ] Forms ℂ) = finrank ℂ (Forms V) := by
    rw [Module.finrank_tensorProduct,dimForms,dimForms,dimForms,← s.finrank_eq,finrank_prod,pow_add]
  exact (TensorProduct.congr (LinearEquiv.refl ℂ _) lineEquiv).trans
    (LinearEquiv.ofBijective (prodTensor s)
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs,hs⟩)

lemma gradedValue {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (s : (W × ℂ) ≃ₗ[ℂ] V) (a : Forms W) (b : ℂ × ℂ) :
    gradedProduct s (a ⊗ₜ[ℂ] b) = prodForm s a (lineEquiv b) := by
  change prodTensor s (TensorProduct.congr (LinearEquiv.refl ℂ _) lineEquiv (a ⊗ₜ[ℂ] b)) = _
  rw [TensorProduct.congr_tmul]
  rfl

lemma powerAll (n : ℕ) (hr : finrank ℂ V = n) :
    Power n V (fun x => innerₛₗ ℂ x) := by
  induction n generalizing V with
  | zero => exact powerZero hr
  | succ n ih =>
    obtain ⟨W,s,hw,hs⟩ := splitSpace hr
    refine ⟨W,inferInstance,inferInstance,fun x => innerₛₗ ℂ x,s,gradedProduct s,
      ih hw,hs,?_⟩
    intro a b
    constructor
    · rw [gradedValue,gradedValue]
      exact (prod_sign s a (lineEquiv b)).trans (by rw [lineSign]; rfl)
    intro v z
    rw [gradedValue,gradedValue,gradedValue]
    have h (y : V) : innerₛₗ ℂ (s (v,z)) y =
        innerₛₗ ℂ v (s.symm y).1 + innerₛₗ ℂ z (s.symm y).2 := by
      obtain ⟨w,rfl⟩ := s.surjective y
      rw [LinearEquiv.symm_apply_apply]
      simpa [innerₛₗ_apply_apply,RCLike.inner_apply,mul_comm] using hs (v,z) w
    rw [prod_symbol s a (lineEquiv b) _ _ _ _ h,LinearEquiv.symm_apply_apply]
    change _ + prodForm s _ (symbol z _ _) = _
    rw [lineSymbol]
    rfl

theorem fiberResult : fiberType.{u} := by
  intro X _ E g x
  let c := ProductOperator.metricCore E g x
  let := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ (E.Fiber x) := .ofCore c.toCore
  have hd : finrank ℂ (E.Fiber x) = E.rank x := by
    let D := E.part (E.rank x)
    let p : Level E.rank (E.rank x) := ⟨x,rfl⟩
    let e := (PlaneBundle.chart D p).continuousLinearEquivAt ℂ p
      (FiberBundle.mem_baseSet_trivializationAt D.F D.E p)
    exact e.toLinearEquiv.finrank_eq.trans (E.dimension _)
  exact powerAll _ hd

end IndexGeometry.TOP05.KoszulClass

namespace IndexGeometry.TOP05.KoszulClass
open KoszulSpec KoszulClassSpec RelativeKSpec Thom Koszul Transport AlternatingMap
universe u
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def formsIso (e : V ≃ₗ[ℂ] W) : Forms W ≃ₗ[ℂ] Forms V where
  toLinearMap := restrictForms e.toLinearMap
  invFun := restrictForms e.symm.toLinearMap
  left_inv a := by
    funext n
    apply AlternatingMap.ext
    intro v
    change a n (fun i => e (e.symm (v i))) = _
    simp
  right_inv a := by
    funext n
    apply AlternatingMap.ext
    intro v
    change a n (fun i => e.symm (e (v i))) = _
    simp

lemma contractIso (e : V ≃ₗ[ℂ] W) (v : V) (a : Forms W) :
    contract v (formsIso e a) = formsIso e (contract (e v) a) := by
  funext n
  apply AlternatingMap.ext
  intro w
  change a (n+1) (fun i => e (Matrix.vecCons v w i)) =
    a (n+1) (Matrix.vecCons (e v) (fun i => e (w i)))
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

lemma wedgeIso (e : V ≃ₗ[ℂ] W) (l : Module.Dual ℂ V) (k : Module.Dual ℂ W)
    (h : ∀ v, l v = k (e v)) (a : Forms W) :
    wedge l (formsIso e a) = formsIso e (wedge k a) := by
  funext n
  cases n with
  | zero => ext; simp [wedge,formsIso,restrictForms]
  | succ n =>
    apply AlternatingMap.ext
    intro w
    change wedge l (formsIso e a) (n+1) w = wedge k a (n+1) (fun i => e (w i))
    simp only [wedge,alternatizeUncurryFin_apply,LinearMap.smulRight_apply,h,smul_apply]
    rfl
end

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X]
  {E : PlaneBundle ℂ X} {F : PlaneBundle ℂ Y} {g : E.Metric} {k : F.Metric}
  {f : C(X,Y)} (a : E.MapOver F f) (bij : ∀ x, Function.Bijective (a.linear x))
  (iso : ∀ x v w, F.inner k (f x) (a.linear x v) (a.linear x w) = E.inner g x v w)
  (B : Model F k)

def fiberIso (x : X) := LinearEquiv.ofBijective (a.linear x) (bij x)

lemma mapAlong : Along (single E) (single F) (ContinuousMap.id X) f
    (fun x => fiberIso a bij x) := by
  intro T _ x v hv
  exact a.continuous.comp (show Continuous (fun t => E.point (x t) (v t)) from hv)

include iso in
lemma flatIso (x : X) (v w : E.Fiber x) :
    flat E g x v w = flat F k (f x) (fiberIso a bij x v) (fiberIso a bij x w) :=
  (iso x w v).symm

include iso in
def pullExterior : Exterior E g where
  plus := B.L.plus.pullback f
  minus := B.L.minus.pullback f
  gp := pullbackMetric _ B.L.gp f
  gm := pullbackMetric _ B.L.gm f
  form x := (B.L.form (f x)).trans (formsIso (fiberIso a bij x))
  parity x v w n := by
    apply AlternatingMap.ext
    intro z
    exact DFunLike.congr_fun (B.L.parity (f x) v w n) (fun i => a.linear x (z i))
  evaluation := by
    intro T _ x u v
    erw [pull_cont B.L.plus f x x.continuous u,pull_cont B.L.minus f x x.continuous v]
    refine (B.L.evaluation (f.comp x) u v).trans ⟨?_,?_⟩
    · intro h n w hw
      exact h n (fun t i => fiberIso a bij (x t) (w t i))
        (fun i => mapAlong a bij x _ (hw i))
    · intro h n w hw
      have hb : Along (single F) (single E) f (ContinuousMap.id X) (fun z => (fiberIso a bij z).symm) := back_along (p := ContinuousMap.id X) (q := f) (H := F) (.atom E) (fiberIso a bij) (mapAlong a bij)
      have hh := h n (fun t i => (fiberIso a bij (x t)).symm (w t i))
        (fun i => hb x _ (hw i))
      change Continuous (fun t => B.L.form (f (x t)) (u t,v t) n
        (fun i => fiberIso a bij (x t) ((fiberIso a bij (x t)).symm (w t i)))) at hh
      simp only [LinearEquiv.apply_symm_apply] at hh
      exact hh
  vacuum := by
    intro x u v h
    have hz (n : ℕ) : B.L.form (f x) (u,v) (n+1) = 0 := by
      apply AlternatingMap.ext
      intro w
      have hh := DFunLike.congr_fun (h n) (fun i => (fiberIso a bij x).symm (w i))
      change B.L.form (f x) (u,v) (n+1)
        (fun i => fiberIso a bij x ((fiberIso a bij x).symm (w i))) = 0 at hh
      simp only [LinearEquiv.apply_symm_apply] at hh
      exact hh
    have he := B.L.vacuum (f x) u v hz
    rw [Subsingleton.elim (Fin.elim0 : Fin 0 → F.Fiber (f x))
      (fun i => fiberIso a bij x (Fin.elim0 i))] at he
    exact he
  adj := by
    intro x v u w
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,contractIso,
      wedgeIso _ _ _ (flatIso a bij iso x v), LinearEquiv.symm_apply_apply]
    exact B.L.adj (f x) (fiberIso a bij x v) u w

def liftDisk (iso : ∀ x v w, F.inner k (f x) (a.linear x v) (a.linear x w) =
    E.inner g x v w) : C(Disk E g,Disk F k) :=
  diskMap E g F k ⟨fun p => F.point (f (E.proj p)) (a.linear _ (E.vector p)),a.continuous⟩
    (by
      rintro ⟨n,⟨⟨x,hx⟩,v⟩⟩
      subst n
      exact congrArg RCLike.re (iso x v v))

lemma liftFace : Set.MapsTo (liftDisk a iso) (boundary E g) (boundary F k) := by
  rintro ⟨⟨n,⟨⟨x,hx⟩,v⟩⟩,_⟩ h
  subst n
  exact (congrArg RCLike.re (iso x v v)).trans h

def pullLink (D : PlaneBundle ℂ Y) :
    Identification (single ((D.pullback f).pullback (base E g)))
      (single (D.pullback (base F k))) (ContinuousMap.id _) (liftDisk a iso) where
  e _ := LinearEquiv.refl ℂ _
  cont := by
    intro T _ b v hv
    apply (pull_cont D _ ((liftDisk a iso).comp b) (ContinuousMap.continuous _) _).mpr
    exact (pull_cont D f ((base E g).comp b) (ContinuousMap.continuous _) _).mp
      ((pull_cont _ _ b b.continuous _).mp hv)
  back := by
    intro T _ b v hv
    apply (pull_cont _ _ b b.continuous _).mpr
    apply (pull_cont D f ((base E g).comp b) (ContinuousMap.continuous _) _).mpr
    exact (pull_cont D _ ((liftDisk a iso).comp b) (ContinuousMap.continuous _) _).mp hv

lemma restrictModel [T2Space Y] [CompactSpace Y] : IsRestriction (model (pullExterior a bij iso B)).rep B.rep
    (liftDisk a iso) (liftFace a iso) := by
  let A := model (pullExterior a bij iso B)
  refine ⟨pullLink a iso B.L.plus,pullLink a iso B.L.minus,?_⟩
  intro p v
  suffices he : A.L.form (base E g p.val) (0,A.D.up.linear p.val v) =
      A.L.form (base E g p.val) (0,B.D.up.linear (liftDisk a iso p.val) v) from
    congrArg Prod.snd ((A.L.form (base E g p.val)).injective he)
  change A.L.form (base E g p.val) (0,A.D.up.linear p.val v) =
    formsIso (fiberIso a bij _) (B.L.form _ (0,B.D.up.linear (liftDisk a iso p.val) v))
  erw [up_formula A,up_formula B (liftDisk a iso p.val) v]
  let y := base E g p.val
  let w := E.vector p.val.val
  change symbol w (flat E g y w) (formsIso (fiberIso a bij y) (B.L.form (f y) (v,0))) =
    formsIso (fiberIso a bij y) (symbol (fiberIso a bij y w)
      (flat F k (f y) (fiberIso a bij y w)) (B.L.form (f y) (v,0)))
  erw [symbol,contractIso,wedgeIso _ _ _ (flatIso a bij iso y w),symbol,map_add]
  rfl

open JointGeometry.Spectra.Specs BundleKSpec
lemma reducedPull {P Q : BasedSpace.{u}} [CompactSpace P] [CompactSpace Q]
    [T2Space P] [T2Space Q] (q : BasedMap P Q) : ∃ p, RelativeSequence.Induced q p := by
  obtain ⟨r,hr,_⟩ := BundleGroup.pull q.hom
  have hz (a : reduced ℂ Q) : r a.val ∈ (evaluation ℂ P.point).ker := by
    suffices rankAt ℂ P.point (r a.val) = rankAt ℂ Q.point a.val from
      (StableGrass.eval_zero _ _).mpr (this.trans ((StableGrass.eval_zero _ _).mp a.property))
    obtain ⟨G,s,h⟩ := BundleGroup.normal a.val
    rw [h,map_sub,map_sub,map_sub,hr,hr,Gluing.rankBundle,Gluing.rankBundle,
      Gluing.rankBundle,Gluing.rankBundle]
    change (G.rank (q P.point) : ℤ) - s = (G.rank Q.point : ℤ) - s
    rw [BasedMap.point_eq]
  exact ⟨(r.comp (evaluation ℂ Q.point).ker.subtype).codRestrict _ hz,r,hr,fun _ => rfl⟩

lemma cgPair {P : BasedSpace.{0}} [CompactSpace P] [T2Space P] : IsCGWH P :=
  ⟨inferInstance,weakHausdorff_of_t2⟩

open CentralSpec.Periodic
lemma grassPull {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (D : PlaneBundle ℂ Z) (m : D.Metric) (h : IsClosed (boundary D m))
    {S : Stage} {q : BasedMap (pairSpace _ h) (pairSpace _ S.closed)}
    (hq : Classifying D m h S q) {p} (hp : RelativeSequence.Induced q p)
    {z w} (hz : ∀ A : Model D m, glued A h z)
    (hw : ∀ A : Model S.T S.metric, glued A S.closed w) : p w = z := by
  obtain ⟨f,a,hb,hi,hq⟩ := hq
  obtain ⟨B⟩ := model_exists S.metric
  obtain ⟨G,r,d,e⟩ := hw B
  let := disk_compact D m
  let := disk_haus D m
  have ep (x : Disk D m) : GluingSpec.collapse _ S.closed (liftDisk a hi x) =
      q (GluingSpec.collapse _ h x) := by
    obtain ⟨y,hy,ey⟩ := hq x
    rw [ey,show liftDisk a hi x = y from Subtype.ext hy.symm]
  have hd := Gluing.Classification.restrictDesc (h := h)
    (restrictModel a hb hi B) q.hom ep q.point_eq.symm d
  have hv := Gluing.Classification.value (z := z) (hz _) hd
  obtain ⟨t,ht,et⟩ := hp
  apply Subtype.ext
  rw [et,e,StableGrass.diff,map_sub,ht,ht,hv]
  exact congrArg (ofBundle (G.pullback q.hom) - ·) (BundleK.ofBundle_iso (Gluing.pullTrivial q.hom r))

def GrassExists : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (D : PlaneBundle ℂ Z) (m : D.Metric) (h : IsClosed (boundary D m)),
    ∃ S q, Classifying D m h S q

lemma viaGrass {K : Connective} {U : Inversion K} (I : ImageMap U)
    (hi : naturalImage I) (gr : GrassExists)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (D : PlaneBundle ℂ Z) (m : D.Metric) (h : IsClosed (boundary D m)) :
    fromGrass D m h I := by
  let := disk_compact D m
  let := disk_haus D m
  let := Gluing.compactPair h
  let := Gluing.hausdorffPair h
  obtain ⟨z,hz,_⟩ := classResult.2 D m h
  refine ⟨inferInstance,inferInstance,cgPair,z,hz,gr D m h,?_⟩
  intro S q hq
  let := disk_compact S.T S.metric
  let := disk_haus S.T S.metric
  let := Gluing.compactPair S.closed
  let := Gluing.hausdorffPair S.closed
  obtain ⟨w,hw,_⟩ := classResult.2 S.T S.metric S.closed
  obtain ⟨p,hp⟩ := reducedPull q
  have eq := grassPull D m h hq hp hz hw
  refine ⟨inferInstance,inferInstance,cgPair,w,p,hw,hp,eq,?_⟩
  rw [← eq]
  exact hi _ _ _ _ _ _ _ _ q p hp w

open PeriodicSpec TriangleSpec CategoryTheory JointGeometry.CWReplacement.Specs
open JointGeometry.StableModels.Specs (suspensionSpectrumExtension)
open ConnectedLiftSpec (post)
variable {K : Connective} {U : Inversion K} (B' : Bridge U)
  {P Q : BasedSpace.{0}}

def finiteIso (h : FiniteBased P) (c : IsCGWH P) :
    reduced ℂ P ≃ KU U P c :=
  (PeriodicK.identify B' h).choose.trans (PeriodicK.stable Triangles.adjunction B' h).choose_spec.choose

lemma finiteRealization (h : FiniteBased P) (c : IsCGWH P)
    (a : reduced ℂ P) (l : BasedMap P ((B'.Q.obj U.Z).obj.stage 0))
    (e : (PeriodicK.identify B' h).choose a =
      post (adjoint ((B'.Q.obj U.Z).obj.structureMap 0)) P ⟦l⟧) :
    finiteIso B' h c a ≫ L.map (B'.η.app U.Z) = L.map ⟨suspensionSpectrumExtension l⟩ := by
  unfold finiteIso
  rw [Equiv.trans_apply,e]
  exact (PeriodicK.stable Triangles.adjunction B' h).choose_spec.choose_spec l

lemma identNatural (h : FiniteBased P) (j : FiniteBased Q) (q : BasedMap P Q)
    (p) (hp : RelativeSequence.Induced q p) (a : reduced ℂ Q) :
    (PeriodicK.identify B' h).choose (p a) =
      CofiberSpec.pull q _ ((PeriodicK.identify B' j).choose a) := by
  let := h.1
  let := j.1
  let : T2Space P := h.2.some.val.hausdorff
  let : T2Space Q := j.2.some.val.hausdorff
  obtain ⟨c,hc,_⟩ := PeriodicK.vertex h
  obtain ⟨d,hd,_⟩ := PeriodicK.vertex j
  obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := K.comparison
  obtain ⟨_,_,_,_,_,_,nat,based⟩ := (H Q ⟨d,hd⟩).2.2
  obtain ⟨g,hg,pt⟩ := (based Q.point (PeriodicK.vertex j)).1 a
  let b : BasedMap Q ConnectiveSpec.D := ⟨g,pt⟩
  obtain ⟨r,hr,eq⟩ := hp
  have hb : K.B P (p a).val (b.comp q).hom := by
    rw [eq]
    exact nat P ⟨c,hc⟩ q.hom r hr _ _ hg
  obtain ⟨z,hz⟩ := (PeriodicK.weakPost j.2.some _ B'.back).2
    (post (onZero (B'.η.app (ConnectiveSpec.spectrum K.a K.v))) Q ⟦b⟧)
  obtain ⟨l,rfl⟩ := Quotient.exists_rep z
  rw [(PeriodicK.identify B' j).choose_spec.1 a b hg _ hz]
  exact (PeriodicK.identify B' h).choose_spec.1 _ _ hb ⟦l.comp q⟧
    (congrArg (CofiberSpec.pull q _) hz)

open JointGeometry.StableModels
lemma finiteNatural (h : FiniteBased P) (j : FiniteBased Q)
    (c : IsCGWH P) (d : IsCGWH Q) (q : BasedMap P Q)
    (p) (hp : RelativeSequence.Induced q p) (a : reduced ℂ Q) :
    finiteIso B' h c (p a) =
      L.map (freeMap (X := ⟨P,c⟩) (Y := ⟨Q,d⟩) q) ≫ finiteIso B' j d a := by
  obtain ⟨z,hz⟩ := (PeriodicK.weakPost j.2.some _ (B'.omega U.Z 0)).2
    ((PeriodicK.identify B' j).choose a)
  obtain ⟨l,rfl⟩ := Quotient.exists_rep z
  have he := (identNatural B' h j q p hp a).trans (congrArg (CofiberSpec.pull q _) hz.symm)
  have : IsIso (L.map (B'.η.app U.Z)) :=
    convenientStableEquivalence.Q_inverts _ (B'.stable _)
  apply (cancel_mono (L.map (B'.η.app U.Z))).mp
  rw [Category.assoc,finiteRealization B' j d a l hz.symm,
    finiteRealization B' h c _ (l.comp q) he,← L.map_comp]
  apply congrArg L.map
  apply ObjectProperty.hom_ext convenientStages
  apply (suspensionSpectrumStrictAdjunction P (B'.Q.obj U.Z).obj).injective
  rfl

lemma realizesFinite (h : FiniteBased P) (c : IsCGWH P) :
    ∃ e : reduced ℂ P ≃ Spaces.Classes P (target B'), Identifies B' P e ∧
    ∀ a (l : BasedMap P ((B'.Q.obj U.Z).obj.stage 0)),
      e a = post (adjoint ((B'.Q.obj U.Z).obj.structureMap 0)) P ⟦l⟧ →
      finiteIso B' h c a ≫ L.map (B'.η.app U.Z) = L.map ⟨suspensionSpectrumExtension l⟩ :=
  ⟨_,(PeriodicK.identify B' h).choose_spec,finiteRealization B' h c⟩

lemma grassFinite {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (D : PlaneBundle ℂ Z) (m : D.Metric) (h : IsClosed (boundary D m))
    (j : FiniteBased (pairSpace _ h)) (c : IsCGWH (pairSpace _ h))
    {S : Stage} {q : BasedMap (pairSpace _ h) (pairSpace _ S.closed)}
    (hq : Classifying D m h S q) (d : IsCGWH (pairSpace _ S.closed))
    {z w} (hz : ∀ A : Model D m, glued A h z)
    (hw : ∀ A : Model S.T S.metric, glued A S.closed w) :
    finiteIso B' j c z =
      L.map (freeMap (X := ⟨_,c⟩) (Y := ⟨_,d⟩) q) ≫ finiteIso B' S.finite d w := by
  let := j.1
  let := S.finite.1
  let := j.2.some.val.hausdorff
  let := S.finite.2.some.val.hausdorff
  obtain ⟨p,hp⟩ := reducedPull q
  rw [← grassPull D m h hq hp hz hw,finiteNatural B' j S.finite c d q p hp]

def StageEmbeddings : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (D : PlaneBundle ℂ Z) (m : D.Metric),
    ∃ (S : Stage) (f : C(Z,S.Y)) (i : D.MapOver S.T f),
      (∀ x, Function.Bijective (i.linear x)) ∧
      ∀ x v w, S.T.inner S.metric (f x) (i.linear x v) (i.linear x w) = D.inner m x v w

lemma grassExists_of_embeddings (st : StageEmbeddings) : GrassExists := by
  intro Z _ _ _ D m h
  obtain ⟨S,f,i,hb,hi⟩ := st D m
  let := disk_compact D m
  let := disk_haus D m
  let q := (GluingSpec.collapse _ S.closed).comp (liftDisk i hi)
  let := disk_haus S.T S.metric
  let := disk_compact S.T S.metric
  obtain ⟨r,hr,hp⟩ := Gluing.Descent.liftPair h q (pairSpace _ S.closed).point
    (fun x => Gluing.collapse_on S.closed ⟨_,liftFace i hi x.property⟩)
  exact ⟨S,⟨r,hp⟩,f,i,hb,hi,fun x => ⟨liftDisk i hi x,rfl,hr x⟩⟩

/-- A finite presentation of a reduced bundle class. -/
structure Presentation (P : BasedSpace.{0}) [CompactSpace P] [T2Space P]
    (a : reduced ℂ P) where
  Y : BasedSpace.{0}
  fin : FiniteBased Y
  q : BasedMap P Y
  b : reduced ℂ Y
  eq : letI := fin.1
       letI := fin.2.some.val.hausdorff
       Products.pb q.hom b.val = a.val

variable [CompactSpace P] [T2Space P] [CompactSpace Q] [T2Space Q]
  {a₀ : reduced ℂ P}

lemma Presentation.cg (A : Presentation P a₀) : IsCGWH A.Y :=
  let := A.fin.1
  let := A.fin.2.some.val.hausdorff
  cgPair

def value (c : IsCGWH P) (A : Presentation P a₀) : KU U P c :=
  L.map (freeMap (X := ⟨P,c⟩) (Y := ⟨A.Y,A.cg⟩) A.q) ≫ finiteIso B' A.fin A.cg A.b

lemma pb_reduced (q : BasedMap P Q) (p) (hp : RelativeSequence.Induced q p)
    (x : reduced ℂ Q) : Products.pb q.hom x.val = (p x).val := by
  obtain ⟨r,hr,e⟩ := hp
  rw [e,(BundleGroup.pull q.hom).unique (Products.pb_of _) hr]

def Presentation.pre {b : reduced ℂ Q} (A : Presentation Q b)
    (q : BasedMap P Q) (p) (hp : RelativeSequence.Induced q p) : Presentation P (p b) where
  Y := A.Y
  fin := A.fin
  q := A.q.comp q
  b := A.b
  eq := by
    let := A.fin.1
    let := A.fin.2.some.val.hausdorff
    exact (Products.pb_comp q.hom A.q.hom A.b.val).symm.trans
      ((congrArg (Products.pb q.hom) A.eq).trans (pb_reduced q p hp b))

lemma freeComp {R : BasedSpace.{0}} (c : IsCGWH P) (d : IsCGWH Q) (e : IsCGWH R)
    (q : BasedMap P Q) (r : BasedMap Q R) :
    freeMap (X := ⟨P,c⟩) (Y := ⟨R,e⟩) (r.comp q) =
      freeMap (X := ⟨P,c⟩) (Y := ⟨Q,d⟩) q ≫ freeMap (X := ⟨Q,d⟩) (Y := ⟨R,e⟩) r := by
  apply ObjectProperty.hom_ext convenientStages
  apply (suspensionSpectrumStrictAdjunction P (suspensionSpectrum R)).injective
  rfl

def Presentation.Refines (A D : Presentation P a₀) : Prop :=
  let := D.fin.1
  let := D.fin.2.some.val.hausdorff
  let := A.fin.1
  let := A.fin.2.some.val.hausdorff
  ∃ f : BasedMap D.Y A.Y, Products.pb f.hom A.b.val = D.b.val ∧
    A.q.hom.HomotopicRel (f.comp D.q).hom {P.point}

lemma sameValue (c : IsCGWH P) (A D : Presentation P a₀) (h : A.Refines D) :
    value B' c A = value B' c D := by
  let := A.fin.1
  let := A.fin.2.some.val.hausdorff
  let := D.fin.1
  let := D.fin.2.some.val.hausdorff
  obtain ⟨f,hf,⟨H⟩⟩ := h
  obtain ⟨p,hp⟩ := reducedPull f
  have eq : p A.b = D.b := Subtype.ext ((pb_reduced f p hp A.b).symm.trans hf)
  have e : L.map (freeMap (X := ⟨P,c⟩) (Y := ⟨A.Y,A.cg⟩) A.q) =
      L.map (freeMap (X := ⟨P,c⟩) (Y := ⟨A.Y,A.cg⟩) (f.comp D.q)) :=
    localized_maps_eq_of_homotopy (suspensionSpectrumExtensionHomotopy
      (X := P) (E := suspensionSpectrum A.Y) (a := A.q) (b := f.comp D.q) H)
  unfold value
  rw [e,freeComp c D.cg A.cg D.q f,L.map_comp,Category.assoc,
    ← finiteNatural B' D.fin A.fin D.cg A.cg f p hp,eq]

def Approximation : Prop :=
  ∀ (X : BasedSpace.{0}) [CompactSpace X] [T2Space X] (a : reduced ℂ X),
    Nonempty (Presentation X a) ∧
    ∀ A C : Presentation X a, ∃ D G : Presentation X a, D.Refines A ∧ D.Refines G ∧ G.Refines C

def image (ap : Approximation) : ImageMap U := fun X _c _t h a =>
  value B' h (ap X a).1.some

lemma imageEq (ap : Approximation) (c : IsCGWH P) (A : Presentation P a₀) :
    image B' ap P inferInstance inferInstance c a₀ = value B' c A := by
  obtain ⟨D,G,h,i,j⟩ := (ap P a₀).2 (ap P a₀).1.some A
  exact (sameValue B' c D _ h).symm.trans ((sameValue B' c D G i).trans (sameValue B' c G _ j))

lemma imageFinite (ap : Approximation) : finiteImage B' (image B' ap) := by
  intro X t s c h
  obtain ⟨e,he,hr⟩ := realizesFinite B' h c
  refine ⟨e,he,?_⟩
  intro a l enc
  let A : Presentation X a := ⟨X,h,.id _,a,Products.pb_id a.val⟩
  have i : freeMap (X := ⟨X,c⟩) (Y := ⟨X,c⟩) (.id X) =
      𝟙 (Sequential.suspensionSpectrumOf ⟨X,c⟩) := by
    apply ObjectProperty.hom_ext convenientStages
    apply (suspensionSpectrumStrictAdjunction X (suspensionSpectrum X)).injective
    rfl
  rw [imageEq B' ap c A]
  change (L.map (freeMap (X := ⟨X,c⟩) (Y := ⟨X,c⟩) (.id X)) ≫ finiteIso B' h c a) ≫ _ = _
  rw [i,L.map_id,Category.id_comp]
  exact hr a l enc

lemma imageNatural (ap : Approximation) : naturalImage (image B' ap) := by
  intro X Y c t hx d s hy q p hp a
  let A := (ap Y a).1.some
  rw [imageEq B' ap hx (A.pre q p hp),imageEq B' ap hy A]
  change L.map (freeMap (X := ⟨X,hx⟩) (Y := ⟨A.Y,A.cg⟩) (A.q.comp q)) ≫
    finiteIso B' A.fin A.cg A.b = _
  rw [freeComp hx hy A.cg q A.q,L.map_comp,Category.assoc]
  rfl

theorem represented_of (st : StageEmbeddings) (ap : Approximation) : representedType := by
  obtain ⟨_,K,U,cl,_,_,_,_,_,_,B,_,hc,_,hs,hl,_⟩ := PeriodicK.localization
  exact ⟨K,U,cl,B,image B ap,hc,hs,hl,imageFinite B ap,imageNatural B ap,
    fun D m h => viaGrass _ (imageNatural B ap) (grassExists_of_embeddings st) D m h⟩

end IndexGeometry.TOP05.KoszulClass

namespace IndexGeometry.TOP05.KoszulClass
open KoszulClassSpec StableGrass JointTopology JointTopology.Bundles GrassSpec
open Grass.Models
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
  {D : PlaneBundle ℂ Z} {G : PlaneBundle ℂ W} {n : ℕ}

lemma embedMetric [CompactSpace Z] [T2Space Z] (m : D.Metric) :
    ∃ N, ∃ j : Emb D N, ∀ x v w,
      (∑ i, j.i x v i * star (j.i x w i)) = D.inner m x v w := by
  obtain ⟨N,hN⟩ := Ambient.varying D.rank D.rank.continuous
    (fun n => D.part n.val) (fun n => some (m n.val))
  have h (k : ℕ) : Nonempty (Inclusion (D.part k) (m k) N) := by
    rcases isEmpty_or_nonempty (Level D.rank k) with u|⟨x,hx⟩
    · exact ⟨⟨fun _ => 0,fun _ => 0,continuous_const,
        continuous_of_const fun x => isEmptyElim x.1,fun x => isEmptyElim x,fun x => isEmptyElim x⟩⟩
    obtain ⟨i,r,ci,cr,hl,_,_,hi⟩ := hN ⟨k,x,hx⟩
    exact ⟨⟨i,r,ci,cr,hl,hi _ rfl⟩⟩
  let j (k : ℕ) := (h k).some
  let e : Emb D N := {
    i := fun x => (j _).i ⟨x,rfl⟩
    inj := fun x => Function.LeftInverse.injective ((j _).left ⟨x,rfl⟩)
    cont := by
      apply continuous_sigma_iff.mpr
      intro k
      apply (j k).ci.congr
      rintro ⟨⟨x,hx⟩,v⟩
      subst k
      rfl }
  refine ⟨N,e,fun x v w => ?_⟩
  exact (Finset.sum_congr rfl (fun i _ => mul_comm _ _)).trans
    ((j (D.rank x)).iso ⟨x,rfl⟩ w v)

lemma dimRange (j : Emb D n) (x : Z) : Module.finrank ℂ (LinearMap.range (j.i x)) =
    D.rank x := by
  let A := D.part (D.rank x)
  let p : Level D.rank (D.rank x) := ⟨x,rfl⟩
  let e := (PlaneBundle.chart A p).continuousLinearEquivAt ℂ p
    (FiberBundle.mem_baseSet_trivializationAt A.F A.E p)
  exact (LinearEquiv.ofInjective (j.i x) (j.inj x)).finrank_eq.symm.trans
    (e.toLinearEquiv.finrank_eq.trans (D.dimension _))

lemma displayRange {U : Tower} {j : Emb D n} {i : Emb G n}
    {d : C(Z,Target U)} {b : C(W,Target U)} (hd : Displays U j 0 d) (hb : Displays U i 0 b)
    (x : Z) (y : W) : d x = b y ↔ LinearMap.range (j.i x) = LinearMap.range (i.i y) := by
  obtain ⟨u,v,hv,ev⟩ := hd x
  obtain ⟨r,w,hw,ew⟩ := hb y
  have aux {A : Type} [AddCommGroup A] [Module ℂ A]
      (f : A →ₗ[ℂ] (Fin n → ℂ)) :
      Set.range (fun a => pad (f a)) = pad '' (LinearMap.range f : Set (Fin n → ℂ)) :=
    Set.range_comp (f := f) (g := pad)
  rw [aux] at ev ew
  constructor
  · intro h
    have hr : D.rank x = G.rank y := by rw [h] at u; omega
    have e := common_plane hr (hv.symm.trans ((congrArg Prod.snd h).trans hw))
    have hp : Function.Injective (pad (K := ℂ) (N := n)) := by
      intro a b eq
      funext l
      simpa [pad,l.isLt] using congrFun eq l.val
    apply SetLike.coe_injective
    exact (Set.image_injective.mpr hp) (ev.symm.trans ((congrArg SetLike.coe e).trans ew))
  · intro h
    have hr := (dimRange j x).symm.trans ((congrArg (fun p : Submodule ℂ (Fin n → ℂ) => Module.finrank ℂ p) h).trans (dimRange i y))
    rw [h] at ev
    obtain ⟨v',e,he⟩ := reindex U hr v
    have hwv : v' = w := by
      apply (Grass.Plane.mk.injEq ..).mpr
      exact he.trans (SetLike.coe_injective (ev.trans ew.symm))
    exact Prod.ext (by rw [u,r,hr]) (hv.trans (e.trans (hwv ▸ hw.symm)))

lemma mapToStage (S : Stage) (m : D.Metric) (j : Emb D S.N)
    (hj : ∀ x v w, (∑ i, j.i x v i * star (j.i x w i)) = D.inner m x v w) :
    ∃ (f : C(Z,S.Y)) (i : D.MapOver S.T f), (∀ x, Function.Bijective (i.linear x)) ∧
      ∀ x v w, S.T.inner S.metric (f x) (i.linear x v) (i.linear x w) = D.inner m x v w := by
  choose y hy using fun x => S.planes.2 (LinearMap.range (j.i x))
  obtain ⟨U,_⟩ := Grassmann.stable.{0}.1 ℂ
  let := U.cw.hausdorff
  obtain ⟨d,hd⟩ := exists_display U j 0
  obtain ⟨b,hb⟩ := exists_display U S.j 0
  have hinj : Function.Injective b :=
    fun x y h => S.planes.1 ((displayRange hb hb x y).mp h)
  have cy : Continuous y := (b.continuous.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr
    (d.continuous.congr fun x => (displayRange hd hb x (y x)).mpr (hy x).symm)
  let f : C(Z,S.Y) := ⟨y,cy⟩
  let e (x : Z) := (LinearEquiv.ofInjective (j.i x) (j.inj x)).trans
    ((LinearEquiv.ofEq _ _ (hy x).symm).trans
      (LinearEquiv.ofInjective (S.j.i (y x)) (S.j.inj _)).symm)
  have he (x : Z) (v : D.Fiber x) : S.j.i (f x) (e x v) = j.i x v :=
    congrArg Subtype.val ((LinearEquiv.ofInjective (S.j.i (y x)) (S.j.inj _)).apply_symm_apply
      (LinearEquiv.ofEq _ _ (hy x).symm (LinearEquiv.ofInjective (j.i x) (j.inj x) v)))
  have ce : Continuous (fun p : D.Total => S.T.point (f (D.proj p)) (e _ (D.vector p))) := by
    apply (S.j.reflects _ (cy.comp (Transport.proj_cont D)) _).mpr
    exact j.cont.congr fun p => (he _ _).symm
  refine ⟨f,⟨fun x => (e x).toLinearMap,ce⟩,fun x => (e x).bijective,?_⟩
  intro x v w
  change S.T.inner S.metric (f x) (e x v) (e x w) = _
  rw [S.induced,he,he,hj]

def UniversalStages := ∀ N : ℕ, ∃ S : Stage, S.N = N

theorem stageEmbeddings_of_universal (h : UniversalStages) : StageEmbeddings := by
  intro X _ _ _ E m
  obtain ⟨n,j,hj⟩ := embedMetric m
  obtain ⟨S,rfl⟩ := h n
  exact ⟨S,mapToStage S m j hj⟩

end IndexGeometry.TOP05.KoszulClass

namespace IndexGeometry.TOP05.KoszulClass
open KoszulClassSpec JointGeometry.Spectra.Specs BundleKSpec RelativeKSpec
open StableGrass
set_option backward.isDefEq.respectTransparency false

def PointedStages : Prop := ∀ n : ℕ, ∃ S : Stage, S.N = n ∧
  ∀ y : S.Y, PeriodicSpec.FiniteBased (based S.Y y)

lemma present (st : PointedStages) (X : BasedSpace.{0}) [CompactSpace X] [T2Space X]
    (a : reduced ℂ X) : Nonempty (Presentation X a) := by
  obtain ⟨E,r,ha⟩ := BundleGroup.normal a.val
  have hc (i : ℕ) : CompactSpace (Level E.rank i) :=
    isCompact_iff_compactSpace.mp (isClosed_eq E.rank.continuous continuous_const).isCompact
  let m : E.Metric := fun i => (Complement.metric (E.part i)).some
  obtain ⟨n,j,hj⟩ := embedMetric m
  obtain ⟨S,rfl,hS⟩ := st n
  obtain ⟨f,i,hi,_⟩ := mapToStage S m j hj
  let e : Identification (single E) (single S.T) (ContinuousMap.id _) f :=
    ⟨fiberIso i hi,mapAlong i hi,Koszul.back_along (H := S.T) (p := ContinuousMap.id _)
      (q := f) (.atom E) (fiberIso i hi) (mapAlong i hi)⟩
  have he := (Gluing.uniqueRep (Gluing.pullRep e) (Gluing.atomRep E)).some
  have eq : Products.pb f (diff S.T r) = a.val := by
    rw [ha,diff,map_sub,Products.pb_of,Products.pb_of]
    exact congrArg₂ (· - ·) (BundleK.ofBundle_iso he)
      (BundleK.ofBundle_iso (Gluing.pullTrivial f r))
  have hv : diff S.T r ∈ (evaluation ℂ (f X.point)).ker := by
    have hz := (eval_zero _ _).mp a.property
    rw [← eq,diff,map_sub,Products.pb_of,Products.pb_of,map_sub,
      Gluing.rankBundle,Gluing.rankBundle] at hz
    apply (eval_zero _ _).mpr
    rw [rank_diff]
    exact hz
  exact ⟨⟨based S.Y (f X.point),hS _,⟨f,rfl⟩,⟨_,hv⟩,eq⟩⟩

def ComparisonChains : Prop :=
  ∀ (X : BasedSpace.{0}) [CompactSpace X] [T2Space X] (a : reduced ℂ X)
    (A C : Presentation X a), ∃ D G : Presentation X a, D.Refines A ∧ D.Refines G ∧ G.Refines C

theorem represented_of_stages (st : PointedStages) (hr : ComparisonChains) : representedType := by
  have stages : UniversalStages := fun n => ⟨(st n).choose,(st n).choose_spec.1⟩
  exact represented_of (stageEmbeddings_of_universal stages)
    (fun X _ _ a => ⟨present st X a,hr X a⟩)

end IndexGeometry.TOP05.KoszulClass

namespace IndexGeometry.TOP05.KoszulClass.FiniteGrass
open JointTopology JointTopology.Bundles Grass StableGrass BundleGroup Transport
open KoszulClassSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
abbrev Base (N : ℕ) := Σ r : ℕ, Plane ℂ r ↑N

variable (N : ℕ)
lemma compact : CompactSpace (Base N) := by
  have t (r : ℕ) : CompactSpace (Plane ℂ r ↑N) := Schubert.compact_planes ℂ r N
  constructor
  have eq : (Set.univ : Set (Base N)) =
      ⋃ r : Fin (N+1), Set.range (@Sigma.mk ℕ (fun i => Plane ℂ i ↑N) r.val) := by
    symm
    apply Set.eq_univ_of_forall
    rintro ⟨r,w⟩
    have hr : r ≤ N := by
      rw [← cut_rank (le_refl N) w]
      exact (Submodule.finrank_le _).trans (by simp [Vec])
    exact Set.mem_iUnion.mpr ⟨⟨r,by omega⟩,w,rfl⟩
  rw [eq]
  exact isCompact_iUnion fun _ => isCompact_range continuous_sigmaMk

lemma haus : T2Space (Base N) := by
  have h (r : ℕ) : T2Space (Plane ℂ r ↑N) := by
    let := Schubert.union_t2 ℂ r
    exact (Schubert.embedding_plane ℂ r N).t2Space
  unfold Base
  infer_instance

def rank : C(Base N,ℕ) := ⟨Sigma.fst,continuous_sigma_iff.mpr fun _ => continuous_const⟩

def level (r : ℕ) : C(Level (rank N) r,Plane ℂ r ↑N) := by
  let w (x : Level (rank N) r) : Plane ℂ r ↑N :=
    (show x.val.1 = r from x.property) ▸ x.val.2
  have eq (x : Level (rank N) r) : (⟨r,w x⟩ : Base N) = x.val := by
    rcases x with ⟨⟨i,v⟩,h⟩
    change i = r at h
    subst r
    rfl
  have he : Topology.IsEmbedding (@Sigma.mk ℕ (fun i => Plane ℂ i ↑N) r) := .sigmaMk
  exact ⟨w,he.continuous_iff.mpr (continuous_subtype_val.congr fun x => (eq x).symm)⟩

def plane (p : Base N) := p.2.space.map (cut N)
lemma dim (p : Base N) : Module.finrank ℂ (plane N p) = rank N p :=
  cut_rank le_rfl _

lemma bij : Function.Bijective (plane N) := by
  constructor
  · rintro ⟨r,v⟩ ⟨s,w⟩ h
    have eq : r = s := (dim N ⟨r,v⟩).symm.trans
      ((congrArg (fun A : Submodule ℂ (Vec N) => Module.finrank ℂ A) h).trans (dim N ⟨s,w⟩))
    subst s
    have back (z : Plane ℂ r ↑N) :
        (plane N ⟨r,z⟩).map (Models.zeroPad (K := ℂ) (N := N)) = z.space := by
      ext y
      constructor
      · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
        exact (show Models.zeroPad (cut N a) = a from
          cut_pad le_rfl (Schubert.finite_supported z ha)).symm ▸ ha
      · intro hy
        exact ⟨_,⟨y,hy,rfl⟩,cut_pad le_rfl (Schubert.finite_supported z hy)⟩
    have hv : v = w := by
      apply (Plane.mk.injEq ..).mpr
      rw [← back v,← back w,h]
    rw [hv]
  · intro A
    let S := A.map (Models.zeroPad (K := ℂ) (N := N))
    have hs : S ≤ Schubert.flag ℂ N := by
      rintro _ ⟨z,_,rfl⟩ i hi
      simp [Models.zeroPad,not_lt.mpr hi]
    let v : Plane ℂ (Module.finrank ℂ S) ↑N := ⟨S,Schubert.represent hs rfl⟩
    refine ⟨⟨_,v⟩,?_⟩
    change S.map (cut N) = A
    unfold S
    rw [← Submodule.map_comp]
    have h : (cut N).comp (Models.zeroPad (K := ℂ)) = LinearMap.id := by
      apply LinearMap.ext
      intro v
      funext i
      exact Models.zeroPad_fin v i
    rw [h,Submodule.map_id]

open KernelBundle
def frame (r : ℕ) (x : Level (rank N) r) : Frame (plane N) x.val r := by
  have eq : plane N = fun z => ((level N (rank N z)) ⟨z,rfl⟩).space.map (cut N) := by
    funext z; rfl
  have hs : Projection.Subbundle (VBundle.trivial ℂ (Base N) N) (plane N) := by
    rw [eq]
    exact
      ConnectiveK.plane_subbundle (rank N) (fun _ => N) (level N) (fun _ => le_rfl)
  have h := frames _ hs x.val
  rw [dim,x.property] at h
  exact h.some

def taut := bundle (plane N) (rank N) (frame N)
def inclusion : Emb (taut N) N where
  i := inc (plane N) (rank N) (frame N)
  inj x := Function.LeftInverse.injective ((frame N _ ⟨x,rfl⟩).left x (frame N _ ⟨x,rfl⟩).mem)
  cont := (incGood _ _ _ _ (proj_cont (taut N)) _).mp (Transport.taut _)

def metric : (taut N).Metric := fun n => Grassmann.inducedMetric ((inclusion N).level n)
lemma metric_eq (x : Base N) (v w : (taut N).Fiber x) :
    (taut N).inner (metric N) x v w =
      ∑ i, (inclusion N).i x v i * star ((inclusion N).i x w i) :=
  by
    change (∑ i, star ((inclusion N).i x w i) * (inclusion N).i x v i) = _
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma universal : Function.Bijective (fun x => LinearMap.range ((inclusion N).i x)) := by
  have h : (fun x => LinearMap.range ((inclusion N).i x)) = plane N :=
    funext fun x => (frame N _ ⟨x,rfl⟩).ran x (frame N _ ⟨x,rfl⟩).mem
  rw [h]
  exact bij N

open JointGeometry.Spectra.Specs PeriodicSpec
def FiniteThom : Prop :=
  FiniteBased (BundleKSpec.pairSpace _ (Koszul.boundary_closed (taut N) (metric N)))
def FiniteBase : Prop := ∀ y : Base N, FiniteBased (based (Base N) y)

def stage (h : FiniteThom N) : Stage where
  Y := Base N
  ch := compact N
  haus := haus N
  N := N
  T := taut N
  j := inclusion N
  planes := universal N
  metric := metric N
  induced := metric_eq N
  closed := Koszul.boundary_closed _ _
  finite := h

theorem represented_of_geometry (hb : ∀ n, FiniteBase n) (ht : ∀ n, FiniteThom n)
    (hr : ComparisonChains) : representedType :=
  represented_of_stages (fun n => ⟨stage n (ht n),rfl,hb n⟩) hr

end IndexGeometry.TOP05.KoszulClass.FiniteGrass

namespace IndexGeometry.TOP05.KoszulClass.FiniteGrass
open P202.Cellular JointTopology.Bundles Grass StableGrass BundleGroup
open JointGeometry.Spectra.Specs Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section SumCells
variable {Y : ℕ → Type} [∀ r, TopologicalSpace (Y r)] [∀ r, CWStructure (Y r)]
  (e : (Σ r, Y r) ≃ₜ (Σ r, Y r))

def cells : CellStructure (Σ r, Y r) where
  Cell n := Σ r, Cell (Y r) n
  characteristic n c :=
    ⟨fun x => e ⟨c.1,characteristic _ n c.2 x⟩,
      e.continuous.comp (continuous_sigmaMk.comp (ContinuousMap.continuous _))⟩

lemma assemble : ∃ t : CWStructure (Σ r, Y r), t.toCellStructure = cells e := by
  classical
  letI := cells e
  refine ⟨P202.Topology.cwStructureOfWeak ?_ ?_ ?_ ?_ ?_ ?_,rfl⟩
  · rintro n ⟨r,c⟩
    exact e.isEmbedding.comp (IsEmbedding.sigmaMk.comp (CWStructure.interior_embedding n c))
  · rintro ⟨n,r,c⟩ _ ⟨m,s,d⟩ _ ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have a : (⟨s,interiorMap _ m d y⟩ : Σ i,Y i) = ⟨r,interiorMap _ n c x⟩ :=
      e.injective hy
    have er := congrArg Sigma.fst a
    change s = r at er
    subst s
    have he := sigma_mk_injective a
    have bad : (⟨n,c⟩ : Σ k, Cell (Y r) k) ≠ ⟨m,d⟩ :=
      fun eq => ne (congrArg (fun z : Σ k, Cell (Y r) k =>
        (⟨z.1,r,z.2⟩ : Σ k,Cell (Σ i,Y i) k)) eq)
    exact Set.disjoint_left.mp (CWStructure.disjoint_interiors (Set.mem_univ _)
      (Set.mem_univ _) bad) ⟨x,rfl⟩ ⟨y,he⟩
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨⟨r,x⟩,rfl⟩ := e.surjective z
    have hx : x ∈ ⋃ n, ⋃ c : Cell (Y r) n, openCell _ n c := by rw [CWStructure.cover]; trivial
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp hx
    obtain ⟨c,t,rfl⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨⟨r,c⟩,t,rfl⟩⟩
  · rintro n ⟨r,c⟩ x _
    obtain ⟨m,h⟩ := Set.mem_iUnion.mp (CWStructure.boundary_lands n c (Set.mem_univ x))
    obtain ⟨lt,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨d,y,hy⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨lt,Set.mem_iUnion.mpr
      ⟨⟨r,d⟩,y,congrArg (fun v : Y r => e ⟨r,v⟩) hy⟩⟩⟩
  · rintro n ⟨r,c⟩
    obtain ⟨F,hF⟩ := CWStructure.closure_finite n c
    let j := fun z : Σ k, Cell (Y r) k => (⟨z.1,r,z.2⟩ : Σ k,Cell (Σ i,Y i) k)
    refine ⟨F.image j,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,h⟩ := Set.mem_iUnion.mp (hF ⟨x,rfl⟩)
    obtain ⟨hz,y,hy⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨j z,Set.mem_iUnion.mpr
      ⟨Finset.mem_image_of_mem j hz,y,congrArg (fun v : Y r => e ⟨r,v⟩) hy⟩⟩
  · intro A
    refine ⟨fun h n c => h.preimage (characteristic _ n c).continuous,fun h => ?_⟩
    apply e.isQuotientMap.isClosed_preimage.mp
    apply isClosed_sigma_iff.mpr
    intro i
    exact (CWStructure.weak_topology _).mpr fun n c => h n ⟨i,c⟩
end SumCells

variable {N : ℕ}
lemma transform (V W : Submodule ℂ (Vec N)) (h : Module.finrank ℂ V = Module.finrank ℂ W) :
    ∃ L : Vec N ≃ₗ[ℂ] Vec N, V.map L.toLinearMap = W := by
  obtain ⟨A,ha⟩ := V.exists_isCompl
  obtain ⟨B,hb⟩ := W.exists_isCompl
  let i := V.prodEquivOfIsCompl A ha
  let j := W.prodEquivOfIsCompl B hb
  have ht := i.finrank_eq.trans j.finrank_eq.symm
  rw [Module.finrank_prod,Module.finrank_prod,h] at ht
  let u := LinearEquiv.ofFinrankEq V W h
  let v := LinearEquiv.ofFinrankEq A B (Nat.add_left_cancel ht)
  let L := i.symm.trans ((u.prodCongr v).trans j)
  have he (x : V) : L x = (u x : Vec N) := by
    change j ((u.prodCongr v) (i.symm x)) = _
    rw [show i.symm x = (x,0) from Submodule.prodEquivOfIsCompl_symm_apply_left V A ha x]
    change (u x : Vec N) + (v 0 : Vec N) = _
    rw [show v 0 = 0 from v.toLinearMap.map_zero]; exact add_zero _
  refine ⟨L,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (he ⟨x,hx⟩).symm ▸ (u ⟨x,hx⟩).property
  · intro x hx
    obtain ⟨y,hy⟩ := u.surjective ⟨x,hx⟩
    exact ⟨y,y.property,(he y).trans (congrArg Subtype.val hy)⟩

lemma move (x y : Base N) (h : x.1 = y.1) :
    ∃ e : Base N ≃ₜ Base N, e x = y := by
  let := compact N
  let := haus N
  let a := inclusion N
  let p := Equiv.ofBijective _ (universal N)
  have hp (z : Base N) : p z = plane N z :=
    (frame N _ ⟨z,rfl⟩).ran z (frame N _ ⟨z,rfl⟩).mem
  obtain ⟨L,hL⟩ := transform (p x) (p y) (by rw [hp,hp,dim,dim]; exact h)
  let f := p.trans ((Submodule.orderIsoMapComap L).toEquiv.trans p.symm)
  have hf (z : Base N) : p (f z) = (p z).map L.toLinearMap :=
    p.apply_symm_apply _
  let j : Emb (taut N) N :=
    ⟨fun z => L.toLinearMap.comp (a.i z),fun z => L.injective.comp (a.inj z),
      L.toLinearMap.continuous_of_finiteDimensional.comp a.cont⟩
  obtain ⟨U,_⟩ := Grassmann.stable.{0}.1 ℂ
  let := U.cw.hausdorff
  obtain ⟨d,hd⟩ := exists_display U j 0
  obtain ⟨b,hb⟩ := exists_display U a 0
  have hinj : Function.Injective b :=
    fun u v huv => p.injective ((displayRange hb hb u v).mp huv)
  have cf : Continuous f := by
    apply (b.continuous.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr
    apply d.continuous.congr
    intro z
    apply (displayRange hd hb z (f z)).mpr
    exact (LinearMap.range_comp (a.i z) L.toLinearMap).trans (hf z).symm
  exact ⟨cf.homeoOfEquivCompactToT2,p.injective ((hf x).trans hL)⟩

theorem finiteBase (n : ℕ) : FiniteBase n := by
  intro y
  let := haus n
  obtain ⟨M,_⟩ := Schubert.ordinary ℂ
  have H (r : ℕ) : ∃ cw : CWStructure (Plane ℂ r ↑n), letI := cw
                    r ≤ n → Nonempty (Cell (Plane ℂ r ↑n) 0) := by
    let := (M r).cw
    obtain ⟨v,_,hb,_⟩ := Grassmann.complexCells (M r)
    obtain ⟨A,_,hA,_,cw,e,_⟩ := (M r).stages n
    exact ⟨cw,fun hr => ⟨(e 0).symm ⟨v,(hA 0 v).mpr (hb n hr)⟩⟩⟩
  choose cw hv using H
  letI := cw
  have hr : y.1 ≤ n := by
    rw [← cut_rank (le_refl n) y.2]
    exact (Submodule.finrank_le _).trans (by simp [Vec])
  obtain ⟨c⟩ := hv y.1 hr
  let z : OpenDisk 0 := ⟨0,by simp⟩
  let x : Base n := ⟨y.1,interiorMap _ 0 c z⟩
  obtain ⟨e,he⟩ := move x y rfl
  obtain ⟨t,ht⟩ := assemble e
  refine ⟨compact n,⟨⟨t,?_⟩⟩⟩
  change ∃ c : @Cell (Base n) _ t.toCellStructure 0, y ∈ @openCell (Base n) _ t.toCellStructure 0 c
  rw [ht]
  exact ⟨⟨y.1,c⟩,z,he⟩

end IndexGeometry.TOP05.KoszulClass.FiniteGrass

namespace IndexGeometry.TOP05.KoszulClass.FiniteGrass
open JointTopology JointTopology.Bundles Grass StableGrass BundleGroup Transport
open P202.Cellular JointTopology.Bundles Grass Set Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Charts
variable {X I : Type} [TopologicalSpace X] [T2Space X]
  (d : I → ℕ) (p : ∀ i, C(Disk (d i),X))

@[instance_reducible] def chartCells : CellStructure X where
  Cell n := {i // d i = n}
  characteristic n i := i.property ▸ p i.val

def indices : (Σ n, {i // d i = n}) ≃ I where
  toFun i := i.2.val
  invFun i := ⟨_,i,rfl⟩
  left_inv := by rintro ⟨_,i,rfl⟩; rfl
  right_inv _ := rfl

lemma charts [Finite I]
    (hi : ∀ i, Function.Injective (p i ∘ interiorInclusion _))
    (hd : ∀ i j x y, p i (interiorInclusion _ x) = p j (interiorInclusion _ y) → i = j)
    (hc : ∀ z, ∃ i x, p i (interiorInclusion _ x) = z)
    (hb : ∀ i j x y, p i (boundaryInclusion _ x) = p j (interiorInclusion _ y) → d j < d i) :
    ∃ t : CWStructure X, t.toCellStructure = chartCells d p := by
  classical
  let := chartCells d p
  let := Fintype.ofFinite I
  apply P202.Topology.weakCWConstructor
  · rintro _ ⟨i,rfl⟩
    apply Schubert.interior_embedding (p i) (hi i)
    rintro x ⟨y,e⟩
    exact lt_irrefl _ (hb i i x y e.symm)
  · rintro ⟨_,i,rfl⟩ _ ⟨_,j,rfl⟩ _ ne
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact ne ((indices d).injective (hd i j x y e.symm))
  · apply eq_univ_of_forall
    intro z
    obtain ⟨i,x,rfl⟩ := hc z
    exact mem_iUnion₂.mpr ⟨_,⟨i,rfl⟩,x,rfl⟩
  · rintro _ ⟨i,rfl⟩ x _
    obtain ⟨j,y,h⟩ := hc (p i (boundaryInclusion _ x))
    exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hb i j x y h.symm,
      mem_iUnion.mpr ⟨⟨j,rfl⟩,y,h⟩⟩⟩
  · intro n c
    refine ⟨Finset.univ.image (indices d).symm,fun z _ => ?_⟩
    obtain ⟨i,x,rfl⟩ := hc z
    exact mem_iUnion₂.mpr ⟨(indices d).symm i,Finset.mem_image_of_mem _ (Finset.mem_univ i),x,rfl⟩
  · intro B
    refine ⟨fun h n c => h.preimage (characteristic _ n c).continuous,fun h => ?_⟩
    have eq : B = ⋃ i, p i '' (p i ⁻¹' B) := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,x,rfl⟩ := hc z
        exact mem_iUnion.mpr ⟨i,_,hz,rfl⟩
      · intro hz
        obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hz
        exact hx
    rw [eq]
    exact isClosed_iUnion_of_finite fun i =>
      ((show IsClosed (p i ⁻¹' B) from h _ ⟨i,rfl⟩).isCompact.image (p i).continuous).isClosed
end Charts

open Schubert.Disks
section PointedCharts
variable {Y I : Type} [TopologicalSpace Y] [T2Space Y] (o : Y) (n k : I → ℕ)
  (p : ∀ i, C(↥(Disk (n i)) × ↥(Disk (k i)),Y))
def core (i : I) := {z | ∃ (x : Disk (n i)) (y : Disk (k i)), ‖x.val‖ < (1:ℝ) ∧ ‖y.val‖ < (1:ℝ) ∧ p i (x,y) = z}

lemma pointedCharts [Finite I]
    (hi : ∀ i (x : Disk (n i)) (y : Disk (k i)) (u : Disk (n i)) (v : Disk (k i)), ‖x.val‖ < (1:ℝ) → ‖y.val‖ < (1:ℝ) →
      ‖u.val‖ < (1:ℝ) → ‖v.val‖ < (1:ℝ) → p i (x,y) = p i (u,v) → x = u ∧ y = v)
    (ho : ∀ i, o ∉ core n k p i)
    (hd : ∀ i j z, z ∈ core n k p i → z ∈ core n k p j → i = j)
    (hc : ∀ z, z = o ∨ ∃ i, z ∈ core n k p i)
    (hb : ∀ i x y j, p i (x,y) ∈ core n k p j →
      ¬ (‖x.val‖ < 1 ∧ ‖y.val‖ < 1) → n j + k j < n i + k i) :
    ∃ t : CWStructure Y, letI := t
      ∃ c : Cell Y 0, o ∈ openCell Y 0 c := by
  choose e he using fun i => Schubert.disk_product (n := n i) (k := k i) rfl
  let d : Option I → ℕ := fun i => i.elim 0 (fun j => n j + k j)
  let f : ∀ i : Option I, C(Disk (d i),Y)
    | none => ContinuousMap.const _ o
    | some i => ⟨fun x => p i ((e i).symm x),(p i).continuous.comp (e i).symm.continuous⟩
  have inside (i : I) (x : OpenDisk (n i + k i)) :
      ‖((e i).symm (interiorInclusion _ x)).1.val‖ < 1 ∧
      ‖((e i).symm (interiorInclusion _ x)).2.val‖ < 1 := by
    rw [← he,Prod.mk.eta,Homeomorph.apply_symm_apply]
    exact open_norm x
  have mem (i : I) (x : OpenDisk (n i + k i)) :
      f (some i) (interiorInclusion _ x) ∈ core n k p i :=
    ⟨_,_,(inside i x).1,(inside i x).2,rfl⟩
  have z : OpenDisk 0 := ⟨0,by simp⟩
  have a : ∃ t : CWStructure Y, t.toCellStructure = chartCells d f := by
    apply charts
    · rintro (_|i) x y h
      · apply Subtype.ext; ext j; exact Fin.elim0 (show Fin 0 from j)
      · apply Subtype.ext
        exact congrArg (fun v : Disk (n i + k i) => v.val) ((e i).symm.injective (Prod.ext_iff.mpr
          (hi i _ _ _ _ (inside i x).1 (inside i x).2 (inside i y).1 (inside i y).2 h)))
    · rintro (_|i) (_|j) x y h
      · rfl
      · exact (ho j ((show f (some j) (interiorInclusion _ y) = o from h.symm) ▸ mem j y)).elim
      · exact (ho i ((show f (some i) (interiorInclusion _ x) = o from h) ▸ mem i x)).elim
      · exact congrArg some (hd i j _ (mem i x) (h.symm ▸ mem j y))
    · intro y
      rcases hc y with rfl|⟨i,x,y,hx,hy,rfl⟩
      · exact ⟨none,z,rfl⟩
      obtain ⟨u,hu⟩ := disk_open _ ((he i x y).mpr ⟨hx,hy⟩)
      refine ⟨some i,u,?_⟩
      change p i ((e i).symm (interiorInclusion _ u)) = _
      rw [hu,Homeomorph.symm_apply_apply]
    · rintro i j x y h
      have a : ‖(boundaryInclusion (d i) x).val‖ = 1 := by
        simpa only [Metric.mem_sphere,dist_zero_right,boundaryInclusion] using x.property
      have b : 0 < d i := by
        by_contra! hn
        have h0 : d i = 0 := Nat.eq_zero_of_le_zero hn
        generalize (boundaryInclusion (d i) x).val = v at a
        revert v
        rw [h0]
        intro v hv
        simp [Subsingleton.elim v 0] at hv
      cases j with
      | none => exact b
      | some j =>
        cases i with
        | none => exact (lt_irrefl 0 b).elim
        | some i =>
          let w := (e i).symm (boundaryInclusion _ x)
          apply hb i w.1 w.2 j (h.symm ▸ mem j y)
          rw [← he,Prod.mk.eta]
          unfold w
          rw [Homeomorph.apply_symm_apply]
          change ‖(boundaryInclusion (n i + k i) x).val‖ = 1 at a
          rw [a]
          exact lt_irrefl _
  obtain ⟨t,ht⟩ := a
  refine ⟨t,?_⟩
  change ∃ c : @Cell Y _ t.toCellStructure 0, o ∈ @openCell Y _ t.toCellStructure 0 c
  rw [ht]
  exact ⟨⟨none,rfl⟩,z,rfl⟩
end PointedCharts
open GluingSpec BundleKSpec JointGeometry.Spectra.Specs
set_option backward.isDefEq.respectTransparency false
section
variable {X : Type} [TopologicalSpace X] {A : Set X}
lemma offCast {B D : BasedSpace.{0}} (e : B = D) (q : C(X,D)) (x : X)
    (s : q x ≠ D.point ∧ ∀ y, q x = q y → x = y) :
    let p := Eq.mpr (congrArg (fun W : BasedSpace.{0} => C(X,W)) e) q
    p x ≠ B.point ∧ ∀ y, p x = p y → x = y := by
  subst D; exact s

lemma off (h : IsClosed A) {x : X} (hx : x ∉ A) :
    collapse A h x ≠ (pairSpace A h).point ∧ ∀ y, collapse A h x = collapse A h y → x = y := by
  classical
  unfold collapse
  by_cases ha : A.Nonempty
  · simp only [ha,dite_eq_left]
    apply offCast (B := pairSpace A h)
      (D := based (Quot (collapseRel (· ∈ A))) (Quot.mk _ ha.choose))
      (by unfold pairSpace; rw [dite_eq_left ha]) ⟨Quot.mk _,continuous_quot_mk⟩
    let g : Quot (collapseRel (· ∈ A)) → Option X :=
      Quot.lift (fun z => if z ∈ A then none else some z) (by
        intro i j h
        rw [ite_eq_left h.1,ite_eq_left h.2])
    have eq (y : X) (e : Quot.mk (collapseRel (· ∈ A)) x = Quot.mk _ y) : x = y := by
      have a := congrArg g e
      change (if x ∈ A then none else some x) = (if y ∈ A then none else some y) at a
      split_ifs at a
      all_goals simp_all
    exact ⟨fun he => hx ((eq ha.choose he).symm ▸ ha.choose_spec),eq⟩
  · simp only [ha]
    apply offCast (B := pairSpace A h) (D := Spaces.plus (TopCat.of X))
      (by unfold pairSpace; rw [dite_eq_right ha]) ⟨Sum.inl,continuous_inl⟩
    exact ⟨fun h => by change Sum.inl x = (Sum.inr PUnit.unit : X ⊕ PUnit) at h; contradiction,fun _ h => Sum.inl.inj h⟩
end
lemma finiteIndices (X : Type) [TopologicalSpace X] [CWStructure X] [CompactSpace X] :
    Finite (Σ n, Cell X n) := by
  obtain ⟨A,hA,h⟩ := P202.Topology.compactContainedInFiniteSubcomplex (univ : Set X) isCompact_univ
  apply Set.finite_univ_iff.mp
  apply hA.subset
  rintro ⟨n,c⟩ _
  let x : OpenDisk n := ⟨0,by simp⟩
  obtain ⟨m,b,hb⟩ := mem_iUnion₂.mp (h (mem_univ (interiorMap X n c x)))
  have eq : (⟨n,c⟩ : Σ n, Cell X n) = ⟨m,b.val⟩ := by
    by_contra hn
    exact disjoint_left.mp (CWStructure.disjoint_interiors (mem_univ _)
      (mem_univ _) hn) ⟨x,rfl⟩ hb
  exact (show (⟨m,b.val⟩ : Σ n, Cell X n) ∈ {d | d.2 ∈ A.cells d.1} from b.property) |>
    fun a => eq.symm ▸ a

section Family
variable {Y : ℕ → Type} [∀ r, TopologicalSpace (Y r)] [∀ r, CWStructure (Y r)]
  {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]

abbrev Idx (Y : ℕ → Type) [∀ r, TopologicalSpace (Y r)] [∀ r, CWStructure (Y r)] :=
  Σ n, Σ r, Cell (Y r) n

def ctr (i : Idx Y) (x : Disk i.1) : Σ r, Y r :=
  ⟨i.2.1,characteristic _ i.1 i.2.2 x⟩

lemma equalCells {i j : Idx Y} {x : Disk i.1} {y : Disk j.1}
    (hx : ‖x.val‖ < 1) (hy : ‖y.val‖ < 1) (h : ctr i x = ctr j y) : i = j := by
  rcases i with ⟨n,r,c⟩
  rcases j with ⟨m,s,b⟩
  have he : r = s := congrArg Sigma.fst h
  subst s
  obtain ⟨x,rfl⟩ := disk_open _ hx
  obtain ⟨y,rfl⟩ := disk_open _ hy
  have eq : (⟨n,c⟩ : Σ n, Cell (Y r) n) = ⟨m,b⟩ := by
    by_contra hn
    exact disjoint_left.mp (CWStructure.disjoint_interiors (mem_univ _)
      (mem_univ _) hn) ⟨x,rfl⟩ ⟨y,sigma_mk_injective (show Sigma.mk r _ = (Sigma.mk r _ : Σ i,Y i) from h.symm)⟩
  exact congrArg (fun a : Σ n, Cell (Y r) n => (⟨a.1,r,a.2⟩ : Idx Y)) eq

lemma cellLower {i j : Idx Y} {x : Disk i.1} {y : Disk j.1}
    (hx : ¬ ‖x.val‖ < 1) (hy : ‖y.val‖ < 1) (h : ctr i x = ctr j y) : j.1 < i.1 := by
  rcases i with ⟨n,r,c⟩
  rcases disk_cases x with ⟨z,rfl⟩|⟨z,rfl⟩
  · exact (hx (open_norm _)).elim
  obtain ⟨m,hm⟩ := mem_iUnion.mp (CWStructure.boundary_lands n c (mem_univ z))
  obtain ⟨lt,b,u,hu⟩ := mem_iUnion₂.mp hm
  have e : ctr (Y := Y) ⟨m,r,b⟩ (interiorInclusion _ u) = ctr j y :=
    (congrArg (fun w : Y r => (⟨r,w⟩ : Σ i,Y i)) hu).trans h
  exact (congrArg Sigma.fst (equalCells (open_norm u) hy e)).symm ▸ lt

lemma familyCW [Finite (Idx Y)]
    (q : T → Σ r, Y r) (a : T → ℝ) (ha : ∀ t, a t ≤ 1)
    (h : IsClosed {t | a t = 1}) (k : ℕ → ℕ)
    (triv : ∀ r n (w : C(Disk n,Y r)),
      ∃ b : C(↥(Disk n) × ↥(Disk (k r)),T),
        (∀ x y, q (b (x,y)) = ⟨r,w x⟩) ∧
        (∀ x y, a (b (x,y)) = ‖y.val‖ ^ 2) ∧
        (∀ x, Function.Injective fun y => b (x,y)) ∧
        ∀ x t, q t = ⟨r,w x⟩ → ∃ y, b (x,y) = t) :
    ∃ t : CWStructure (pairSpace _ h), letI := t
      ∃ c : Cell (pairSpace _ h) 0, (pairSpace _ h).point ∈ openCell _ 0 c := by
  let := Gluing.hausdorffPair h
  choose b proj len inj sur using fun i : Idx Y =>
    triv i.2.1 i.1 (characteristic _ i.1 i.2.2)
  let p := fun i => (collapse _ h).comp (b i)
  have good (i : Idx Y) x (y : Disk (k i.2.1)) (hy : ‖y.val‖ < 1) :
      b i (x,y) ∉ {t | a t = 1} := by
    change a _ ≠ 1
    rw [len]
    nlinarith [norm_nonneg y.val]
  have eq (i j : Idx Y) x y u v (hy : ‖y.val‖ < 1) (e : p i (x,y) = p j (u,v)) :
      ctr i x = ctr j u := by
    exact (proj i x y).symm.trans ((congrArg q ((off h (good i x y hy)).2 _ e)).trans
      (proj j u v))
  apply pointedCharts (pairSpace _ h).point (fun i : Idx Y => i.1) (fun i => k i.2.1) p
  · intro i x y u v hx hy hu _ e
    have ex : x = u := by
      obtain ⟨x,rfl⟩ := disk_open _ hx
      obtain ⟨u,rfl⟩ := disk_open _ hu
      have he : interiorMap _ i.1 i.2.2 x = interiorMap _ i.1 i.2.2 u :=
        sigma_mk_injective (eq i i _ _ _ _ hy e)
      rw [(CWStructure.interior_embedding _ _).injective he]
    subst u
    exact ⟨rfl,inj i x ((off h (good i x y hy)).2 _ e)⟩
  · rintro i ⟨x,y,_,hy,hp⟩
    exact (off h (good i x y hy)).1 hp
  · rintro i j _ ⟨x,y,hx,hy,rfl⟩ ⟨u,v,hu,_,e⟩
    exact equalCells hx hu (eq i j x y u v hy e.symm)
  · intro z
    rcases Gluing.Classification.cover h z with e|⟨t,rfl⟩
    · exact .inl e
    rcases (ha t).lt_or_eq with ht|ht
    · right
      generalize he : q t = w
      rcases w with ⟨r,w⟩
      have hw : w ∈ ⋃ n, ⋃ c : Cell (Y r) n, openCell _ n c := by rw [CWStructure.cover]; trivial
      obtain ⟨n,c,x,rfl⟩ := mem_iUnion₂.mp hw
      let i : Idx Y := ⟨n,r,c⟩
      obtain ⟨y,ey⟩ := sur i (interiorInclusion _ x) t he
      refine ⟨i,_,y,open_norm x,?_,congrArg (collapse _ h) ey⟩
      rw [← ey,len] at ht
      nlinarith
    · exact .inl (Gluing.collapse_on h ⟨t,ht⟩)
  · rintro i x y j ⟨u,v,hu,hv,e⟩ hn
    have ee := (off h (good j u v hv)).2 (b i (x,y)) e
    have hy : ‖y.val‖ < 1 := by
      have hl := congrArg a ee
      rw [len,len] at hl
      nlinarith [norm_nonneg v.val]
    have he := (eq j i u v x y hv e).symm
    have hr : i.2.1 = j.2.1 := congrArg Sigma.fst he
    rw [hr]
    exact Nat.add_lt_add_right (cellLower (fun hx => hn ⟨hx,hy⟩) hu he) _
end Family
open Charts
open Schubert
section
variable {N n r : ℕ}
abbrev width (r : ℕ) := Module.finrank ℝ ℂ * r

lemma frameLength (a : Stiefel ℂ r ↑N) (y : Charts.Euc ℝ (width r)) :
    RCLike.re (∑ j : Fin N, frameEval a y j.val * star (frameEval a y j.val)) = ‖y‖ ^ 2 := by
  rw [← Schubert.frame_length a y]
  unfold Schubert.lengthSq
  rw [← Fin.sum_univ_eq_sum_range]
  change Complex.re _ = _
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

variable {X : Type} [TopologicalSpace X] (E : PlaneBundle ℂ X) (m : E.Metric)
  (j : ∀ x, E.Fiber x →ₗ[ℂ] (Fin N → ℂ))

lemma diskTriv (hj : ∀ x, Function.Injective (j x))
    (hjc : ∀ {T : Type} [TopologicalSpace T] (x : T → X), Continuous x →
      ∀ v : ∀ t, E.Fiber (x t), Continuous (fun t => j (x t) (v t)) →
      Continuous (fun t => E.point (x t) (v t)))
    (hm : ∀ x v, E.inner m x v v = ∑ i, j x v i * star (j x v i))
    (w : C(Disk n,X)) (a : C(Disk n, Stiefel ℂ r ↑N))
    (hr : ∀ x, LinearMap.range (j (w x)) =
      (LinearMap.range (a x).eval).map (LinearMap.pi fun i : Fin N => LinearMap.proj i.val))
    (hi : ∀ x, Function.Injective fun v => fun i : Fin N => (a x).eval v i.val) :
    ∃ b : C(↥(Disk n) × ↥(Disk (width r)),Thom.Disk E m),
      (∀ x y, E.proj (b (x,y)).val = w x) ∧
      (∀ x y, Thom.normSq E m (b (x,y)).val = ‖y.val‖ ^ 2) ∧
      (∀ x, Function.Injective fun y => b (x,y)) ∧
      ∀ x (t : Thom.Disk E m), E.proj t.val = w x → ∃ y, b (x,y) = t := by
  have ex (x : Disk n) (y : Charts.Euc ℝ (width r)) :
      ∃ v, j (w x) v = fun i => frameEval (a x) y i.val := by
    change (fun i : Fin N => frameEval (a x) y i.val) ∈ LinearMap.range (j (w x))
    rw [hr]
    exact ⟨_,⟨_,rfl⟩,rfl⟩
  choose u hu using ex
  have len (x : Disk n) (y : Charts.Euc ℝ (width r)) :
      Thom.normSq E m (E.point (w x) (u x y)) = ‖y‖ ^ 2 := by
    change RCLike.re (E.inner m (w x) (u x y) (u x y)) = _
    rw [hm,hu]
    exact frameLength _ _
  let b : C(↥(Disk n) × ↥(Disk (width r)),Thom.Disk E m) := {
    toFun := fun p => ⟨E.point (w p.1) (u p.1 p.2.val),by
      rw [len]
      have hy : ‖p.2.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using p.2.property
      nlinarith [norm_nonneg p.2.val]⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply hjc _ (w.continuous.comp continuous_fst)
      apply continuous_pi
      intro i
      change Continuous (fun p : ↥(Disk n) × ↥(Disk (width r)) => j (w p.1) (u p.1 p.2.val) i)
      simp only [hu]
      exact (continuous_apply i.val).comp (Schubert.frame_cont a) }
  refine ⟨b,fun _ _ => rfl,fun _ _ => len _ _,?_,?_⟩
  · intro x y z e
    have et := congrArg (fun t : Thom.Disk E m => j _ (E.vector t.val)) e
    change j (w x) (u x y.val) = j (w x) (u x z.val) at et
    rw [hu,hu] at et
    exact Subtype.ext ((realCoordinates ℂ _).injective (eu.symm.injective (hi x et)))
  · intro x t et
    have hv : ∃ v, E.point (w x) v = t.val := by
      rw [← et]
      exact ⟨_,Transport.point_vector _ _⟩
    obtain ⟨v,hv⟩ := hv
    have h : j (w x) v ∈ LinearMap.range (j (w x)) := ⟨v,rfl⟩
    rw [hr] at h
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := h
    obtain ⟨z,rfl⟩ := eu.symm.surjective z
    obtain ⟨y,rfl⟩ := (realCoordinates ℂ r).surjective z
    have hu' : u x y = v := hj _ ((hu x y).trans hz)
    have hl := len x y
    rw [hu',hv] at hl
    have hy : ‖y‖ ≤ 1 := by nlinarith [t.property]
    exact ⟨⟨y,by rwa [Metric.mem_closedBall,dist_zero_right]⟩,
      Subtype.ext ((congrArg (E.point (w x)) hu').trans hv)⟩
end
open StableGrass BundleGroup

theorem finiteThom (N : ℕ) : FiniteThom N := by
  let := compact N
  let := haus N
  let := Koszul.disk_compact (taut N) (metric N)
  let := Koszul.disk_haus (taut N) (metric N)
  let h := Koszul.boundary_closed (taut N) (metric N)
  refine ⟨Gluing.compactPair h,?_⟩
  obtain ⟨M,_⟩ := Schubert.ordinary ℂ
  have H (r : ℕ) : Nonempty (CWStructure (Plane ℂ r ↑N)) := by
    let := (M r).cw
    obtain ⟨_,_,_,_,cw,_⟩ := (M r).stages N
    exact ⟨cw⟩
  letI cw := fun r => (H r).some
  obtain ⟨t,ht⟩ := assemble (Y := fun r => Plane ℂ r ↑N) (Homeomorph.refl _)
  have fin : Finite (Idx (fun r => Plane ℂ r ↑N)) := by
    have hf := @finiteIndices (Base N) _ t (compact N)
    change Finite (Σ n, @Cell (Base N) _ t.toCellStructure n) at hf
    rw [ht] at hf
    exact hf
  suffices a : ∃ t : CWStructure (pairSpace _ h), letI := t
      ∃ c : Cell (pairSpace _ h) 0, (pairSpace _ h).point ∈ openCell _ 0 c by
    obtain ⟨t,ht⟩ := a
    exact ⟨⟨t,ht⟩⟩
  apply familyCW (Y := fun r => Plane ℂ r ↑N) (KoszulSpec.base (taut N) (metric N))
    (fun t => Thom.normSq (taut N) (metric N) t.val) (fun t => t.property) h width
  intro r n w
  obtain ⟨a,ha⟩ := Schubert.disk_frame w
  let f : C(Disk n,Base N) := ⟨fun x => ⟨r,w x⟩,continuous_sigmaMk.comp w.continuous⟩
  apply diskTriv (taut N) (metric N) (inclusion N).i (inclusion N).inj
    (fun x hx v => ((inclusion N).reflects x hx v).mpr) (fun x v => metric_eq N x v v) f a
  · intro x
    have hr : LinearMap.range ((inclusion N).i (f x)) = plane N (f x) :=
      (frame N _ ⟨f x,rfl⟩).ran _ (frame N _ ⟨f x,rfl⟩).mem
    rw [hr]
    change (w x).space.map (cut N) = _
    rw [← ha]
    rfl
  · exact fun x => cut_inj le_rfl (a x)
end IndexGeometry.TOP05.KoszulClass.FiniteGrass
namespace IndexGeometry.TOP05.KoszulClass
open StableGrass BundleGroup Transport
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Rotation
variable {X : Type} [TopologicalSpace X] {E : PlaneBundle ℂ X}
  {N M : ℕ}

abbrev total (N M : ℕ) := N + (N + M)
def pack (N M : ℕ) : (Vec N × Vec N × Vec M) ≃L[ℂ] Vec (total N M) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,Vec,total])
def left (N M : ℕ) : Vec N →ₗ[ℂ] Vec (total N M) :=
  (pack N M).toLinearEquiv.toLinearMap.comp (LinearMap.id.prod 0)

variable (J : Vec M →ₗ[ℂ] Vec N) (L : Vec N →ₗ[ℂ] Vec M)
def right : Vec M →ₗ[ℂ] Vec (total N M) :=
  (pack N M).toLinearEquiv.toLinearMap.comp (J.prod ((0 : Vec M →ₗ[ℂ] Vec N).prod
    (LinearMap.id - L.comp J)))

lemma left_inj (n m : ℕ) : Function.Injective (left n m) :=
  fun _ _ h => congrArg Prod.fst ((pack n m).injective h)
lemma right_inj : Function.Injective (right J L) := by
  intro x y h
  have e : (J x,(0 : Vec N),x - L (J x)) = (J y,0,y - L (J y)) := (pack N M).injective h
  simp only [Prod.mk.injEq] at e
  have h := e.2.2
  rw [e.1] at h
  exact sub_left_injective h

def path {V : Type} [AddCommGroup V] [Module ℂ V] (a : V →ₗ[ℂ] Vec N)
    (b : V →ₗ[ℂ] Vec M) (t : ℂ) : V →ₗ[ℂ] Vec (total N M) :=
  let d := a - J.comp b
  (pack N M).toLinearEquiv.toLinearMap.comp ((a - t • d).prod
    (((t * (1-t)) • d).prod (t • (b - L.comp (J.comp b)))))

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (a : V →ₗ[ℂ] Vec N) (b : V →ₗ[ℂ] Vec M)
lemma path_apply (t : ℂ) (v : V) : path J L a b t v =
    pack N M (a v - t • (a v - J (b v)),(t * (1-t)) • (a v - J (b v)),
      t • (b v - L (J (b v)))) := rfl
lemma atZero : path J L a b 0 = (left N M).comp a := by
  apply LinearMap.ext
  intro v
  rw [path_apply]
  simp only [zero_smul,zero_mul,sub_zero]
  rfl
lemma atOne : path J L a b 1 = (right J L).comp b := by
  apply LinearMap.ext
  intro v
  rw [path_apply]
  simp only [one_smul,sub_self,mul_zero,zero_smul,sub_sub_cancel]
  rfl
lemma fixed (h : ∀ v, J (b v) = a v) (g : ∀ v, L (a v) = b v) (t : ℂ) :
    path J L a b t = (left N M).comp a := by
  apply LinearMap.ext
  intro v
  rw [path_apply]
  simp only [h,g,sub_self,smul_zero,sub_zero]
  rfl
lemma path_inj (ha : Function.Injective a) (hb : Function.Injective b) (t : ℂ) :
    Function.Injective (path J L a b t) := by
  by_cases h : t = 1
  · rw [h,atOne]
    exact (right_inj J L).comp hb
  by_cases g : t = 0
  · rw [g,atZero]
    exact (left_inj N M).comp ha
  intro v w e
  rw [path_apply,path_apply] at e
  obtain ⟨u,z⟩ := Prod.mk.inj ((pack N M).injective e)
  have eq : a v - J (b v) = a w - J (b w) :=
    smul_right_injective _ (mul_ne_zero g (sub_ne_zero.mpr (Ne.symm h))) (Prod.mk.inj z).1
  change a v - t • (a v - J (b v)) = a w - t • (a w - J (b w)) at u
  rw [eq] at u
  exact ha (sub_left_injective u)
end

def postEmb (a : Emb E N) (f : Vec N →ₗ[ℂ] Vec M) (hf : Function.Injective f) : Emb E M where
  i x := f.comp (a.i x)
  inj x := hf.comp (a.inj x)
  cont := f.continuous_of_finiteDimensional.comp a.cont

def sndMap (X : Type) [TopologicalSpace X] : C(I × X,X) := ⟨Prod.snd,continuous_snd⟩
def rotate (a : Emb E N) (b : Emb E M) :
    Emb (E.pullback (sndMap X)) (total N M) where
  i x := path J L (a.i x.2) (b.i x.2) x.1.val
  inj x := path_inj J L _ _ (a.inj _) (b.inj _) _
  cont := by
    let D := E.pullback (sndMap X)
    let t := fun x : D.Total => ((D.proj x).1.val : ℂ)
    have ht : Continuous t := Complex.continuous_ofReal.comp (proj_cont D).fst.subtype_val
    let u := fun x : D.Total => (a.pull (sndMap X)).i (D.proj x) (D.vector x)
    let v := fun x : D.Total => (b.pull (sndMap X)).i (D.proj x) (D.vector x)
    have hu : Continuous u := (a.pull _).cont
    have hv : Continuous v := (b.pull _).cont
    have hj := J.continuous_of_finiteDimensional.comp hv
    have hd := hu.sub hj
    exact (pack N M).continuous.comp ((hu.sub (ht.smul hd)).prodMk
      (((ht.mul (continuous_const.sub ht)).smul hd).prodMk
      (ht.smul (hv.sub (L.continuous_of_finiteDimensional.comp hj)))))

lemma extensions (a : Emb E N) (b : Emb E M) (x : X) :
    ∃ f : Vec M →ₗ[ℂ] Vec N, ∀ v, f (b.i x v) = a.i x v := by
  obtain ⟨g,hg⟩ := (b.i x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (b.inj x))
  exact ⟨(a.i x).comp g,fun v => congrArg (a.i x) (DFunLike.congr_fun hg v)⟩
end Rotation

open BundleKSpec
section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [CompactSpace Z] [T2Space Z]
lemma pullDiff (f : C(X,Y)) (E : PlaneBundle ℂ Y) (s : ℕ) :
    Products.pb f (diff E s) = diff (E.pullback f) s := by
  unfold diff
  rw [map_sub,Products.pb_of,Products.pb_of]
  exact congrArg (ofBundle _ - ·) (BundleK.ofBundle_iso (trivPull s f))

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
def pullStab (E : PlaneBundle ℂ Y) (f : C(X,Y)) (t r : ℕ) :
    (((E.sum (.trivial ℂ Y t)).sum (.trivial ℂ Y r)).pullback f).Iso
    (((E.pullback f).sum (.trivial ℂ X t)).sum (.trivial ℂ X r)) :=
  isoTrans (pullSum _ _ f) (sumIso
    (isoTrans (pullSum _ _ f) (sumIso (isoRefl _) (trivPull t f))) (trivPull r f))

lemma jointNormal (f : C(X,Y)) (g : C(X,Z)) (a : K0 Y) (b : K0 Z)
    (h : Products.pb f a = Products.pb g b) :
    ∃ (E : PlaneBundle ℂ Y) (F : PlaneBundle ℂ Z) (s : ℕ),
      a = diff E s ∧ b = diff F s ∧ Nonempty ((E.pullback f).Iso (F.pullback g)) := by
  obtain ⟨E,s,rfl⟩ := BundleGroup.normal a
  obtain ⟨F,t,rfl⟩ := BundleGroup.normal b
  change Products.pb f (diff E s) = Products.pb g (diff F t) at h
  rw [pullDiff,pullDiff] at h
  obtain ⟨r,⟨e⟩⟩ := (BundleGroup.equality (E.pullback f) (.trivial ℂ X s)
    (F.pullback g) (.trivial ℂ X t)).mp h
  refine ⟨_,_,s+t+r,?_,?_,⟨isoTrans (pullStab E f t r)
    (isoTrans e (isoSymm (pullStab F g s r)))⟩⟩
  · rw [diff_add,diff_add]; rfl
  · rw [Nat.add_comm s t,diff_add,diff_add]; rfl

lemma embed (E : PlaneBundle ℂ X) : ∃ N, Nonempty (Emb E N) := by
  obtain ⟨N,⟨d⟩⟩ := BundleGroup.realization E
  exact ⟨N,⟨⟨d.i,fun x => Function.LeftInverse.injective (d.left x),
    d.ci _ (proj_cont E) _ (taut E)⟩⟩⟩
end
namespace Rotation
open FiniteGrass
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {E : PlaneBundle ℂ X} {N : ℕ}

lemma classify (a : Emb E N) :
    ∃ f : C(X,Base N), ∀ x, LinearMap.range ((inclusion N).i (f x)) = LinearMap.range (a.i x) := by
  let := compact N
  let := haus N
  choose f hf using fun x => (universal N).2 (LinearMap.range (a.i x))
  obtain ⟨U,_⟩ := Grassmann.stable.{0}.1 ℂ
  let := U.cw.hausdorff
  obtain ⟨d,hd⟩ := exists_display U a 0
  obtain ⟨b,hb⟩ := exists_display U (inclusion N) 0
  have hinj : Function.Injective b :=
    fun x y h => (universal N).1 ((displayRange hb hb x y).mp h)
  have cf : Continuous f := (b.continuous.isClosedEmbedding hinj).isEmbedding.continuous_iff.mpr
    (d.continuous.congr fun x => (displayRange hd hb x (f x)).mpr (hf x).symm)
  exact ⟨⟨f,cf⟩,hf⟩

lemma compare (q : C(X,Y)) (u : C(X,Z)) (o : X)
    {A : PlaneBundle ℂ Y} {D : PlaneBundle ℂ Z} {n m : ℕ}
    (a : Emb A n) (b : Emb D m) (e : (A.pullback q).Iso (D.pullback u)) :
    ∃ (f : C(Y,Base (total n m))) (g : C(Z,Base (total n m))),
      Nonempty (((FiniteGrass.taut _).pullback f).Iso A) ∧
      Nonempty (((FiniteGrass.taut _).pullback g).Iso D) ∧
      f (q o) = g (u o) ∧ (f.comp q).HomotopicRel (g.comp u) {o} := by
  let j := a.pull q
  let k := (b.pull u).pre e
  obtain ⟨J,hJ⟩ := extensions j k o
  obtain ⟨L,hL⟩ := extensions k j o
  let a' := postEmb a (left n m) (left_inj n m)
  let b' := postEmb b (right J L) (right_inj J L)
  obtain ⟨f,hf⟩ := classify a'
  obtain ⟨g,hg⟩ := classify b'
  obtain ⟨H,hH⟩ := classify (rotate J L j k)
  have start (x : X) : H (0,x) = f (q x) := by
    apply (universal _).1
    refine (hH _).trans (Eq.trans ?_ (hf _).symm)
    change LinearMap.range (path J L (j.i x) (k.i x) ((0:I).val : ℂ)) = _
    rw [show (0:I).val = 0 from rfl,Complex.ofReal_zero,atZero]
    rfl
  have stop (x : X) : H (1,x) = g (u x) := by
    apply (universal _).1
    refine (hH _).trans (Eq.trans ?_ (hg _).symm)
    change LinearMap.range (path J L (j.i x) (k.i x) ((1:I).val : ℂ)) = _
    rw [show (1:I).val = 1 from rfl,Complex.ofReal_one,atOne]
    apply SetLike.coe_injective
    exact Set.range_comp (f := Transport.fiberIso e x) (g := b'.i (u x)) |>.trans
      (by rw [(Transport.fiberIso e x).surjective.range_eq,Set.image_univ]; rfl)
  have mark (t : I) : H (t,o) = f (q o) := by
    apply (universal _).1
    refine (hH _).trans (Eq.trans ?_ (hf _).symm)
    exact congrArg LinearMap.range (fixed J L _ _ hJ hL t.val)
  refine ⟨f,g,isoRange ((inclusion _).pull f) a' hf,isoRange ((inclusion _).pull g) b' hg,
    (mark 1).symm.trans (stop o),⟨⟨⟨H,start,stop⟩,?_⟩⟩⟩
  rintro t _ rfl
  exact mark t
end Rotation

open JointGeometry.Spectra.Specs
lemma chain : ComparisonChains := by
  intro X _ _ a A C
  let := A.fin.1
  let := A.fin.2.some.val.hausdorff
  let := C.fin.1
  let := C.fin.2.some.val.hausdorff
  obtain ⟨E,F,s,he,hf,⟨e⟩⟩ := jointNormal A.q.hom C.q.hom A.b.val C.b.val
    (A.eq.trans C.eq.symm)
  obtain ⟨n,⟨j⟩⟩ := embed E
  obtain ⟨m,⟨k⟩⟩ := embed F
  obtain ⟨f,g,⟨i⟩,⟨l⟩,pt,H⟩ := Rotation.compare A.q.hom C.q.hom X.point j k e
  let N := Rotation.total n m
  let := FiniteGrass.compact N
  let := FiniteGrass.haus N
  let T := FiniteGrass.taut N
  have ef : Products.pb f (diff T s) = A.b.val := by
    rw [pullDiff,he]
    exact congrArg (· - ofBundle (.trivial ℂ A.Y s)) (BundleK.ofBundle_iso i)
  have eg : Products.pb g (diff T s) = C.b.val := by
    rw [pullDiff,hf]
    exact congrArg (· - ofBundle (.trivial ℂ C.Y s)) (BundleK.ofBundle_iso l)
  let Y := based (FiniteGrass.Base N) (f A.Y.point)
  let fin := FiniteGrass.finiteBase N (f A.Y.point)
  let : CompactSpace Y := fin.1
  let : T2Space Y := fin.2.some.val.hausdorff
  have hv : diff T s ∈ (evaluation ℂ (f A.Y.point)).ker := by
    have hz := (eval_zero _ _).mp A.b.property
    rw [← ef,pullDiff,rank_diff] at hz
    exact (eval_zero _ _).mpr ((rank_diff _ _).trans hz)
  let b : reduced ℂ Y := ⟨_,hv⟩
  let u : BasedMap A.Y Y := ⟨f,rfl⟩
  let v : BasedMap C.Y Y := ⟨g,by
    change g C.Y.point = f A.Y.point
    rw [A.q.point_eq,C.q.point_eq] at pt
    exact pt.symm⟩
  let D : Presentation X a := ⟨Y,fin,u.comp A.q,b,
    (Products.pb_comp A.q.hom f (diff T s)).symm.trans
      ((congrArg (Products.pb A.q.hom) ef).trans A.eq)⟩
  let G : Presentation X a := ⟨Y,fin,v.comp C.q,b,
    (Products.pb_comp C.q.hom g (diff T s)).symm.trans
      ((congrArg (Products.pb C.q.hom) eg).trans C.eq)⟩
  exact ⟨D,G,⟨u,ef,.refl _⟩,⟨.id Y,Products.pb_id b.val,H⟩,⟨v,eg,.refl _⟩⟩

theorem representedResult : KoszulClassSpec.representedType :=
  FiniteGrass.represented_of_geometry FiniteGrass.finiteBase FiniteGrass.finiteThom chain

end IndexGeometry.TOP05.KoszulClass
namespace IndexGeometry.TOP05.KoszulClass
open KoszulClassSpec CategoryTheory JointGeometry.CWReplacement.Specs JointGeometry.Spectra.Specs
open CentralSpec.Periodic PeriodicSpec TriangleSpec
open BundleKSpec (reduced ofBundle K0)
open ConnectedLiftSpec (post)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {K : Connective} {U : Inversion K} {B : Bridge U} {I : ImageMap U}

lemma realizesOfFinite (h : finiteImage B I) : realizesDisplay B I := by
  intro P c d x hp a g hg
  obtain ⟨e,he,hr⟩ := h P c d x hp
  obtain ⟨w,hw⟩ := (PeriodicK.weakPost hp.2.some _ (B.omega U.Z 0)).2
    (post (onZero (B.η.app U.Z)) P ⟦PeriodicSpec.image U g⟧)
  obtain ⟨l,rfl⟩ := Quotient.exists_rep w
  refine ⟨l,hw,hr a l ?_⟩
  exact (he.1 a ((onZero B.h).comp g) hg _ (PeriodicK.zeroSquare B B.h g)).trans
    ((PeriodicK.zeroSquare B U.j g).trans hw.symm)

theorem finiteTensorResult : finiteTensorType := by
  have st : PointedStages := fun n =>
    ⟨FiniteGrass.stage n (FiniteGrass.finiteThom n),rfl,FiniteGrass.finiteBase n⟩
  have ap : Approximation := fun X _ _ a => ⟨present st X a,chain X a⟩
  have stage : UniversalStages := fun n => ⟨(st n).choose,(st n).choose_spec.1⟩
  obtain ⟨_,K,U,cl,_,_,_,_,_,_,B,t,hc,_,hs,hl,_,ht,_,_,⟨_,_,_,_,_,_,_,tensor⟩,_⟩ :=
    PeriodicK.compatibility
  exact ⟨K,U,cl,B,image B ap,t,hc,hs,hl,imageFinite B ap,imageNatural B ap,
    fun D k h => viaGrass _ (imageNatural B ap)
      (grassExists_of_embeddings (stageEmbeddings_of_universal stage)) D k h,
    ht,tensor,realizesOfFinite (imageFinite B ap)⟩

open ProductSpec ProductOperator Products GluingSpec Gluing
variable {P Q : ProductSpec.Pair.{0}} {X Y : BasedSpace.{0}}
  [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

lemma descIdx (a : ProductSpec.K P) (x : R P) : desc P a x ↔ idx P a = x := by
  constructor
  · rintro ⟨b,G,n,rfl,d,e⟩
    exact ((gluing P.sub P.closed).choose_spec.choose_spec.2.2.2 b x).mpr ⟨G,n,d,e⟩
  · rintro rfl
    obtain ⟨b⟩ := a
    obtain ⟨G,n,d,e⟩ := idx_graph P b
    exact ⟨b,G,n,rfl,d,e⟩

lemma mulUnique {m r} (h : Laws.{0} m r) : m = multiply := by
  funext A D a b
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨_,_,l,hl⟩ := h.extension A a
  obtain ⟨_,_,k,hk⟩ := h.extension D b
  exact ((h.computes A D a b l k hl hk).2 (productSeam hl hk)).trans
    (multiply_computes A D a b l k hl hk (productSeam hl hk)).symm

def toPointPair (f : BasedMap (space P) X) : C(P.space,X) :=
  f.hom.comp (collapse _ P.closed)

lemma toPointMaps (f : BasedMap (space P) X) :
    Set.MapsTo (toPointPair f) P.sub (PeriodicK.single X).sub := by
  intro s hs
  change f (collapse _ P.closed s) = X.point
  rw [collapse_on P.closed ⟨s,hs⟩,f.point_eq]

lemma reducePoint (f : BasedMap (space P) X) (x : R P) (u : reduced ℂ X)
    (h : PullImage I f x u) :
    ∃ a : R (PeriodicK.single X), forgetR _ a = u.val ∧
      res P (PeriodicK.single X) (toPointPair f) (toPointMaps f) a = x := by
  let S := PeriodicK.single X
  obtain ⟨l,hl,pl⟩ := Descent.liftPair S.closed (ContinuousMap.id X) X.point
    (fun s => s.property)
  let a := Products.reducedPull (A := space S) (B := X) l pl u
  refine ⟨a,?_,?_⟩
  · change pb (collapse _ S.closed) (pb l u.val) = u.val
    rw [pb_comp,show l.comp (collapse _ S.closed) = ContinuousMap.id X from ContinuousMap.ext hl]
    exact pb_id u.val
  obtain ⟨⟨p,⟨t,ht,eq⟩,rfl⟩,_⟩ := h
  obtain ⟨g,hg,pg⟩ := Descent.liftPair P.closed ((collapse _ S.closed).comp (toPointPair f))
    (space S).point (fun s => collapse_on S.closed ⟨_,toPointMaps f s.property⟩)
  have he : l.comp g = f.hom := by
    apply ContinuousMap.ext
    intro y
    rcases Classification.cover P.closed y with e|⟨v,rfl⟩
    · rw [e,ContinuousMap.comp_apply,pg,pl,f.point_eq]
    · rw [ContinuousMap.comp_apply,hg,ContinuousMap.comp_apply,hl]
      rfl
  apply Subtype.ext
  rw [res_val P S _ _ g (fun v => (hg v).symm) pg.symm,eq]
  change pb g (pb l u.val) = _
  rw [pb_comp,he,(BundleGroup.pull f.hom).unique (pb_of _) ht]

lemma crossTensor {t : Binary.{0}} (ht : TensorRing t) (a : K0 X) (b : K0 Y) :
    cross a b = t (X × Y) (pb ContinuousMap.fst a) (pb ContinuousMap.snd b) := by
  obtain ⟨E,n,rfl⟩ := BundleGroup.normal a
  obtain ⟨F,m,rfl⟩ := BundleGroup.normal b
  simp only [map_sub,AddMonoidHom.sub_apply,pb_of,cross_of,ht.tensor]
  rfl

lemma transportBox (hi : naturalImage I)
    (f : BasedMap (space P) X) (j : BasedMap (space Q) Y)
    (x : R P) (y : R Q) (u : reduced ℂ X) (v : reduced ℂ Y)
    (h : PullImage I f x u) (k : PullImage I j y v) :
    ∃ (w : R (axesPair X Y)) (q : BasedMap (space (prod P Q)) (space (axesPair X Y))),
      forgetR _ w = cross u.val v.val ∧
      (∀ s t, q (collapse _ (prod P Q).closed (s,t)) =
        collapse _ (axesPair X Y).closed (f (collapse _ P.closed s),j (collapse _ Q.closed t))) ∧
      PullImage I q (boxK P Q x y) w := by
  obtain ⟨a,ha,ea⟩ := reducePoint f x u h
  obtain ⟨b,hb,eb⟩ := reducePoint j y v k
  let S := axesPair X Y
  let D := prod P Q
  let F := (toPointPair f).prodMap (toPointPair j)
  have hf : Set.MapsTo F D.sub S.sub :=
    fun _ i => Or.imp (fun z => toPointMaps f z) (fun z => toPointMaps j z) i
  let w := boxK (PeriodicK.single X) (PeriodicK.single Y) a b
  obtain ⟨g,hg,pg⟩ := Descent.liftPair D.closed ((collapse _ S.closed).comp F)
    (space S).point (fun s => collapse_on S.closed ⟨_,hf s.property⟩)
  let q : BasedMap (space D) (space S) := ⟨g,pg⟩
  let p := Products.reducedPull (A := space D) (B := space S) g pg
  have hp : RelativeSequence.Induced q p := ⟨pb g,pb_of g,fun _ => rfl⟩
  have eq : p w = boxK P Q x y := by
    rw [← ea,← eb,boxK_nat]
    exact Subtype.ext (res_val D S F hf g (fun v => (hg v).symm) pg.symm w).symm
  refine ⟨w,q,?_,fun s t => hg (s,t),⟨p,hp,eq⟩,inferInstance,inferInstance,cgPair,
    inferInstance,inferInstance,cgPair,?_⟩
  · exact (forget_mul _ _ a b).trans (by rw [ha,hb]; rfl)
  rw [← eq]
  exact hi _ _ _ _ _ _ _ _ q p hp w

lemma axesExtend : ExtensionProperty (axesPair X Y).sub := by
  intro U _ _ _ f
  let A := (axesPair X Y).sub
  let r : C(X × Y,A) := ⟨fun p => ⟨(X.point,p.2),Or.inl rfl⟩,by fun_prop⟩
  let s : C(X × Y,A) := ⟨fun p => ⟨(p.1,Y.point),Or.inr rfl⟩,by fun_prop⟩
  let g := f.comp r
  refine ⟨extendFace f g s,?_⟩
  intro p
  change f (s p.val) * (g (s p.val).val)⁻¹ * g p.val = f p
  have h (a : A) (e : a.val.1 = X.point) : g a.val = f a :=
    congrArg f (Subtype.ext (Prod.ext e.symm rfl))
  rcases p.property with i|i
  · rw [h (s p.val) i,h p i,mul_inv_cancel,one_mul]
  · have e : s p.val = p := Subtype.ext (Prod.ext rfl (Eq.symm i))
    rw [e,mul_assoc,inv_mul_cancel,mul_one]

open P202.Cellular JointTopology.Homotopy
lemma axesFinite (hx : FiniteBased X) (hy : FiniteBased Y) :
    FiniteBased (space (axesPair X Y)) := by
  obtain ⟨sx,nx,i,hi⟩ := PeriodicK.vertex hx
  obtain ⟨sy,ny,j,hj⟩ := PeriodicK.vertex hy
  let := KuRelativeTensor.productCW X Y
  obtain ⟨A,hA⟩ := KuRelativeTensor.wedge hi hj
  have eq : (axesPair X Y).sub = A.carrier := hA.symm
  unfold space
  generalize_proofs h
  revert h
  rw [eq]
  exact PeriodicK.pairs (X × Y) A

lemma displayDescent (hx : FiniteBased X) (hy : FiniteBased Y)
    (w : R (axesPair X Y)) (l : BasedMap (space (axesPair X Y)) (zeroModel K.Y))
    (h : K.B (X × Y) (forgetR _ w)
      (((onZero B.h).comp l).hom.comp (collapse _ (axesPair X Y).closed))) :
    Displays B w l := by
  let S := axesPair X Y
  have hs := PeriodicK.vertex (axesFinite hx hy)
  have fs := ConnectiveK.vertex_finite hs
  have fp := KuTensor.finite_prod (ConnectiveK.vertex_finite (PeriodicK.vertex hx))
    (ConnectiveK.vertex_finite (PeriodicK.vertex hy))
  obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := K.comparison
  obtain ⟨_,all,_,_,_,_,nat,based⟩ := (H (space S) fs).2.2
  obtain ⟨a,ha⟩ := all ((onZero B.h).comp l).hom
  let b : R S := ⟨a,(based _ hs).2.1 _ _ ha ((onZero B.h).comp l).point_eq⟩
  have hp := nat _ fp (collapse _ S.closed) _ (pb_of _) _ _ ha
  have eq : b = w := by
    apply forget_inj _ axesExtend
    exact ((H _ fp).2.2.2.2.1 _ _ _ _ hp h).mpr (.refl _)
  exact eq ▸ (show Displays B b l from ha)

lemma externalOfTensor (hi : naturalImage I) {t : Binary.{0}}
    (ht : TensorRing t) (htensor : Tensor B t) : externalImage B I := by
  obtain ⟨p,hp,_,mult⟩ := htensor
  obtain ⟨m,r,law⟩ := ProductOperator.product.{0}
  have em := mulUnique law
  subst m
  refine ⟨_,r,law,p,hp,?_⟩
  intro P Q a b x y hx hy X Y _ _ _ _ fx fy f j u v hu hv g k hg hk
  have ex := (descIdx a x).mp hx
  have ey := (descIdx b y).mp hy
  obtain ⟨w,q,hw,hq,eq⟩ := transportBox hi f j x y u v hu hv
  obtain ⟨l,hl,pt,H,J,eH,eJ,h⟩ := mult X Y fx fy _ _ (pb_of _) (pb_of _) u v g k hg hk
  let S := axesPair X Y
  obtain ⟨d,hd,pd⟩ := Descent.liftPair S.closed l (zeroModel K.Y).point
    (fun s => pt s.val s.property)
  let D : BasedMap (space S) (zeroModel K.Y) := ⟨d,pd⟩
  have hd' : d.comp (collapse _ S.closed) = l := ContinuousMap.ext hd
  refine ⟨boxK P Q x y,w,q,D,axesFinite fx fy,(descIdx _ _).mpr ?_,hq,eq,
    displayDescent fx fy w D ?_,H,J,eH,?_,h⟩
  · rw [← ex,← ey,boxK_idx]
  · rw [hw,crossTensor ht]
    rw [← hd'] at hl
    exact hl
  · intro z i o
    change J (z,i,o) = U.Z.obj.structureMap 1
      (suspMk _ i (asPath (onZero U.j (d (collapse _ S.closed z))) o))
    rw [hd]
    exact eJ z i o

theorem externalResult : externalType := by
  obtain ⟨K,U,cl,B,I,t,hc,hs,hl,hf,hi,hg,ht,hp,hd⟩ := finiteTensorResult
  exact ⟨K,U,cl,B,I,t,hc,hs,hl,hf,hi,hg,ht,hp,hd,externalOfTensor hi ht hp⟩
end IndexGeometry.TOP05.KoszulClass
noncomputable section
namespace IndexGeometry.TOP05.KoszulClass.Line
open FamilyLoops FamilyLoops.DualLine BottSpec OnePoint
open JointGeometry.Spectra.Specs ProductSpec Products GluingSpec Gluing
open RelativeKSpec BundleGroup
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Classical

def rim : Set Ball := {x | ‖x.val‖ = 1}
lemma rimClosed : IsClosed rim := isClosed_eq continuous_subtype_val.norm continuous_const
def pair : ProductSpec.Pair := ⟨Ball,rim,rimClosed⟩
def expand (x : Ball) : S2 :=
  if ‖x.val‖ = 1 then ∞ else ↑(x.val / (1 - (‖x.val‖ : ℂ)))

lemma ball_le (x : Ball) : ‖x.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using x.property

lemma expandCont : Continuous expand := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : ‖x.val‖ = 1
  · have hx : x.val ≠ 0 := by intro e; simp [e] at h
    have hc : ContinuousAt (fun y : Ball => ((1 : ℂ) - ‖y.val‖) / y.val) x :=
      (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val.norm)).continuousAt.div
        continuous_subtype_val.continuousAt hx
    apply (reciprocalContinuous.continuousAt.comp hc).congr
    filter_upwards [continuous_subtype_val.continuousAt.eventually_ne hx] with y hy
    change reciprocal _ = expand y
    unfold reciprocal expand
    have eq : ((1:ℂ) - ‖y.val‖) / y.val = 0 ↔ ‖y.val‖ = 1 := by
      rw [div_eq_zero_iff,sub_eq_zero,← Complex.ofReal_one,Complex.ofReal_inj]; simp [hy,eq_comm]
    simp only [eq,inv_div]
  · have hn : (1 : ℂ) - ‖x.val‖ ≠ 0 := by rw [Ne,sub_eq_zero,← Complex.ofReal_one,Complex.ofReal_inj]; exact Ne.symm h
    have hc : ContinuousAt (fun y : Ball => y.val / ((1 : ℂ) - ‖y.val‖)) x :=
      continuous_subtype_val.continuousAt.div
        (continuous_const.sub (Complex.continuous_ofReal.comp continuous_subtype_val.norm)).continuousAt hn
    apply (OnePoint.continuous_coe.continuousAt.comp hc).congr
    filter_upwards [continuous_subtype_val.norm.continuousAt.eventually_ne h] with y hy
    exact (ite_eq_right hy).symm

def chart : C(Ball,S2) := ⟨expand,expandCont⟩

lemma chart_rim (x : rim) : chart x.val = ∞ := ite_eq_left x.property

lemma chart_norm (x : Ball) (h : ‖x.val‖ ≠ 1) :
    ‖affine (chart x)‖ = ‖x.val‖ / (1 - ‖x.val‖) := by
  change ‖affine (expand x)‖ = _
  rw [expand,ite_eq_right h]
  change ‖x.val / (1 - (‖x.val‖ : ℂ))‖ = _
  rw [norm_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (ball_le x))]

def phase (x : Ball) : ℂ := star (x.val / (‖x.val‖ : ℂ))

lemma nonzero (x : Ball) (h : chart x ∈ disk true) : x.val ≠ 0 := by
  intro e
  have he : chart x = ((0 : ℂ) : S2) := by change expand _ = _; simp [expand,e]
  rw [he] at h
  rcases h with h|h
  · exact coe_ne_infty _ h
  · change (1:ℝ) ≤ ‖(0 : ℂ)‖ at h
    norm_num at h

lemma phase_ne (x : Ball) (h : chart x ∈ disk true) : phase x ≠ 0 := by
  have := nonzero x h
  simp [phase,this]

lemma seamPhase (x : Ball) (w : Circle) (e : (↑(z w) : S2) = chart x) :
    phase x = star (z w) := by
  have hn : ‖x.val‖ ≠ 1 := by
    intro h
    exact coe_ne_infty _ (e.trans (chart_rim ⟨x,h⟩))
  have he := chart_norm x hn
  rw [← e] at he
  change ‖(w : ℂ)‖ = _ at he
  rw [Circle.norm_coe,eq_div_iff (sub_ne_zero.mpr (Ne.symm hn)),one_mul] at he
  change _ = expand _ at e
  rw [expand,ite_eq_right hn] at e
  rw [phase,OnePoint.coe_injective e,← Complex.ofReal_one,← Complex.ofReal_sub,he]


def localFrame (x : Ball) (i : Bool) (h : chart x ∈ disk i) :
    Vec 1 ≃ₗ[ℂ] H.dual.Fiber (chart x) :=
  match i with
  | false => frameAt false ⟨_,h⟩
  | true => (LinearEquiv.smulOfNeZero ℂ _ (phase x) (phase_ne x h)).trans (frameAt true ⟨_,h⟩)

lemma matchFrames (x : Ball) (a : chart x ∈ disk false) (b : chart x ∈ disk true) :
    localFrame x false a = localFrame x true b := by
  obtain ⟨w,hw⟩ := onSeam _ a b
  have ht (p : S2) (u : p ∈ disk false) (v : p ∈ disk true) (e : (↑(z w) : S2) = p)
      (r : Vec 1) : frameAt false ⟨p,u⟩ r = frameAt true ⟨p,v⟩ (star (z w) • r) := by
    subst p
    change frameAt false (BottSpec.boundary false w) r = frameAt true (BottSpec.boundary true w) _
    rw [frameRelation,smul_smul]
    have hx : z w * star (z w) = 1 := by
      change (w : ℂ) * (starRingEnd ℂ) (w : ℂ) = 1
      rw [← Circle.coe_inv_eq_conj,Circle.coe_inv,mul_inv_cancel₀ w.coe_ne_zero]
    rw [hx,one_smul]
  apply LinearEquiv.ext
  intro v
  change frameAt false ⟨_,a⟩ v = frameAt true ⟨_,b⟩ (phase x • v)
  rw [seamPhase x w hw]
  exact ht _ a b hw v

def globalFrame (x : Ball) : Vec 1 ≃ₗ[ℂ] H.dual.Fiber (chart x) :=
  if a : chart x ∈ disk false then localFrame x false a
  else localFrame x true ((diskCover _).resolve_left a)

lemma global_eq (x : Ball) (i : Bool) (h : chart x ∈ disk i) :
    globalFrame x = localFrame x i h := by
  unfold globalFrame
  cases i <;> split
  · rfl
  · contradiction
  · exact matchFrames _ _ _
  · rfl


lemma frameCont {T : Type} [TopologicalSpace T] (b : C(T,Ball)) (v : T → Vec 1) :
    Continuous v ↔ Good H.dual (chart.comp b) (fun t => globalFrame (b t) (v t)) := by
  change Continuous v ↔ Continuous (fun t => H.dual.point (chart (b t)) (globalFrame (b t) (v t)))
  rw [byDisks (chart.comp b) (chart.comp b).continuous v,
      byDisks (chart.comp b) (chart.comp b).continuous (fun t =>
        H.dual.point (chart (b t)) (globalFrame (b t) (v t)))]
  apply forall_congr'
  intro i
  let A := {t // chart (b t) ∈ disk i}
  let p : A → disk i := fun a => ⟨_,a.property⟩
  have hp : Continuous p := ((chart.comp b).continuous.comp continuous_subtype_val).subtype_mk _
  have e : (fun a : A => H.dual.point (chart (b a.val)) (globalFrame (b a.val) (v a.val))) =
      fun a : A => H.dual.point (chart (b a.val)) (localFrame (b a.val) i a.property (v a.val)) := by
    funext a
    rw [global_eq _ i a.property]
  erw [e]
  cases i
  · exact frameGood false p hp _
  · have hn (a : A) := phase_ne (b a.val) a.property
    have hc : Continuous (fun a : A => phase (b a.val)) := by
      have c := continuous_subtype_val.comp (b.continuous.comp (continuous_subtype_val (p := fun t => chart (b t) ∈ disk true)))
      exact (c.div₀ (Complex.continuous_ofReal.comp c.norm)
        (fun a => by simpa using nonzero (b a.val) a.property)).star
    refine Iff.trans ?_ (frameGood true p hp (fun a => phase (b a.val) • v a.val))
    exact ⟨fun h => hc.smul h,fun h => ((hc.inv₀ hn).smul h).congr
      fun a => inv_smul_smul₀ (hn a) _⟩

abbrev trivialLine := PlaneBundle.trivial ℂ Ball 1

def trivialize : Identification (single trivialLine) (single H.dual) (ContinuousMap.id Ball) chart where
  e := globalFrame
  cont := by
    intro T _ b v hv
    exact (frameCont b v).mp ((trivialGood 1 b b.continuous v).mp hv)
  back := by
    intro T _ b v hv
    apply (trivialGood 1 b b.continuous _).mpr
    apply (frameCont b _).mpr
    apply (show Good H.dual (chart.comp b) v from hv).congr
    intro t
    exact congrArg (H.dual.point _) ((globalFrame (b t)).apply_symm_apply (v t)).symm


def seam : Identification (single trivialLine) (single trivialLine) (inc rim) (inc rim) where
  e x := LinearEquiv.smulOfNeZero ℂ (Vec 1) (star x.val.val)
    (by have h : ‖x.val.val‖ = 1 := x.property
        simp [show x.val.val ≠ 0 by intro e; rw [e,norm_zero] at h; exact zero_ne_one h])
  cont := by
    intro T _ b v hv
    exact (trivialGood 1 _ ((inc rim).comp b).continuous _).mpr
      ((continuous_subtype_val.comp (continuous_subtype_val.comp b.continuous)).star.smul
        ((trivialGood 1 _ ((inc rim).comp b).continuous v).mp hv))
  back := by
    intro T _ b v hv
    have hn (t : T) : star (b t).val.val ≠ 0 := by
      have h : ‖(b t).val.val‖ = 1 := (b t).property
      simp [show (b t).val.val ≠ 0 by intro e; rw [e,norm_zero] at h; exact zero_ne_one h]
    exact (trivialGood 1 _ ((inc rim).comp b).continuous _).mpr
      (((continuous_subtype_val.comp (continuous_subtype_val.comp b.continuous)).star.inv₀ hn).smul
        ((trivialGood 1 _ ((inc rim).comp b).continuous v).mp hv))

def symbolTriple : Triple rim := ofBundles trivialLine trivialLine seam
def outside : disk true := ⟨∞,Or.inl rfl⟩

lemma frame_rim (x : rim) (v : Vec 1) :
    H.dual.point (chart x.val) (globalFrame x.val v) =
    H.dual.point ∞ (frameAt true outside (star x.val.val • v)) := by
  have h : chart x.val ∈ disk true := Or.inl (chart_rim x)
  rw [global_eq _ true h]
  change H.dual.point (chart x.val) (frameAt true ⟨_,h⟩ (phase x.val • v)) = _
  rw [show phase x.val = star x.val.val by unfold phase; rw [show ‖x.val.val‖ = 1 from x.property]; simp]
  exact congrArg (fun p : disk true => H.dual.point p.val
    (frameAt true p (star x.val.val • v))) (show (⟨_,h⟩ : disk true) = outside from Subtype.ext (chart_rim x))

def quotientChart : C(space pair,S2) := (Descent.liftPair rimClosed chart ∞ chart_rim).choose
lemma chart_eq (x : Ball) : quotientChart (collapse rim rimClosed x) = chart x :=
  (Descent.liftPair rimClosed chart ∞ chart_rim).choose_spec.1 x
lemma chart_pt : quotientChart (space pair).point = ∞ :=
  (Descent.liftPair rimClosed chart ∞ chart_rim).choose_spec.2

lemma symbolDescends : Descends rimClosed symbolTriple (H.dual.pullback quotientChart) 1 := by
  let i := Classification.chain (dropZeroTrivial Ball 1) trivialize
  let j := Classification.rebase i quotientChart (collapse rim rimClosed) (fun x => (chart_eq x).symm)
  let s := (frameAt true outside).trans (move H.dual chart_pt.symm)
  refine ⟨.trivial ℂ Ball 0,j,dropZeroTrivial Ball 1,s,?_⟩
  intro x v
  apply Classification.pullPoint quotientChart (collapse_on rimClosed x)
  exact (move_point H.dual (chart_eq x.val).symm (globalFrame x.val v.1)).trans
    ((frame_rim x v.1).trans (move_point H.dual chart_pt.symm _).symm)

lemma symbolClass : (ProductOperator.idx pair (RelativeKSpec.mk symbolTriple)).val =
    pb quotientChart beta := by
  have e := Classification.value (ProductOperator.idx_graph pair symbolTriple) symbolDescends
  rw [e,beta,map_sub,pb_of,pb_of,isoK (pullTrivial _ _)]

def compress (z : ℂ) : Ball :=
  ⟨z / (1 + (‖z‖ : ℂ)),by
    rw [Metric.mem_closedBall,dist_zero_right,norm_div,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith⟩

lemma compress_norm (z : ℂ) : ‖(compress z).val‖ = ‖z‖ / (1 + ‖z‖) := by
  change ‖z / (1 + (‖z‖ : ℂ))‖ = _
  rw [norm_div,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity)]

lemma chart_compress (z : ℂ) : chart (compress z) = (z : S2) := by
  have hp : (1 : ℂ) + ‖z‖ ≠ 0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.ofReal_ne_zero]; positivity
  have hn : ‖(compress z).val‖ < 1 := by
    rw [compress_norm,div_lt_iff₀ (by positivity)]; linarith
  change expand _ = _
  rw [expand,ite_eq_right hn.ne,compress_norm,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one]
  congr 1
  change z / (1 + (‖z‖ : ℂ)) / _ = z
  rw [← div_mul_eq_div_div_swap]; field_simp; ring

lemma compress_chart (x : Ball) (h : ‖x.val‖ ≠ 1) :
    compress (affine (chart x)) = x := by
  apply Subtype.ext
  change affine (chart x) / (1 + (‖affine (chart x)‖ : ℂ)) = x.val
  rw [chart_norm x h,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
  change affine (expand x) / _ = _
  rw [expand,ite_eq_right h]
  have hp : (1 : ℂ) - ‖x.val‖ ≠ 0 := by
    rw [Ne,sub_eq_zero,← Complex.ofReal_one,Complex.ofReal_inj]; exact Ne.symm h
  change x.val / (1 - (‖x.val‖ : ℂ)) / _ = _
  rw [← div_mul_eq_div_div_swap]; field_simp; ring

def inverse (p : S2) : space pair := p.elim (space pair).point
  (fun z => collapse _ rimClosed (compress z))

def oriented : space pair ≃ₜ S2 :=
  Continuous.homeoOfEquivCompactToT2 (f := (⟨quotientChart,inverse,by
    intro y
    rcases Classification.cover rimClosed y with h|⟨x,rfl⟩
    · rw [h]; erw [chart_pt]; rfl
    rw [chart_eq]
    by_cases h : ‖x.val‖ = 1
    · rw [chart_rim ⟨x,h⟩]
      exact (collapse_on rimClosed ⟨x,h⟩).symm
    have he : inverse (chart x) = collapse _ rimClosed (compress (affine (chart x))) := by
      change inverse (expand x) = collapse _ rimClosed (compress (affine (expand x)))
      rw [expand,ite_eq_right h]; rfl
    rw [he,compress_chart x h]
    ,by
    intro y
    cases y using OnePoint.rec with
    | infty => exact chart_pt
    | coe z => exact (chart_eq (compress z)).trans (chart_compress z)⟩ : space pair ≃ S2))
    quotientChart.continuous

lemma oriented_beta : pb (⟨oriented.symm,oriented.symm.continuous⟩ : C(S2,space pair))
    (ProductOperator.idx pair (RelativeKSpec.mk symbolTriple)).val = beta := by
  rw [symbolClass,pb_comp]
  have e : quotientChart.comp (⟨oriented.symm,oriented.symm.continuous⟩ : C(S2,space pair)) =
      ContinuousMap.id S2 := ContinuousMap.ext oriented.apply_symm_apply
  rw [e,pb_id]

open Koszul KoszulSpec Thom
open scoped InnerProductSpace
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {E : PlaneBundle ℂ X} {g : E.Metric} {x : X}
  (A : Model E g) (s : ℂ ≃ₗ[ℂ] E.Fiber x)
  (hs : ∀ v w, E.inner g x (s v) (s w) = v * star w)

def coords := ((A.L.form x).trans (formsIso s)).trans lineEquiv.symm

omit [CompactSpace X] [T2Space X] in
lemma coords_sign (a : A.L.plus.Fiber x) (b : A.L.minus.Fiber x) :
    coords A s (a,-b) = ((coords A s (a,b)).1,-(coords A s (a,b)).2) := by
  apply lineEquiv.injective
  rw [← lineSign]
  unfold coords
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  funext n
  apply AlternatingMap.ext
  intro w
  change A.L.form x (a,-b) n (fun i => s (w i)) = _
  rw [A.L.parity]
  rfl

end IndexGeometry.TOP05.KoszulClass.Line
noncomputable section
namespace IndexGeometry.TOP05.KoszulClass.Line
open JointGeometry.Spectra.Specs ProductSpec Products GluingSpec Gluing
open RelativeKSpec BundleGroup Koszul KoszulSpec Thom FamilyLoops
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (c : (V × W) ≃ₗ[ℂ] (ℂ × ℂ))
  (hc : ∀ a b, c (a,-b) = ((c (a,b)).1,-(c (a,b)).2))
include hc

lemma evenZero (a : V) : (c (a,0)).2 = 0 := by
  have h := congrArg Prod.snd (hc a 0)
  simp only [neg_zero] at h
  exact (mul_eq_zero.mp (show (2 : ℂ) * (c (a,0)).2 = 0 from by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left two_ne_zero

lemma oddZero (b : W) : (c (0,b)).1 = 0 := by
  have h := congrArg Prod.fst (hc 0 b)
  rw [show ((0:V),-b) = -(0,b) by simp,map_neg] at h
  exact (mul_eq_zero.mp (show (2 : ℂ) * (c (0,b)).1 = 0 from by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h.symm)).resolve_left two_ne_zero

lemma splitCoords :
    ∃ (l : Vec 1 ≃ₗ[ℂ] V) (r : Vec 1 ≃ₗ[ℂ] W),
    ∀ v, c (l v,0) = (v 0,0) ∧ c (0,r v) = (0,v 0) := by
  let f := (LinearMap.fst ℂ ℂ ℂ).comp (c.toLinearMap.comp (LinearMap.inl ℂ V W))
  let g := (LinearMap.snd ℂ ℂ ℂ).comp (c.toLinearMap.comp (LinearMap.inr ℂ V W))
  have hf (a) : c (a,0) = (f a,0) := Prod.ext rfl (evenZero c hc a)
  have hg (b) : c (0,b) = (0,g b) := Prod.ext (oddZero c hc b) rfl
  have sur (z : ℂ) : ∃ a b, f a = z ∧ g b = z := by
    obtain ⟨⟨a,b⟩,e⟩ := c.surjective (z,z)
    rw [show (a,b) = (a,0) + (0,b) by simp, map_add,hf,hg] at e
    exact ⟨a,b,by simpa using e⟩
  let l := LinearEquiv.ofBijective f ⟨fun a b e => congrArg Prod.fst
    (c.injective (by rw [hf,hf,e] : c (a,0) = c (b,0))),fun z => by
      obtain ⟨a,b,h,_⟩ := sur z; exact ⟨a,h⟩⟩
  let r := LinearEquiv.ofBijective g ⟨fun a b e => congrArg Prod.snd
    (c.injective (by rw [hg,hg,e] : c (0,a) = c (0,b))),fun z => by
      obtain ⟨a,b,_,h⟩ := sur z; exact ⟨b,h⟩⟩
  let u := LinearEquiv.funUnique (Fin 1) ℂ ℂ
  refine ⟨u.trans l.symm,u.trans r.symm,fun v => ?_⟩
  rw [hf,hg]
  exact ⟨Prod.ext (l.apply_symm_apply _) rfl,Prod.ext rfl (r.apply_symm_apply _)⟩
end

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {E : PlaneBundle ℂ X} {g : E.Metric} {x : X}
  (A : Model E g) (s : ℂ ≃ₗ[ℂ] E.Fiber x)
  (hs : ∀ v w, E.inner g x (s v) (s w) = v * star w)
include hs
omit [CompactSpace X] [T2Space X] in
lemma length (z : ℂ) : normSq E g (E.point x (s z)) = ‖z‖ ^ 2 := by
  change RCLike.re (E.inner g x (s z) (s z)) = _
  rw [hs]
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

def diskIncl (s : ℂ ≃ₗ[ℂ] E.Fiber x) (hs : ∀ v w, E.inner g x (s v) (s w) = v * star w) : C(Ball,Disk E g) where
  toFun p := ⟨E.point x (s p.val),by rw [length s hs]; exact pow_le_one₀ (norm_nonneg _) (ball_le p)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (fixedGood E x (fun p : Ball => s p.val)).mpr (s.toContinuousLinearEquiv.continuous.comp continuous_subtype_val)

omit [CompactSpace X] [T2Space X] in
lemma diskMaps : Set.MapsTo (diskIncl s hs) rim (boundary E g) := by
  intro p h
  change normSq E g (E.point x (s p.val)) = 1
  rw [length s hs,show ‖p.val‖ = 1 from h,one_pow]

def link (s : ℂ ≃ₗ[ℂ] E.Fiber x) (hs : ∀ v w, E.inner g x (s v) (s w) = v * star w) (F : PlaneBundle ℂ X) (e : Vec 1 ≃ₗ[ℂ] F.Fiber x) :
    Identification (single trivialLine) (single (F.pullback (base E g)))
      (ContinuousMap.id Ball) (diskIncl s hs) where
  e _ := e
  cont := by
    intro T _ b v hv
    apply (pulled F _ ((diskIncl s hs).comp b) ((diskIncl s hs).comp b).continuous _).mpr
    exact (fixedGood F x _).mpr
      (e.toContinuousLinearEquiv.continuous.comp ((trivialGood 1 b b.continuous v).mp hv))
  back := by
    intro T _ b v hv
    apply (trivialGood 1 b b.continuous _).mpr
    exact e.symm.toContinuousLinearEquiv.continuous.comp ((fixedGood F x _).mp
      ((pulled F _ ((diskIncl s hs).comp b) ((diskIncl s hs).comp b).continuous v).mp hv))

lemma restrictLine : IsRestriction symbolTriple A.rep (diskIncl s hs) (diskMaps s hs) := by
  obtain ⟨l,r,h⟩ := splitCoords (coords A s) (coords_sign A s)
  refine ⟨link s hs A.L.plus l,link s hs A.L.minus r,?_⟩
  intro p v
  change Vec 1 at v
  suffices e : coords A s (0,r (star p.val.val • v)) =
      coords A s (0,A.D.up.linear (diskIncl s hs p.val) (l v)) from
    congrArg Prod.snd ((coords A s).injective e)
  rw [(h _).2]
  apply lineEquiv.injective
  have hv := congrArg lineEquiv (h v).1
  unfold coords at hv ⊢
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] at hv ⊢
  erw [up_formula A (diskIncl s hs p.val) (l v)]
  have ht (w : ℂ) : innerₛₗ ℂ p.val.val w = flat E g x (s p.val.val) (s w) := by
    change _ = E.inner g x (s w) (s p.val.val)
    rw [hs]
    simp [RCLike.inner_apply]
  have he := lineSymbol p.val.val (v 0,0)
  rw [← hv] at he
  unfold symbol at he
  rw [contractIso,wedgeIso _ _ _ ht,← map_add] at he
  simp only [KoszulClassSpec.lineOp,mul_zero] at he
  exact he.symm

open KoszulClassSpec BundleKSpec OnePoint
open BottSpec (S2 beta)
lemma lineRestriction (h : IsClosed (boundary E g)) (a : reduced ℂ (pairSpace _ h))
    (ha : ∀ A : Model E g, glued A h a) :
    ∃ q : BasedMap (based S2 ∞) (pairSpace _ h),
      (∀ z : ℂ, q (z : S2) = collapse _ h (diskIncl s hs (compress z))) ∧
      ∃ r : BundleKSpec.Group ℂ (pairSpace _ h) →+ K0 S2, (∀ F, r (ofBundle F) = ofBundle (F.pullback q.hom)) ∧ r a.val = beta := by
  let := disk_compact E g
  let := disk_haus E g
  let D : ProductSpec.Pair := ⟨_,_,h⟩
  obtain ⟨A⟩ := model_exists g
  obtain ⟨p,hp,pp⟩ := Descent.liftPair rimClosed ((collapse _ h).comp (diskIncl s hs))
    (space D).point (fun z => collapse_on h ⟨_,diskMaps s hs z.property⟩)
  let u : C(S2,space pair) := ⟨oriented.symm,oriented.symm.continuous⟩
  have pu : u ∞ = (space pair).point := oriented.symm_apply_eq.mpr chart_pt.symm
  let q : BasedMap (based S2 ∞) (space D) := ⟨p.comp u,by
    change p (u ∞) = _
    rw [pu]; exact pp⟩
  have ea : ProductOperator.idx D (RelativeKSpec.mk A.rep) = a :=
    ((gluing _ h).choose_spec.choose_spec.2.2.2 A.rep a).mpr (ha A)
  let := compactPair rimClosed
  let := hausdorffPair rimClosed
  let := compactPair h
  let := hausdorffPair h
  have ep : pb p a.val = (ProductOperator.idx pair (RelativeKSpec.mk symbolTriple)).val := by
    have e := res_val pair D (diskIncl s hs) (diskMaps s hs) p (fun v => (hp v).symm) pp.symm a
    rw [← ea,res_idx,(ProductOperator.pullback_iff _ _ _ _ _ _).mpr
      ⟨symbolTriple,restrictLine A s hs,rfl⟩] at e
    rw [← ea]
    exact e.symm
  refine ⟨q,fun z => hp (compress z),pb (p.comp u),pb_of _,?_⟩
  rw [← pb_comp,ep]
  exact oriented_beta
end IndexGeometry.TOP05.KoszulClass.Line
noncomputable section
namespace IndexGeometry.TOP05.KoszulClass
open KoszulClassSpec KoszulSpec Koszul Thom Gluing GluingSpec BundleKSpec
open JointGeometry.Spectra.Specs CentralSpec.Periodic
open Module ProductOperator
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

lemma fiberRank {X : Type} [TopologicalSpace X] (E : PlaneBundle ℂ X) (x : X) :
    finrank ℂ (E.Fiber x) = E.rank x := by
  rw [← (frame E x).toLinearEquiv.finrank_eq]
  simp

variable {E : PlaneBundle ℂ Unit} {g : E.Metric} (A : Model E g)

lemma ranksZero (h : E.rank () = 0) :
    A.L.plus.rank () = 1 ∧ A.L.minus.rank () = 0 := by
  have hd := (fiberRank E ()).trans h
  have hz : Subsingleton (A.L.minus.Fiber ()) := by
    suffices ∀ b : A.L.minus.Fiber (), b = 0 from ⟨fun a b => (this a).trans (this b).symm⟩
    intro b
    have e := neg_sign A.L () b
    have i : sign (neg A.L () b) = neg A.L () b := by
      funext n
      cases n with
      | zero => simp [sign]
      | succ n =>
        have hn := high (n+1) (neg A.L () b (n+1)) (by omega)
        simp [sign,hn]
    rw [i] at e
    have j : neg A.L () b = 0 := (smul_eq_zero.mp
      (show (2 : ℂ) • neg A.L () b = 0 by
        rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e)).resolve_left two_ne_zero
    exact congrArg Prod.snd ((A.L.form ()).injective (j.trans (map_zero _).symm))
  have hm := (fiberRank A.L.minus ()).symm.trans (finrank_zero_iff.mpr hz)
  have he := parity_dim A.L ()
  rw [fiberRank,fiberRank,hd,pow_zero,hm,add_zero] at he
  exact ⟨he,hm⟩

lemma unitClass (h : E.rank () = 0) :
    unitFactor E g (RelativeKSpec.mk A.rep) := by
  let := disk_compact E g
  let := disk_haus E g
  let l := boundary_closed E g
  let := compactPair l
  let := hausdorffPair l
  obtain ⟨a,ha,_⟩ := classResult.2 E g l
  have hn : normSq E g (E.point () 0) = 0 := (norm_zero g _).mpr rfl
  let p : Disk E g := ⟨E.point () 0,hn.le.trans zero_le_one⟩
  obtain ⟨G,n,d,e⟩ := ha A
  refine ⟨h,inferInstance,inferInstance,l,a,p,rfl,⟨A.rep,G,n,rfl,d,e⟩,?_⟩
  have t := Gluing.forget d _ (Products.pb_of _) (atomRep (P A.L)) (atomRep (N A.L))
  have r := congrArg (rankAt ℂ p) t
  rw [map_sub,Products.pb_of,Products.pb_of,map_sub,map_sub,rankBundle,
      rankBundle,rankBundle,rankBundle] at r
  change (G.rank (collapse _ l p) : ℤ) - n =
    (A.L.plus.rank () : ℤ) - A.L.minus.rank () at r
  obtain ⟨hp,hm⟩ := ranksZero A h
  rw [hp,hm] at r
  change rankAt ℂ (collapse _ l p) a.val • Products.line Unit = _
  rw [e,StableGrass.diff,map_sub,rankBundle,rankBundle]
  change ((G.rank (collapse _ l p) : ℤ) - n) • _ = _
  rw [r]
  simp

lemma isometry {X : Type} [TopologicalSpace X] (D : PlaneBundle ℂ X) (k : D.Metric)
    (x : X) (g : E.Metric) (h : E.rank () = D.rank x) :
    ∃ s : E.Fiber () ≃ₗ[ℂ] D.Fiber x, ∀ v w, D.inner k x (s v) (s w) = E.inner g () v w := by
  let c := metricCore E g ()
  let d := metricCore D k x
  let := c.toNormedAddCommGroup
  let := d.toNormedAddCommGroup
  let : InnerProductSpace ℂ (E.Fiber ()) := .ofCore c.toCore
  let : InnerProductSpace ℂ (D.Fiber x) := .ofCore d.toCore
  let s := (stdOrthonormalBasis ℂ (E.Fiber ())).equiv (stdOrthonormalBasis ℂ (D.Fiber x))
    (finCongr (by rw [fiberRank,fiberRank,h]))
  exact ⟨s.toLinearEquiv,fun v w => s.inner_map_map w v⟩

lemma unitaryLine (g : E.Metric) (h : E.rank () = 1) :
    ∃ s : ℂ ≃ₗ[ℂ] E.Fiber (), ∀ v w, E.inner g () (s v) (s w) = v * star w := by
  let c := metricCore E g ()
  let := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ (E.Fiber ()) := .ofCore c.toCore
  let s := (stdOrthonormalBasis ℂ ℂ).equiv (stdOrthonormalBasis ℂ (E.Fiber ()))
    (finCongr (by rw [finrank_self,fiberRank,h]))
  exact ⟨s.toLinearEquiv,fun v w => (s.inner_map_map w v).trans (by simp [RCLike.inner_apply])⟩

variable {K : Connective} {U : Inversion K} {I : ImageMap U}

lemma imageOfPull (hi : naturalImage I) {X Y : BasedSpace.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (f : BasedMap X Y) (a : reduced ℂ X) (b : reduced ℂ Y)
    (h : Products.pb f.hom b.val = a.val) : PullImage I f a b := by
  let p := Products.reducedPull f.hom f.point_eq
  have hp : RelativeSequence.Induced f p := ⟨_,Products.pb_of _,fun _ => rfl⟩
  have eq : p b = a := Subtype.ext h
  exact ⟨⟨p,hp,eq⟩,inferInstance,inferInstance,cgPair,inferInstance,inferInstance,cgPair,
    by rw [← eq]; exact hi _ _ _ _ _ _ _ _ f p hp b⟩

open BottSpec (S2 beta)
open scoped OnePoint

lemma lineClass (hi : naturalImage I) (h : E.rank () = 1) :
    lineFactor I E g (RelativeKSpec.mk A.rep) := by
  let := disk_compact E g
  let := disk_haus E g
  let l := boundary_closed E g
  let := compactPair l
  let := hausdorffPair l
  let : CompactSpace (based S2 ∞) := inferInstanceAs (CompactSpace S2)
  let : T2Space (based S2 ∞) := inferInstanceAs (T2Space S2)
  obtain ⟨a,ha,_⟩ := classResult.2 E g l
  obtain ⟨s,hs⟩ := unitaryLine g h
  obtain ⟨q,hq,r,hr,er⟩ := Line.lineRestriction s hs l a ha
  obtain ⟨G,n,d,e⟩ := ha A
  let u : reduced ℂ (based S2 ∞) :=
    ⟨beta,BottProduct.zeroConstant _ _ BottProduct.betaZero⟩
  refine ⟨h,s,inferInstance,inferInstance,l,a,q,u,hs,⟨A.rep,G,n,rfl,d,e⟩,rfl,
    imageOfPull hi q u a ?_,fun z => ⟨_,rfl,hq z⟩⟩
  rw [(BundleGroup.pull q.hom).unique (Products.pb_of _) hr]
  exact er

lemma pointPower (hi : naturalImage I) {m r} (laws : ProductSpec.Laws.{0} m r) (n : ℕ) :
    ∃ (V : PlaneBundle ℂ Unit) (k : V.Metric) (C : Model V k), V.rank () = n ∧
      BetaPower I m r n V k (RelativeKSpec.mk C.rep) := by
  induction n with
  | zero =>
    let V := PlaneBundle.trivial ℂ Unit 0
    let k : V.Metric := fun j => (Complement.metric (V.part j)).some
    obtain ⟨C⟩ := model_exists k
    exact ⟨V,k,C,rfl,.zero (unitClass C rfl)⟩
  | succ n ih =>
    obtain ⟨V,k,C,hn,hp⟩ := ih
    let F := PlaneBundle.trivial ℂ Unit 1
    let h : F.Metric := fun j => (Complement.metric (F.part j)).some
    obtain ⟨B⟩ := model_exists h
    obtain ⟨D⟩ := model_exists (sumMetric k h)
    have orth := sum_metric k F h
    refine ⟨V.sum F,_,D,?_,.step hp (lineClass B hi rfl) orth
      (productResult m r laws V F k h _ orth C B D)⟩
    rw [← fiberRank,← (KoszulSpec.join V F ()).finrank_eq,finrank_prod,fiberRank,fiberRank,hn]
    rfl

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  (D : PlaneBundle ℂ Z) (x : Z) (s : E.Fiber () ≃ₗ[ℂ] D.Fiber x)

def pointMap : E.MapOver D (ContinuousMap.const Unit x) where
  linear _ := s.toLinearMap
  continuous := by
    have hv : Continuous (fun p : E.Total => (show E.Fiber () from E.vector p)) := by
      apply (fixedGood E () _).mp
      exact continuous_id.congr (fun p => (Transport.point_vector E p).symm)
    exact (fixedGood D x _).mpr (s.toContinuousLinearEquiv.continuous.comp hv)

lemma fibers (hi : naturalImage I) : fiberClass I := by
  intro m r laws X _ _ _ F k h a ha y
  obtain ⟨V,j,C,hn,hp⟩ := pointPower hi laws (F.rank y)
  obtain ⟨s,hs⟩ := isometry F k y j hn
  let f := pointMap F y s
  have bij : ∀ x, Function.Bijective (f.linear x) := fun _ => s.bijective
  have iso : ∀ x v w, F.inner k y (f.linear x v) (f.linear x w) = V.inner j x v w := fun _ => hs
  let := disk_compact V j
  let := disk_haus V j
  let := disk_compact F k
  let := disk_haus F k
  let l := boundary_closed V j
  let := compactPair l
  let := hausdorffPair l
  let := compactPair h
  let := hausdorffPair h
  obtain ⟨b,hb,_⟩ := classResult.2 V j l
  obtain ⟨G,n,d,e⟩ := hb C
  let p := liftDisk f iso
  obtain ⟨q,hq,pq⟩ := Descent.liftPair l ((collapse _ h).comp p) (pairSpace _ h).point
    (fun z => collapse_on h ⟨_,liftFace f iso z.property⟩)
  let Q : BasedMap (pairSpace _ l) (pairSpace _ h) := ⟨q,pq⟩
  refine ⟨V,j,s,inferInstance,inferInstance,l,_,b,Q,hs,fun z => ⟨p z,rfl,hq z⟩,
    hp,⟨C.rep,G,n,rfl,d,e⟩,imageOfPull hi Q b a ?_⟩
  obtain ⟨M⟩ := model_exists k
  obtain ⟨H,t,dh,eh⟩ := ha M
  have hd := Classification.restrictDesc (h := l)
    (restrictModel f bij iso M) q (fun z => (hq z).symm) pq.symm dh
  have hv := Classification.value (z := b) (hb _) hd
  change Products.pb q a.val = b.val
  rw [eh,StableGrass.diff,map_sub,Products.pb_of,Products.pb_of,hv]
  exact congrArg (ofBundle (H.pullback q) - ·) (BundleK.ofBundle_iso (pullTrivial q t))

theorem comparisonResult : comparisonType := by
  obtain ⟨K,U,cl,B,I,t,hc,hs,hl,hf,hi,hg,ht,hp,hd,he⟩ := externalResult
  exact ⟨K,U,cl,B,I,t,hc,hs,hl,hf,hi,hg,ht,hp,hd,he,fibers hi⟩

end IndexGeometry.TOP05.KoszulClass
