import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ForgetBundle
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.NoncommRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SymbolTriples
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BundlePairs
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Support

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.Thom IndexGeometry.TOP05.RelativeKSpec
open IndexGeometry.TOP05.Transport IndexGeometry.GEO12.Support.BundlePairs
open IndexGeometry.GEO12.SymbolSpec
open scoped unitInterval Topology
namespace IndexGeometry.GEO12.Support.SymbolTriples
set_option maxHeartbeats 900000

variable {M : Manifold} (D : Model M)

lemma nonneg (p : D.V.Total) : 0 ≤ normSq D.V D.g p := by
  by_cases h : nz D.V p
  · exact (norm_pos D.g p h).le
  exact le_of_eq (norm_zero D.g p h).symm

def zero : C(M,Ball D) where
  toFun x := ⟨D.V.point x 0, by
    rw [norm_zero D.g _ (by change ¬ (0 : D.V.Fiber x) ≠ 0; simp)]
    exact zero_le_one⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply local_rank D.V.rank
    intro n
    apply (level_cont D.V n id (fun _ => 0)).mpr
    have e (x : Level D.V.rank n) : atLevel D.V n x 0 = 0 := map_zero _
    simp only [id_eq, e]
    exact Bundle.Trivialization.continuous_zeroSection ℝ (F := (D.V.part n).F)
      (E := (D.V.part n).E)

lemma bound (z : Ball D × I) : normSq D.V D.g (scale D.V z.2 z.1.val) ≤ 1 := by
  rw [norm_scale]
  exact mul_le_one₀ (pow_le_one₀ z.2.property.1 z.2.property.2) (nonneg D _) z.1.property

def contraction : C(Ball D × I,Ball D) :=
  ⟨fun z => ⟨_,bound D z⟩, (scale_cont D.V (fun z : Ball D × I => z.2.val)
    (fun z => z.1.val) (continuous_subtype_val.comp continuous_snd)
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩

lemma start_eq (p : Ball D) : contraction D (p,0) = zero D (πd D p) := by
  obtain ⟨⟨n,⟨⟨x,h⟩,v⟩⟩,hv⟩ := p
  subst n
  apply Subtype.ext
  change D.V.point x ((0 : ℝ) • v) = D.V.point x 0
  rw [zero_smul]

lemma end_eq (p : Ball D) : contraction D (p,1) = p := by
  obtain ⟨⟨n,⟨⟨x,h⟩,v⟩⟩,hv⟩ := p
  subst n
  apply Subtype.ext
  change D.V.point x ((1 : ℝ) • v) = D.V.point x v
  rw [one_smul]

lemma alongCylinder {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (E : PlaneBundle ℂ X) (H : C(X × I,X)) (a b : C(X,X))
    (ha : (fun x => H (x,1)) = ⇑a) (hb : (fun x => H (x,0)) = ⇑b) :
    Nonempty (Identification (single E) (single E) a b) := by
  obtain ⟨a,ca⟩ := a
  obtain ⟨b,cb⟩ := b
  change _ = a at ha
  change _ = b at hb
  subst a b
  let V := E.pullback H
  let T := fun n => Classical.choice (moves V n)
  refine ⟨⟨fun x => travel V T x 1 0, ?_, ?_⟩⟩
  · intro Z _ x v hv
    apply (pull_cont E H (fun z => (x z,0)) (x.continuous.prodMk continuous_const) _).mp
    exact travel_cont V T x (fun _ => 1) (fun _ => 0) v x.continuous
      continuous_const continuous_const
      ((pull_cont E H (fun z => (x z,1)) (x.continuous.prodMk continuous_const) v).mpr hv)
  · intro Z _ x v hv
    apply (pull_cont E H (fun z => (x z,1)) (x.continuous.prodMk continuous_const) _).mp
    apply (travel_cont V T x (fun _ => 0) (fun _ => 1) v x.continuous
      continuous_const continuous_const
      ((pull_cont E H (fun z => (x z,0)) (x.continuous.prodMk continuous_const) v).mpr hv)).congr
    exact fun z => congrArg (V.point _) (travel_symm V T (x z) 1 0 (v z)).symm

lemma descend [CompactSpace (Ball D)] [T2Space D.V.Total] {G : Family (Ball D)}
    (h : Presented G) : ∃ E : B M,
      Nonempty (Identification G (single E) (ContinuousMap.id _) (πd D)) := by
  obtain ⟨W,⟨i⟩⟩ := Gluing.represent h
  obtain ⟨k⟩ := alongCylinder W (contraction D) (ContinuousMap.id _)
    ((zero D).comp (πd D)) (funext (end_eq D)) (funext (start_eq D))
  refine ⟨W.pullback (zero D),⟨⟨fun x => (i.e x).trans (k.e x), ?_, ?_⟩⟩⟩
  · intro T _ x v hv
    exact (pull_cont W (zero D) _ ((πd D).comp x).continuous _).mpr
      (k.cont x _ (i.cont x v hv))
  · intro T _ x v hv
    exact i.back x _ (k.back x v ((pull_cont W (zero D) _ ((πd D).comp x).continuous v).mp hv))

lemma reduce [CompactSpace (Ball D)] [T2Space D.V.Total] (a : Triple (A D)) :
    ∃ E F u, SymbolSpec.Represents D E F a u := by
  obtain ⟨E,⟨l⟩⟩ := descend D a.even
  obtain ⟨F,⟨r⟩⟩ := descend D a.odd
  let u : Seam D E F := {
    e := fun x => (l.e x.val).symm.trans ((a.seam.e x).trans (r.e x.val))
    cont := by
      intro T _ x v hv
      let p := (inc (A D)).comp x
      exact r.cont p _ (a.seam.cont x _ (l.back p v hv))
    back := by
      intro T _ x v hv
      let p := (inc (A D)).comp x
      exact l.cont p _ (a.seam.back x _ (r.back p v hv)) }
  refine ⟨E,F,u,l,r,fun x v => ?_⟩
  change _ = r.e x.val (a.seam.e x ((l.e x.val).symm (l.e x.val v)))
  exact congrArg (fun w => r.e x.val (a.seam.e x w)) ((l.e x.val).symm_apply_apply v).symm

abbrev rad (p : D.V.Total) := Real.sqrt (normSq D.V D.g p)

lemma rad_cont : Continuous (rad D) := (norm_cont D.g).sqrt

lemma rad_scale (p : D.V.Total) {s : ℝ} (hs : 0 ≤ s) :
    rad D (scale D.V s p) = s * rad D p := by
  unfold rad
  rw [norm_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs]

lemma cancelScale (p : D.V.Total) (r s : ℝ) (h : r * s = 1) :
    scale D.V r (scale D.V s p) = p := by
  obtain ⟨n,x,v⟩ := p
  change (⟨n,⟨x,r • s • v⟩⟩ : D.V.Total) = ⟨n,⟨x,v⟩⟩
  rw [smul_smul,h,one_smul]

lemma rad_le (p : D.V.Total) (h : normSq D.V D.g p ≤ 1) : rad D p ≤ 1 :=
  (Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one

lemma diskLevel [CompactSpace M] (n N : ℕ)
    (i : ∀ x, (D.V.part n).E x →ₗ[ℝ] (Fin N → ℝ))
    (r : ∀ x, (Fin N → ℝ) →ₗ[ℝ] (D.V.part n).E x)
    (ci : Continuous (fun p : (D.V.part n).Total => i p.1 p.2))
    (cr : Continuous (fun z : Level D.V.rank n × (Fin N → ℝ) =>
      (⟨z.1,r z.1 z.2⟩ : (D.V.part n).Total)))
    (left : ∀ x v, r x (i x v) = v) :
    IsCompact {p : D.V.Total | p.1 = n ∧ normSq D.V D.g p ≤ 1} := by
  let X := Level D.V.rank n
  letI : CompactSpace X := isCompact_iff_compactSpace.mp
    (isClosed_eq D.V.rank.continuous (continuous_const (y := n))).isCompact
  let p : X × (Fin N → ℝ) → D.V.Total := fun z => ⟨n,⟨z.1,r z.1 z.2⟩⟩
  have cp : Continuous p := continuous_sigmaMk.comp cr
  let d (z : X × (Fin N → ℝ)) := max (rad D (p z)) (1 - ‖i z.1 (r z.1 z.2)‖)
  have cd : Continuous d := ((rad_cont D).comp cp).max (continuous_const.sub (ci.comp cr).norm)
  have pos (z) : 0 < d z := by
    by_cases h : r z.1 z.2 = 0
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      rw [h,map_zero,_root_.norm_zero,sub_zero]
      exact one_pos
    apply lt_of_lt_of_le _ (le_max_left _ _)
    exact Real.sqrt_pos.mpr ((D.g n).pos z.1 _ h)
  let f := fun z => scale D.V (d z)⁻¹ (p z)
  have cf : Continuous f := scale_cont _ _ _ (cd.inv₀ fun z => (pos z).ne') cp
  have closed : IsClosed {p : D.V.Total | p.1 = n ∧ normSq D.V D.g p ≤ 1} :=
    (isClosed_eq (show Continuous (fun p : D.V.Total => p.1) from continuous_sigma_iff.mpr fun _ => continuous_const) continuous_const).inter
      (isClosed_le (norm_cont D.g) continuous_const)
  apply ((isCompact_univ.prod (isCompact_closedBall (0 : Fin N → ℝ) 1)).image cf).of_isClosed_subset closed
  rintro ⟨m,x,v⟩ ⟨h,hv⟩
  change m = n at h
  subst m
  let w := i x v
  let s := (1 + ‖w‖)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hn : ‖s • w‖ = 1 - s := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    unfold s
    field_simp
    ring
  let z : X × (Fin N → ℝ) := (x,s • w)
  refine ⟨z,⟨Set.mem_univ _,Metric.mem_closedBall.mpr ?_⟩,?_⟩
  · change dist (s • w) 0 ≤ 1
    rw [dist_zero_right,hn]
    linarith
  have hr : r z.1 z.2 = s • v := by
    change r x (s • i x v) = _
    rw [map_smul,left]
  have hp : p z = scale D.V s ⟨n,⟨x,v⟩⟩ := by unfold p; rw [hr]; rfl
  have hi : i z.1 (r z.1 z.2) = s • w := by rw [hr,map_smul]
  have hd : d z = s := by
    unfold d
    rw [hp,rad_scale D _ hs.le,hi,hn,sub_sub_cancel,
      max_eq_right (mul_le_of_le_one_right hs.le (rad_le D _ hv))]
  unfold f
  rw [hp,hd]
  exact cancelScale D _ _ _ (inv_mul_cancel₀ hs.ne')

lemma compactPair [CompactSpace M] : T2Space D.V.Total ∧ CompactSpace (Ball D) := by
  obtain ⟨fin,g,N,P,_,h⟩ := Complement.compact D.V
  constructor
  · haveI : ∀ n, T2Space (D.V.part n).Total := by
      intro n
      obtain ⟨i,r,ci,_,left,_⟩ := h n
      apply T2Space.of_injective_continuous _
        ((FiberBundle.continuous_proj (D.V.part n).F (D.V.part n).E).prodMk ci)
      apply Function.LeftInverse.injective (g := fun z => ⟨z.1,r z.1 z.2⟩)
      rintro ⟨x,v⟩
      change (⟨x,r x (i x v)⟩ : (D.V.part n).Total) = ⟨x,v⟩
      rw [left]
    unfold PlaneBundle.Total
    infer_instance
  · apply isCompact_iff_compactSpace.mp
    let C := fun n => {p : D.V.Total | p.1 = n ∧ normSq D.V D.g p ≤ 1}
    have c : ∀ n ∈ Set.range D.V.rank, IsCompact (C n) := by
      intro n _
      obtain ⟨i,r,ci,cr,left,_⟩ := h n
      exact diskLevel D n N i r ci cr left
    apply (fin.isCompact_biUnion c).of_isClosed_subset
      (isClosed_le (norm_cont D.g) continuous_const)
    intro p hp
    exact Set.mem_iUnion₂.mpr ⟨p.1,⟨p.2.1.val,p.2.1.property⟩,rfl,hp⟩

theorem reduction : SymbolSpec.reduction := by
  intro M h D
  letI := h.1
  obtain ⟨hT,hC⟩ := compactPair D
  exact reduce D

lemma rad_lt (p : D.V.Total) : rad D p < 1 ↔ normSq D.V D.g p < 1 := by
  have e : rad D p ^ 2 = normSq D.V D.g p := Real.sq_sqrt (nonneg D p)
  have h : 0 ≤ rad D p := Real.sqrt_nonneg _
  constructor <;> intro a <;> nlinarith

def interior (D : Model M) := {p : Ball D | normSq D.V D.g p.val < 1}

lemma shrink (p : D.V.Total) :
    normSq D.V D.g (scale D.V (1 + rad D p)⁻¹ p) < 1 := by
  have h : 0 < 1 + rad D p := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
  rw [← rad_lt,rad_scale D _ (inv_pos.mpr h).le,inv_mul_lt_iff₀ h,mul_one]
  exact lt_add_of_pos_left _ one_pos

def inside (p : D.V.Total) : ↥(interior D) := ⟨⟨_,(shrink D p).le⟩,shrink D p⟩

def expand (p : ↥(interior D)) := scale D.V (1 - rad D p.val.val)⁻¹ p.val.val

lemma gap (p : ↥(interior D)) : 0 < 1 - rad D p.val.val :=
  sub_pos.mpr ((rad_lt D _).mpr p.property)

def chart : D.V.Total ≃ₜ ↥(interior D) where
  toFun := inside D
  invFun := expand D
  left_inv p := by
    have h : 0 < 1 + rad D p := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
    apply cancelScale
    change (1 - rad D (scale D.V (1 + rad D p)⁻¹ p))⁻¹ * (1 + rad D p)⁻¹ = 1
    rw [rad_scale D _ (inv_pos.mpr h).le,← mul_inv,sub_mul,one_mul,
      mul_right_comm, inv_mul_cancel₀ h.ne',one_mul,add_sub_cancel_right,inv_one]
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply cancelScale
    unfold expand
    rw [rad_scale D _ (inv_pos.mpr (gap D p)).le,← mul_inv,add_mul,one_mul,
      mul_right_comm,inv_mul_cancel₀ (gap D p).ne',one_mul,sub_add_cancel,inv_one]
  continuous_toFun := by
    have h (p) : 0 < 1 + rad D p := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
    exact ((scale_cont D.V _ id ((continuous_const.add (rad_cont D)).inv₀
      (fun p => (h p).ne')) continuous_id).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun p : ↥(interior D) => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact scale_cont D.V _ _ ((continuous_const.sub ((rad_cont D).comp c)).inv₀
      (fun p => (gap D p).ne')) c

theorem comparison : SymbolSpec.comparison := by
  intro M h D
  letI := h.1
  obtain ⟨hT,hC⟩ := compactPair D
  have c : Continuous (fun p : Ball D => normSq D.V D.g p.val) :=
    (norm_cont D.g).comp continuous_subtype_val
  have ho : IsOpen (interior D) := isOpen_lt c continuous_const
  have hc : IsClosed (A D) := isClosed_eq c continuous_const
  let j := Subtype.val ∘ chart D
  have hj := ho.isOpenEmbedding_subtypeVal.comp (chart D).isOpenEmbedding
  have hr : Set.range j = (A D)ᶜ := by
    rw [show j = Subtype.val ∘ chart D from rfl, Set.range_comp,
      (chart D).surjective.range_eq,Set.image_univ,Subtype.range_val]
    ext p
    exact ⟨fun hp => ne_of_lt hp,fun hp => lt_of_le_of_ne p.property hp⟩
  letI := hj.locallyCompactSpace
  refine ⟨hT,inferInstance,hC,hc,j,hj,hr,?_,TOP05.Support.pair _ hc j hj hr⟩
  rintro ⟨n,⟨⟨x,hx⟩,v⟩⟩
  subst n
  rfl

section Pull
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {C' : Set X}
  {E F : B M}

def make (f : C(X,M))
    (u : Identification (single E) (single F) (f.comp (inc C')) (f.comp (inc C'))) :
    Triple C' :=
  ofBundles (E.pullback f) (F.pullback f) {
    e := u.e
    cont := by
      intro Z _ x v hv
      have c := ((inc C').comp x).continuous
      exact (pull_cont F f _ c _).mpr (u.cont x v ((pull_cont E f _ c v).mp hv))
    back := by
      intro Z _ x v hv
      have c := ((inc C').comp x).continuous
      exact (pull_cont E f _ c _).mpr (u.back x v ((pull_cont F f _ c v).mp hv)) }

def toPull {G : Family X} (f : C(Y,M)) (q : C(X,Y))
    (l : Identification G (single E) (ContinuousMap.id _) (f.comp q)) :
    Identification G (single (E.pullback f)) (ContinuousMap.id _) q where
  e := l.e
  cont := by
    intro Z _ x v hv
    exact (pull_cont E f _ (q.comp x).continuous _).mpr (l.cont x v hv)
  back := by
    intro Z _ x v hv
    exact l.back x v ((pull_cont E f _ (q.comp x).continuous v).mp hv)

def fromPull (E : B M) (f : C(X,M)) :
    Identification (single (E.pullback f)) (single E) (ContinuousMap.id _) f where
  e := fun _ => LinearEquiv.refl _ _
  cont := by
    intro Z _ x v hv
    exact (pull_cont E f _ x.continuous v).mp hv
  back := by
    intro Z _ x v hv
    exact (pull_cont E f _ x.continuous v).mpr hv

lemma realize (u : Seam D E F) :
    SymbolSpec.Represents D E F (make (C' := A D) (πd D) u) u :=
  ⟨fromPull E _, fromPull F _,fun _ _ => rfl⟩

abbrev strip := (Prod.fst : Ball D × I → Ball D) ⁻¹' A D

def split : C(strip D,S D × I) :=
  ⟨fun x => (⟨x.val.1,x.property⟩,x.val.2),
    (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd⟩

def cylinderSeam (H : PathIso D E F) :
    Identification (single E) (single F) (((πd D).comp ContinuousMap.fst).comp (inc (strip D)))
      (((πd D).comp ContinuousMap.fst).comp (inc (strip D))) where
  e x := H.e (split D x)
  cont := by intro Z _ x v hv; exact H.cont ((split D).comp x) v hv
  back := by intro Z _ x v hv; exact H.back ((split D).comp x) v hv

lemma restrict {a : Triple (A D)} {u : Seam D E F} (ha : SymbolSpec.Represents D E F a u)
    (H : PathIso D E F) (t : I) (e : ∀ p, H.e (p,t) = u.e p) :
    IsRestriction a (make (C' := strip D) ((πd D).comp ContinuousMap.fst) (cylinderSeam D H))
      (endpoint _ t) (fun _ h => h) := by
  obtain ⟨l,r,h⟩ := ha
  let f := (πd D).comp (ContinuousMap.fst : C(Ball D × I,Ball D))
  refine ⟨toPull f (endpoint _ t) l,toPull f (endpoint _ t) r,fun p v => ?_⟩
  exact (h p v).trans (congrArg (fun k => k (l.e p.val v)) (e p).symm)

lemma path {a b : Triple (A D)} {u w : Seam D E F}
    (ha : SymbolSpec.Represents D E F a u) (hb : SymbolSpec.Represents D E F b w)
    (H : PathIso D E F) (e : Ends D H u w) : Rel a b :=
  .path ⟨_,restrict D ha H 0 e.1,restrict D hb H 1 e.2⟩

lemma representation_of_smoothing (hb : SymbolSpec.bundles) (hs : SymbolSpec.smoothing) :
    SymbolSpec.representation := by
  intro M h D a
  obtain ⟨E,F,u,ha⟩ := reduction h D a
  obtain ⟨P⟩ := hb h E
  obtain ⟨Q⟩ := hb h F
  obtain ⟨w,H,hw,e⟩ := hs h D P Q u
  exact ⟨⟨E,F,P,Q,w,hw⟩,_,realize D w,path D ha (realize D w) H e⟩
end Pull

section Operations
variable {D} {E F G : B M} {P : Summand E} {Q : Summand F} {R : Summand G}
  {X : Type} [TopologicalSpace X]

lemma map_cont (f : ∀ x, E.Fiber x →ₗ[ℂ] F.Fiber x)
    (h : RegularMap P Q (fun x => f x)) (x : C(X,M)) (v : ∀ z, E.Fiber (x z))
    (hv : Continuous (fun z => E.point (x z) (v z))) :
    Continuous (fun z => F.point (x z) (f (x z) (v z))) := by
  let m : M → (Fin P.n → ℂ) →L[ℂ] (Fin Q.n → ℂ) :=
    fun y => ((Q.i y).comp ((f y).comp (P.r y))).toContinuousLinearMap
  have cm : Continuous m := continuous_clm_apply.mpr fun w =>
    continuous_pi fun j => continuousOn_univ.mp (ContMDiffOn.continuousOn (h w j))
  have cv : Continuous (fun z => P.i (x z) (v z)) := P.embed.comp hv
  apply (Q.retract.comp (x.continuous.prodMk ((cm.comp x.continuous).clm_apply cv))).congr
  intro z
  change F.point (x z) (Q.r _ (Q.i _ (f _ (P.r _ (P.i _ (v z)))))) = _
  rw [P.left,Q.left]

def base (e : BaseIso P Q) (x : C(X,M)) :
    Identification (single E) (single F) x x where
  e z := e.e (x z)
  cont := by
    intro T _ y v hv
    exact map_cont (P := P) (Q := Q) (fun a => (e.e a).toLinearMap)
      e.smooth (x.comp y) v hv
  back := by
    intro T _ y v hv
    exact map_cont (P := Q) (Q := P) (fun a => (e.e a).symm.toLinearMap)
      e.back (x.comp y) v hv

lemma sum_cont (e : SumIso P Q R) (x : C(X,M))
    (v : ∀ z, E.Fiber (x z)) (w : ∀ z, F.Fiber (x z))
    (hv : Continuous (fun z => E.point (x z) (v z)))
    (hw : Continuous (fun z => F.point (x z) (w z))) :
    Continuous (fun z => G.point (x z) (e.e (x z) (v z,w z))) := by
  have l := map_cont (P := P) (Q := R)
    (fun a => (e.e a).toLinearMap.comp (LinearMap.inl ℂ _ _)) e.inl x v hv
  have r := map_cont (P := Q) (Q := R)
    (fun a => (e.e a).toLinearMap.comp (LinearMap.inr ℂ _ _)) e.inr x w hw
  apply (R.retract.comp (x.continuous.prodMk ((R.embed.comp l).add (R.embed.comp r)))).congr
  intro z
  change G.point (x z) (R.r _ (R.i _ (e.e _ (v z,0)) + R.i _ (e.e _ (0,w z)))) = _
  rw [← map_add, R.left, ← map_add, Prod.mk_add_mk,add_zero,zero_add]

def sumId {U V : Family X} {x : C(X,M)}
    (e : SumIso P Q R)
    (l : Identification U (single E) (ContinuousMap.id _) x)
    (r : Identification V (single F) (ContinuousMap.id _) x) :
    Identification (whitney U V) (single G) (ContinuousMap.id _) x where
  e z := ((l.e z).prodCongr (r.e z)).trans (e.e (x z))
  cont := by
    intro T _ y v hv
    exact sum_cont e (x.comp y) (fun t => l.e (y t) (v t).1)
      (fun t => r.e (y t) (v t).2) (l.cont y _ hv.1) (r.cont y _ hv.2)
  back := by
    intro T _ y v hv
    have a := map_cont (P := R) (Q := P)
      (fun b => (LinearMap.fst ℂ _ _).comp (e.e b).symm.toLinearMap)
      e.fst (x.comp y) v hv
    have b := map_cont (P := R) (Q := Q)
      (fun b => (LinearMap.snd ℂ _ _).comp (e.e b).symm.toLinearMap)
      e.snd (x.comp y) v hv
    exact ⟨l.back y _ a,r.back y _ b⟩

lemma sum_realizes {a b c : Symbol D} {t w : Triple (A D)}
    (ht : Realizes a t) (hw : Realizes b w) (h : SymbolSpec.Sum a b c) :
    Realizes c (directSum t w) := by
  obtain ⟨l,r,e⟩ := h
  obtain ⟨s,u,i⟩ := ht
  obtain ⟨d,k,j⟩ := hw
  refine ⟨sumId l s d,sumId r u k,?_⟩
  intro p v
  change r.e (πs D p) (u.e p.val (t.seam.e p v.1), k.e p.val (w.seam.e p v.2)) =
    c.u.e p (l.e (πs D p) (s.e p.val v.1,d.e p.val v.2))
  erw [e p (s.e p.val v.1) (d.e p.val v.2),i p v.1,j p v.2]

def conjugate {U V : Family X} {x : C(X,M)}
    (l : Identification U (single E) (ContinuousMap.id _) x)
    (k : Identification (single E) (single F) x x)
    (r : Identification V (single F) (ContinuousMap.id _) x) :
    Identification U V (ContinuousMap.id _) (ContinuousMap.id _) where
  e z := (l.e z).trans ((k.e z).trans (r.e z).symm)
  cont := by intro T _ y v hv; exact r.back y _ (k.cont y _ (l.cont y v hv))
  back := by intro T _ y v hv; exact l.back y _ (k.back y _ (r.cont y v hv))

lemma elementary {a : Symbol D} {t : Triple (A D)} (ht : Realizes a t)
    (k : Identification (single a.even) (single a.odd) (πd D) (πd D))
    (e : ∀ p : S D, a.u.e p = k.e p.val) :
    Rel t (neutral (A D) t.F t.odd) := by
  obtain ⟨l,r,h⟩ := ht
  apply Gluing.Classification.neutralRel
  refine ⟨conjugate l k r, fun p v => ?_⟩
  apply (r.e p.val).injective
  change r.e p.val ((r.e p.val).symm (k.e p.val (l.e p.val v))) = _
  erw [(r.e p.val).apply_symm_apply,h p v,e p]
  rfl

lemma stabilize {a b c : Symbol D} {t : Triple (A D)}
    (ht : Realizes a t) (hb : Identity b) (h : SymbolSpec.Sum a b c) :
    ∃ w, Realizes c w ∧ Rel t w := by
  obtain ⟨e,k⟩ := hb
  let y := make (C' := A D) (πd D) b.u
  have hy : Realizes b y := realize D b.u
  have hne := elementary hy (base e (πd D)) k
  exact ⟨_,sum_realizes ht hy h,(Rel.stabilize t y.F y.odd).trans
    (.add (.refl t) hne.symm)⟩

def last (H : PathIso D E F) : Seam D E F where
  e p := H.e (p,1)
  cont := by intro T _ x v hv; exact H.cont ((endpoint _ 1).comp x) v hv
  back := by intro T _ x v hv; exact H.back ((endpoint _ 1).comp x) v hv

lemma equivalent_rel {a b : Symbol D} {t w : Triple (A D)}
    (ht : Realizes a t) (hw : Realizes b w) (h : Equivalent a b) : Rel t w := by
  obtain ⟨c,d,s,y,hc,hd,ac,bd,l,r,H,_,h0,h1⟩ := h
  obtain ⟨t',i,j⟩ := stabilize ht hc ac
  obtain ⟨w',k,m⟩ := stabilize hw hd bd
  have p := path D i (realize D (last H)) H ⟨h0,fun _ => rfl⟩
  refine j.trans (p.trans (Rel.trans (.iso ?_) m.symm))
  obtain ⟨u,v,hv⟩ := k
  refine ⟨conjugate (fromPull s.even (πd D)) (base l _) u,
    conjugate (fromPull s.odd (πd D)) (base r _) v,?_⟩
  intro x z
  apply (v.e x.val).injective
  change v.e x.val ((v.e x.val).symm (r.e _ (H.e (x,1) z))) =
    v.e x.val (w'.seam.e x ((u.e x.val).symm (l.e _ z)))
  erw [(v.e x.val).apply_symm_apply,hv x,(u.e x.val).apply_symm_apply]
  exact h1 x z

end Operations
end IndexGeometry.GEO12.Support.SymbolTriples

open scoped ContDiff Manifold
open Filter Topology
namespace IndexGeometry.GEO12.Support.SymbolTriples
section Projection
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

lemma root :
    ∃ g : A → A, g 0 = 0 ∧ ∀ᶠ y in 𝓝 (0 : A),
      ContDiffAt ℝ ∞ g y ∧ g y + g y * g y = y ∧ ‖g y‖ < 1 / 2 := by
  let f : A → A := fun a => a + a * a
  have h : ContDiffAt ℝ ω f 0 := by unfold f; fun_prop
  have d : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ A) : A →L[ℝ] A) 0 := by
    have i := hasFDerivAt_id (𝕜 := ℝ) (0 : A)
    simpa [f] using! i.add (i.mul' i)
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let g := h.localInverse d hn
  have e : f 0 = 0 := by simp [f]
  have l : g 0 = 0 := (congrArg g e.symm).trans (h.localInverse_apply_image d hn)
  have c : ContDiffAt ℝ ω g 0 := e ▸ h.to_localInverse d hn
  have r : ∀ᶠ y in 𝓝 (0 : A), f (g y) = y := by
    have t : ∀ᶠ y in 𝓝 (f 0), f (g y) = y :=
      (h.hasStrictFDerivAt' d hn).eventually_right_inverse
    rwa [e] at t
  refine ⟨g,l,?_⟩
  filter_upwards [r,c.eventually (by simp),
    c.continuousAt.norm.eventually (gt_mem_nhds (show ‖g 0‖ < 1 / 2 by rw [l]; norm_num))] with y hy cy sy
  exact ⟨cy.of_le (by simp),hy,sy⟩


lemma root_comm {x z : A} (e : z + z * z = x * x - x) (s : ‖z‖ < 1/2) :
    z * x = x * z := by
  let c := z * x - x * z
  have k : -(z*c + c*z) = c := by
    unfold c
    calc
      _ = z*x - x*z + (x*(z+z*z) - (z+z*z)*x) := by noncomm_ring
      _ = _ := by rw [e]; noncomm_ring
  by_contra h
  have p : 0 < ‖c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have q : ‖c‖ ≤ ‖z‖ * ‖c‖ + ‖c‖ * ‖z‖ :=
    calc
      _ = ‖z*c+c*z‖ := by exact (congrArg norm k).symm.trans (norm_neg _)
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  nlinarith

lemma corrected {x z : A} (e : z + z * z = x * x - x) (s : ‖z‖ < 1/2)
    (u : IsUnit (1 + z + z)) :
    let p := (x + z) * Ring.inverse (1 + z + z)
    p * p = p := by
  let d := 1 + z + z
  let p := (x + z) * Ring.inverse d
  have r : p*d = x+z := by
    unfold p
    rw [mul_assoc,Ring.inverse_mul_cancel d u,mul_one]
  have c : d*(x+z) = (x+z)*d := by
    unfold d
    simp only [mul_add,add_mul,mul_one,one_mul,root_comm e s]
    abel
  have l : d*p = x+z := by
    unfold p
    rw [← mul_assoc,c,mul_assoc,Ring.mul_inverse_cancel d u,mul_one]
  have b : (x+z)*(x+z) = d*(x+z) := by
    unfold d
    have a : x*x = z+z*z+x := (sub_eq_iff_eq_add.mp e.symm)
    simp only [mul_add,add_mul,one_mul,a,root_comm e s]
    abel
  change p*p=p
  change IsUnit d at u
  apply u.mul_left_inj.mp
  apply u.mul_right_inj.mp
  rw [mul_assoc p p d,r,← mul_assoc d p,l]
  exact b

lemma project : ∃ q : A → A, ∀ p, p*p=p → q p=p ∧
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ q x ∧ q x * q x = q x := by
  obtain ⟨g,g0,hg⟩ := root (A := A)
  let z := fun x : A => g (x*x-x)
  let u := fun x => 1 + z x + z x
  let q := fun x => (x + z x) * Ring.inverse (u x)
  refine ⟨q,fun p hp => ?_⟩
  have zp : z p = 0 := by simp [z,hp,g0]
  have up : u p = 1 := by simp [u,zp]
  have c (x : A) : ContDiffAt ℝ ∞ (fun y : A => y*y-y) x := by fun_prop
  have t : Tendsto (fun x => x*x-x) (𝓝 p) (𝓝 0) := by
    simpa only [hp,sub_self] using (c p).continuousAt.tendsto
  have cz : ContDiffAt ℝ ∞ z p := by
    apply ContDiffAt.comp p _ (c p)
    simpa only [hp,sub_self] using hg.self_of_nhds.1
  have cu : ContinuousAt u p := (continuousAt_const.add cz.continuousAt).add cz.continuousAt
  have hu : ∀ᶠ x in 𝓝 p, IsUnit (u x) :=
    cu.eventually (Units.isOpen.eventually_mem (show IsUnit (u p) by rw [up]; exact isUnit_one))
  refine ⟨by simp [q,zp,up],?_⟩
  filter_upwards [t.eventually hg,hu] with x hx h
  have cx : ContDiffAt ℝ ∞ z x := by apply ContDiffAt.comp x _ (c x); exact hx.1
  have iu : ContDiffAt ℝ ∞ Ring.inverse (u x) := contDiffAt_ringInverse ℝ h.unit
  exact ⟨(contDiffAt_id.add cx).mul (iu.comp x ((contDiffAt_const.add cx).add cx)),
    corrected hx.2.1 hx.2.2 h⟩

variable {M : Manifold}

def intertwine (p q : A) := q*p+(1-q)*(1-p)

lemma approximate [CompactSpace M] (f : M → A) (cf : Continuous f) (hf : ∀ x, f x*f x=f x) :
    ∃ g : M → A, ContMDiff M.model 𝓘(ℝ, A) ∞ g ∧
      ∀ x, g x*g x=g x ∧ IsUnit (intertwine (f x) (g x)) := by
  obtain ⟨q,hq⟩ := project (A := A)
  let good : Set (A × A) := {z | ContDiffAt ℝ ∞ q z.2 ∧ q z.2*q z.2=q z.2 ∧
    IsUnit (intertwine z.1 (q z.2))}
  let d : M → A × A := fun x => (f x,f x)
  have sub : Set.range d ⊆ _root_.interior good := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨e,t⟩ := hq _ (hf x)
    have cq : ContinuousAt q (f x) := t.self_of_nhds.1.continuousAt
    have ci : ContinuousAt (fun z : A × A => intertwine z.1 (q z.2)) (d x) := by
      have a : ContinuousAt (fun z : A × A => q z.2) (d x) := by
        have cc : ContinuousAt q (Prod.snd (d x)) := cq
        exact cc.comp continuousAt_snd
      exact (a.mul continuousAt_fst).add
        ((continuousAt_const.sub a).mul (continuousAt_const.sub continuousAt_fst))
    have iu : IsUnit (intertwine (f x) (q (f x))) := by
      rw [e,intertwine,sub_mul,one_mul,mul_sub,mul_one,hf x,sub_self,sub_zero]
      convert isUnit_one (M := A) using 1
      abel
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(continuousAt_snd (p := d x)).eventually (show ∀ᶠ w in 𝓝 (d x).2, ContDiffAt ℝ ∞ q w ∧ q w*q w=q w from t),
      ci.eventually (Units.isOpen.eventually_mem iu)] with z hz hu
    exact ⟨hz.1,hz.2,hu⟩
  obtain ⟨δ,hδ,b⟩ := (isCompact_range (show Continuous d from cf.prodMk cf)).exists_thickening_subset_open
    isOpen_interior sub
  obtain ⟨a,ha⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const M.model
    (n := ⊤) (t := fun x => Metric.ball (f x) δ) (fun _ => convex_ball _ _) (fun x => by
      refine ⟨f x,?_⟩
      filter_upwards [cf.continuousAt.eventually (Metric.ball_mem_nhds (f x) hδ)] with y hy
      exact Metric.mem_ball'.mpr hy)
  have k (x : M) : (f x,a x) ∈ good := by
    apply interior_subset (b (Metric.mem_thickening_iff.mpr ⟨d x,Set.mem_range_self _,?_⟩))
    rw [Prod.dist_eq]
    exact max_lt (by change dist (f x) (f x) < δ; rwa [dist_self]) (ha x)
  exact ⟨q ∘ a,fun x => (show ContDiffAt ℝ ∞ q (a x) from (k x).1).comp_contMDiffAt (a.contMDiff x),fun x => (k x).2⟩

end Projection

lemma conjugates {A : Type} [Ring A] {p q : A} (hp : p*p=p) (hq : q*q=q)
    (u : IsUnit (q*p+(1-q)*(1-p))) :
    (q*p+(1-q)*(1-p))*p*Ring.inverse (q*p+(1-q)*(1-p)) = q := by
  have h : (q*p+(1-q)*(1-p))*p = q*(q*p+(1-q)*(1-p)) := by
    rw [add_mul,mul_assoc,mul_assoc,sub_mul 1 p p,one_mul,hp,sub_self,mul_zero,add_zero,
      mul_add,← mul_assoc,hq,← mul_assoc,mul_sub q 1 q,mul_one,hq,sub_self,zero_mul,add_zero]
  rw [h,mul_assoc,Ring.mul_inverse_cancel _ u,mul_one]

theorem bundles : SymbolSpec.bundles := by
  intro M h E
  letI := h.1
  obtain ⟨n,⟨R⟩⟩ := ProductOperator.embedding E
  let V := Fin n → ℂ
  let p : M → V →L[ℂ] V := fun x => ((R.i x).comp (R.p x)).toContinuousLinearMap
  have cp : Continuous p := continuous_clm_apply.mpr fun v =>
    R.ci id continuous_id _ (R.cp id continuous_id (fun _ => v) continuous_const)
  have hp (x : M) : p x * p x = p x := by
    ext v : 1
    change R.i x (R.p x (R.i x (R.p x v))) = _
    rw [R.left]
    rfl
  obtain ⟨q,cq,hq⟩ := approximate p cp hp
  let u := fun x => intertwine (p x) (q x)
  let b := fun x => Ring.inverse (u x)
  have cu : Continuous u := (cq.continuous.mul cp).add
    ((continuous_const.sub cq.continuous).mul (continuous_const.sub cp))
  have cb : Continuous b := continuous_iff_continuousAt.mpr fun x =>
    (show ContinuousAt Ring.inverse (u x) from
      (contDiffAt_ringInverse ℝ (n := ∞) (hq x).2.unit).continuousAt).comp cu.continuousAt
  refine ⟨⟨n,fun x => (u x).toLinearMap.comp (R.i x),
    fun x => (R.p x).comp (b x).toLinearMap,?_,?_,?_,?_⟩⟩
  · intro x v
    have e : b x * u x = 1 := Ring.inverse_mul_cancel _ (hq x).2
    change R.p x ((b x * u x) (R.i x v)) = v
    rw [e]
    exact R.left x v
  · exact (cu.comp (proj_cont E)).clm_apply (R.ci E.proj (proj_cont E) E.vector (taut E))
  · exact R.cp Prod.fst continuous_fst _ ((cb.comp continuous_fst).clm_apply continuous_snd)
  · intro v j
    have sm : ContMDiff M.model 𝓘(ℝ, ℂ) ∞ (fun x => q x v j) := by
      let ev : (V →L[ℂ] V) →ₗ[ℝ] ℂ := {
        toFun := fun a => a v j
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
      exact ev.toContinuousLinearMap.contMDiff.comp cq
    apply sm.contMDiffOn.congr
    intro x _
    have e : u x * p x * b x = q x := conjugates (hp x) (hq x).1 (hq x).2
    change (u x * p x * b x) v j = q x v j
    rw [e]

end IndexGeometry.GEO12.Support.SymbolTriples

namespace IndexGeometry.GEO12.Support.SymbolTriples

theorem representation_of_boundary_smoothing (hs : SymbolSpec.smoothing) :
    SymbolSpec.representation :=
  representation_of_smoothing bundles hs

end IndexGeometry.GEO12.Support.SymbolTriples

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec
open IndexGeometry.GEO12.SymbolSpec
open IndexGeometry.TOP05.Transport
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.Support.SymbolTriples
set_option maxHeartbeats 900000

def juxtapose (m n : ℕ) :
    ((Fin m → ℂ) × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (m+n) → ℂ) where
  toFun w := Fin.append w.1 w.2
  invFun v := (fun i => v (Fin.castAdd n i),fun i => v (Fin.natAdd m i))
  left_inv := by intro w; ext <;> simp
  right_inv := by intro v; ext i; refine Fin.addCases ?_ ?_ i <;> simp
  map_add' := by intro x y; ext i; refine Fin.addCases ?_ ?_ i <;> simp
  map_smul' := by intro x y; ext i; refine Fin.addCases ?_ ?_ i <;> simp

variable {M : Manifold} {E F : B M} (P : Summand E) (Q : Summand F)

lemma scalar_pair {m n : ℕ} (f : M → Fin m → ℂ) (g : M → Fin n → ℂ)
    (hf : ∀ j, ScalarOn M Set.univ (fun x => f x j))
    (hg : ∀ j, ScalarOn M Set.univ (fun x => g x j)) (j : Fin (m+n)) :
    ScalarOn M Set.univ (fun x => juxtapose m n (f x,g x) j) := by
  change ScalarOn M Set.univ (fun x => Fin.append (f x) (g x) j)
  refine Fin.addCases ?_ ?_ j
  · intro i; simp only [Fin.append_left]; exact hf i
  · intro i; simp only [Fin.append_right]; exact hg i

def sumBundle : Summand (E.sum F) where
  n := P.n + Q.n
  i x := (juxtapose P.n Q.n).toLinearMap.comp
    (((P.i x).prodMap (Q.i x)).comp (BundleGroup.join E F x).symm.toLinearMap)
  r x := (BundleGroup.join E F x).toLinearMap.comp
    (((P.r x).prodMap (Q.r x)).comp (juxtapose P.n Q.n).symm.toLinearMap)
  left := by
    intro x v
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply,P.left,Q.left,Prod.mk.eta,LinearEquiv.apply_symm_apply]
  embed := by
    have h := (BundleGroup.parts E F _ (proj_cont (E.sum F)) _).mp (taut (E.sum F))
    exact (juxtapose P.n Q.n).toContinuousLinearEquiv.continuous.comp
      ((P.embed.comp h.1).prodMk (Q.embed.comp h.2))
  retract := by
    let J := (juxtapose P.n Q.n).symm.toContinuousLinearEquiv
    have c : Continuous (fun z : M × (Fin (P.n + Q.n) → ℂ) => J z.2) :=
      J.continuous.comp continuous_snd
    exact (BundleGroup.joinCont E F _ continuous_fst _ _).mpr
      ⟨P.retract.comp (continuous_fst.prodMk c.fst), Q.retract.comp (continuous_fst.prodMk c.snd)⟩
  regular := by
    intro v j
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply]
    exact scalar_pair (fun x => P.i x (P.r x ((juxtapose P.n Q.n).symm v).1))
      (fun x => Q.i x (Q.r x ((juxtapose P.n Q.n).symm v).2)) (P.regular _) (Q.regular _) j

lemma sum_i (x : M) v w :
    (sumBundle P Q).i x (BundleGroup.join E F x (v,w)) =
      juxtapose P.n Q.n (P.i x v,Q.i x w) := by
  change juxtapose P.n Q.n (P.i x ((BundleGroup.join E F x).symm (BundleGroup.join E F x (v,w))).1,
    Q.i x ((BundleGroup.join E F x).symm (BundleGroup.join E F x (v,w))).2) = _
  rw [LinearEquiv.symm_apply_apply]

lemma sum_r (x : M) v :
    (sumBundle P Q).r x v = BundleGroup.join E F x (P.r x ((juxtapose P.n Q.n).symm v).1,
      Q.r x ((juxtapose P.n Q.n).symm v).2) := rfl

def sumIso : SumIso P Q (sumBundle P Q) where
  e := BundleGroup.join E F
  inl := by
    intro v j
    simp only [sum_i,map_zero]
    exact scalar_pair (fun x => P.i x (P.r x v)) (fun _ => 0) (P.regular _)
      (fun _ => contMDiffOn_const) j
  inr := by
    intro v j
    simp only [sum_i,map_zero]
    exact scalar_pair (fun _ => 0) (fun x => Q.i x (Q.r x v))
      (fun _ => contMDiffOn_const) (Q.regular _) j
  fst := by
    intro v j
    simp only [sum_r,LinearEquiv.symm_apply_apply]
    exact P.regular _ j
  snd := by
    intro v j
    simp only [sum_r,LinearEquiv.symm_apply_apply]
    exact Q.regular _ j

variable {D : Model M} (a b : Symbol D)
def sumSeam : Seam D (a.even.sum b.even) (a.odd.sum b.odd) where
  e p := (BundleGroup.join a.even b.even (πs D p)).symm.trans
    (((a.u.e p).prodCongr (b.u.e p)).trans (BundleGroup.join a.odd b.odd (πs D p)))
  cont := by
    intro T _ x v hv
    have c := ((πs D).comp x).continuous
    have h := (BundleGroup.parts a.even b.even _ c v).mp hv
    exact (BundleGroup.joinCont a.odd b.odd _ c _ _).mpr ⟨a.u.cont x _ h.1,b.u.cont x _ h.2⟩
  back := by
    intro T _ x v hv
    have c := ((πs D).comp x).continuous
    have h := (BundleGroup.parts a.odd b.odd _ c v).mp hv
    exact (BundleGroup.joinCont a.even b.even _ c _ _).mpr ⟨a.u.back x _ h.1,b.u.back x _ h.2⟩

lemma block (p : S D) v w :
    (sumSeam a b).e p (BundleGroup.join a.even b.even (πs D p) (v,w)) =
      BundleGroup.join a.odd b.odd (πs D p) (a.u.e p v,b.u.e p w) := by
  exact congrArg (fun z => BundleGroup.join a.odd b.odd (πs D p) (a.u.e p z.1,b.u.e p z.2))
    ((BundleGroup.join a.even b.even (πs D p)).symm_apply_apply (v,w))

def sumSymbol : Symbol D where
  even := a.even.sum b.even
  odd := a.odd.sum b.odd
  P := sumBundle a.P b.P
  Q := sumBundle a.Q b.Q
  u := sumSeam a b
  smooth := by
    intro v j
    let w := (juxtapose a.P.n b.P.n).symm v
    have eq (p : S D) :
        (sumBundle a.Q b.Q).i (πs D p)
          ((sumSeam a b).e p ((sumBundle a.P b.P).r (πs D p) v)) =
        Fin.append (a.Q.i _ (a.u.e p (a.P.r _ w.1))) (b.Q.i _ (b.u.e p (b.P.r _ w.2))) := by
      erw [sum_r,block,sum_i]
      rfl
    change Regular D (fun p _ => (sumBundle a.Q b.Q).i (πs D p)
      ((sumSeam a b).e p ((sumBundle a.P b.P).r (πs D p) v)) j)
    simp_rw [eq]
    refine Fin.addCases ?_ ?_ j
    · intro i; simp only [Fin.append_left]; exact a.smooth _ i
    · intro i; simp only [Fin.append_right]; exact b.smooth _ i

lemma sums : SymbolSpec.Sum a b (sumSymbol a b) :=
  ⟨sumIso a.P b.P,sumIso a.Q b.Q,block a b⟩

end IndexGeometry.GEO12.Support.SymbolTriples
noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec
open IndexGeometry.GEO12.SymbolSpec
open scoped Manifold ContDiff Topology unitInterval
namespace IndexGeometry.GEO12.Support.SymbolTriples
set_option maxHeartbeats 900000
namespace Perturb
variable {M : Manifold} {E F : B M} {Z : Type} [TopologicalSpace Z]
    {x : C(Z,M)} (P : Summand E) (Q : Summand F)
abbrev Vec (P : Summand E) := Fin P.n → ℂ
abbrev Mat := Vec P →L[ℂ] Vec Q
abbrev Iso (E F : B M) (x : C(Z,M)) := Identification (single E) (single F) x x
variable (u : Iso E F x)

def matrix (z : Z) : Mat P Q :=
  ((Q.i (x z)).comp ((u.e z).toLinearMap.comp (P.r (x z)))).toContinuousLinearMap

lemma matrix_cont : Continuous (matrix P Q u) := by
  rw [continuous_clm_apply]
  intro v
  exact Q.embed.comp (show Continuous (fun z => F.point (x z) (u.e z (P.r _ v))) from
    u.cont (ContinuousMap.id _) (fun z => P.r (x z) v)
      (P.retract.comp (x.continuous.prodMk continuous_const)))

def inv : Iso F E x :=
  ⟨fun z => (u.e z).symm,u.back,u.cont⟩

def decode (z : Z) (a : Mat P Q) : E.Fiber (x z) →ₗ[ℂ] F.Fiber (x z) :=
  (Q.r _).comp (a.toLinearMap.comp (P.i _))

lemma decode_matrix (z : Z) v : decode P Q (x := x) z (matrix P Q u z) v = u.e z v := by
  change Q.r _ (Q.i _ (u.e z (P.r _ (P.i _ v)))) = _
  erw [P.left,Q.left]

def op (z : Z) (a : Mat P Q) : Mat P P :=
  1 + (matrix Q P (inv u) z).comp (a - matrix P Q u z)

lemma op_apply (z : Z) (a : Mat P Q) (v : E.Fiber (x z)) :
    op P Q u z a (P.i _ v) =
      matrix Q P (inv u) z (Q.i _ (decode P Q (x := x) z a v)) := by
  change P.i _ v + P.i _ ((u.e z).symm (Q.r _ (a (P.i _ v) -
    Q.i _ (u.e z (P.r _ (P.i _ v)))))) =
    P.i _ ((u.e z).symm (Q.r _ (Q.i _ (Q.r _ (a (P.i _ v))))))
  erw [P.left,map_sub,Q.left,Q.left,map_sub,LinearEquiv.symm_apply_apply,map_sub]
  abel

lemma near [CompactSpace Z] : ∃ δ : ℝ, 0 < δ ∧
    ∀ z a, dist a (matrix P Q u z) < δ → IsUnit (op P Q u z a) := by
  let f : Z × Mat P Q → Mat P P := fun p => 1 + (matrix Q P (inv u) p.1).comp p.2
  have c : Continuous f := continuous_const.add
    (((matrix_cont Q P (inv u)).comp continuous_fst).clm_comp continuous_snd)
  have ho : IsOpen {p | IsUnit (f p)} := Units.isOpen.preimage c
  have sub : Set.univ ×ˢ ({0} : Set (Mat P Q)) ⊆ {p | IsUnit (f p)} := by
    rintro ⟨z,w⟩ ⟨_,hw⟩
    change w = 0 at hw
    subst w
    simp [f]
  obtain ⟨_,W,_,hW,hz,h0,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho sub
  obtain ⟨δ,hδ,k⟩ := Metric.isOpen_iff.mp hW 0 (h0 rfl)
  refine ⟨δ,hδ,fun z a ha => h (a := (z,a - matrix P Q u z)) ⟨hz (Set.mem_univ z),k ?_⟩⟩
  rwa [Metric.mem_ball,dist_zero_right,← dist_eq_norm]

variable {Y : Type} [TopologicalSpace Y]
def lift (y : C(Y,Z)) (a : Y → Mat P Q) (ca : Continuous a)
    (h : ∀ t, IsUnit (op P Q u (y t) (a t))) : Iso E F (x.comp y) := by
  let k := fun t => op P Q u (y t) (a t)
  let d := fun t => decode P Q (x := x) (y t) (a t)
  let b := fun t => matrix Q P (inv u) (y t)
  let r := fun t (w : F.Fiber (x (y t))) => P.r (x (y t)) (Ring.inverse (k t) (b t (Q.i _ w)))
  have left (t) : Function.LeftInverse (r t) (d t) := by
    intro v
    unfold r b d
    rw [← op_apply,show op P Q u (y t) (a t) = k t from rfl]
    change P.r _ ((Ring.inverse (k t) * k t) (P.i _ v)) = _
    rw [Ring.inverse_mul_cancel _ (h t)]
    exact P.left _ _
  have right (t) : Function.RightInverse (r t) (d t) := by
    haveI : FiniteDimensional ℂ (E.Fiber (x (y t))) :=
      FiniteDimensional.of_injective (P.i _) (Function.LeftInverse.injective (P.left _))
    haveI : FiniteDimensional ℂ (F.Fiber (x (y t))) :=
      FiniteDimensional.of_injective (Q.i _) (Function.LeftInverse.injective (Q.left _))
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show E.Fiber (x (y t)) ≃ₗ[ℂ] F.Fiber (x (y t)) from u.e (y t)).finrank_eq (f := d t)).mp (left t).injective
    intro w
    obtain ⟨v,rfl⟩ := hs w
    rw [left t v]
  refine ⟨fun t => { (d t) with invFun := r t, left_inv := left t, right_inv := right t },?_,?_⟩
  · intro T _ g v hv
    have cv : Continuous (fun i => P.i (x (y (g i))) (v i)) := P.embed.comp hv
    exact Q.retract.comp (((x.comp y).comp g).continuous.prodMk
      ((ca.comp g.continuous).clm_apply cv))
  · intro T _ g v hv
    have cv : Continuous (fun i => Q.i (x (y (g i))) (v i)) := Q.embed.comp hv
    have cb : Continuous b := (matrix_cont Q P (inv u)).comp y.continuous
    have ck : Continuous k := continuous_const.add
      (cb.clm_comp (ca.sub ((matrix_cont P Q u).comp y.continuous)))
    have ci : Continuous (fun t => Ring.inverse (k t)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (show ContinuousAt Ring.inverse (k t) from
          NormedRing.inverse_continuousAt (h t).unit).comp ck.continuousAt
    exact P.retract.comp (((x.comp y).comp g).continuous.prodMk
      ((ci.comp g.continuous).clm_apply ((cb.comp g.continuous).clm_apply cv)))

lemma perturb [CompactSpace Z] : ∃ δ : ℝ, 0 < δ ∧ ∀ a : Z → Mat P Q, Continuous a →
    (∀ z, dist (a z) (matrix P Q u z) < δ) →
    ∃ (w : Iso E F x) (H : Iso E F (x.comp (ContinuousMap.fst : C(Z × I,Z)))),
      (∀ z v, w.e z v = decode P Q (x := x) z (a z) v) ∧
      (∀ z, H.e (z,0) = u.e z) ∧ (∀ z, H.e (z,1) = w.e z) ∧
      ∀ z, a z = matrix P Q u z → ∀ t, H.e (z,t) = u.e z := by
  obtain ⟨δ,hδ,hn⟩ := near P Q u
  refine ⟨δ,hδ,fun a ca ha => ?_⟩
  let y : C(Z × I,Z) := ContinuousMap.fst
  let g := matrix P Q u
  let f := fun p : Z × I => g p.1 + (p.2 : ℝ) • (a p.1 - g p.1)
  have cg : Continuous g := matrix_cont P Q u
  have cf : Continuous f := (cg.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul ((ca.sub cg).comp continuous_fst))
  have hf (p : Z × I) : IsUnit (op P Q u (y p) (f p)) := by
    apply hn
    change dist (g p.1 + _ ) (g p.1) < δ
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.2.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) p.2.property.2)
      (by rw [← dist_eq_norm]; exact ha p.1)
  refine ⟨lift P Q u (ContinuousMap.id _) a ca (fun z => hn _ _ (ha z)),
    lift P Q u y f cf hf,fun _ _ => rfl,?_,?_,?_⟩
  · intro z
    ext v
    change decode P Q (x := x) z (g z + (0 : ℝ) • (a z - g z)) v = _
    have ee : g z + (0 : ℝ) • (a z - g z) = g z := by
      exact (congrArg (g z + ·) (zero_smul ℝ (a z - g z))).trans (add_zero _)
    exact (congrArg (fun b => decode P Q (x := x) z b v) ee).trans (decode_matrix P Q u z v)
  · intro z
    ext v
    change decode P Q (x := x) z (g z + (1 : ℝ) • (a z - g z)) v =
      decode P Q (x := x) z (a z) v
    rw [one_smul,add_sub_cancel]
  · intro z e t
    ext v
    change decode P Q (x := x) z (g z + (t : ℝ) • (a z - g z)) v = _
    rw [show a z = g z from e,sub_self,smul_zero,add_zero]
    exact decode_matrix P Q u z v

end Perturb
end IndexGeometry.GEO12.Support.SymbolTriples
noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec
open IndexGeometry.GEO12.SymbolSpec
open scoped Manifold ContDiff Topology unitInterval
namespace IndexGeometry.GEO12.Support.SymbolTriples
set_option maxHeartbeats 900000
namespace Approx
variable {M : Manifold} {Z A L : Type} [TopologicalSpace Z] [CompactSpace Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

lemma interpolate [CompactSpace M] (e : Z → M × L) (ce : Continuous e)
    (ie : Function.Injective e) (f a : Z → A) (w : Z → ℝ) (cf : Continuous f)
    (ca : Continuous a) (cw : Continuous w) (hw : ∀ z, w z = 0 → a z = f z)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : M × L → A, ContMDiff (M.model.prod 𝓘(ℝ, L)) 𝓘(ℝ, A) ∞ g ∧
      ∀ z, dist (a z + w z • g (e z)) (f z) < δ := by
  let S := fun y : M × L => {v : A | ∀ z, e z = y → dist (a z + w z • v) (f z) < δ}
  have cv (y) : Convex ℝ (S y) := by
    intro u hu v hv r s hr hs hrs z h
    have t := convex_ball (f z) δ (show a z + w z • u ∈ Metric.ball (f z) δ from hu z h)
      (show a z + w z • v ∈ Metric.ball (f z) δ from hv z h) hr hs hrs
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hrs,one_smul,
      smul_comm r (w z),smul_comm s (w z),← smul_add] at t
    exact t
  have localS (y) : ∃ v, ∀ᶠ y' in 𝓝 y, v ∈ S y' := by
    have ex : ∃ v, v ∈ S y := by
      by_cases hy : y ∈ Set.range e
      · obtain ⟨z,rfl⟩ := hy
        refine ⟨(w z)⁻¹ • (f z - a z),fun z' he => ?_⟩
        have := ie he
        subst z'
        by_cases h : w z = 0
        · simpa [h,hw z h] using hδ
        · simpa [smul_inv_smul₀ h] using hδ
      exact ⟨0,fun z hz => (hy ⟨z,hz⟩).elim⟩
    obtain ⟨v,hv⟩ := ex
    let C := {z | δ ≤ dist (a z + w z • v) (f z)}
    have hc : IsClosed C := isClosed_le continuous_const
      ((ca.add (cw.smul continuous_const)).dist cf)
    have hy : y ∉ e '' C := by
      rintro ⟨z,hz,rfl⟩
      exact (hv z rfl).not_ge hz
    refine ⟨v,?_⟩
    filter_upwards [(hc.isCompact.image ce).isClosed.isOpen_compl.mem_nhds hy] with b hb
    exact fun z hz => lt_of_not_ge fun h => hb ⟨z,h,hz⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (M.model.prod 𝓘(ℝ, L)) (n := ⊤) cv localS
  exact ⟨g,g.contMDiff,fun z => hg (e z) z rfl⟩
end Approx
end IndexGeometry.GEO12.Support.SymbolTriples

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.Thom
open IndexGeometry.GEO12.SymbolSpec
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.Support.SymbolTriples
set_option maxHeartbeats 900000
namespace Frames
open Geometry TensorCalculus Transport.Native
variable {M : Manifold}

def U (a : M) := (extChartAt M.model a).source
lemma opened (a : M) : IsOpen (U a) := isOpen_extChartAt_source a
lemma covers (a : M) : a ∈ U a := mem_extChartAt_source a

open Classical in
def b (a x : M) : Frame M x :=
  if h : x ∈ U a then
    (Pi.basisFun ℝ (Fin M.dim)).map
      (Classical.choose (isInvertible_mfderiv_extChartAt h)).symm.toLinearEquiv
  else basis x

lemma b_eq {a x : M} (hx : x ∈ U a) (i : Fin M.dim) :
    b a x i = coordField a i x := by
  erw [b, dite_eq_left hx, Module.Basis.map_apply]
  unfold coordField extend
  rw [coord_basis]
  have h := isInvertible_mfderiv_extChartAt hx
  unfold ContinuousLinearMap.inverse
  rw [dite_eq_left h]
  rfl

lemma smooth (a : M) : FrameOn M (U a) (b a) := by
  intro i
  apply (show VectorFieldOn M (U a) (coordField a i) from extend_smooth a (basis a i)).congr
  intro x hx
  simp only [b_eq hx]

lemma expansion {a x : M} (hx : x ∈ U a) (η : Cotangent M x) (v : Tangent M x) :
    η v = ∑ i, coframe a i x v * η (b a x i) := by
  have e := congrArg η (coframe_span hx v)
  simpa only [map_sum,map_smul,smul_eq_mul,b_eq hx] using e.symm

def dualCoord (a x : M) := (b a x).dualBasis.equivFun

lemma dualCoord_apply (a x : M) (η : Cotangent M x) i :
    dualCoord a x η i = η (b a x i) := Module.Basis.dualBasis_equivFun _ _ _

def bundle (M : Manifold) : SmoothBundle M ℝ where
  rank := M.dim
  fiber := Cotangent M
  patch := U
  opened := opened
  covers := covers
  coord := dualCoord
  transition a c v i := by
    have h (j : Fin M.dim) : ScalarOn M (U a ∩ U c)
        (fun x => coframe c j x (b a x i) * v j) :=
      (coframe_smooth (x := c) j _ ((opened a).inter (opened c)) Set.inter_subset_right _
        (ContMDiffOn.mono (smooth a i) Set.inter_subset_left)).mul contMDiffOn_const
    apply (contMDiffOn_finsetSum (fun j _ => h j)).congr
    intro x hx
    rw [dualCoord_apply,expansion (a := c) hx.2]
    apply Finset.sum_congr rfl
    intro j _
    rw [← dualCoord_apply c x,LinearEquiv.apply_symm_apply]

lemma spanning (M : Manifold) [CompactSpace M] :
    ∃ (J : Type) (_ : Fintype J) (X : J → TangentField M),
      (∀ j, VectorFieldOn M Set.univ (X j)) ∧
      ∀ x (η : Cotangent M x), (∀ j, η (X j x) = 0) → η = 0 := by
  classical
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ (U (M := M))
    opened (fun x _ => Set.mem_iUnion.mpr ⟨x,covers x⟩)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun a => {x | 0 < ρ a x}) (fun a => isOpen_lt continuous_const (ρ a).contMDiff.continuous)
    (fun x hx => Set.mem_iUnion.mpr (ρ.exists_pos_of_mem hx))
  refine ⟨↥s × Fin M.dim,inferInstance,fun j x => ρ j.1.val x • b j.1.val x j.2,?_,?_⟩
  · intro j
    have h := (ρ j.1.val).contMDiff.contMDiffOn.smul_section_of_tsupport
      (opened _) (hρ _) (smooth j.1.val j.2)
    exact h.contMDiffOn
  · intro x η h
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    apply (b a x).ext
    intro i
    have e : η (ρ a x • b a x i) = 0 := h (⟨a,ha⟩,i)
    rw [map_smul,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (ne_of_gt hx)

open Forget Forget.Proof
variable {V : PlaneBundle ℝ M}

lemma topo {E : SmoothBundle M ℝ} (h : Underlying E V)
    (a : M) {T : Type} [TopologicalSpace T] (x : C(T,M))
    (hx : ∀ t, x t ∈ E.patch a) (v : ∀ t, E.fiber (x t)) :
    Continuous (fun t => V.point (x t) (h.identify (x t) (v t))) ↔
      Continuous (fun t => E.coord a (x t) (v t)) := by
  let g := fun y => (⟨y,h.level y⟩ : Level V.rank h.n)
  let f : T → (V.part h.n).Total := fun t => ⟨g (x t),frame h.charts (x t) (v t)⟩
  let e := PlaneBundle.chart (V.part h.n) (g a)
  have dom (t) : f t ∈ e.source := e.mem_source.mpr (h.charts.domain a _ (hx t))
  have eq (t) : (e (f t)).2 = h.charts.model (E.coord a (x t) (v t)) :=
    readFrame h.charts _ _ (hx t) _
  simp_rw [point_frame]
  erw [← (Topology.IsEmbedding.sigmaMk («σ» := fun n => (V.part n).Total)
    (i := h.n)).isInducing.continuous_iff (f := f)]
  constructor
  · intro hf
    have c := e.continuousOn.comp_continuous hf dom
    exact (h.charts.model.symm.toContinuousLinearEquiv.continuous.comp c.snd).congr
      (fun t => by simpa only [Function.comp_apply,eq] using!
        h.charts.model.symm_apply_apply (E.coord a (x t) (v t)))
  · intro cv
    have cg : Continuous (g ∘ x) := x.continuous.subtype_mk _
    have ce : Continuous (e ∘ f) :=
      (cg.prodMk (h.charts.model.toContinuousLinearEquiv.continuous.comp cv)).congr
        fun t => Prod.ext (e.proj_toFun _ (dom t)).symm (eq t).symm
    exact continuous_iff_continuousAt.mpr fun t =>
      e.continuousAt_of_comp_left cg.continuousAt (e.mem_source.mp (dom t)) ce.continuousAt

def dual (h : Underlying (bundle M) V) (x : M) : V.Fiber x ≃ₗ[ℝ] Cotangent M x :=
  (h.identify x).symm

lemma topology (h : Underlying (bundle M) V) (a : M) (T : Type) [TopologicalSpace T]
    (x : C(T,M)) (hx : ∀ t, x t ∈ U a) (v : ∀ t, V.Fiber (x t)) :
    Continuous (fun t => V.point (x t) (v t)) ↔
      ∀ i, Continuous (fun t => dual h (x t) (v t) (b a (x t) i)) := by
  have e := topo h a x hx (fun t => (h.identify (x t)).symm (v t))
  simp only [LinearEquiv.apply_symm_apply] at e
  rw [e,continuous_pi_iff]
  have e2 (i : Fin M.dim) : (fun t => (bundle M).coord a (x t) ((h.identify (x t)).symm (v t)) i) =
      (fun t => dual h (x t) (v t) (b a (x t) i)) := funext fun _ => dualCoord_apply _ _ _ _
  exact forall_congr' fun i => iff_of_eq (congrArg Continuous (e2 i))

lemma evalCont (h : Underlying (bundle M) V) (X : TangentField M)
    (hX : VectorFieldOn M Set.univ X) {T : Type} [TopologicalSpace T]
    (x : C(T,M)) (v : ∀ t, V.Fiber (x t)) (hv : Continuous (fun t => V.point (x t) (v t))) :
    Continuous (fun t => dual h (x t) (v t) (X (x t))) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let a := x t
  let L := x ⁻¹' U a
  apply ContinuousOn.continuousAt (s := L) _ (((opened a).preimage x.continuous).mem_nhds (covers a))
  rw [continuousOn_iff_continuous_domRestrict]
  let y := x.comp (RelativeKSpec.inc L)
  have c := (topology h a L y (fun z => z.property) (fun z => v z.val)).mp
    (hv.comp continuous_subtype_val)
  have d (i : Fin M.dim) : Continuous (fun z : L => coframe a i (y z) (X (y z))) :=
    (ContMDiffOn.continuousOn (coframe_smooth (x := a) i _ (opened a) Set.Subset.rfl X
      (hX.mono (Set.subset_univ _)))).comp_continuous y.continuous (fun z => z.property)
  exact (continuous_finsetSum _ (fun i _ => (d i).mul (c i))).congr
    fun z => (expansion (a := a) z.property _ _).symm

open IndexGeometry.TOP05.Transport
variable {J : Type} [Fintype J] (h : Underlying (bundle M) V)
  (X : J → TangentField M) (hX : ∀ j, VectorFieldOn M Set.univ (X j))
  (sp : ∀ x (η : Cotangent M x), (∀ j, η (X j x) = 0) → η = 0)

def read (n : ℕ) (x : Level V.rank n) : (V.part n).E x ≃ₗ[ℝ] Cotangent M x.val :=
  (atLevel V n x).symm.trans (dual h x.val)

include hX in
lemma sensor (n : ℕ) (j : J) :
    Continuous (fun p : (V.part n).Total => read h n p.1 p.2 (X j p.1.val)) := by
  let x : C((V.part n).Total,M) := ⟨fun z => z.1.val,
    continuous_subtype_val.comp (FiberBundle.continuous_proj _ _)⟩
  apply evalCont h (X j) (hX j) x (fun p => (atLevel V n p.1).symm p.2)
  apply (level_cont V n (fun z : (V.part n).Total => z.1) _).mpr
  simp only [LinearEquiv.apply_symm_apply]
  exact continuous_id

def metric (hX : ∀ j, VectorFieldOn M Set.univ (X j))
    (sp : ∀ x (η : Cotangent M x), (∀ j, η (X j x) = 0) → η = 0) :
    V.Metric := fun n => {
  inner := fun x v w => ∑ j, read h n x v (X j x.val) * read h n x w (X j x.val)
  symm := by intro x u v; simp only [star_trivial]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  add := by intro x u v w; simp [mul_add,Finset.sum_add_distrib]
  smul := by
    intro x u c v
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  pos := by
    intro x u hu
    have hn : read h n x u ≠ 0 := (map_ne_zero_iff _ (read h n x).injective).mpr hu
    obtain ⟨j,hj⟩ := not_forall.mp (mt (sp x.val _) hn)
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      ⟨j,Finset.mem_univ _,mul_self_pos.mpr hj⟩
  continuous := by
    let W := V.part n
    have c := (FiberBundle.Prod.isInducing_diag W.F W.E W.F W.E).continuous
    exact continuous_finsetSum _ fun j _ => ((sensor h X hX n j).comp c.fst).mul
      ((sensor h X hX n j).comp c.snd) }

end Frames

theorem models : SymbolSpec.models := by
  intro M hm
  letI := hm.1
  obtain ⟨V,⟨h⟩⟩ := Forget.Proof.existsUnderlying (Frames.bundle M)
  obtain ⟨J,inst,X,hX,sp⟩ := Frames.spanning M
  refine ⟨⟨V,Frames.metric h X hX sp,Frames.dual h,Frames.U,Frames.opened,Frames.covers,
    Frames.b,Frames.smooth,Frames.topology h,?_⟩⟩
  intro a v hv
  have sm (j : J) := hv _ (Frames.opened a) Set.Subset.rfl (X j)
    ((hX j).mono (Set.subset_univ _))
  exact contMDiffOn_finsetSum fun j _ => (sm j).mul (sm j)

end IndexGeometry.GEO12.Support.SymbolTriples
noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec
open IndexGeometry.GEO12.SymbolSpec
open scoped Manifold ContDiff Topology unitInterval
namespace IndexGeometry.GEO12.Support.SymbolTriples
set_option maxHeartbeats 900000
namespace Approx
open Geometry (TangentField basis)
open TensorCalculus (coframe coframe_center coframe_smooth smooth_solution)
variable {M : Manifold} {D : Model M}

lemma coeff {U : Set M} (ho : IsOpen U) (b : ∀ x, Frame M x)
    (hb : FrameOn M U b) (X : TangentField M) (hX : VectorFieldOn M Set.univ X)
    (i : Fin M.dim) : ScalarOn M U (fun y => (b y).repr (X y) i) := by
  intro x hx
  let A := fun y => Matrix.of fun j k => coframe x j y (b y k)
  let f := fun y j => coframe x j y (X y)
  let v := fun y j => (b y).repr (X y) j
  have hd : (A x).det ≠ 0 := by
    have e : A x = (basis x).toMatrix (b x) := by
      ext j k
      exact coframe_center j _
    rw [e]
    exact Matrix.det_ne_zero_of_left_inverse ((b x).toMatrix_mul_toMatrix_flip (basis x))
  have eq (y) : (A y).mulVec (v y) = f y := by
    funext j
    have e := congrArg (coframe x j y) ((b y).sum_repr (X y))
    simpa only [Matrix.mulVec,dotProduct,A,f,v,Matrix.of_apply,map_sum,map_smul,smul_eq_mul,
      mul_comm] using e
  have op := (Frames.opened x).inter ho
  have mem := op.mem_nhds ⟨Frames.covers x,hx⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply smooth_solution A f v _ _ hd (Filter.Eventually.of_forall eq) i
  · intro j k
    exact (coframe_smooth (x := x) j _ op Set.inter_subset_left _
      ((hb k).mono Set.inter_subset_right)).contMDiffAt mem
  · intro j
    exact (coframe_smooth (x := x) j _ op Set.inter_subset_left _
      (hX.mono (Set.subset_univ _))).contMDiffAt mem

lemma extend [CompactSpace M] {U : Set M} (ho : IsOpen U) {x : M} (hx : x ∈ U)
    {f : M → ℝ} (hf : ScalarOn M U f) :
    ∃ g : M → ℝ, ContMDiff M.model 𝓘(ℝ, ℝ) ∞ g ∧ ∀ᶠ y in 𝓝 x, g y = f y := by
  obtain ⟨ρ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (n := ⊤) ho.isClosed_compl (isClosed_singleton (x := x)) (by simp [hx])
  refine ⟨fun y => ρ y * f y,fun y => ?_,?_⟩
  · by_cases h : y ∈ U
    · exact (ρ.contMDiff y).mul (hf.contMDiffAt (ho.mem_nhds h))
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet h)] with z hz
    simp [hz]
  · filter_upwards [h1.filter_mono (nhds_le_nhdsSet (Set.mem_singleton x))] with z hz
    simp [hz]

def value (D : Model M) (X : TangentField M) (p : S D) : ℝ :=
  D.dual (πs D p) (D.V.vector p.val.val) (X (πs D p))

lemma formula (a : M) (p : S D) (X : TangentField M) :
    value D X p = ∑ i, (D.frame a (πs D p)).repr (X (πs D p)) i * coord D a p i := by
  let η := D.dual (πs D p) (D.V.vector p.val.val)
  have e := congrArg η ((D.frame a (πs D p)).sum_repr (X (πs D p)))
  simpa only [value,coord,η,map_sum,map_smul,smul_eq_mul] using e.symm

lemma value_cont (D : Model M) (X : TangentField M) (hX : VectorFieldOn M Set.univ X) :
    Continuous (value D X) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let a := πs D p
  let L := πs D ⁻¹' D.patch a
  apply ContinuousOn.continuousAt (s := L) _
    (((D.opened a).preimage (πs D).continuous).mem_nhds (D.covers a))
  rw [continuousOn_iff_continuous_domRestrict]
  let y := (πs D).comp (inc L)
  have c := (D.topology a L y (fun z => z.property) (fun z => D.V.vector z.val.val.val)).mp
    (by
      simp only [y,πs,πd,ContinuousMap.comp_apply,ContinuousMap.coe_mk,inc,
        TOP05.Transport.point_vector]
      exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have k (i) := (ContMDiffOn.continuousOn
    (coeff (D.opened a) (D.frame a) (D.regular a) X hX i)).comp_continuous
      y.continuous (fun z => z.property)
  exact (continuous_finsetSum _ (fun i _ => (k i).mul (c i))).congr
    (fun z => (formula a z.val X).symm)

variable {J : Type} [Fintype J] (D : Model M) (X : J → TangentField M)
def record (z : S D × I) : M × ((J → ℝ) × ℝ) :=
  (πs D z.1,fun j => value D (X j) z.1,z.2)

lemma record_cont (hX : ∀ j, VectorFieldOn M Set.univ (X j)) : Continuous (record D X) :=
  ((πs D).continuous.comp continuous_fst).prodMk
    ((continuous_pi fun j => (value_cont D _ (hX j)).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

lemma record_inj (sp : ∀ x (η : Cotangent M x), (∀ j, η (X j x) = 0) → η = 0) :
    Function.Injective (record D X) := by
  have u (p q : D.V.Total) (e : D.V.proj p = D.V.proj q)
      (h : ∀ j, D.dual _ (D.V.vector p) (X j (D.V.proj p)) =
        D.dual _ (D.V.vector q) (X j (D.V.proj q))) : p = q := by
    obtain ⟨n,⟨⟨x,hx⟩,v⟩⟩ := p
    obtain ⟨m,⟨⟨y,hy⟩,w⟩⟩ := q
    subst n m
    change x = y at e
    subst y
    change ∀ j, D.dual x v (X j x) = D.dual x w (X j x) at h
    have t : D.dual x v - D.dual x w = 0 := sp x _ fun j => sub_eq_zero.mpr (h j)
    have := (D.dual x).injective (sub_eq_zero.mp t)
    subst w
    rfl
  intro z w h
  exact Prod.ext (Subtype.ext (Subtype.ext (u _ _ (congrArg Prod.fst h)
    (congrFun (congrArg (fun p => p.2.1) h))))) (Subtype.ext (congrArg (fun p => p.2.2) h))

abbrev Ambient (M : Manifold) := M × ((Fin M.dim → ℝ) × ℝ)
abbrev mdl (M : Manifold) := M.model.prod 𝓘(ℝ, (Fin M.dim → ℝ) × ℝ)
def arg (a : M) (z : S D × I) : Ambient M := (πs D z.1,coord D a z.1,z.2)

lemma record_ext [CompactSpace M] (hX : ∀ j, VectorFieldOn M Set.univ (X j))
    (a : M) (p : S D) (t : I) (hp : πs D p ∈ D.patch a) :
    ∃ f : Ambient M → M × ((J → ℝ) × ℝ),
      ContMDiff (mdl M) (M.model.prod 𝓘(ℝ, (J → ℝ) × ℝ)) ∞ f ∧
      ∀ᶠ z in 𝓝 (p,t), f (arg D a z) = record D X z := by
  classical
  choose g hg he using fun j i => extend (D.opened a) hp
    (coeff (D.opened a) (D.frame a) (D.regular a) (X j) (hX j) i)
  let f := fun z : Ambient M => fun j => ∑ i, g j i z.1 * z.2.1 i
  have c : ContMDiff (mdl M) 𝓘(ℝ, J → ℝ) ∞ f := by
    apply contMDiff_pi_module_iff.mpr
    intro j
    apply contMDiff_finsetSum
    intro i _
    have e : ContMDiff (mdl M) 𝓘(ℝ, ℝ) ∞ (fun z : Ambient M => z.2.1 i) :=
      ((ContinuousLinearMap.proj i : (Fin M.dim → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)).contMDiff.comp contMDiff_snd
    exact ((hg j i).comp contMDiff_fst).mul e
  have r : ContMDiff (mdl M) 𝓘(ℝ, ℝ) ∞ (fun z : Ambient M => z.2.2) :=
    (ContinuousLinearMap.snd ℝ (Fin M.dim → ℝ) ℝ).contMDiff.comp contMDiff_snd
  refine ⟨fun z => (z.1,f z,z.2.2),contMDiff_fst.prodMk (c.prodMk_space r),?_⟩
  have h : ∀ᶠ y in 𝓝 (πs D p), ∀ j i,
      g j i y = (D.frame a y).repr (X j y) i :=
    Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr (he j)
  filter_upwards [(((πs D).continuous.comp continuous_fst).continuousAt
    (x := (p,t))).eventually h] with z hz
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
  change ∑ i, g j i (πs D z.1) * coord D a z.1 i = value D (X j) z.1
  refine Eq.trans ?_ (formula a z.1 (X j)).symm
  exact Finset.sum_congr rfl fun i _ => congrArg (· * coord D a z.1 i) (hz j i)

variable {D} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def Local (D : Model M) (g : S D × I → Y) :=
  ∀ (a : M) p t, πs D p ∈ D.patch a →
    ∃ f : Ambient M → Y, ContMDiff (mdl M) 𝓘(ℝ, Y) ∞ f ∧
      ∀ᶠ z in 𝓝 (p,t), f (arg D a z) = g z

lemma approx [CompactSpace M] [CompactSpace (S D)] (f b : S D × I → Y)
    (w : S D × I → ℝ) (cf : Continuous f) (cb : Continuous b) (cw : Continuous w)
    (zero : ∀ z, w z = 0 → b z = f z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : S D × I → Y, Continuous g ∧ Local D g ∧
      ∀ z, dist (b z + w z • g z) (f z) < δ := by
  obtain ⟨J,inst,X,hX,sp⟩ := Frames.spanning M
  obtain ⟨g,cg,hg⟩ := interpolate (record D X) (record_cont D X hX)
    (record_inj D X sp) f b w cf cb cw zero hδ
  refine ⟨g ∘ record D X,cg.continuous.comp (record_cont D X hX),?_,hg⟩
  intro a p t hp
  obtain ⟨k,ck,ek⟩ := record_ext D X hX a p t hp
  exact ⟨g ∘ k,cg.comp ck,ek.mono (fun _ h => congrArg g h)⟩
end Approx
end IndexGeometry.GEO12.Support.SymbolTriples
noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec
open IndexGeometry.GEO12.SymbolSpec
open scoped Manifold ContDiff Topology unitInterval
namespace IndexGeometry.GEO12.Support.SymbolTriples
set_option maxHeartbeats 900000
namespace Approx
variable {M : Manifold} {D : Model M} {Y W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {g : S D × I → Y}

lemma Local.map (h : Local D g) (f : Y → W) (hf : ContDiff ℝ ∞ f) :
    Local D (fun z => f (g z)) := by
  intro a p t hp
  obtain ⟨k,c,e⟩ := h a p t hp
  exact ⟨f ∘ k,hf.comp_contMDiff c,e.mono fun _ i => congrArg f i⟩

lemma Local.pair (h : Local D g) {b : S D × I → W} (k : Local D b) :
    Local D (fun z => (g z,b z)) := by
  intro a p t hp
  obtain ⟨u,cu,eu⟩ := h a p t hp
  obtain ⟨v,cv,ev⟩ := k a p t hp
  exact ⟨fun z => (u z,v z),cu.prodMk_space cv,(eu.and ev).mono fun _ i => Prod.ext i.1 i.2⟩

lemma Local.add (h : Local D g) {b : S D × I → Y} (k : Local D b) :
    Local D (fun z => g z + b z) :=
  (h.pair k).map (fun z => z.1 + z.2) (contDiff_fst.add contDiff_snd)

lemma Local.mul {f b : S D × I → ℂ} (h : Local D f) (k : Local D b) :
    Local D (fun z => f z * b z) :=
  (h.pair k).map (fun z => z.1 * z.2) (contDiff_fst.mul contDiff_snd)

lemma Local.scale {f : S D × I → ℝ} (h : Local D f) (k : Local D g) :
    Local D (fun z => f z • g z) :=
  (h.pair k).map (fun z => z.1 • z.2) (contDiff_fst.smul contDiff_snd)

lemma const (D : Model M) (v : Y) : Local D (fun _ => v) :=
  fun _ _ _ _ => ⟨fun _ => v,contMDiff_const,Filter.Eventually.of_forall fun _ => rfl⟩

lemma Local.freeze (h : Local D g) (s : I) : Local D (fun z => g (z.1,s)) := by
  intro a p t hp
  obtain ⟨f,c,e⟩ := h a p s hp
  have k : ContMDiff (mdl M) 𝓘(ℝ, (Fin M.dim → ℝ)) ∞
      (fun z : Ambient M => z.2.1) :=
    (ContinuousLinearMap.fst ℝ (Fin M.dim → ℝ) ℝ).contMDiff.comp contMDiff_snd
  let l : Ambient M → Ambient M := fun z => (z.1,z.2.1,s)
  have cl : ContMDiff (mdl M) (mdl M) ∞ l :=
    contMDiff_fst.prodMk (k.prodMk_space contMDiff_const)
  have t' : Filter.Tendsto (fun z : S D × I => (z.1,s)) (𝓝 (p,t)) (𝓝 (p,s)) :=
    (continuous_fst.prodMk continuous_const).continuousAt
  exact ⟨f ∘ l,c.comp cl,t'.eventually e⟩

lemma Local.fin {n : ℕ} {f : Fin n → S D × I → ℂ} (h : ∀ i, Local D (f i)) :
    Local D (fun z => ∑ i, f i z) := by
  classical
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simpa using const D (0 : ℂ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma act {m n : ℕ} {f : S D × I → (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    {v : S D × I → Fin m → ℂ} (hf : ∀ w j, Local D (fun z => f z w j))
    (hv : ∀ i, Local D (fun z => v z i)) (j : Fin n) :
    Local D (fun z => f z (v z) j) := by
  let b := Pi.basisFun ℂ (Fin m)
  have e : (fun z => f z (v z) j) = fun z => ∑ i, v z i * f z (b i) j := by
    funext z
    have l := congrArg (fun w => f z w j) (b.sum_repr (v z))
    simpa [b,map_sum,Finset.sum_apply] using l.symm
  rw [e]
  exact Local.fin (f := fun i z => v z i * f z (b i) j) fun i =>
    (hv i).mul (hf (b i) j)

open Perturb
variable {E F : B M} (P : Summand E) (Q : Summand F)
def Entries (D : Model M) (a : S D × I → Mat P Q) :=
  ∀ v j, Local D (fun z => a z v j)

lemma local_entries {a : S D × I → Mat P Q} (ha : Local D a) : Entries P Q D a := by
  intro v j
  let e : Mat P Q →ₗ[ℝ] ℂ := {
    toFun := fun b => b v j
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  exact ha.map e e.toContinuousLinearMap.contDiff

lemma projection (D : Model M) (v : Vec P) (j : Fin P.n) :
    Local D (fun z => P.i (πs D z.1) (P.r _ v) j) := by
  intro a p t hp
  exact ⟨fun z => P.i z.1 (P.r _ v) j,
    (contMDiffOn_univ.mp (P.regular v j)).comp contMDiff_fst,Filter.Eventually.of_forall fun _ => rfl⟩

lemma project_entries {a : S D × I → Mat P Q} (ha : Entries P Q D a)
    (v : Vec P) (j : Fin Q.n) :
    Local D (fun z => Q.i (πs D z.1) (Q.r _ (a z (P.i _ (P.r (πs D z.1) v)))) j) := by
  let y := fun z : S D × I => πs D z.1
  let w := fun z => P.i (y z) (P.r _ v)
  have h := act (f := fun z => (a z).toLinearMap) (v := w) ha (projection P D v)
  exact act (f := fun z => (Q.i (y z)).comp (Q.r _)) (v := fun z => a z (w z))
    (projection Q D) h j

lemma local_time (D : Model M) : Local D (fun z => (z.2 : ℝ)) :=
  fun _ _ _ _ => ⟨fun z => z.2.2,
    (ContinuousLinearMap.snd ℝ (Fin M.dim → ℝ) ℝ).contMDiff.comp contMDiff_snd,
    Filter.Eventually.of_forall fun _ => rfl⟩

end Approx
end IndexGeometry.GEO12.Support.SymbolTriples
noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec
open IndexGeometry.GEO12.SymbolSpec
open scoped Manifold ContDiff Topology unitInterval
namespace IndexGeometry.GEO12.Support.SymbolTriples
set_option maxHeartbeats 900000
open Perturb Approx

lemma sphereCompact {M : Manifold} [CompactSpace M] (D : Model M) : CompactSpace (S D) := by
  obtain ⟨_,hc⟩ := compactPair D
  have c : IsClosed (A D) := isClosed_eq
    ((BundlePairs.norm_cont D.g).comp continuous_subtype_val) continuous_const
  exact isCompact_iff_compactSpace.mp c.isCompact

theorem smoothing : SymbolSpec.smoothing := by
  intro M h D E F P Q u
  letI := h.1
  letI := sphereCompact D
  obtain ⟨δ,hδ,k⟩ := perturb P Q u
  obtain ⟨g,cg,hg,eg⟩ := approx (D := D)
    (fun z => matrix P Q u z.1) (fun _ => 0) (fun _ => 1)
    ((matrix_cont P Q u).comp continuous_fst) continuous_const continuous_const
    (fun _ e => (one_ne_zero e).elim) hδ
  have close (p : S D) : dist (g (p,0)) (matrix P Q u p) < δ := by
    have hh := eg (p,0)
    simpa only [one_smul,zero_add] using hh
  obtain ⟨w,H,ew,h0,h1,_⟩ := k (fun p => g (p,0))
    (cg.comp (continuous_id.prodMk continuous_const)) close
  refine ⟨w,H,?_,h0,h1⟩
  intro v j
  have r := project_entries P Q (local_entries P Q (hg.freeze 0)) v j
  change Local D (fun z => Q.i _ (w.e z.1 (P.r _ v)) j)
  have e : (fun z : S D × I => Q.i _ (w.e z.1 (P.r _ v)) j) =
      fun z => Q.i (πs D z.1) (Q.r _ (g (z.1,0) (P.i _ (P.r (πs D z.1) v)))) j :=
    funext fun z => congrArg (fun b => Q.i (πs D z.1) b j) (ew z.1 (P.r _ v))
  rw [e]
  exact r

theorem representation : SymbolSpec.representation :=
  representation_of_boundary_smoothing smoothing

theorem relative : SymbolSpec.relative := by
  intro M h D E F P Q u w hu hw H ends
  letI := h.1
  letI := sphereCompact D
  obtain ⟨δ,hδ,k⟩ := perturb P Q H
  let f := matrix P Q H
  let t : S D × I → ℝ := fun z => z.2
  let s := fun z => 1 - t z
  let b := fun z => s z • matrix P Q u z.1 + t z • matrix P Q w z.1
  let r := fun z => s z * t z
  have ct : Continuous t := continuous_subtype_val.comp continuous_snd
  have cs : Continuous s := continuous_const.sub ct
  have cb : Continuous b := (cs.smul ((matrix_cont P Q u).comp continuous_fst)).add
    (ct.smul ((matrix_cont P Q w).comp continuous_fst))
  have zs (v : Mat P Q) : (0 : ℝ) • v = 0 := zero_smul ℝ v
  have eq0 (p : S D) : b (p,0) = f (p,0) := by
    change ((1 : ℝ)-0) • matrix P Q u p + (0 : ℝ) • matrix P Q w p = _
    rw [sub_zero,one_smul,zs,add_zero]
    ext v : 1
    change Q.i (πs D p) (u.e p (P.r _ v)) = Q.i (πs D p) (H.e (p,0) (P.r _ v))
    erw [ends.1 p]
    rfl
  have eq1 (p : S D) : b (p,1) = f (p,1) := by
    change ((1 : ℝ)-1) • matrix P Q u p + (1 : ℝ) • matrix P Q w p = _
    rw [sub_self,zs,one_smul,zero_add]
    ext v : 1
    change Q.i (πs D p) (w.e p (P.r _ v)) = Q.i (πs D p) (H.e (p,1) (P.r _ v))
    erw [ends.2 p]
    rfl
  have zero (z) (e : r z = 0) : b z = f z := by
    rcases z with ⟨p,l⟩
    rcases mul_eq_zero.mp e with he|he
    · have hl : l = 1 := Subtype.ext (sub_eq_zero.mp he).symm
      rw [hl]; exact eq1 p
    · have hl : l = 0 := Subtype.ext he
      rw [hl]; exact eq0 p
  obtain ⟨g,cg,hg,eg⟩ := approx f b r (matrix_cont P Q H) cb (cs.mul ct) zero hδ
  let a := fun z => b z + r z • g z
  obtain ⟨L,K,eL,h0,h1,fix⟩ := k a (cb.add ((cs.mul ct).smul cg)) eg
  have fix0 (p : S D) (l : I) : K.e ((p,0),l) = u.e p := by
    refine (fix (p,0) ?_ l).trans (ends.1 p)
    unfold a
    rw [show r (p,0) = 0 from mul_zero _,zs,add_zero]
    exact eq0 p
  have fix1 (p : S D) (l : I) : K.e ((p,1),l) = w.e p := by
    refine (fix (p,1) ?_ l).trans (ends.2 p)
    unfold a
    rw [show r (p,1) = 0 by change (1-1 : ℝ)*1 = 0; norm_num,zs,add_zero]
    exact eq1 p
  refine ⟨L,⟨fun p => (h1 (p,0)).symm.trans (fix0 p 1),
    fun p => (h1 (p,1)).symm.trans (fix1 p 1)⟩,?_,K,h0,h1,fun p l => ⟨fix0 p l,fix1 p l⟩⟩
  have lt' : Local D t := local_time D
  have ls : Local D s := lt'.map (fun z => 1 - z) (contDiff_const.sub contDiff_id)
  have lr : Local D r := (ls.pair lt').map (fun z => z.1 * z.2) (contDiff_fst.mul contDiff_snd)
  have ha : Entries P Q D a := by
    intro v j
    have hU : Local D (fun z => matrix P Q u z.1 v j) := hu v j
    have hW : Local D (fun z => matrix P Q w z.1 v j) := hw v j
    exact ((ls.scale hU).add (lt'.scale hW)).add (lr.scale (local_entries P Q hg v j))
  intro v j
  change Local D (fun z => Q.i _ (L.e z (P.r _ v)) j)
  have e : (fun z : S D × I => Q.i _ (L.e z (P.r _ v)) j) =
      fun z => Q.i (πs D z.1) (Q.r _ (a z (P.i _ (P.r (πs D z.1) v)))) j :=
    funext fun z => congrArg (fun c => Q.i (πs D z.1) c j) (eL z (P.r _ v))
  rw [e]
  exact project_entries P Q ha v j
end IndexGeometry.GEO12.Support.SymbolTriples
noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec
open IndexGeometry.GEO12.SymbolSpec
open scoped Manifold ContDiff Topology unitInterval
namespace IndexGeometry.GEO12.Support.SymbolTriples
set_option maxHeartbeats 900000
namespace Stable
open Gluing Gluing.Classification
variable {X : Type} [TopologicalSpace X] {A : Set X}
abbrev EquivOver (U V : Family X) := Identification U V (ContinuousMap.id _) (ContinuousMap.id _)

def twist (U V C H D : Family X) : EquivOver
    (whitney U (whitney (whitney (whitney V C) H) D))
    (whitney V (whitney (whitney (whitney U C) D) H)) where
  e x := {
    toFun := fun z => (z.2.1.1.1,(((z.1,z.2.1.1.2),z.2.2),z.2.1.2))
    invFun := fun z => (z.2.1.1.1,(((z.1,z.2.1.1.2),z.2.2),z.2.1.2))
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  cont := by
    intro T _ x v h
    exact ⟨h.2.1.1.1,⟨⟨⟨h.1,h.2.1.1.2⟩,h.2.2⟩,h.2.1.2⟩⟩
  back := by
    intro T _ x v h
    exact ⟨h.2.1.1.1,⟨⟨⟨h.1,h.2.1.1.2⟩,h.2.2⟩,h.2.1.2⟩⟩

def middle (U D : Family X) {V W : Family X} (i : EquivOver V W) :
    EquivOver (whitney U (whitney V D)) (whitney U (whitney W D)) where
  e x := (LinearEquiv.refl ℂ _).prodCongr ((i.e x).prodCongr (LinearEquiv.refl ℂ _))
  cont := by intro T _ x v h; exact ⟨h.1,i.cont x _ h.2.1,h.2.2⟩
  back := by intro T _ x v h; exact ⟨h.1,i.back x _ h.2.1,h.2.2⟩

def through {U V W Z : Family X} (l : EquivOver U V) (m : EquivOver V W)
    (r : EquivOver Z W) : EquivOver U Z where
  e x := (l.e x).trans ((m.e x).trans (r.e x).symm)
  cont := by intro T _ x v h; exact r.back x _ (m.cont x _ (l.cont x v h))
  back := by intro T _ x v h; exact l.back x _ (m.back x _ (r.cont x v h))

def StableIso (a b : Triple A) := ∃ (U V : Family X) (u : Presented U) (v : Presented V),
  IsRestriction (directSum a (neutral A U u)) (directSum b (neutral A V v))
    (ContinuousMap.id _) (fun _ h => h)

lemma of_ext {a b c : Triple A} (i : StableExt (directSum a c)) (j : StableExt (directSum b c)) :
    StableIso a b := by
  obtain ⟨D,d,l,hl⟩ := i
  obtain ⟨H,h,r,hr⟩ := j
  let L := middle a.F D r
  let R := middle b.F H l
  let k := twist a.F b.F c.F H D
  refine ⟨_,_,.sum (.sum (.sum b.even c.even) h) d,.sum (.sum (.sum a.even c.even) d) h,
    twist a.E b.E c.E H D,through L k R,?_⟩
  intro x z
  apply (R.e x.val).injective
  exact ((R.e x.val).apply_symm_apply _).trans (by
    change k.e x.val (a.seam.e x z.1,(r.e x.val z.2.1,z.2.2)) =
      (b.seam.e x z.2.1.1.1,(l.e x.val ((z.1,z.2.1.1.2),z.2.2),z.2.1.2))
    erw [hr x,hl x]
    rfl)

lemma of_rel [T2Space X] [CompactSpace X] (h : IsClosed A) {a b : Triple A} (e : Rel a b) :
    StableIso a b := by
  obtain ⟨z,f⟩ := total h a
  obtain ⟨w,g⟩ := total h b
  have eq := invariant e f g
  subst w
  obtain ⟨c,k⟩ := onto h (-z)
  have i := graph_add f k
  have j := graph_add g k
  rw [add_neg_cancel] at i j
  exact of_ext (detects h i) (detects h j)
end Stable
end IndexGeometry.GEO12.Support.SymbolTriples
noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec
open IndexGeometry.GEO12.SymbolSpec
open scoped Manifold ContDiff Topology unitInterval
namespace IndexGeometry.GEO12.Support.SymbolTriples
set_option maxHeartbeats 1200000
namespace Base
open Perturb
variable {M : Manifold} {E F : B M} (P : Summand E) (Q : Summand F)

abbrev Sm {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : M → Y) :=
  ContMDiff M.model 𝓘(ℝ, Y) ∞ f

lemma assemble (a : M → Mat P Q)
    (ha : ∀ v j, ScalarOn M Set.univ (fun y => a y v j)) : Sm a := by
  let b := Pi.basisFun ℂ (Fin P.n)
  let T : Mat P Q →ₗ[ℝ] (Fin P.n → Vec Q) := {
    toFun := fun t i => t (b i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hi : Function.Injective T := by
    intro t s e
    have h : t.toLinearMap = s.toLinearMap := b.ext (congrFun e)
    exact ContinuousLinearMap.ext fun w => DFunLike.congr_fun h w
  obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have c : Sm (fun y => T (a y)) := contMDiff_pi_module_iff.mpr fun i =>
    contMDiff_pi_module_iff.mpr fun j => contMDiffOn_univ.mp (ha (b i) j)
  exact (L.toContinuousLinearMap.contMDiff.comp c).congr
    fun y => (DFunLike.congr_fun hL (a y)).symm

def proj (P : Summand E) (x : M) : Mat P P :=
  ((P.i x).comp (P.r x)).toContinuousLinearMap

lemma smooth_proj : Sm (proj P) := assemble P P _ P.regular

lemma smooth_act {a : M → Mat P Q} (ha : Sm a) {v : M → Vec P} (hv : Sm v) :
    Sm (fun x => a x (v x)) := by
  let T : Mat P Q →ₗ[ℝ] (Vec P →L[ℝ] Vec Q) := {
    toFun t := t.restrictScalars ℝ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact (T.toContinuousLinearMap.contMDiff.comp ha).clm_apply hv

lemma smooth_inverse {u : Iso E F (ContinuousMap.id M)} (h : Sm (matrix P Q u)) :
    RegularMap Q P (fun x => (u.e x).symm) := by
  intro v j y _
  let A := matrix P Q u
  let B := matrix Q P (inv u)
  let C := B y
  let T : Mat P Q →ₗ[ℝ] Mat P P := {
    toFun t := C.comp t
    map_add' := by intro t r; ext w : 1; exact map_add C (t w) (r w)
    map_smul' := by intro k t; ext w : 1; exact map_smul (C.restrictScalars ℝ) k (t w) }
  let K : M → Mat P P := fun x => 1 - proj P x + T (A x)
  have ck : Sm K := (contMDiff_const.sub (smooth_proj P)).add
    (T.toContinuousLinearMap.contMDiff.comp h)
  have ky : K y = 1 := by
    ext w : 1
    change w - P.i y (P.r y w) + P.i y ((u.e y).symm
      (Q.r y (Q.i y (u.e y (P.r y w))))) = w
    erw [Q.left,LinearEquiv.symm_apply_apply,sub_add_cancel]
  have ci : ContDiffAt ℝ ∞ Ring.inverse (K y) := by
    rw [ky]
    exact contDiffAt_ringInverse ℝ (1 : (Mat P P)ˣ)
  have cg : Sm (fun x => C (proj Q x v)) :=
    (C.restrictScalars ℝ).contMDiff.comp (smooth_act Q Q (smooth_proj Q) (v := fun _ => v) contMDiff_const)
  let U : Mat P P →ₗ[ℝ] (Vec P →L[ℝ] Vec P) := {
    toFun t := t.restrictScalars ℝ
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have cc := (U.toContinuousLinearMap.contMDiff.contMDiffAt.comp y
    (ci.comp_contMDiffAt (ck y))).clm_apply (cg y)
  have cj := (ContinuousLinearMap.proj j : Vec P →L[ℝ] ℂ).contMDiff.contMDiffAt.comp y cc
  apply ContMDiffAt.contMDiffWithinAt
  apply cj.congr_of_eventuallyEq
  filter_upwards [ck.continuous.continuousAt.eventually
    (Units.isOpen.eventually_mem (show IsUnit (K y) by rw [ky]; exact isUnit_one))] with x hx
  have e : K x (B x v) = C (proj Q x v) := by
    let w := (u.e x).symm (Q.r x v)
    change P.i x w - P.i x (P.r x (P.i x w)) + C (Q.i x (u.e x (P.r x (P.i x w)))) = _
    erw [P.left,sub_self,zero_add]
    exact congrArg (fun a => C (Q.i x a)) ((u.e x).apply_symm_apply (Q.r x v))
  change B x v j = Ring.inverse (K x) (C (proj Q x v)) j
  rw [← e]
  exact congrArg (fun m : Mat P P => m (B x v) j) (Ring.inverse_mul_cancel _ hx).symm

lemma smooth [CompactSpace M] (u : Iso E F (ContinuousMap.id M)) :
    ∃ (w : BaseIso P Q) (H : Iso E F (ContinuousMap.fst : C(M × I,M))),
      (∀ x, H.e (x,0) = u.e x) ∧ (∀ x, H.e (x,1) = w.e x) := by
  obtain ⟨δ,hδ,k⟩ := perturb P Q u
  obtain ⟨a,ha⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const M.model
    (n := ⊤) (t := fun x => Metric.ball (matrix P Q u x) δ) (fun _ => convex_ball _ _) (fun x => by
      refine ⟨matrix P Q u x,?_⟩
      filter_upwards [(matrix_cont P Q u).continuousAt.eventually
        (Metric.ball_mem_nhds (matrix P Q u x) hδ)] with y hy
      exact Metric.mem_ball'.mpr hy)
  obtain ⟨w,H,e,h0,h1,_⟩ := k a a.contMDiff.continuous ha
  have cw : RegularMap P Q (fun x => w.e x) := by
    intro v j
    have c := smooth_act Q Q (smooth_proj Q)
      (smooth_act P Q a.contMDiff (smooth_act P P (smooth_proj P) (v := fun _ => v) contMDiff_const))
    apply ((contMDiff_pi_module_iff.mp c j).contMDiffOn).congr
    intro x _
    exact congrArg (fun r => Q.i x r j) (e x (P.r x v))
  exact ⟨⟨w.e,cw,smooth_inverse P Q (u := w) (assemble P Q _ cw)⟩,H,h0,h1⟩
end Base
end IndexGeometry.GEO12.Support.SymbolTriples
noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.RelativeKSpec
open IndexGeometry.GEO12.SymbolSpec
open scoped Manifold ContDiff Topology unitInterval
namespace IndexGeometry.GEO12.Support.SymbolTriples
set_option maxHeartbeats 1300000
namespace Transfer
open Perturb Approx
variable {M : Manifold} {D : Model M} {E F G : B M} {Z W : Type}
    [TopologicalSpace Z] [TopologicalSpace W] {x : C(Z,M)}

def pull (l : Iso E F x) (f : C(W,Z)) : Iso E F (x.comp f) where
  e w := l.e (f w)
  cont := by intro T _ y v hv; exact l.cont (f.comp y) v hv
  back := by intro T _ y v hv; exact l.back (f.comp y) v hv

def comp (l : Iso E F x) (r : Iso F G x) : Iso E G x where
  e z := (l.e z).trans (r.e z)
  cont := by intro T _ y v hv; exact r.cont y _ (l.cont y v hv)
  back := by intro T _ y v hv; exact l.back y _ (r.back y v hv)

def reverse (D : Model M) : C(S D × I,Ball D) :=
  (contraction D).comp ⟨fun z => (z.1.val,unitInterval.symm z.2),
    (continuous_subtype_val.comp continuous_fst).prodMk
      (unitInterval.continuous_symm.comp continuous_snd)⟩

lemma radial [CompactSpace M] (P : Summand E) (Q : Summand F) (l : Iso E F (πd D)) :
    ∃ (w : BaseIso P Q) (L : PathIso D E F),
      (∀ p : S D, L.e (p,0) = l.e p.val) ∧
      ∀ p, L.e (p,1) = w.e (πs D p) := by
  let u : Iso E F (ContinuousMap.id M) := pull l (zero D)
  obtain ⟨w,H,h0,h1⟩ := Base.smooth P Q u
  let y : C(S D × I,M) := (πs D).comp ContinuousMap.fst
  let g : C(S D × I,M × I) := y.prodMk ContinuousMap.snd
  let L : PathIso D E F :=
    comp (pull l (reverse D)) (comp (pull (inv u) y) (pull H g))
  have e (p : S D) (t : I) v : L.e (p,t) v =
      H.e (πs D p,t) ((u.e (πs D p)).symm (l.e (reverse D (p,t)) v)) := rfl
  have he (p q : Ball D) (h : p = q) : HEq (l.e p) (l.e q) := by subst q; rfl
  refine ⟨w,L,?_,?_⟩
  · intro p
    have eq : reverse D (p,0) = p.val := by
      change contraction D (p.val,unitInterval.symm 0) = _
      rw [unitInterval.symm_zero,end_eq]
    have t : l.e (reverse D (p,0)) = l.e p.val := eq_of_heq (he _ _ eq)
    ext v
    erw [e p 0,h0,t,LinearEquiv.apply_symm_apply]
    rfl
  · intro p
    have eq : reverse D (p,1) = zero D (πs D p) := by
      change contraction D (p.val,unitInterval.symm 1) = _
      rw [unitInterval.symm_one,start_eq]
      rfl
    have t : l.e (reverse D (p,1)) = u.e (πs D p) := eq_of_heq (he _ _ eq)
    ext v
    erw [e p 1,h1,t,LinearEquiv.symm_apply_apply]
    rfl

lemma change_smooth {E' F' : B M} {P : Summand E} {Q : Summand F}
    {P' : Summand E'} {Q' : Summand F'} (l : BaseIso P P') (r : BaseIso Q Q')
    {u : Seam D E' F'} (hu : SmoothSeam D P' Q' u) :
    SmoothSeam D P Q (comp (base l (πs D)) (comp u (inv (base r (πs D))))) := by
  intro v j
  let y := fun z : S D × I => πs D z.1
  let f := fun z => P'.i (y z) (l.e _ (P.r _ v))
  have hf (i) : Local D (fun z => f z i) := by
    intro a p t hp
    exact ⟨fun z => P'.i z.1 (l.e _ (P.r _ v)) i,
      (contMDiffOn_univ.mp (l.smooth v i)).comp contMDiff_fst,Filter.Eventually.of_forall fun _ => rfl⟩
  let m := fun z : S D × I => (Q'.i (y z)).comp
    ((u.e z.1).toLinearMap.comp (P'.r (y z)))
  have hm := act (f := m) (v := f) (fun w k => hu w k) hf
  let n := fun z => (Q.i (y z)).comp ((r.e _).symm.toLinearMap.comp (Q'.r _))
  have hn (w i) : Local D (fun z => n z w i) := by
    intro a p t hp
    exact ⟨fun z => Q.i z.1 ((r.e _).symm (Q'.r _ w)) i,
      (contMDiffOn_univ.mp (r.back w i)).comp contMDiff_fst,Filter.Eventually.of_forall fun _ => rfl⟩
  have h := act (f := n) (v := fun z => m z (f z)) hn hm j
  have eq (z : S D × I) : n z (m z (f z)) j =
      Q.i (y z) ((r.e _).symm (u.e z.1 (l.e _ (P.r _ v)))) j := by
    change Q.i (y z) ((r.e _).symm (Q'.r _ (Q'.i _ (u.e z.1
      (P'.r _ (P'.i _ (l.e _ (P.r _ v)))))))) j = _
    erw [P'.left,Q'.left]
  rw [show (fun z => n z (m z (f z)) j) = _ from funext eq] at h
  exact h

def transport {U V : Family Z}
    (l : Identification U (single E) (ContinuousMap.id _) x)
    (r : Identification V (single F) (ContinuousMap.id _) x)
    (k : Stable.EquivOver U V) : Iso E F x where
  e z := (l.e z).symm.trans ((k.e z).trans (r.e z))
  cont := by intro T _ y v hv; exact r.cont y _ (k.cont y _ (l.back y v hv))
  back := by intro T _ y v hv; exact l.cont y _ (k.back y _ (r.back y v hv))

lemma transfer {a b : Symbol D} {t w : Triple (A D)} (ht : Realizes a t) (hw : Realizes b w)
    (e : IsRestriction t w (ContinuousMap.id _) (fun _ h => h)) :
    ∃ (l : Iso a.even b.even (πd D)) (r : Iso a.odd b.odd (πd D)),
      ∀ p : S D, ∀ v, r.e p.val (a.u.e p v) = b.u.e p (l.e p.val v) := by
  obtain ⟨i,j,hi⟩ := ht
  obtain ⟨k,m,hk⟩ := hw
  obtain ⟨l,r,hr⟩ := e
  refine ⟨transport i k l,transport j m r,?_⟩
  intro p v
  obtain ⟨z,rfl⟩ := (i.e p.val).surjective v
  change m.e p.val (r.e p.val ((j.e p.val).symm (a.u.e p (i.e p.val z)))) =
    b.u.e p (k.e p.val (l.e p.val ((i.e p.val).symm (i.e p.val z))))
  erw [← hi p z,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,hr p z]
  exact hk p _

lemma connect (h : Closed M) (a b : Symbol D)
    (l : Iso a.even b.even (πd D)) (r : Iso a.odd b.odd (πd D))
    (e : ∀ p : S D, ∀ v, r.e p.val (a.u.e p v) = b.u.e p (l.e p.val v)) :
    ∃ (i : BaseIso a.P b.P) (j : BaseIso a.Q b.Q)
      (H : PathIso D a.even a.odd), SmoothPath D a.P a.Q H ∧
      (∀ p, H.e (p,0) = a.u.e p) ∧
      ∀ p v, j.e _ (H.e (p,1) v) = b.u.e p (i.e _ v) := by
  letI := h.1
  obtain ⟨i,L,l0,l1⟩ := radial a.P b.P l
  obtain ⟨j,R,r0,r1⟩ := radial a.Q b.Q r
  let H : PathIso D a.even a.odd :=
    comp L (comp (pull b.u ContinuousMap.fst) (inv R))
  let u := comp (base i (πs D)) (comp b.u (inv (base j (πs D))))
  have hu : SmoothSeam D a.P a.Q u := change_smooth i j b.smooth
  have eh : Ends D H a.u u := by
    constructor
    · intro p
      ext v
      change (R.e (p,0)).symm (b.u.e p (L.e (p,0) v)) = _
      erw [l0 p,r0 p,← e p v,LinearEquiv.symm_apply_apply]
      rfl
    · intro p
      ext v
      change (R.e (p,1)).symm (b.u.e p (L.e (p,1) v)) =
        (j.e (πs D p)).symm (b.u.e p (i.e _ v))
      erw [l1 p,r1 p]
      rfl
  obtain ⟨K,ek,sk,_⟩ := relative h D a.P a.Q a.u u a.smooth hu H eh
  refine ⟨i,j,K,sk,ek.1,?_⟩
  intro p v
  erw [ek.2 p]
  exact (j.e _).apply_symm_apply _

lemma unit (h : Closed M) {U : Family (Ball D)} (d : Presented U) :
    ∃ a : Symbol D, Identity a ∧ Realizes a (neutral (A D) U d) := by
  letI := h.1
  obtain ⟨ht,hc⟩ := compactPair D
  obtain ⟨E,⟨l⟩⟩ := descend D d
  obtain ⟨P⟩ := bundles h E
  let i : BaseIso P P := ⟨fun _ => LinearEquiv.refl _ _,P.regular,P.regular⟩
  have s : SmoothSeam D P P (base i (πs D)) := projection P D
  exact ⟨⟨E,E,P,P,base i (πs D),s⟩,⟨i,fun _ => rfl⟩,l,l,fun _ _ => rfl⟩

lemma reverse_rel (h : Closed M) {a b : Symbol D} {t w : Triple (A D)}
    (ht : Realizes a t) (hw : Realizes b w) (e : Rel t w) : Equivalent a b := by
  letI := h.1
  obtain ⟨hT,hC⟩ := compactPair D
  have c : IsClosed (A D) := isClosed_eq
    ((BundlePairs.norm_cont D.g).comp continuous_subtype_val) continuous_const
  obtain ⟨U,V,u,v,k⟩ := Stable.of_rel c e
  obtain ⟨p,hp,rp⟩ := unit (D := D) h u
  obtain ⟨q,hq,rq⟩ := unit (D := D) h v
  obtain ⟨l,r,hr⟩ := transfer (sum_realizes ht rp (sums a p))
    (sum_realizes hw rq (sums b q)) k
  exact ⟨p,q,_,_,hp,hq,sums a p,sums b q,connect h _ _ l r hr⟩
end Transfer

theorem relations : SymbolSpec.relations := by
  intro M h D
  refine ⟨fun a => ⟨_,realize D a.u⟩,fun a b => ⟨_,sums a b⟩,
    fun _ _ _ _ _ ht hw => sum_realizes ht hw,
    fun _ _ _ _ ht hw => ⟨Transfer.reverse_rel h ht hw,equivalent_rel ht hw⟩,?_⟩
  rintro a t ht ⟨k,e⟩
  obtain ⟨b,hb,rb⟩ := Transfer.unit (D := D) h t.odd
  exact ⟨b,hb,Transfer.reverse_rel h ht rb (elementary ht k e)⟩
end IndexGeometry.GEO12.Support.SymbolTriples
