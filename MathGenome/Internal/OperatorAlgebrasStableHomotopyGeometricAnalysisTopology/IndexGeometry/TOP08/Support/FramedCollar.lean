import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace IndexGeometry.TOP08.FramedCollar
open FramedCollarSpec
open FramedSumSpec IndexGeometry.TOP08.Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X}
  {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} {S : FramedSumSpec.Sphere P} {h : P.dim + P.dim = R.M.dim}
theorem rim_injective (S : FramedSumSpec.Sphere P) : Function.Injective S.rim := by
  have unit (x : P) : ∑ i, (S.radial x i)^2 = 1 :=
    show S.radial x ∈ {v : E (P.dim+1) | ∑ i, (v i)^2 = 1} from
      S.onto ▸ Set.mem_range_self x
  have nz (x : P) : 0 < ‖S.radial x‖ := by
    apply norm_pos_iff.mpr
    intro e
    have := unit x
    simp [e] at this
  intro x y hxy
  have e := congrArg Subtype.val hxy
  rw [S.coord,S.coord] at e
  have eqn := congrArg (fun v : E (P.dim+1) => ∑ i, (v i)^2) e
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,unit,mul_one] at eqn
  have eq : ‖S.radial x‖⁻¹ = ‖S.radial y‖⁻¹ := by
    nlinarith [inv_pos.mpr (nz x),inv_pos.mpr (nz y)]
  rw [eq] at e
  exact S.emb.injective (smul_right_injective _ (inv_ne_zero (nz y).ne') e)

abbrev Wall (k : ℕ) := {p : Time × Disk k // p.1 = 0 ∨ ‖p.2.val‖ = 1}

theorem retract_wall (k : ℕ) :
    ∃ r : C(Time × Disk k, Wall k), ∀ p : Wall k, r p.val = p := by
  let d := fun p : Time × Disk k => max (1 - p.1.val / 2) ‖p.2.val‖
  have hd : Continuous d := by unfold d; fun_prop
  have lo (p : Time × Disk k) : 1 - p.1.val / 2 ≤ d p := le_max_left _ _
  have hi (p : Time × Disk k) : d p ≤ 1 := by
    exact max_le (by linarith [p.1.property.1]) (by simpa only [Metric.mem_closedBall,dist_zero_right] using p.2.property)
  have pos (p : Time × Disk k) : 0 < d p := by linarith [lo p,p.1.property.2]
  let t := fun p : Time × Disk k => 2 - (2-p.1.val) / d p
  let y := fun p : Time × Disk k => (d p)⁻¹ • p.2.val
  have ct : Continuous t := continuous_const.sub
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div hd
      (fun p => (pos p).ne'))
  have cy : Continuous y := (hd.inv₀ (fun p => (pos p).ne')).smul
    (continuous_subtype_val.comp continuous_snd)
  have ht (p) : t p ∈ unitInterval := by
    unfold t
    constructor
    · exact sub_nonneg.mpr ((div_le_iff₀ (pos p)).mpr (by linarith [lo p]))
    · have aux : 1 ≤ (2-p.1.val) / d p :=
        (le_div_iff₀ (pos p)).mpr (by linarith [hi p,p.1.property.2])
      linarith
  have ny (p) : ‖y p‖ = ‖p.2.val‖ / d p := by
    simp [y,norm_smul,Real.norm_eq_abs,abs_of_pos (pos p),div_eq_inv_mul]
  have hy (p) : y p ∈ Metric.closedBall (0 : E (k+1)) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,ny,div_le_iff₀ (pos p),one_mul]
    exact le_max_right _ _
  let f : Time × Disk k → Time × Disk k := fun p => (⟨t p,ht p⟩,⟨y p,hy p⟩)
  have cf : Continuous f := (ct.subtype_mk ht).prodMk (cy.subtype_mk hy)
  have wall (p) : (f p).1 = 0 ∨ ‖(f p).2.val‖ = 1 := by
    rcases le_total ‖p.2.val‖ (1 - p.1.val / 2) with l|l
    · left
      apply Subtype.ext
      change 2 - (2-p.1.val) / d p = 0
      rw [sub_eq_zero,eq_div_iff (pos p).ne',show d p = _ from max_eq_left l]
      ring
    · right
      change ‖y p‖ = 1
      rw [ny,div_eq_iff (pos p).ne',one_mul]
      exact (max_eq_right l).symm
  refine ⟨⟨fun p => ⟨f p,wall p⟩,cf.subtype_mk wall⟩,fun p => ?_⟩
  have eq : d p.val = 1 := by
    apply le_antisymm (hi _)
    rcases p.property with z|z
    · simpa [z] using lo p.val
    · exact le_trans z.ge (show ‖p.val.2.val‖ ≤ d p.val from le_max_right _ _)
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · change 2 - (2-p.val.1.val) / d p.val = p.val.1.val
    rw [eq]; ring
  · change (d p.val)⁻¹ • p.val.2.val = p.val.2.val
    simp [eq]

/-- The two parametrizations cover the bottom and the side of the disk
cylinder. Compactness gives the quotient topology on this union. -/
theorem extend_disk {Y : Type} [TopologicalSpace Y] (S : FramedSumSpec.Sphere P)
    (a : C(Disk P.dim,Y)) (g : C(Time × P,Y)) (seam : ∀ x, a (S.rim x) = g (0,x)) :
    ∃ F : C(Wall P.dim,Y),
      (∀ w, w.val.1 = 0 → F w = a w.val.2) ∧
      ∀ w x, w.val.2 = S.rim x → F w = g (w.val.1,x) := by
  let : CompactSpace P := S.closed.1
  have norm (x : P) : ‖(S.rim x).val‖ = 1 := by
    have hx : S.rim x ∈ Set.range S.rim := Set.mem_range_self x
    rw [S.boundary] at hx
    exact hx
  let bot : Disk P.dim → Wall P.dim := fun y => ⟨(0,y),Or.inl rfl⟩
  let side : Time × P → Wall P.dim := fun p => ⟨(p.1,S.rim p.2),Or.inr (norm _)⟩
  let q : C(Disk P.dim ⊕ (Time × P), Wall P.dim) :=
    ⟨Sum.elim bot side, (show Continuous bot by unfold bot; fun_prop).sumElim
      (show Continuous side by unfold side; fun_prop)⟩
  have sur : Function.Surjective q := by
    rintro ⟨⟨t,y⟩,ht|hy⟩
    · change t = 0 at ht
      subst t
      exact ⟨.inl y,rfl⟩
    · have mem : y ∈ Set.range S.rim := by rw [S.boundary]; exact hy
      obtain ⟨x,rfl⟩ := mem
      exact ⟨.inr (t,x),rfl⟩
  have hq := Topology.IsQuotientMap.of_surjective_continuous sur q.continuous
  let f : C(Disk P.dim ⊕ (Time × P),Y) :=
    ⟨Sum.elim a g,a.continuous.sumElim g.continuous⟩
  have glue (y : Disk P.dim) (p : Time × P) (e : bot y = side p) : a y = g p := by
    obtain ⟨t,x⟩ := p
    have eq : ((0 : Time),y) = (t,S.rim x) := congrArg Subtype.val e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact seam x
  have hf : Function.FactorsThrough f q := by
    rintro (y|p) (z|u) he
    · exact congrArg a (congrArg (fun w : Wall P.dim => w.val.2) he)
    · exact glue y u he
    · exact (glue z p he.symm).symm
    · exact congrArg g (Prod.ext (congrArg (fun w : Wall P.dim => w.val.1) he)
        (rim_injective S (congrArg (fun w : Wall P.dim => w.val.2) he)))
  have hqf (z) : hq.lift f hf (q z) = f z :=
    DFunLike.congr_fun (hq.lift_comp f hf) z
  refine ⟨hq.lift f hf,?_,?_⟩
  · rintro ⟨⟨t,y⟩,hw⟩ ht
    change t = 0 at ht
    subst t
    exact hqf (.inl y)
  · rintro ⟨⟨t,y⟩,hw⟩ x hy
    change y = S.rim x at hy
    subst y
    exact hqf (.inr (t,x))

/-- Test continuity after pulling the two closed faces back to any parameter space. -/
lemma wall_test {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (S : FramedSumSpec.Sphere P) (p : C(Y, Wall P.dim)) (f : Y → Z)
    (hb : ∀ (U : Set Y), (∀ u : U, (p u.val).val.1 = 0) → Continuous fun u : U => f u.val)
    (hs : ∀ (U : Set Y) (x : C(U,P)), (∀ u : U, (p u.val).val.2 = S.rim (x u)) →
      Continuous fun u : U => f u.val) : Continuous f := by
  let : CompactSpace P := S.closed.1
  let B := {y | (p y).val.1 = 0}
  let D := {y | ‖(p y).val.2.val‖ = 1}
  have cb : IsClosed B := isClosed_eq (by fun_prop) continuous_const
  have cd : IsClosed D := isClosed_eq (by fun_prop) continuous_const
  have fb : ContinuousOn f B := continuousOn_iff_continuous_domRestrict.mpr (hb B fun u => u.property)
  have fd : ContinuousOn f D := by
    have mem (u : D) : (p u.val).val.2 ∈ Set.range S.rim := by
      rw [S.boundary]; exact u.property
    choose x hx using mem
    have cx : Continuous x := by
      apply (S.rim.continuous.isClosedEmbedding (rim_injective S)).isEmbedding.continuous_iff.mpr
      exact (show Continuous fun u : D => (p u.val).val.2 by fun_prop).congr fun u => (hx u).symm
    exact continuousOn_iff_continuous_domRestrict.mpr (hs D ⟨x,cx⟩ fun u => (hx u).symm)
  apply continuousOn_univ.mp
  exact (fb.union_of_isClosed fd cb cd).mono fun y _ => (p y).property

def polar (S : FramedSumSpec.Sphere P) (x : P) :
    E P.dim × ℝ →ₗ[ℝ] E (P.dim+1) where
  toFun p := NormalSpec.derivative P S.radial x p.1 + p.2 • S.radial x
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
  map_smul' r p := by simp [smul_add, mul_smul]

variable {e : Sheet S R b h}

lemma polar_bij (e : Sheet S R b h) (x : P) : Function.Bijective (polar S x) := by
  obtain ⟨j,T,_,ht⟩ := e.extension
  have he : HEq (0 : (NormalSpec.stabilized A R.b.extra).Fiber (e.fill (S.rim x)))
      (R.b.iso (baseMap e.lift x) 0) := by
    rw [map_zero]
    have hz := e.edge x
    generalize e.fill (S.rim x) = z at hz ⊢
    subst z; rfl
  have inj : Function.Injective (polar S x) := by
    rintro ⟨w,t⟩ ⟨u,s⟩ heq
    have eq := congrArg (fun l => (T (S.rim x) (l,0,0,0)).2.1) heq
    change (T _ (NormalSpec.derivative P S.radial x w + t • S.radial x,0,0,0)).2.1 =
      (T _ (NormalSpec.derivative P S.radial x u + s • S.radial x,0,0,0)).2.1 at eq
    rw [ht x w t 0 0 0 0 he,ht x u s 0 0 0 0 he] at eq
    change t = s at eq
    subst s
    exact Prod.ext (S.regular x (add_right_cancel (show
      NormalSpec.derivative P S.radial x w + t • S.radial x =
      NormalSpec.derivative P S.radial x u + t • S.radial x from heq))) rfl
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := polar S x) (by simp [Module.finrank_prod])).mp inj⟩

def coords (e : Sheet S R b h) (x : P) :=
  (LinearEquiv.ofBijective (polar S x) (polar_bij e x)).symm

open Bundle in
lemma coords_cont (e : Sheet S R b h) {Y : Type} [TopologicalSpace Y]
    (x : C(Y,P)) (l : C(Y,E (P.dim+1))) :
    Continuous (fun y => (⟨x y,(coords e (x y) (l y)).1⟩ : TangentBundle P.model P)) ∧
    Continuous (fun y => (coords e (x y) (l y)).2) := by
  suffices Continuous (fun y =>
      ((⟨x y,(coords e (x y) (l y)).1⟩ : TangentBundle P.model P),
        (coords e (x y) (l y)).2)) from ⟨this.fst,this.snd⟩
  apply continuous_iff_continuousAt.mpr
  intro y
  let t := trivializationAt (E P.dim) (TangentSpace P.model) (x y)
  let U := x ⁻¹' t.baseSet
  apply ContinuousOn.continuousAt _ ((t.open_baseSet.preimage x.continuous).mem_nhds
    (show y ∈ U from FiberBundle.mem_baseSet_trivializationAt (E P.dim) (TangentSpace P.model) (x y)))
  rw [continuousOn_iff_continuous_domRestrict]
  let B (u : U) := (t.continuousLinearEquivAt ℝ (x u.val) u.property).symm
  let L (u : U) := ((B u).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (coords e (x u.val)).symm.toContinuousLinearEquiv
  have cx : Continuous fun u : U => x u.val := x.continuous.comp continuous_subtype_val
  have lift (v : U → E P.dim) (cv : Continuous v) :
      Continuous fun u : U => (⟨x u.val,B u (v u)⟩ : TangentBundle P.model P) := by
    have c := t.continuousOn_symm.comp_continuous (cx.prodMk cv)
      (fun u => ⟨u.property,trivial⟩)
    apply c.congr
    intro u
    dsimp [B]
    rw [Trivialization.symm_continuousLinearEquivAt_eq,Trivialization.symmL_apply _ u.property]
  have cl : Continuous fun u => (L u).toContinuousLinearMap := by
    apply continuous_clm_apply.mpr
    intro v
    exact (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E (P.dim+1))).continuous.snd.comp
      (S.smooth.continuous_tangentMap (by simp))).comp (lift (fun _ => v.1) continuous_const)).add
      ((continuous_const (y := v.2)).smul (S.smooth.continuous.comp cx))
  have ci : Continuous fun u => (L u).symm.toContinuousLinearMap := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have c := (contDiffAt_map_inverse (n := 1) (L u)).continuousAt.comp
      (f := fun w => (L w).toContinuousLinearMap) cl.continuousAt
    simpa only [Function.comp_def,ContinuousLinearMap.inverse_equiv] using c
  have cv := ci.clm_apply (l.continuous.comp continuous_subtype_val)
  apply ((lift _ cv.fst).prodMk cv.snd).congr
  intro u
  change ((⟨x u.val, B u ((B u).symm _)⟩ : TangentBundle P.model P),_) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

abbrev V (R : NormalMapSpec.Representative m A) := NormalSpec.stabilized A R.b.extra
abbrev Iso (R : NormalMapSpec.Representative m A) (k j : ℕ) (x : X) :=
  (E (k+1) × E k × (V R).Fiber x × E j) ≃ₗ[ℝ] (E R.b.ambient × ℝ × E j)
abbrev Data (R : NormalMapSpec.Representative m A) (k j : ℕ) := Σ x : X, Iso R k j x

def Good {Y : Type} [TopologicalSpace Y] {k j : ℕ} (F : Y → Data R k j) : Prop :=
  ∀ (v : ∀ y, (V R).Fiber (F y).1),
    Continuous (fun y => (V R).point (F y).1 (v y)) →
    ∀ (l : C(Y,E (k+1))) (r : C(Y,E k)) (z : C(Y,E j)),
      Continuous fun y => (F y).2 (l y,r y,v y,z y)

lemma good_wall {j : ℕ} (S : FramedSumSpec.Sphere P)
    (F : Wall P.dim → Data R P.dim j)
    (a : Disk P.dim → Data R P.dim j) (g : Time × P → Data R P.dim j)
    (ha : ∀ w, w.val.1 = 0 → F w = a w.val.2)
    (hg : ∀ w x, w.val.2 = S.rim x → F w = g (w.val.1,x))
    (ca : ∀ (Y : Type) [TopologicalSpace Y] (p : C(Y,Disk P.dim)), Good (a ∘ p))
    (cg : ∀ (Y : Type) [TopologicalSpace Y] (p : C(Y,Time × P)), Good (g ∘ p))
    {Y : Type} [TopologicalSpace Y] (p : C(Y, Wall P.dim)) : Good (F ∘ p) := by
  intro v cv l r z
  apply wall_test S p
  · intro U hu
    let q : C(U,Disk P.dim) := ⟨fun u => (p u.val).val.2, by fun_prop⟩
    have hq : Good (fun u : U => F (p u.val)) := by
      rw [show (fun u : U => F (p u.val)) = a ∘ q from funext fun u => ha _ (hu u)]
      exact ca _ q
    exact hq (fun u => v u.val) (cv.comp continuous_subtype_val)
      ⟨_,l.continuous.comp continuous_subtype_val⟩
      ⟨_,r.continuous.comp continuous_subtype_val⟩ ⟨_,z.continuous.comp continuous_subtype_val⟩
  · intro U x hx
    let q : C(U,Time × P) := ⟨fun u => ((p u.val).val.1,x u), by fun_prop⟩
    have hq : Good (fun u : U => F (p u.val)) := by
      rw [show (fun u : U => F (p u.val)) = g ∘ q from funext fun u => hg _ _ (hx u)]
      exact cg _ q
    exact hq (fun u => v u.val) (cv.comp continuous_subtype_val)
      ⟨_,l.continuous.comp continuous_subtype_val⟩
      ⟨_,r.continuous.comp continuous_subtype_val⟩ ⟨_,z.continuous.comp continuous_subtype_val⟩

def rearrange {U W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    (k j : ℕ) : ((U × ℝ) × E k × W × E j) ≃ₗ[ℝ] (((U × E k) × W) × ℝ × E j) where
  toFun p := (((p.1.1,p.2.1),p.2.2.1),p.1.2,p.2.2.2)
  invFun p := ((p.1.1.1,p.2.1),p.1.1.2,p.1.2,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def frameIso (D : Deformation e) (p : Time × P) :
    (E P.dim × E P.dim) ≃ₗ[ℝ] E R.M.dim :=
  LinearEquiv.ofBijective {
    toFun q := derivative (slice D.H p.1) p.2 q.1 + ∑ i, q.2 i • D.N i p
    map_add' u v := by
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]
      abel
    map_smul' t u := by
      simp [smul_add,Finset.smul_sum,mul_smul] } ((D.framed p.1).2 p.2)

variable {j : ℕ}

def Match (S : FramedSumSpec.Sphere P) (f : C(P,Total b)) (N : Fin P.dim → P → E R.M.dim)
    (x : P) (d : Data R P.dim j) : Prop :=
  ∀ (w : Tangent P x) (t : ℝ) (r : E P.dim)
    (v : NormalSpec.normal R.M R.b.emb (baseMap f x)) (z : E j)
    (u : (V R).Fiber d.1), HEq u (R.b.iso (baseMap f x) v) →
      d.2 (polar S x (w,t),r,u,z) =
        (NormalSpec.derivative R.M R.b.emb (baseMap f x)
          (derivative f x w + ∑ i, r i • N i x) + v.val,t,z)

lemma match_unique (e : Sheet S R b h) (x : P) (d d' : Data R P.dim j)
    (hd : d.1 = R.f (baseMap e.lift x)) (hd' : d'.1 = R.f (baseMap e.lift x))
    (a : Match S e.lift e.N x d) (a' : Match S e.lift e.N x d') : d = d' := by
  obtain ⟨y,T⟩ := d
  obtain ⟨y',T'⟩ := d'
  change y = _ at hd
  change y' = _ at hd'
  subst y y'
  congr 1
  apply LinearEquiv.ext
  rintro ⟨l,r,u,z⟩
  obtain ⟨⟨w,t⟩,rfl⟩ := (polar_bij e x).2 l
  obtain ⟨v,rfl⟩ := (R.b.iso (baseMap e.lift x)).surjective u
  exact (a w t r v z _ HEq.rfl).trans (a' w t r v z _ HEq.rfl).symm

abbrev SplitIso (R : NormalMapSpec.Representative m A) (y : R.M) :=
  (Tangent R.M y × NormalSpec.normal R.M R.b.emb y) ≃ₗ[ℝ] E R.b.ambient

variable (L : ∀ y : R.M, SplitIso R y)

def side (D : Deformation e) (j : ℕ) (p : Time × P) : Data R P.dim j :=
  let y := down (D.H p)
  let B := ((frameIso D p).prodCongr (R.b.iso y).symm).trans (L y)
  ⟨R.f y, ((coords e p.2).prodCongr (LinearEquiv.refl ℝ _)).trans
    ((rearrange P.dim j).trans (B.prodCongr (LinearEquiv.refl ℝ _)))⟩

variable (hL : ∀ y a v, L y (a,v) = NormalSpec.derivative R.M R.b.emb y a + v.val)

include hL in
lemma side_match (D : Deformation e) (j : ℕ) (p : Time × P) :
    Match S (slice D.H p.1) (fun i x => D.N i (p.1,x)) p.2 (side L D j p) := by
  intro w t r v z u hu
  have eq : u = R.b.iso (down (D.H p)) v := eq_of_heq hu
  subst u
  let y := down (D.H p)
  change (L y (frameIso D p ((coords e p.2 (polar S p.2 (w,t))).1,r),
    (R.b.iso y).symm (R.b.iso y v)), (coords e p.2 (polar S p.2 (w,t))).2,z) = _
  have hc : coords e p.2 (polar S p.2 (w,t)) = (w,t) :=
    (coords e p.2).apply_symm_apply _
  rw [hc,LinearEquiv.symm_apply_apply,hL]
  rfl

include hL in
lemma seam (D : Deformation e) (x : P) (d : Data R P.dim j)
    (hd : d.1 = R.f (baseMap e.lift x)) (ha : Match S e.lift e.N x d) :
    d = side L D j (0,x) := by
  refine match_unique e x _ _ hd ?_ ha ?_
  · change R.f (baseMap (slice D.H 0) x) = _
    rw [D.start]
  · have hm := side_match L hL D j (0,x)
    change Match S (slice D.H 0) (fun i y => D.N i (0,y)) x _ at hm
    rw [D.start,show (fun i y => D.N i (0,y)) = e.N from funext fun i => funext (D.initial i)] at hm
    exact hm

lemma down_cont [ConnectedSpace R.M] (b : R.M) : Continuous (down (b := b)) :=
  (P202.Topology.covering_to_library (((Covering.manifold R.M.model R.M).2.2.2 b).2.1.1)).continuous

include hL in
lemma side_good [ConnectedSpace R.M] (D : Deformation e) (j : ℕ)
    (Y : Type) [TopologicalSpace Y] (p : C(Y,Time × P)) :
    Good (side L D j ∘ p) := by
  intro v cv l r z
  let x : C(Y,P) := ⟨fun u => (p u).2,p.continuous.snd⟩
  let y := fun u => down (D.H (p u))
  have cy : Continuous y := (down_cont b).comp (D.H.continuous.comp p.continuous)
  have cn : Continuous fun u => ((R.b.iso (y u)).symm (v u)).val :=
    R.b.inverse.comp ((TOP05.Transport.pull_cont (V R) R.f y cy v).mpr cv)
  obtain ⟨ct,cr⟩ := coords_cont e x l
  let T := fun q : TangentBundle R.M.model R.M =>
    NormalSpec.derivative R.M R.b.emb q.proj q.2
  have cT : Continuous T :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E R.b.ambient)).continuous.snd.comp
      (R.b.regular.1.continuous_tangentMap (by simp))
  have cw := cT.comp (D.spatial.comp (p.continuous.fst.prodMk ct))
  have cm : Continuous fun u => ∑ i, r u i •
      NormalSpec.derivative R.M R.b.emb (y u) (D.N i (p u)) := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp r.continuous).smul (cT.comp ((D.columns i).comp p.continuous))
  apply (((cw.add cm).add cn).prodMk (cr.prodMk z.continuous)).congr
  intro u
  change (_,_,_) = (L (y u) (derivative (slice D.H (p u).1) (x u)
    (coords e (x u) (l u)).1 + ∑ i, r u i • D.N i (p u),
    (R.b.iso (y u)).symm (v u)), (coords e (x u) (l u)).2,z u)
  rw [hL,map_add,map_sum]
  simp only [map_smul]
  rfl

/-- Use the same retraction for the core and the comparison. The induced
topology here tracks only the base. Good supplies the joint continuity
of evaluation on vectors, checked separately on both closed faces. -/
lemma endpoint [ConnectedSpace R.M] (D : Deformation e) :
    ∃ c : Sheet S R b h, c.lift = slice D.H 1 ∧
      (∀ i x, c.N i x = D.N i (1,x)) ∧ Related c.toCore e.toCore := by
  let : CompactSpace R.M := R.compact
  choose L hL using ((NormalBundles.ambient R.M).2 _ R.b.emb R.b.regular).2
  obtain ⟨j,T,ct,ht⟩ := e.extension
  let : TopologicalSpace (Data R P.dim j) := TopologicalSpace.induced Sigma.fst inferInstance
  let a : C(Disk P.dim,Data R P.dim j) :=
    ⟨fun y => ⟨e.fill y,T y⟩, continuous_induced_rng.mpr e.fill.continuous⟩
  let g : C(Time × P,Data R P.dim j) :=
    ⟨side L D j, continuous_induced_rng.mpr
      (R.f.continuous.comp ((down_cont b).comp D.H.continuous))⟩
  obtain ⟨F,ha,hg⟩ := extend_disk S a g (fun x =>
    seam L hL D x (a (S.rim x)) (e.edge x) (ht x))
  obtain ⟨ρ,hρ⟩ := retract_wall P.dim
  let K : C(Time × Disk P.dim,X) :=
    ⟨fun p => (F (ρ p)).1, continuous_induced_rng.mp (F.continuous.comp ρ.continuous)⟩
  have bottom (y : Disk P.dim) : K (0,y) = e.fill y := by
    let w : Wall P.dim := ⟨(0,y),Or.inl rfl⟩
    change (F (ρ w.val)).1 = _
    rw [hρ,ha w rfl]
    rfl
  have edge (t : Time) (x : P) : F (ρ (t,S.rim x)) = g (t,x) := by
    have hn : ‖(S.rim x).val‖ = 1 := by
      have hx : S.rim x ∈ Set.range S.rim := Set.mem_range_self x
      rw [S.boundary] at hx
      exact hx
    let w : Wall P.dim := ⟨(t,S.rim x),Or.inr hn⟩
    change F (ρ w.val) = _
    rw [hρ,hg w x rfl]
  have he (t : Time) (x : P) : K (t,S.rim x) = R.f (down (D.H (t,x))) :=
    congrArg Sigma.fst (edge t x)
  let c : Core S R b := {
    lift := slice D.H 1
    fill := ⟨fun y => K (1,y), by fun_prop⟩
    edge := he 1 }
  have ext : Extends c (fun i x => D.N i (1,x)) := by
    refine ⟨j,fun y => (F (ρ (1,y))).2,?_,?_⟩
    · intro Y _ p
      exact good_wall S F a g ha hg ct (side_good L hL D j)
        (Y := Y) ⟨fun y => ρ (1,p y),by fun_prop⟩
    · intro x
      change Match S (slice D.H 1) (fun i y => D.N i (1,y)) x (F (ρ (1,S.rim x)))
      rw [edge]
      exact side_match L hL D j (1,x)
  let H : e.lift.Homotopy c.lift :=
    ⟨D.H,fun x => DFunLike.congr_fun D.start x,fun _ => rfl⟩
  let J : e.fill.Homotopy c.fill := ⟨K,bottom,fun _ => rfl⟩
  exact ⟨⟨c,fun _ ⟨x,hx⟩ => D.inside ⟨(1,x),hx⟩,D.immersed 1,_,D.framed 1,
    D.oriented,ext,D.transverse,D.simple⟩,rfl,fun _ _ => rfl,H.symm,J.symm,
    fun t x => he (unitInterval.symm t) x⟩

lemma related_trans {a c d : Core S R b} (ha : Related a c) (hc : Related c d) :
    Related a d := by
  obtain ⟨H,K,hk⟩ := ha
  obtain ⟨J,L,hl⟩ := hc
  refine ⟨H.trans J,K.trans L,fun t x => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply,ContinuousMap.Homotopy.trans_apply]
  dsimp only
  split <;> [exact hk _ x; exact hl _ x]

def splice {Y Z : Type} (f g : Time × Y → Z) (p : Time × Y) :=
  if p.1.val ≤ 1/2 then f (Set.projIcc 0 1 zero_le_one (2*p.1.val),p.2)
  else g (Set.projIcc 0 1 zero_le_one (2*p.1.val-1),p.2)

lemma splice_zero {Y Z : Type} (f g : Time × Y → Z) (x : Y) :
    splice f g (0,x) = f (0,x) := by norm_num [splice]

lemma splice_one {Y Z : Type} (f g : Time × Y → Z) (x : Y) :
    splice f g (1,x) = g (1,x) := by norm_num [splice]

lemma splice_cont {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f g : Time × Y → Z} (cf : Continuous f) (cg : Continuous g)
    (hfg : ∀ x, f (1,x) = g (0,x)) : Continuous (splice f g) := by
  unfold splice
  refine continuous_if_le (by fun_prop) continuous_const
    (cf.comp (by fun_prop)).continuousOn (cg.comp (by fun_prop)).continuousOn ?_
  intro p hp
  change p.1.val = 1/2 at hp
  norm_num [hp,hfg]

theorem transport : transportType := by
  intro X A m R _ b P S h a e g neg hp D
  obtain ⟨c,hc,hn,rel⟩ := endpoint D
  refine ⟨c,hc,hn,?_,rel⟩
  obtain ⟨⟨d,f,s,hd,hf,hu,hs⟩,r,H,N,hr,hH,hN,cn,fr⟩ := hp
  have seamH (x : P) : H (1,x) = D.H (0,x) :=
    (hH x).2.trans (DFunLike.congr_fun D.start.symm x)
  have seamN (i) (x : P) : N i (1,x) = D.N i (0,x) :=
    (hN i x).2.trans (D.initial i x).symm
  let J : C(Time × P,Total b) :=
    ⟨splice H D.H,splice_cont H.continuous D.H.continuous seamH⟩
  let M := fun i => splice (N i) (D.N i)
  refine ⟨⟨d,f,s,related_trans rel hd,hf,hu,hs⟩,r,J,M,hr,?_,?_,?_,?_⟩
  · intro x
    exact ⟨(splice_zero H D.H x).trans (hH x).1,
      (splice_one H D.H x).trans (DFunLike.congr_fun hc.symm x)⟩
  · intro i x
    exact ⟨(splice_zero _ _ x).trans (hN i x).1,(splice_one _ _ x).trans (hn i x).symm⟩
  · intro i
    have ct := splice_cont (cn i) (D.columns i) (fun x => by rw [seamH x,seamN i x])
    apply ct.congr
    intro p
    dsimp [J,M,splice]
    split <;> rename_i ht
    · exact congrArg (fun v : Total b => (⟨down v,N i (Set.projIcc 0 1 zero_le_one (2*p.1.val),p.2)⟩ : TangentBundle R.M.model R.M)) (ite_eq_left ht).symm
    · exact congrArg (fun v : Total b => (⟨down v,D.N i (Set.projIcc 0 1 zero_le_one (2*p.1.val-1),p.2)⟩ : TangentBundle R.M.model R.M)) (ite_eq_right ht).symm
  · intro t
    change Immersion P R.M (baseMap (slice J t)) ∧ Framing (slice J t) (fun i x => M i (t,x))
    by_cases ht : t.val ≤ 1/2
    · let u : Time := Set.projIcc 0 1 zero_le_one (2*t.val)
      have eq : slice J t = slice H u := by
        apply ContinuousMap.ext
        intro x
        exact ite_eq_left ht
      rw [eq]
      have em : (fun i x => M i (t,x)) = fun i x => N i (u,x) :=
        funext fun i => funext fun x => ite_eq_left ht
      rw [em]
      exact fr u
    · let u : Time := Set.projIcc 0 1 zero_le_one (2*t.val-1)
      have eq : slice J t = slice D.H u := by
        apply ContinuousMap.ext
        intro x
        exact ite_eq_right ht
      rw [eq]
      have em : (fun i x => M i (t,x)) = fun i x => D.N i (u,x) :=
        funext fun i => funext fun x => ite_eq_right ht
      rw [em]
      exact ⟨D.immersed u,D.framed u⟩

end IndexGeometry.TOP08.FramedCollar
