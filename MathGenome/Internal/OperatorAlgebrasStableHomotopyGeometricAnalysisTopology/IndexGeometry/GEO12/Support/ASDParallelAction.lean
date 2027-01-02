import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDParallelAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDComplex

noncomputable section
open scoped Manifold ContDiff Matrix Topology Matrix.Norms.Elementwise
open Filter Set
namespace IndexGeometry.GEO12.ASD.Obstruction
open Gauge Geometry C601
open BundleConstruction (conjMap conjugate_mem)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r k : ℕ} {G : StructureGroup r}
  {B : Principal M G} {g : RiemannianMetric M} {o : Orientation M}
  {dim : M.dim = 4} {A : Loc M r 1} {σ : M → M → Mat r} {a x : M}

namespace Parallel

def GaugeField (B : Principal M G) (σ : M → M → Mat r) :=
  (∀ i, SmoothMatrix (B.patch i) (σ i) ∧ ∀ y ∈ B.patch i, σ i y ∈ G.carrier) ∧
  ∀ i j y, y ∈ B.patch i ∩ B.patch j → σ j y = (B.t i j y)ᴴ * σ i y * B.t i j y

lemma inverse (h : GaugeField B σ) : GaugeField B (fun i y => (σ i y)ᴴ) := by
  refine ⟨fun i => ⟨?_,fun y hy => G.inv _ ((h.1 i).2 y hy)⟩,?_⟩
  · intro l m y hy
    have s : S y (σ i) := fun j k => ((h.1 i).1 j k).contMDiffAt ((B.opened i).mem_nhds hy)
    exact (s.star l m).contMDiffWithinAt
  · intro i j y hy
    dsimp only
    rw [h.2 i j y hy,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,mul_assoc]

def act (σ : M → M → Mat r) (u : Loc M r k) : Loc M r k :=
  fun i y => (conjMap (σ i y)).compAlternatingMap (u i y)

lemma act_mem (h : GaugeField B σ) {u : Loc M r k} (hu : u ∈ forms B k) :
    act σ u ∈ forms B k := by
  obtain ⟨⟨l,t⟩,z⟩ := (sections_forms B k u).mp hu
  refine (sections_forms B k _).mpr ⟨⟨fun i => ⟨?_,fun y hy v =>
    conjugate_mem ((l i).2 y hy v) ((h.1 i).2 y hy)⟩,?_⟩,?_⟩
  · intro V hv sub X hx j m y hy
    have s : S y (σ i) := fun j k => ((h.1 i).1 j k).contMDiffAt
      ((B.opened i).mem_nhds (sub hy))
    have b : S y (fun w => u i w (fun n => X n w)) := fun j k =>
      ((l i).1 V hv sub X hx j k).contMDiffAt (hv.mem_nhds hy)
    exact ((s.star.times b).times s j m).contMDiffWithinAt
  · intro i j y hy v
    have e := (G.unitary _ (B.group i j y hy)).2
    change (σ j y)ᴴ * u j y v * σ j y = _ * ((σ i y)ᴴ * u i y v * σ i y) * _
    rw [h.2 i j y hy,t i j y hy v,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [mul_assoc,← mul_assoc (B.t i j y) (B.t i j y)ᴴ,e,one_mul]
  · intro i y hy
    apply AlternatingMap.ext
    intro v
    simp only [act,LinearMap.compAlternatingMap_apply,z i y hy,zero_apply,map_zero]

lemma act_plus (h : GaugeField B σ) {u : Loc M r 2} (hu : u ∈ plusForms B g o dim) :
    act σ u ∈ plusForms B g o dim := by
  refine ⟨act_mem h hu.1,?_⟩
  intro i y hy b hb
  have s : SD g o dim (u i y) := hu.2 i y hy
  rw [act,LinearMap.compAlternatingMap_apply,s b hb,map_smul]
  rfl

def action (h : GaugeField B σ) (L : Submodule ℝ (Loc M r k)) (sub : L ≤ forms B k)
    (stable : ∀ {τ}, GaugeField B τ → ∀ {u}, u ∈ L → act τ u ∈ L) : L ≃ₗ[ℝ] L where
  toFun u := ⟨act σ u.val,stable h u.property⟩
  invFun u := ⟨act (fun i y => (σ i y)ᴴ) u.val,stable (inverse h) u.property⟩
  left_inv u := by
    apply Subtype.ext
    funext i y
    apply AlternatingMap.ext
    intro v
    change (σ i y)ᴴᴴ * ((σ i y)ᴴ * u.val i y v * σ i y) * (σ i y)ᴴ = _
    by_cases hy : y ∈ B.patch i
    · have e := (G.unitary _ ((h.1 i).2 y hy)).2
      rw [Matrix.conjTranspose_conjTranspose,← mul_assoc,← mul_assoc,e,one_mul,mul_assoc,e,mul_one]
    · simp [(sub u.property).2 i y hy]
  right_inv u := by
    apply Subtype.ext
    funext i y
    apply AlternatingMap.ext
    intro v
    change (σ i y)ᴴ * ((σ i y)ᴴᴴ * u.val i y v * (σ i y)ᴴ) * σ i y = _
    by_cases hy : y ∈ B.patch i
    · have e := (G.unitary _ ((h.1 i).2 y hy)).1
      rw [Matrix.conjTranspose_conjTranspose,← mul_assoc,← mul_assoc,e,one_mul,mul_assoc,e,mul_one]
    · simp [(sub u.property).2 i y hy]
  map_add' u v := by
    apply Subtype.ext
    funext i y
    apply AlternatingMap.ext
    intro w
    exact map_add (conjMap (σ i y)) (u.val i y w) (v.val i y w)
  map_smul' c u := by
    apply Subtype.ext
    funext i y
    apply AlternatingMap.ext
    intro w
    exact map_smul (conjMap (σ i y)) c (u.val i y w)

lemma preserves (h : GaugeField B σ) (g : RiemannianMetric M) (P : ChartPartition M)
    (p : ℝ) {L : Submodule ℝ (Loc M r k)} (sub : L ≤ forms B k)
    (e : L ≃ₗ[ℝ] L) (he : ∀ b, Conj B σ b.val (e b).val) : Preserves B g P p σ e := by
  have eq (b c : L) (y : M) :
      formPair g (fun u v => G.inner u v) ((e b).val y) ((e c).val y) y =
      formPair g (fun u v => G.inner u v) (b.val y) (c.val y) y := by
    unfold formPair
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [he b y y (B.covers y),he c y y (B.covers y),
      G.invariant _ ((h.1 y).2 y (B.covers y)) _
        (((sub b.property).1.1 y).2 y (B.covers y) _) _
        (((sub c.property).1.1 y).2 y (B.covers y) _)]
  refine ⟨he,fun b c => congrArg (integral g P) (funext (eq b c)),?_⟩
  intro b
  unfold lp
  simp only [eq b b]

lemma covariant (h : Stabilizes B A σ) (hx : x ∈ B.patch a) {f t : M → Mat r}
    (sf : S x f) (st : S x t)
    (eq : ∀ᶠ y in 𝓝 x, t y = (σ a y)ᴴ * f y * σ a y) (X : TangentField M) :
    covMat (A a) t X x = conjMap (σ a x) (covMat (A a) f X x) := by
  let u := σ a
  have un (y) (hy : y ∈ B.patch a) : Unitary (u y) :=
    G.unitary _ (((h.1 a).2 y hy).1)
  have su : S x u := fun i j => ((h.1 a).1 i j).contMDiffAt ((B.opened a).mem_nhds hx)
  have commute : u * t =ᶠ[𝓝 x] f * u := by
    filter_upwards [(B.opened a).mem_nhds hx,eq] with y hy he
    change u y * t y = f y * u y
    rw [he,← mul_assoc,← mul_assoc,(un y hy).2,one_mul]
  have ut : u x * t x = f x * u x := commute.self_of_nhds
  have prod := dir_congr (X := X) commute
  rw [dir_mul su st,dir_mul sf su] at prod
  have par : u x * ev (A a) X x = ev (A a) X x * u x + dir X u x := by
    change u x * part (A a) x (X x) = _
    rw [← ((h.1 a).2 x hx).2]
    exact intertwine hx ⟨(h.1 a).1,un⟩ (A a) X
  have id : u x * covMat (A a) t X x = covMat (A a) f X x * u x := by
    unfold covMat
    rw [mul_add,mul_sub,← mul_assoc,← mul_assoc,par,ut,eq_sub_of_add_eq' prod,
      add_mul (ev (A a) X x * u x),mul_assoc (ev (A a) X x),ut,
      mul_assoc (f x) (u x),par]
    noncomm_ring
  change _ = (u x)ᴴ * _ * u x
  rw [mul_assoc,← id,← mul_assoc,(un x hx).1,one_mul]

lemma covEv (h : Stabilizes B A σ) (hx : x ∈ B.patch a) {b c : forms B 1}
    (e : Conj B σ b.val c.val) (v : Tangent M x) (X : TangentField M) :
    covMat (A a) (ev (c.val a) (extend x v)) X x =
    conjMap (σ a x) (covMat (A a) (ev (b.val a) (extend x v)) X x) := by
  apply covariant h hx (evS (B.opened a) (b.property.1.1 a).1 hx (extVF _))
    (evS (B.opened a) (c.property.1.1 a).1 hx (extVF _))
  filter_upwards [(B.opened a).mem_nhds hx] with y hy
  exact e a y hy _

lemma covFirst (g : RiemannianMetric M) (h : Stabilizes B A σ) (hx : x ∈ B.patch a)
    {b c : forms B 1} (e : Conj B σ b.val c.val) (v : Tangent M x) (X : TangentField M) :
    covOne g (A a) (c.val a) x (extend x v) X =
    conjMap (σ a x) (covOne g (A a) (b.val a) x (extend x v) X) := by
  rw [covOne,covOne,map_sub,covEv h hx e]
  exact congrArg (_ - ·) (e a x hx _)

lemma gradConj (ha : PrincipalConnection B A) (h : Stabilizes B A σ)
    {b c : forms B 0} (e : Conj B σ b.val c.val) :
    Conj B σ (grad ha b).val (grad ha c).val := by
  intro i y hy v
  rw [grad_formula ha c i y hy,grad_formula ha b i y hy]
  have eq : (fun _ : Fin 1 => v 0) = v := funext fun j => congrArg v (Subsingleton.elim _ _)
  have H := covariant h hy (val_smooth (B.opened i) hy (b.property.1.1 i).1)
    (val_smooth (B.opened i) hy (c.property.1.1 i).1)
    (by filter_upwards [(B.opened i).mem_nhds hy] with z hz; exact e i z hz _) (extend y (v 0))
  unfold covMat at H
  rw [← first_formula,← first_formula] at H
  simp only [ext_self,eq] at H
  exact H

lemma codiffConj (g : RiemannianMetric M) (ha : PrincipalConnection B A)
    (h : Stabilizes B A σ) {b c : forms B 1} (e : Conj B σ b.val c.val) :
    Conj B σ (codiff g ha b).val (codiff g ha c).val := by
  intro i y hy v
  rw [codiff_formula g ha c i y hy,codiff_formula g ha b i y hy]
  change _ = conjMap (σ i y) _
  simp only [adjoint_eq_trace,negativeTrace,map_neg,map_sum,map_smul,covFirst g h hy e]

lemma dPlusConj (g : RiemannianMetric M) (o : Orientation M) (dim : M.dim = 4)
    (ha : PrincipalConnection B A) (h : Stabilizes B A σ) {b c : forms B 1}
    (e : Conj B σ b.val c.val) :
    Conj B σ (dPlus g o dim ha b).val (dPlus g o dim ha c).val := by
  intro i y hy v
  let L := conjMap (σ i y)
  have eq : (curl ha c).val i y = L.compAlternatingMap ((curl ha b).val i y) := by
    apply AlternatingMap.ext
    intro w
    rw [LinearMap.compAlternatingMap_apply,curl_eq ha c i y hy,curl_eq ha b i y hy,
      dA_covMat,dA_covMat,map_sub,covEv h hy e,covEv h hy e]
  change project g o dim y r ((curl ha c).val i y) v =
    L (project g o dim y r ((curl ha b).val i y) v)
  rw [eq]
  simp only [project,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
    star_natural,smul_apply,add_apply,
    LinearMap.compAlternatingMap_apply,map_smul,map_add]

lemma adjConj (ha : PrincipalConnection B A) (h : Stabilizes B A σ)
    {b c : plusForms B g o dim} (e : Conj B σ b.val c.val) :
    Conj B σ (plusAdjoint g o dim ha b).val (plusAdjoint g o dim ha c).val := by
  intro i y hy v
  have eq : (fun _ : Fin 1 => v 0) = v := funext fun j => congrArg v (Subsingleton.elim _ _)
  rw [← eq]
  change part ((plusAdjoint g o dim ha c).val i) y (v 0) =
    conjMap (σ i y) (part ((plusAdjoint g o dim ha b).val i) y (v 0))
  rw [plusAdjoint_formula g o dim ha c i y hy,plusAdjoint_formula g o dim ha b i y hy,
    ← twoTrace_adjointTwo,← twoTrace_adjointTwo]
  simp only [twoTrace,negativeTrace,map_neg,map_sum,map_smul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [covTwo_eval,covTwo_eval,map_sub,map_sub]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ (e i y hy _)) (e i y hy _)
  apply covariant h hy
    (evTwoS (B.opened i) (b.property.1.1.1 i).1 hy (extVF _) (extVF _))
    (evTwoS (B.opened i) (c.property.1.1.1 i).1 hy (extVF _) (extVF _))
  filter_upwards [(B.opened i).mem_nhds hy] with z hz
  exact e i z hz _

def component (g : RiemannianMetric M) (A : Loc M r 1) (b : Loc M r 1)
    (x : M) (i j : Fin M.dim) :=
  covOne g (A x) (b x) x (extend x (basis x j)) (extend x (basis x i))

lemma component_mem (g : RiemannianMetric M) (ha : PrincipalConnection B A)
    (b : forms B 1) (y : M) (i j : Fin M.dim) : component g A b.val y i j ∈ G.lie := by
  have l := b.property.1.1 y
  apply G.lie.sub_mem
  · apply covMat_mem ha (B.covers y) (evS (B.opened y) l.1 (B.covers y) (extVF _))
    filter_upwards [(B.opened y).mem_nhds (B.covers y)] with z hz
    exact l.2 z hz _
  · exact l.2 y (B.covers y) _

lemma w_formula (g : RiemannianMetric M) (A : Loc M r 1) (P : ChartPartition M)
    (p : ℝ) (G : StructureGroup r) (b : Loc M r 1) :
    wOne g A P p G b = lp g P p G b + (integral g P fun y =>
      let H := (gram g y (basis y))⁻¹
      let c := component g A b y
      (∑ i, ∑ j, ∑ l, ∑ m, H i l * H j m * G.inner (c i j) (c l m)) ^ (p/2)) ^ p⁻¹ := by
  simp only [wOne,component,covOne,covMat,ev,dir,nabla,ext_self,← add_sub_assoc]
  rfl

lemma sobolev (g : RiemannianMetric M) (ha : PrincipalConnection B A)
    (h : Stabilizes B A σ) (P : ChartPartition M) (p : ℝ) {b c : forms B 1}
    (e : Conj B σ b.val c.val) (lpEq : lp g P p G c.val = lp g P p G b.val) :
    wOne g A P p G c.val = wOne g A P p G b.val := by
  have inner (y : M) (i j l m : Fin M.dim) :
      G.inner (component g A c.val y i j) (component g A c.val y l m) =
      G.inner (component g A b.val y i j) (component g A b.val y l m) := by
    unfold component
    rw [covFirst g h (B.covers y) e,covFirst g h (B.covers y) e]
    exact G.invariant _ (((h.1 y).2 y (B.covers y)).1) _
      (component_mem g ha b y i j) _ (component_mem g ha b y l m)
  simp only [w_formula,lpEq,inner]

lemma quadratic (h : Stabilizes B A σ) {b c : Loc M r 1} {z w : Loc M r 2}
    (e : Conj B σ b c) (d : Conj B σ z w) (q : Quadratic B g o dim b z) :
    Quadratic B g o dim c w := by
  intro i y hy
  obtain ⟨f,m,⟨s,hs,plus,minus⟩,hf⟩ := q i y hy
  let L := conjMap (σ i y)
  refine ⟨L.compAlternatingMap f,L.compAlternatingMap m,
    ⟨L.compAlternatingMap s,?_,?_,?_⟩,?_⟩
  · intro t ht
    rw [LinearMap.compAlternatingMap_apply,hs t ht,map_smul]
    rfl
  · have ew : w i y = L.compAlternatingMap (z i y) := AlternatingMap.ext (d i y hy)
    rw [ew,plus]
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply,smul_apply,
      add_apply,map_smul,map_add]
  · rw [minus]
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply,smul_apply,
      sub_apply,map_smul,map_sub]
  · intro v
    have prod (u t : Mat r) : L (u*t) = L u * L t := by
      change (σ i y)ᴴ * (u*t) * σ i y =
        (σ i y)ᴴ * u * σ i y * ((σ i y)ᴴ * t * σ i y)
      simp only [mul_assoc,← mul_assoc (σ i y) (σ i y)ᴴ,
        (G.unitary _ (((h.1 i).2 y hy).1)).2,one_mul]
    have ec (v) : c i y v = L (b i y v) := e i y hy v
    simp only [LinearMap.compAlternatingMap_apply,hf,wedge,map_smul,map_sum,map_zsmul,
      prod,ec]

end Parallel

open Parallel in
theorem parallelAction (_hc : Closed M) (asd : AntiSelfDual B g o dim A) :
    ParallelAction B g o dim A (grad asd.1) (codiff g asd.1)
      (dPlus g o dim asd.1) (plusAdjoint g o dim asd.1) := by
  intro P p _ _ σ h
  have f : GaugeField B σ := ⟨fun i => ⟨(h.1 i).1,fun y hy =>
    ((h.1 i).2 y hy).1⟩,h.2⟩
  have sub : plusForms B g o dim ≤ forms B 2 := fun _ hu => hu.1
  let u := action f (forms B 0) le_rfl (fun {_} ht {_} hu => act_mem ht hu)
  let v := action f (forms B 1) le_rfl (fun {_} ht {_} hu => act_mem ht hu)
  let w := action f (plusForms B g o dim) sub (fun {_} ht {_} hu => act_plus ht hu)
  have eu := preserves f g P p le_rfl u (fun _ _ _ _ _ => rfl)
  have ev := preserves f g P p le_rfl v (fun _ _ _ _ _ => rfl)
  have ew := preserves f g P p sub w (fun _ _ _ _ _ => rfl)
  refine ⟨u,v,w,eu,ev,ew,fun b => sobolev g asd.1 h P p (ev.1 b) (ev.2.2 b),
    ?_,?_,?_,?_,fun b z => quadratic h (ev.1 b) (ew.1 z)⟩
  · intro b
    exact sections_ext (gradConj asd.1 h (eu.1 b))
  · intro b
    exact sections_ext (codiffConj g asd.1 h (ev.1 b))
  · intro b
    apply Subtype.ext
    apply congrArg (fun t : forms B 2 => t.val) (a₁ := ⟨_,sub (dPlus g o dim asd.1 (v b)).property⟩)
      (a₂ := ⟨_,sub (w (dPlus g o dim asd.1 b)).property⟩)
    exact sections_ext (dPlusConj g o dim asd.1 h (ev.1 b))
  · intro z
    exact sections_ext (adjConj asd.1 h (ew.1 z))

theorem parallelActionResult : parallelActionSpec := by
  intro M hc r G B g o dim A asd
  refine ⟨forms B 0,forms B 1,plusForms B g o dim,grad asd.1,codiff g asd.1,
    dPlus g o dim asd.1,plusAdjoint g o dim asd.1,sections_forms B 0,sections_forms B 1,
    sections_plus B g o dim,grad_formula asd.1,dPlus_formula g o dim asd.1,?_,
    plusAdjoint_formula g o dim asd.1,parallelAction hc asd⟩
  intro b a x hx v
  rw [codiff_formula g asd.1 b a x hx]
  simp only [adjointOne,dir,ext_self]
  rfl

end IndexGeometry.GEO12.ASD.Obstruction
