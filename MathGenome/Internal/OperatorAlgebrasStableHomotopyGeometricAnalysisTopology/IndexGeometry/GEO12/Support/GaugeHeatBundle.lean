import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeHeatBundle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SobolevScaleCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC06_01
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup

noncomputable section
open scoped Manifold ContDiff Matrix Topology Matrix.Norms.Frobenius
open Set Filter
namespace IndexGeometry.GEO12.GaugeHeat
open Gauge Geometry C606 TensorCalculus
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {r : ℕ}

abbrev Fiber (r : ℕ) (x : M) := Tangent M x →ₗ[ℝ] ↥(skew r)
abbrev Tuple (M : Manifold) (r : ℕ) := Fin M.dim → ↥(skew r)
abbrev rank (M : Manifold) (r : ℕ) := Module.finrank ℝ (Tuple M r)
def coords (M : Manifold) (r : ℕ) :=
  (Module.finBasis ℝ (Tuple M r)).equivFun

def conjMap (g : Mat r) : skew r →ₗ[ℝ] skew r where
  toFun A := ⟨gᴴ * A.val * g, by
    have h : A.valᴴ = -A.val := A.property
    change (gᴴ * A.val * g)ᴴ = -(gᴴ * A.val * g)
    simp [h, Matrix.mul_assoc]⟩
  map_add' A B := by apply Subtype.ext; simp [mul_add, add_mul]
  map_smul' t A := by apply Subtype.ext; simp

lemma conj_comp (g h : Mat r) (A : skew r) :
    conjMap h (conjMap g A) = conjMap (g*h) A := by
  apply Subtype.ext
  simp [conjMap, Matrix.mul_assoc]

@[simp] lemma conj_one (A : skew r) : conjMap 1 A = A := by
  apply Subtype.ext
  simp [conjMap]

variable (P : Frames M r)

def localize (a x : M) : Fiber r x →ₗ[ℝ] Fiber r x :=
  LinearMap.llcomp ℝ _ _ _ (conjMap (P.τ x a x))

lemma changeFrame (a b x : M) (hx : x ∈ P.patch a ∩ P.patch b)
    (u : Fiber r x) (v : Tangent M x) :
    localize P b x u v = conjMap (P.τ a b x) (localize P a x u v) := by
  change conjMap (P.τ x b x) (u v) = conjMap (P.τ a b x) (conjMap (P.τ x a x) (u v))
  rw [conj_comp, P.cocycle x a b x ⟨⟨P.covers x,hx.1⟩,hx.2⟩]

def inFrame (a x : M) (hx : x ∈ P.patch a) : Fiber r x ≃ₗ[ℝ] Fiber r x where
  toLinearMap := localize P a x
  invFun u := (conjMap (P.τ a x x)).comp u
  left_inv u := by
    ext v : 1
    change conjMap (P.τ a x x) (conjMap (P.τ x a x) (u v)) = u v
    rw [conj_comp, P.cocycle x a x x ⟨⟨P.covers x,hx⟩,P.covers x⟩,
      P.diagonal x x (P.covers x), conj_one]
  right_inv u := by
    ext v : 1
    change conjMap (P.τ x a x) (conjMap (P.τ a x x) (u v)) = u v
    rw [conj_comp, P.cocycle a x a x ⟨⟨hx,P.covers x⟩,hx⟩,
      P.diagonal a x hx, conj_one]

def asForm (x : M) : Fiber r x →ₗ[ℝ] FormAt x (Mat r) 1 where
  toFun u := AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1) ((skew r).subtype.comp u)
  map_add' u v := by ext w : 1; rfl
  map_smul' t u := by ext w : 1; rfl

lemma asForm_inj (x : M) : Function.Injective (asForm (r := r) x) := by
  intro u v h
  ext w : 1
  apply Subtype.ext
  exact congrArg (fun A : FormAt x (Mat r) 1 => A (fun _ => w)) h

lemma asForm_range (x : M) (F : FormAt x (Mat r) 1) :
    F ∈ Set.range (asForm x) ↔ ∀ v, (F v)ᴴ = -F v := by
  constructor
  · rintro ⟨u,rfl⟩ v
    exact (u (v 0)).property
  · intro h
    let L := (AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm F
    refine ⟨L.codRestrict (skew r) (fun v => h (fun _ => v)), ?_⟩
    exact (AlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).apply_symm_apply F


def chartEquiv (r : ℕ) (a x : M) (hx : x ∈ (extChartAt M.model a).source) :
    Fiber r x ≃ₗ[ℝ] Tuple M r where
  toFun u i := u (coordField a i x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ∑ i, (coframe a i x).smulRight (z i)
  left_inv u := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, ← map_smul, ← map_sum,
      coframe_span hx]
  right_inv z := by
    funext j
    simp [LinearMap.sum_apply, coframe_basis hx]

open Classical in
def trivial (a x : M) : Fiber r x ≃ₗ[ℝ] Tuple M r :=
  if h : x ∈ P.patch a ∩ (extChartAt M.model a).source then
    (inFrame P a x h.1).trans (chartEquiv r a x h.2)
  else chartEquiv r x x (mem_extChartAt_source x)

lemma trivial_eval {a x : M} (h : x ∈ P.patch a ∩ (extChartAt M.model a).source)
    (u : Fiber r x) (i : Fin M.dim) :
    trivial P a x u i = localize P a x u (coordField a i x) := by
  rw [trivial, dite_eq_left h]
  rfl

lemma expansion {a b x : M} (ha : x ∈ P.patch a)
    (hb : x ∈ P.patch b ∩ (extChartAt M.model b).source) (u : Fiber r x) (v : Tangent M x) :
    localize P a x u v = conjMap (P.τ b a x)
      (∑ i, coframe b i x v • trivial P b x u i) := by
  rw [changeFrame P b a x ⟨hb.1,ha⟩]
  simp only [trivial_eval P hb, ← map_smul, ← map_sum, coframe_span hb.2]

abbrev Sm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : M) (f : M → V) :=
  ContMDiffAt M.model 𝓘(ℝ,V) ∞ f x

abbrev Entries (r : ℕ) := Fin r → Fin r → ℂ

def entries (r : ℕ) : skew r →ₗ[ℝ] Entries r where
  toFun A := fun i j => A.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma smooth_skew {x : M} {f : M → ↥(skew r)} :
    Sm x f ↔ C601.S x (fun y => (f y).val) := by
  have hi : LinearMap.ker (entries r) = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro A B h
    apply Subtype.ext
    ext i j
    exact congrFun (congrFun h i) j
  constructor
  · intro h i j
    have he : Sm x (fun y => entries r (f y)) :=
      (entries r).toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x h
    exact contMDiffAt_pi_module_iff.mp (contMDiffAt_pi_module_iff.mp he i) j
  · intro h
    have he : Sm x (fun y => entries r (f y)) :=
      contMDiffAt_pi_module_iff.mpr fun i => contMDiffAt_pi_module_iff.mpr (h i)
    apply ((entries r).leftInverse.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x
      he).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => (LinearMap.leftInverse_apply_of_inj hi (f y)).symm

lemma smooth_coords {x : M} {u : M → Tuple M r} (h : Sm x u) :
    Sm x (fun y => coords M r (u y)) :=
  (coords M r).toLinearMap.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x h

lemma smooth_uncoords {x : M} {u : M → (Fin (rank M r) → ℝ)} (h : Sm x u) :
    Sm x (fun y => (coords M r).symm (u y)) :=
  (coords M r).symm.toLinearMap.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp x h

lemma local_smooth {a b x : M} {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    (ha : x ∈ P.patch a) (hb : x ∈ P.patch b ∩ (extChartAt M.model b).source)
    {s : ∀ y : M, Fiber r y} (hs : Sm x (fun y => trivial P b y (s y)))
    {X : TangentField M} (hX : VectorFieldOn M U X) :
    Sm x (fun y => localize P a y (s y) (X y)) := by
  let W := U ∩ (extChartAt M.model b).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source b)
  have hτ : C601.S x (P.τ b a) := fun i j =>
    ((P.unitary b a).1 i j).contMDiffAt
      (((P.opened b).inter (P.opened a)).mem_nhds ⟨hb.1,ha⟩)
  let z : M → ↥(skew r) := fun y =>
    ∑ i, coframe b i y (X y) • trivial P b y (s y) i
  have hz : Sm x z := by
    apply contMDiffAt_finsetSum (f := fun i y => coframe b i y (X y) • trivial P b y (s y) i)
    intro i _
    have hc : Sm x (fun y => coframe b i y (X y)) :=
      (coframe_smooth i W hw inter_subset_right X (hX.mono inter_subset_left)).contMDiffAt
        (hw.mem_nhds ⟨hx,hb.2⟩)
    exact hc.smul (contMDiffAt_pi_module_iff.mp hs i)
  apply ((smooth_skew (x := x) (f := fun y => conjMap (P.τ b a y) (z y))).mpr
    ((hτ.star.times (smooth_skew.mp hz)).times hτ)).congr_of_eventuallyEq
  filter_upwards [(P.opened a).mem_nhds ha, (P.opened b).mem_nhds hb.1,
    (isOpen_extChartAt_source b).mem_nhds hb.2] with y h1 h2 h3
  exact expansion P h1 ⟨h2,h3⟩ (s y) (X y)

variable (V : M → Set M) (ho : ∀ a, IsOpen (V a)) (hc : ∀ a, a ∈ V a)
  (hsub : ∀ a, V a ⊆ P.patch a ∩ (extChartAt M.model a).source)

def coordEquiv (a x : M) := (trivial P a x).trans (coords M r)

include hsub in
lemma transition (a b : M) (v : Fin (rank M r) → ℝ) (i : Fin (rank M r)) :
    ScalarOn M (V a ∩ V b) (fun y => coordEquiv P a y ((coordEquiv P b y).symm v) i) := by
  intro x hx
  let s := fun y => (coordEquiv P b y).symm v
  have hs : Sm x (fun y => trivial P b y (s y)) := by
    simpa only [s, coordEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply] using
      (contMDiffAt_const (I := M.model) (I' := 𝓘(ℝ, Tuple M r)) (n := ∞)
        (x := x) (c := (coords M r).symm v))
  have ht : Sm x (fun y => trivial P a y (s y)) := by
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    have ha := hsub a hx.1
    apply (local_smooth P (isOpen_extChartAt_source a) ha.2 ha.1 (hsub b hx.2) hs
      (Transport.Native.extend_smooth a (basis a j))).congr_of_eventuallyEq
    filter_upwards [(P.opened a).mem_nhds ha.1,
      (isOpen_extChartAt_source a).mem_nhds ha.2] with y hy hy'
    exact trivial_eval P ⟨hy,hy'⟩ (s y) j
  exact (contMDiffAt_pi_module_iff.mp (smooth_coords ht) i).contMDiffWithinAt

def bundle (ho : ∀ a, IsOpen (V a)) (hc : ∀ a, a ∈ V a)
    (hsub : ∀ a, V a ⊆ P.patch a ∩ (extChartAt M.model a).source) :
    SmoothBundle M ℝ where
  rank := rank M r
  fiber := Fiber r
  patch := V
  opened := ho
  covers := hc
  coord := coordEquiv P
  transition := transition P V hsub

include ho hc hsub in
lemma decode_smooth (U : Set M) (hU : IsOpen U) (s : ∀ x : M, Fiber r x)
    (hs : (bundle P V ho hc hsub).SectionOn U s) (a : M) :
    SmoothOnForm (U ∩ P.patch a) (fun x => asForm x (localize P a x (s x))) := by
  intro W hW hw X hX i j x hx
  have hs' : Sm x (fun y => coordEquiv P x y (s y)) :=
    contMDiffAt_pi_module_iff.mpr fun k =>
      (hs x k).contMDiffAt ((hU.inter (ho x)).mem_nhds ⟨(hw hx).1,hc x⟩)
  have ht : Sm x (fun y => trivial P x y (s y)) := by
    simpa only [coordEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      using smooth_uncoords hs'
  exact (smooth_skew.mp (local_smooth P hW hx (hw hx).2 (hsub x (hc x)) ht
    (hX 0)) i j).contMDiffWithinAt

namespace Glue
variable {E : SmoothBundle M ℝ}
abbrev Sec (E : SmoothBundle M ℝ) := ∀ x, E.fiber x
def component (a : M) (s : Sec E) (i : Fin E.rank) (x : M) :=
  E.coord a x (s x) i

def partialMap (a : M) (s : Sec E) (x : M) :
    Tangent M x →ₗ[ℝ] (Fin E.rank → ℝ) :=
  LinearMap.pi fun i => (mfderiv M.model 𝓘(ℝ,ℝ) (component a s i) x).toLinearMap

def flat (a : M) (s : Sec E) (x : M) : Tangent M x →ₗ[ℝ] E.fiber x :=
  (E.coord a x).symm.toLinearMap.comp (partialMap a s x)

lemma regular {a x : M} {U : Set M} (o : IsOpen U) {s : Sec E} (hs : E.SectionOn U s)
    (hx : x ∈ U) (ha : x ∈ E.patch a) (i : Fin E.rank) :
    Sm x (component a s i) :=
  (hs a i).contMDiffAt ((o.inter (E.opened a)).mem_nhds ⟨hx,ha⟩)

lemma flat_regular {a b x : M} {U : Set M} (o : IsOpen U) {s : Sec E} (hs : E.SectionOn U s)
    {X : TangentField M} (hX : VectorFieldOn M U X) (hx : x ∈ U)
    (ha : x ∈ E.patch a) (hb : x ∈ E.patch b) (i : Fin E.rank) :
    Sm x (fun y => E.coord b y (flat a s y (X y)) i) := by
  let e := Pi.basisFun ℝ (Fin E.rank)
  let z := fun y => partialMap a s y (X y)
  have hz (j : Fin E.rank) : Sm x (fun y => z y j) := by
    have ht := (regular o hs hx ha j).contMDiffAt_tangentMap
      (X := (⟨x,X x⟩ : TangentBundle M.model M)) (m := ∞) (by simp)
    exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).contMDiffAt.comp x
      (ht.comp x (hX.contMDiffAt (o.mem_nhds hx)))
  have h (j) : Sm x (fun y => E.coord b y ((E.coord a y).symm (e j)) i) :=
    (E.transition b a (e j) i).contMDiffAt
      (((E.opened b).inter (E.opened a)).mem_nhds ⟨hb,ha⟩)
  apply (contMDiffAt_finsetSum (t := Finset.univ)
    (f := fun j y => z y j • E.coord b y ((E.coord a y).symm (e j)) i)
    (fun j _ => (hz j).smul (h j))).congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  change E.coord b y ((E.coord a y).symm (z y)) i = _
  have he := e.sum_repr (z y)
  simp only [e, Pi.basisFun_repr] at he
  conv_lhs => rw [← he]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, e]

variable (Q : Sobolev.Partition E univ)
def globalMap (s : Sec E) (x : M) : Tangent M x →ₗ[ℝ] E.fiber x :=
  ∑ j, Q.cut j x • flat (Q.center j) s x

lemma global_smooth {U : Set M} (o : IsOpen U) {s : Sec E} (hs : E.SectionOn U s)
    {X : TangentField M} (hX : VectorFieldOn M U X) :
    E.SectionOn U (fun y => globalMap Q s y (X y)) := by
  intro b i x hx
  simp only [globalMap, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply]
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_finsetSum (f := fun j y =>
    Q.cut j y • E.coord b y (flat (Q.center j) s y (X y)) i)
  intro j _
  by_cases ht : x ∈ tsupport (Q.cut j)
  · exact ((Q.smooth j).contMDiffAt univ_mem).smul
      (flat_regular o hs hX hx.1 (Q.subordinate j ht).2 hx.2 i)
  · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (Q.cut j)).isOpen_compl.mem_nhds ht] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

lemma flat_add {a x : M} {U : Set M} (o : IsOpen U) {s t : Sec E}
    (hs : E.SectionOn U s) (ht : E.SectionOn U t) (hx : x ∈ U) (ha : x ∈ E.patch a) :
    flat a (fun y => s y + t y) x = flat a s x + flat a t x := by
  apply LinearMap.ext
  intro v
  change (E.coord a x).symm (partialMap a _ x v) =
    (E.coord a x).symm (partialMap a s x v) + (E.coord a x).symm (partialMap a t x v)
  rw [← map_add]
  congr 1
  funext i
  have he : component a (fun y => s y + t y) i = component a s i + component a t i := by
    funext y
    simp [component]
  have ds := ((regular o hs hx ha i).mdifferentiableAt (by simp)).hasMFDerivAt
  have dt := ((regular o ht hx ha i).mdifferentiableAt (by simp)).hasMFDerivAt
  change mfderiv M.model 𝓘(ℝ,ℝ) (component a _ i) x v = _
  rw [he, (ds.add dt).mfderiv]
  rfl

lemma flat_mul {a x : M} {U : Set M} (o : IsOpen U) {s : Sec E} {f : M → ℝ}
    (hf : ScalarOn M U f) (hs : E.SectionOn U s) (hx : x ∈ U)
    (ha : x ∈ E.patch a) (v : Tangent M x) :
    flat a (fun y => f y • s y) x v =
      (@id ℝ (mfderiv M.model 𝓘(ℝ,ℝ) f x v)) • s x + f x • flat a s x v := by
  let c : ℝ := mfderiv M.model 𝓘(ℝ,ℝ) f x v
  have he : partialMap a (fun y => f y • s y) x v =
      c • E.coord a x (s x) + f x • partialMap a s x v := by
    funext i
    have hm : component a (fun y => f y • s y) i = f * component a s i := by
      funext y
      simp [component]
    have ds := ((regular o hs hx ha i).mdifferentiableAt (by simp)).hasMFDerivAt
    have df := ((hf.contMDiffAt (o.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
    change mfderiv M.model 𝓘(ℝ,ℝ) (component a _ i) x v = _
    rw [hm, (df.mul ds).mfderiv]
    change f x * partialMap a s x v i + E.coord a x (s x) i * c =
      c * E.coord a x (s x) i + f x * partialMap a s x v i
    ring
  change (E.coord a x).symm (partialMap a _ x v) =
    c • s x + f x • (E.coord a x).symm (partialMap a s x v)
  rw [he, map_add, map_smul, map_smul, LinearEquiv.symm_apply_apply]

def connection : E.Connection where
  D := globalMap Q
  smooth _ o _ _ hs hX := global_smooth Q o hs hX
  locality := by
    intro U o s t _ _ h x hx
    have he (a : M) : partialMap a s x = partialMap a t x := by
      apply LinearMap.ext
      intro v
      funext i
      have eq : component a s i =ᶠ[𝓝 x] component a t i := by
        filter_upwards [o.mem_nhds hx] with y hy
        simp [component, h y hy]
      exact DFunLike.congr_fun (eq.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,ℝ))) v
    change globalMap Q s x = globalMap Q t x
    simp only [globalMap, flat, he]
  add := by
    intro U o s t hs ht x hx
    change globalMap Q _ x = globalMap Q s x + globalMap Q t x
    unfold globalMap
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x ∈ tsupport (Q.cut j)
    · rw [flat_add o hs ht hx (Q.subordinate j h).2, smul_add]
    · simp [image_eq_zero_of_notMem_tsupport h]
  leibniz := by
    intro U o f s hf hs x hx v
    let c : ℝ := mfderiv M.model 𝓘(ℝ,ℝ) f x v
    change globalMap Q _ x v = c • s x + f x • globalMap Q s x v
    have he : c • s x = ∑ j, Q.cut j x • (c • s x) := by
      rw [← Finset.sum_smul, Q.unity x (mem_univ x), one_smul]
    simp only [globalMap, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [he, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x ∈ tsupport (Q.cut j)
    · rw [flat_mul o hf hs hx (Q.subordinate j h).2, smul_add, smul_comm (f x)]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport h]

end Glue

def makeModel (hM : Closed M) (m : RiemannianMetric M)
    (Q : Sobolev.Partition (bundle P V ho hc hsub) univ) : ModelData P m V where
  E := bundle P V ho hc hsub
  G := ⟨hM, m, Glue.connection Q, Q⟩
  metric := rfl
  patch _ := rfl
  subset := hsub
  decode a x := (asForm x).comp (localize P a x)
  injective a x hx := (asForm_inj x).comp (inFrame P a x hx).injective
  range_iff a x hx F := by
    rw [← asForm_range]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨localize P a x u,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨(inFrame P a x hx).symm u, ?_⟩
      exact congrArg (asForm x) ((inFrame P a x hx).apply_symm_apply u)
  overlap a b x hx u v :=
    congrArg Subtype.val (changeFrame P a b x hx u (v 0))
  tuple := (coords M r).symm
  eval a x hx u i := by
    change (localize P a x u (coordField a i x)).val =
      ((coords M r).symm (coords M r (trivial P a x u)) i).val
    rw [LinearEquiv.symm_apply_apply, trivial_eval P (hsub a hx)]
  smooth := decode_smooth P V ho hc hsub


theorem model_exists : modelExists := by
  intro M hM r P m A₀ _ V ho hc hsub
  obtain ⟨Q⟩ := Sobolev.Scale.partition_exists hM (bundle P V ho hc hsub)
  exact ⟨makeModel P V ho hc hsub hM m Q⟩

end IndexGeometry.GEO12.GaugeHeat
