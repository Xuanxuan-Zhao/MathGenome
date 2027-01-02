import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Operator.Prod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DoubleTraceParity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace IndexGeometry.TOP08.DoubleTraceParity
open GEO12 Geometry IntersectionSpec DoubleTraceSpec Set Filter
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (d : Data)

theorem interior (he : Extends d) : drops d ⊆ d.X.model.interior d.X := by
  obtain ⟨A,hi,_,ha⟩ := he
  intro x hx
  apply (d.X.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  intro hb
  have h := hi x
  rw [ha x hb] at h
  exact hx h

abbrev center (x : d.X) := extChartAt d.X.model x x
def matrix (x : d.X) (z : E d.X.dim) :=
  fderivWithin ℝ (writtenInExtChartAt d.X.model d.M.model x d.f) (range d.X.model) z

lemma matrix_center (x : d.X) : matrix d x (center d x) = D d x :=
  ((d.smooth x).mdifferentiableAt (by simp)).mfderiv_abuse.symm

lemma matrix_smooth (x : d.X) (hx : d.X.model.IsInteriorPoint x) :
    ContDiffAt ℝ ∞ (matrix d x) (center d x) := by
  have hr := range_mem_nhds_isInteriorPoint hx
  have h := (contMDiffAt_iff.mp (d.smooth x)).2.contDiffAt hr
  apply (h.fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq
  filter_upwards [eventually_eventually_nhds.mpr hr] with y hy
  exact fderivWithin_of_mem_nhds hy

abbrev V := E d.X.dim
abbrev W := E d.M.dim

lemma solve (hd : Generic d) (he : Extends d) (x : d.X) (hx : x ∈ drops d)
    (v : V d) (hv : D d x v = 0) (l : V d →L[ℝ] ℝ) (hl : l v = 1)
    (y : W d) (s : ℝ) :
    ∃ u w : V d, fderiv ℝ (matrix d x) (center d x) u v + D d x w = y ∧ l w = s := by
  let A := (D d x).toLinearMap
  let Q := (LinearMap.range A).mkQ
  let R : LinearMap.ker A →ₗ[ℝ] (W d ⧸ LinearMap.range A) :=
    (l.toLinearMap.comp (LinearMap.ker A).subtype).smulRight (Q y)
  obtain ⟨⟨t,u⟩,hu⟩ := (hd.2.2 x hx).2 R
  let : Subsingleton (JetSpec.Time false) := ⟨fun a b => funext fun i => Fin.elim0 i⟩
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  have eq := DFunLike.congr_fun hu (⟨v,hv⟩ : LinearMap.ker A)
  let G := fun p : JetSpec.Time false × V d => matrix d x p.2
  let S := JetSpec.cube false ×ˢ range d.X.model
  let c : JetSpec.Time false × V d := (0,center d x)
  change Q (fderivWithin ℝ G S c (0,u) v) = l v • Q y at eq
  have hS : S ∈ 𝓝 c := by
    apply prod_mem_nhds
    · apply Filter.Eventually.of_forall
      intro z
      exact ⟨le_of_eq (Subsingleton.elim _ _),le_of_eq (Subsingleton.elim _ _)⟩
    · exact range_mem_nhds_isInteriorPoint (interior d he hx)
  have diff := (matrix_smooth d x (interior d he hx)).differentiableAt (by simp)
  have dg := diff.hasFDerivAt.comp c
    (ContinuousLinearMap.snd ℝ (JetSpec.Time false) (V d)).hasFDerivAt
  rw [fderivWithin_of_mem_nhds hS,hl,one_smul] at eq
  have eg : fderiv ℝ G c = _ := dg.fderiv
  rw [eg] at eq
  let b := fderiv ℝ (matrix d x) (center d x) u v
  change Q b = Q y at eq
  have hm : y - b ∈ LinearMap.range A := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change Q (y - b) = 0
    rw [map_sub,eq,sub_self]
  obtain ⟨w,hw⟩ := hm
  change D d x w = y - b at hw
  refine ⟨u,w + (s - l w) • v,?_,?_⟩
  · rw [map_add,map_smul,hv,smul_zero,add_zero,hw]
    exact add_sub_cancel _ _
  · rw [map_add,map_smul,hl,smul_eq_mul,mul_one,add_sub_cancel]

/-- Local equations for a line in the kernel in the affine chart l(v) = 1. -/
def incidence (x : d.X) (l : V d →L[ℝ] ℝ) (p : V d × V d) : W d × ℝ :=
  (matrix d x p.1 p.2,l p.2)

lemma regular (hd : Generic d) (he : Extends d) (x : d.X) (hx : x ∈ drops d)
    (v : V d) (hv : D d x v = 0) (l : V d →L[ℝ] ℝ) (hl : l v = 1) :
    Function.Bijective (fderiv ℝ (incidence d x l) (center d x,v)) := by
  let p := (center d x,v)
  let F := ContinuousLinearMap.fst ℝ (V d) (V d)
  let G := ContinuousLinearMap.snd ℝ (V d) (V d)
  have diff := (matrix_smooth d x (interior d he hx)).differentiableAt (by simp)
  have der := ((diff.hasFDerivAt.comp p F.hasFDerivAt).clm_apply G.hasFDerivAt).prodMk
    (l.hasFDerivAt.comp p G.hasFDerivAt)
  have eq : fderiv ℝ (incidence d x l) p = _ := der.fderiv
  have sur : Function.Surjective (fderiv ℝ (incidence d x l) p) := by
    rintro ⟨y,s⟩
    obtain ⟨u,w,h,k⟩ := solve d hd he x hx v hv l hl y s
    refine ⟨(u,w),?_⟩
    rw [eq]
    change (matrix d x (center d x) w + fderiv ℝ (matrix d x) (center d x) u v,l w) = _
    rw [matrix_center,add_comm,h,k]
  have dim : Module.finrank ℝ (V d × V d) = Module.finrank ℝ (W d × ℝ) := by
    simp only [Module.finrank_prod,V,W,E,Module.finrank_pi, Fintype.card_fin,
      Module.finrank_self]
    rw [d.j.dim,d.l.dim,← d.dim]
    omega
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
    (f := (fderiv ℝ (incidence d x l) p).toLinearMap)).mpr sur,sur⟩

theorem normalizedDrop (hd : Generic d) (he : Extends d) (x : d.X) (hx : x ∈ drops d) :
    ∃ l : V d →L[ℝ] ℝ, ∃ v : V d,
      incidence d x l (center d x,v) = (0,1) ∧
      (∀ w, incidence d x l (center d x,w) = (0,1) → w = v) ∧
      ContDiffAt ℝ ∞ (incidence d x l) (center d x,v) ∧
      Function.Bijective (fderiv ℝ (incidence d x l) (center d x,v)) := by
  have hn : ¬ Function.Injective (D d x) := hx
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,e,ne⟩ := hn
  let v := a - b
  have hv : v ≠ 0 := sub_ne_zero.mpr ne
  have hz : D d x v = 0 := by rw [show v = a - b from rfl,map_sub,e,sub_self]
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  let l := ‖v‖⁻¹ • g
  have hl : l v = 1 := by
    change ‖v‖⁻¹ * g v = 1
    rw [hg,RCLike.ofReal_real_eq_id]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  refine ⟨l,v,?_,?_,?_,regular d hd he x hx v hz l hl⟩
  · simp [incidence,matrix_center,hz,hl]
  · intro w hw
    simp only [incidence,matrix_center,Prod.mk.injEq] at hw
    let K := LinearMap.ker (D d x).toLinearMap
    let u : K := ⟨v,hz⟩
    have hu : u ≠ 0 := fun h => hv (congrArg Subtype.val h)
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp
      (hd.2.2 x hx).1 (⟨w,hw.1⟩ : K)
    have h : c • v = w := congrArg Subtype.val hc
    have h1 := hw.2
    rw [← h,map_smul,hl,smul_eq_mul,mul_one] at h1
    rw [← h,h1,one_smul]
  · exact ((matrix_smooth d x (interior d he hx)).comp (center d x,v)
      contDiffAt_fst |>.clm_apply contDiffAt_snd).prodMk
        (l.contDiff.contDiffAt.comp _ contDiffAt_snd)

section Variation
open MeasureTheory JointTopology.DJetTest JointTopology.DJetAtlas
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
abbrev Base := ℝ × V d
abbrev Vars := Base d × V d

/-- Perturb a homotopy in the matrix variable before evaluating on a normalized vector. -/
def equations (A : P × Base d → V d →L[ℝ] W d) (l : V d →L[ℝ] ℝ)
    (z : P × Vars d) : W d × ℝ :=
  (A (z.1,z.2.1) z.2.2,l z.2.2 - 1)

lemma totalRegular (A : P × Base d → V d →L[ℝ] W d) (l : V d →L[ℝ] ℝ)
    (z : P × Vars d) (hz : equations d A l z = 0)
    (hs : Local A (z.1,z.2.1))
    (ha : Function.Surjective (fun p : P => fderiv ℝ A (z.1,z.2.1) (p,0))) :
    Local (equations d A l) z ∧ Function.Surjective (fderiv ℝ (equations d A l) z) := by
  let F : P × Vars d →L[ℝ] P × Base d :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))
  let G : P × Vars d →L[ℝ] V d :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  constructor
  · obtain ⟨U,ho,hu,h⟩ := hs
    refine ⟨F ⁻¹' U,ho.preimage F.continuous,hu,?_⟩
    exact ((h.comp F.contDiff.contDiffOn (mapsTo_preimage F U)).clm_apply
      G.contDiff.contDiffOn).prodMk ((l.contDiff.comp G.contDiff).contDiffOn.sub
        contDiffOn_const)
  let v := z.2.2
  have hv : l v = 1 := sub_eq_zero.mp (congrArg Prod.snd hz)
  have der := ((((hs.atPoint.differentiableAt (by simp)).hasFDerivAt.comp z
    F.hasFDerivAt).clm_apply G.hasFDerivAt).prodMk
      ((l.hasFDerivAt.comp z G.hasFDerivAt).sub_const 1))
  have eq : fderiv ℝ (equations d A l) z = _ := der.fderiv
  rintro ⟨y,s⟩
  obtain ⟨p,hp⟩ := ha (l.smulRight y)
  refine ⟨(p,0,s • v),?_⟩
  rw [eq]
  change (A (z.1,z.2.1) (s • v) + fderiv ℝ A (z.1,z.2.1) (p,0) v,l (s • v)) = _
  have h0 : A (z.1,z.2.1) v = 0 := congrArg Prod.fst hz
  simp [map_smul,h0,hp,hv]

namespace Two
variable {B V W : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev R := ℝ × ℝ
abbrev Frames (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := R →L[ℝ] V
abbrev Config (B V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := B × Frames V

def test (A : P × B → V →L[ℝ] W) (L : V →L[ℝ] R)
    (z : P × Config B V) : Frames W × Frames R :=
  ((A (z.1,z.2.1)).comp z.2.2,L.comp z.2.2 - ContinuousLinearMap.id ℝ R)

lemma onto (A : P × B → V →L[ℝ] W) (L : V →L[ℝ] R) (z : P × Config B V)
    (hz : test A L z = 0) (hs : DifferentiableAt ℝ A (z.1,z.2.1))
    (ha : Function.Surjective (fun p : P => fderiv ℝ A (z.1,z.2.1) (p,0))) :
    Function.Surjective (fderiv ℝ (test A L) z) := by
  let F : P × Config B V →L[ℝ] P × B :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))
  let G : P × Config B V →L[ℝ] Frames V :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have der := ((hs.hasFDerivAt.comp z F.hasFDerivAt).clm_comp G.hasFDerivAt).prodMk
    (((hasFDerivAt_const L z (𝕜 := ℝ)).clm_comp G.hasFDerivAt).sub_const
      (ContinuousLinearMap.id ℝ R))
  have eq : fderiv ℝ (test A L) z = _ := der.fderiv
  obtain ⟨h0,h1⟩ := Prod.mk.inj hz
  have hi : L.comp z.2.2 = ContinuousLinearMap.id ℝ R := sub_eq_zero.mp h1
  rintro ⟨Y,T⟩
  obtain ⟨p,hp⟩ := ha (Y.comp L)
  refine ⟨(p,0,z.2.2.comp T),?_⟩
  rw [eq]
  change ((A (z.1,z.2.1)).comp (z.2.2.comp T) +
    (fderiv ℝ A (z.1,z.2.1) (p,0)).comp z.2.2,
    L.comp (z.2.2.comp T) + (0 : V →L[ℝ] R).comp z.2.2) = _
  change fderiv ℝ A (z.1,z.2.1) (p,0) = _ at hp
  rw [hp,← ContinuousLinearMap.comp_assoc,h0,ContinuousLinearMap.comp_assoc Y,
    hi,← ContinuousLinearMap.comp_assoc L,hi]
  simp

lemma dim [FiniteDimensional ℝ W] :
    Module.finrank ℝ (Frames W) = 2 * Module.finrank ℝ W := by
  rw [← (LinearMap.toContinuousLinearMap : (R →ₗ[ℝ] W) ≃ₗ[ℝ] Frames W).finrank_eq,
    Module.finrank_linearMap]
  simp [R,Module.finrank_prod]

variable {n : ℕ}
abbrev col (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
def pairMap (i j : Fin n) := (col i).prod (col j)

lemma unique (A : (Fin n → ℝ) →L[ℝ] W)
    (no : ∀ i j (g : Frames (Fin n → ℝ)), A.comp g = 0 →
      (pairMap i j).comp g ≠ ContinuousLinearMap.id ℝ R)
    (u : Fin n → ℝ) (hu : A u = 0) (i : Fin n) (hi : u i = 1)
    (v : Fin n → ℝ) (hv : A v = 0) : v = v i • u := by
  let w := v - v i • u
  have hw : A w = 0 := by simp [w,hu,hv]
  have wi : w i = 0 := by simp [w,hi]
  by_contra h
  have nz : w ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! he
    exact nz (funext he)
  let b := (w j)⁻¹ • w
  let a := u - u j • b
  have bi : b i = 0 := by simp [b,wi]
  have bj : b j = 1 := by simp [b,hj]
  have ai : a i = 1 := by simp [a,hi,bi]
  have aj : a j = 0 := by simp [a,bj]
  have hb : A b = 0 := by simp [b,hw]
  have ha : A a = 0 := by simp [a,hu,hb]
  let g : Frames (Fin n → ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b
  apply no i j g
  · apply ContinuousLinearMap.ext; intro x
    simp [g,ha,hb]
  · apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext <;> simp [g,pairMap,col,ai,aj,bi,bj]
lemma smooth (A : P × B → V →L[ℝ] W) (L : V →L[ℝ] R)
    (U : Set (P × B)) (hs : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (test A L) {z | (z.1,z.2.1) ∈ U} := by
  let F : P × Config B V →L[ℝ] P × B :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))
  let G : P × Config B V →L[ℝ] Frames V :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  exact ((hs.comp F.contDiff.contDiffOn (mapsTo_preimage F U)).clm_comp
    G.contDiff.contDiffOn).prodMk ((contDiffOn_const (c := L) |>.clm_comp
    G.contDiff.contDiffOn).sub contDiffOn_const)

end Two

open JointTopology.DJetAtlas in
def Simple (A : V d →L[ℝ] W d) : Prop :=
  ∀ i j (g : Two.Frames (V d)), A.comp g = 0 →
    (Two.pairMap i j).comp g ≠ ContinuousLinearMap.id ℝ Two.R

open MeasureTheory JointTopology.DJetTest JointTopology.DJetAtlas in
lemma higherNull [FiniteDimensional ℝ P] (A : P × Base d → V d →L[ℝ] W d)
    (U : Set (P × Base d)) (hs : ∀ z ∈ U, Local A z)
    (ha : ∀ z ∈ U, Function.Surjective (fun p : P => fderiv ℝ A z (p,0))) :
    volume ((coord P ∘ Prod.fst) '' {z ∈ U | ¬ Simple d (A z)}) = 0 := by
  let N := fun ij : Fin d.X.dim × Fin d.X.dim =>
    {z : P × Two.Config (Base d) (V d) |
      MultiJet.Incidence.Critical (Two.test A (Two.pairMap ij.1 ij.2)) z.1 z.2}
  have small : volume (⋃ ij, (coord P ∘ Prod.fst) '' N ij) = 0 := by
    apply measure_iUnion_null
    intro ij
    apply MultiJet.Incidence.null_of_equations (B := Two.Config (Base d) (V d))
      (V := Two.Frames (W d) × Two.Frames Two.R)
    intro z _
    exact ⟨Two.test A (Two.pairMap ij.1 ij.2),Eventually.of_forall fun y hy => ⟨y.2,hy⟩⟩
  apply measure_mono_null _ small
  rintro _ ⟨⟨p,b⟩,⟨hb,h⟩,rfl⟩
  unfold Simple at h
  push Not at h
  obtain ⟨i,j,g,hg,eg⟩ := h
  let L := Two.pairMap i j
  have eq : Two.test A L (p,b,g) = 0 := Prod.ext hg (sub_eq_zero.mpr eg)
  refine mem_iUnion.mpr ⟨(i,j),(p,b,g),⟨?_,eq,
    Two.onto A L (p,b,g) eq ((hs _ hb).atPoint.differentiableAt (by simp)) (ha _ hb),?_⟩,rfl⟩
  · obtain ⟨s,op,mem,sm⟩ := hs _ hb
    refine ⟨_,?_,mem,Two.smooth A L s sm⟩
    exact op.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · intro bad
    have bound := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ (fun w => Two.test A L (p,w)) (b,g)).toLinearMap) bad
    change Module.finrank ℝ (Two.Frames (W d) × Two.Frames Two.R) ≤
      Module.finrank ℝ (Base d × Two.Frames (V d)) at bound
    rw [Module.finrank_prod,Module.finrank_prod,Two.dim,Two.dim,Two.dim] at bound
    simp only [Two.R,Base,V,W,E,Module.finrank_prod,Module.finrank_self,
      Module.finrank_pi,Fintype.card_fin] at bound
    rw [d.j.dim,d.l.dim,← d.dim] at bound
    omega

/-- One arbitrarily small parameter works simultaneously in every chart.
The configuration sets may be noncompact and depend on the parameter. -/
theorem regularParameter [FiniteDimensional ℝ P] {ι : Type} [Countable ι]
    (A : ι → P × Base d → V d →L[ℝ] W d) (l : ι → V d →L[ℝ] ℝ)
    (U : ι → Set (P × Base d))
    (hs : ∀ i, ∀ z ∈ U i, Local (A i) z)
    (ha : ∀ i, ∀ z ∈ U i, Function.Surjective (fun p : P => fderiv ℝ (A i) z (p,0))) :
    ∃ᶠ p in 𝓝 (0 : P), ∀ i, (∀ b, (p,b) ∈ U i → Simple d (A i (p,b))) ∧
      ∀ b : Vars d, (p,b.1) ∈ U i →
      equations d (A i) (l i) (p,b) = 0 →
      Function.Surjective (fderiv ℝ (fun x => equations d (A i) (l i) (p,x)) b) := by
  let H := fun i => equations d (A i) (l i)
  let C := fun i => {z : P × Vars d | MultiJet.Incidence.Critical (H i) z.1 z.2}
  let N := fun i => (coord P ∘ Prod.fst) '' C i
  have null : volume (⋃ i, N i) = 0 := by
    apply measure_iUnion_null
    intro i
    apply MultiJet.Incidence.null_of_equations (B := Vars d) (V := W d × ℝ)
    intro z _
    exact ⟨H i,Eventually.of_forall fun y hy => ⟨y.2,hy⟩⟩
  let M := fun i => (coord P ∘ Prod.fst) '' {z ∈ U i | ¬ Simple d (A i z)}
  have small : volume (⋃ i, M i) = 0 :=
    measure_iUnion_null fun i => higherNull d (A i) (U i) (hs i) (ha i)
  obtain ⟨q,hq⟩ := MultiJet.regular_ray (D := P) _ (measure_union_null null small)
  have hq' : Tendsto (fun a : ℝ => a • q) (𝓝[>] 0) (𝓝 (0 : P)) := by
    have h : Tendsto (fun a : ℝ => a • q) (𝓝[>] 0) (𝓝 ((0 : ℝ) • q)) :=
      (continuousAt_id.smul (continuousAt_const (y := q)) :
        ContinuousAt (fun a : ℝ => a • q) 0).continuousWithinAt
    rwa [zero_smul] at h
  apply hq'.frequently
  refine hq.mono ?_
  intro a h i
  constructor
  · intro b hb
    by_contra bad
    exact h (.inr (mem_iUnion.mpr ⟨i,(a • q,b),⟨hb,bad⟩,rfl⟩))
  intro b hb he
  obtain ⟨hL,hR⟩ := totalRegular d (A i) (l i) (a • q,b) he (hs i _ hb) (ha i _ hb)
  by_contra bad
  exact h (.inl (mem_iUnion.mpr ⟨i,⟨(a • q,b),⟨hL,he,hR,bad⟩,rfl⟩⟩))
/-- A family affine in the coefficients needs only a spanning test on its fields. -/
lemma affineResponse (a : Base d → V d →L[ℝ] W d)
    (R : Base d → P →L[ℝ] V d →L[ℝ] W d)
    (p : P) (b : Base d)
    (hs : Local (fun z : P × Base d => a z.2 + R z.2 z.1) (p,b))
    (hr : Function.Surjective (R b)) :
    Function.Surjective (fun q : P =>
      fderiv ℝ (fun z : P × Base d => a z.2 + R z.2 z.1) (p,b) (q,0)) := by
  have h := (hs.atPoint.differentiableAt (by simp)).hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const b p))
  have h' : HasFDerivAt (fun q : P => a b + R b q) (R b) p :=
    (R b).hasFDerivAt.const_add _
  have eq := h.unique h'
  intro y
  obtain ⟨q,rfl⟩ := hr y
  exact ⟨q,DFunLike.congr_fun eq q⟩
end Variation

namespace Cut
open Set Filter
open scoped Topology Classical
variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- Parametrized compact intervals. The interior of each subinterval is open
in the ambient space. A boundary point, if present, is the left endpoint. -/
structure Arc (B : Set X) where
  a : ℝ
  b : ℝ
  lt : a < b
  f : ℝ → X
  cont : ContinuousOn f (Icc a b)
  inj : InjOn f (Icc a b)
  op : ∀ u v, a ≤ u → v ≤ b → IsOpen (f '' Ioo u v)
  clean : ∀ t ∈ Ioo a b, f t ∉ B
  half : f a ∈ B → ∀ v ∈ Ioc a b, f '' Ico a v ∈ 𝓝 (f a)

variable {B : Set X} {S : Finset X} {x : X} {U V : Set X}

def Edge (S : Finset X) (x : X) (U : Set X) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ (∀ z ∈ U, z ∉ S) ∧ x ∈ closure U ∧
  ∃ y ∈ S, x ≠ y ∧ y ∈ closure U ∧ closure U ⊆ U ∪ {x,y}

omit [T2Space X] in
lemma Edge.subset {y : X} (h : Edge S x U) (k : Edge S y V)
    (hx : x ∈ S) (m : (U ∩ V).Nonempty) : V ⊆ U := by
  obtain ⟨z,hz,_,_,c⟩ := h.2.2.2.2
  apply k.2.1.subset_of_closure_inter_subset h.1 (inter_comm U V ▸ m)
  rintro w ⟨hw,hw'⟩
  rcases c hw with hu | hu
  · exact hu
  · simp only [mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact (k.2.2.1 _ hw' hx).elim
    · exact (k.2.2.1 _ hw' hz).elim

lemma Arc.edge (c : Arc B) (u v : ℝ) (hu : c.a ≤ u) (hv : v ≤ c.b)
    (hlt : u < v) (su : c.f u ∈ S) (sv : c.f v ∈ S)
    (h : ∀ t ∈ Ioo u v, c.f t ∉ S) :
    Edge S (c.f u) (c.f '' Ioo u v) ∧ Edge S (c.f v) (c.f '' Ioo u v) := by
  have sub : Icc u v ⊆ Icc c.a c.b := Icc_subset_Icc hu hv
  have co := c.cont.mono sub
  have small : Ioo u v ⊆ Icc u v := Ioo_subset_Icc_self
  have cl : closure (c.f '' Ioo u v) = c.f '' Icc u v := by
    refine Subset.antisymm (closure_minimal (image_mono small)
      (isCompact_Icc.image_of_continuousOn co).isClosed) ?_
    rintro _ ⟨t,ht,rfl⟩
    exact ((co t ht).mono small).mem_closure_image (by rwa [closure_Ioo hlt.ne])
  have left := left_mem_Icc.mpr hlt.le
  have right := right_mem_Icc.mpr hlt.le
  have ne : c.f u ≠ c.f v := fun e => hlt.ne (c.inj (sub left) (sub right) e)
  have avoid : ∀ z ∈ c.f '' Ioo u v, z ∉ S := by
    rintro _ ⟨t,ht,rfl⟩
    exact h t ht
  have con := isPreconnected_Ioo.image c.f (co.mono small)
  have cover : closure (c.f '' Ioo u v) ⊆ (c.f '' Ioo u v) ∪ {c.f u,c.f v} := by
    rw [cl]
    rintro _ ⟨t,⟨ht,ht'⟩,rfl⟩
    rcases ht.eq_or_lt with rfl | l
    · exact Or.inr (by simp)
    rcases ht'.eq_or_lt with rfl | r
    · exact Or.inr (by simp)
    exact Or.inl ⟨t,⟨l,r⟩,rfl⟩
  have lu : c.f u ∈ closure (c.f '' Ioo u v) := cl.symm ▸ mem_image_of_mem _ left
  have lv : c.f v ∈ closure (c.f '' Ioo u v) := cl.symm ▸ mem_image_of_mem _ right
  exact ⟨⟨c.op _ _ hu hv,con,avoid,lu,_,sv,ne,lv,cover⟩,
    ⟨c.op _ _ hu hv,con,avoid,lv,_,su,ne.symm,lu,by rwa [Set.pair_comm]⟩⟩

def Star (S : Finset X) (B : Set X) (x : X) :=
  ∃ F : Finset (Set X), (∀ U, U ∈ F ↔ Edge S x U) ∧
    F.card = if x ∈ B then 1 else 2

omit [T2Space X] in
lemma star_of_cover (hx : x ∈ S) (F : Finset (Set X))
    (h : ∀ U ∈ F, Edge S x U) (n : insert x (⋃ U ∈ F, U) ∈ 𝓝 x)
    (k : F.card = if x ∈ B then 1 else 2) : Star S B x := by
  refine ⟨F,fun U => ⟨h U,fun e => ?_⟩,k⟩
  obtain ⟨z,hz,hU⟩ := mem_closure_iff_nhds.mp e.2.2.2.1 _ n
  rcases hz with rfl | hz
  · exact (e.2.2.1 _ hU hx).elim
  obtain ⟨V,hV,hz'⟩ := mem_iUnion₂.mp hz
  have eq := Subset.antisymm ((h V hV).subset e hx ⟨z,hz',hU⟩)
    (e.subset (h V hV) hx ⟨z,hU,hz'⟩)
  rwa [eq]

omit [T2Space X] in
lemma Arc.cuts (c : Arc B) (S : Finset X) :
    ∃ T : Finset ℝ, ∀ t, t ∈ T ↔ t ∈ Icc c.a c.b ∧ c.f t ∈ S := by
  have fin : (Icc c.a c.b ∩ c.f ⁻¹' (S : Set X)).Finite :=
    Set.Finite.of_injOn (f := c.f) (fun _ h => h.2) (c.inj.mono inter_subset_left) S.finite_toSet
  exact ⟨fin.toFinset,fun t => by rw [Set.Finite.mem_toFinset]; rfl⟩

lemma Arc.star (c : Arc B) (ha : c.f c.a ∈ S) (hb : c.f c.b ∈ S)
    (t : ℝ) (ht : t ∈ Ico c.a c.b) (hs : c.f t ∈ S)
    (ht' : c.a = t → c.f t ∈ B) : Star S B (c.f t) := by
  obtain ⟨T,hT⟩ := c.cuts S
  let R := T.filter (t < ·)
  have r : R.Nonempty := ⟨c.b,Finset.mem_filter.mpr
    ⟨(hT _).mpr ⟨right_mem_Icc.mpr c.lt.le,hb⟩,ht.2⟩⟩
  let v := R.min' r
  obtain ⟨m,tv⟩ := Finset.mem_filter.mp (R.min'_mem r)
  obtain ⟨hv,sv⟩ := (hT v).mp m
  have right := (c.edge t v ht.1 hv.2 tv hs sv (by
    intro z hz sz
    have mz : z ∈ R := Finset.mem_filter.mpr ⟨(hT z).mpr
      ⟨⟨ht.1.trans hz.1.le,hz.2.le.trans hv.2⟩,sz⟩,hz.1⟩
    exact hz.2.not_ge (R.min'_le z mz))).1
  rcases ht.1.eq_or_lt with e|at'
  · subst t
    have bd := ht' rfl
    apply star_of_cover hs {c.f '' Ioo c.a v} _ _ (by simp [bd])
    · simpa using right
    · apply mem_of_superset (c.half bd v ⟨tv,hv.2⟩)
      rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
      rcases hz.eq_or_lt with rfl|hz
      · exact Or.inl rfl
      exact Or.inr (mem_iUnion₂.mpr ⟨_,Finset.mem_singleton_self _,⟨z,⟨hz,hz'⟩,rfl⟩⟩)
  let L := T.filter (· < t)
  have l : L.Nonempty := ⟨c.a,Finset.mem_filter.mpr
    ⟨(hT _).mpr ⟨left_mem_Icc.mpr c.lt.le,ha⟩,at'⟩⟩
  let u := L.max' l
  obtain ⟨n,ut⟩ := Finset.mem_filter.mp (L.max'_mem l)
  obtain ⟨hu,su⟩ := (hT u).mp n
  have left := (c.edge u t hu.1 ht.2.le ut su hs (by
    intro z hz sz
    have mz : z ∈ L := Finset.mem_filter.mpr ⟨(hT z).mpr
      ⟨⟨hu.1.trans hz.1.le,hz.2.le.trans ht.2.le⟩,sz⟩,hz.2⟩
    exact hz.1.not_ge (L.le_max' z mz))).2
  have ne : c.f '' Ioo u t ≠ c.f '' Ioo t v := by
    obtain ⟨z,hz,hz'⟩ := exists_between (show u < t from ut)
    intro eq
    obtain ⟨w,hw,ew⟩ := eq ▸ (show c.f z ∈ c.f '' Ioo u t from ⟨z,⟨hz,hz'⟩,rfl⟩)
    have e := c.inj ⟨ht.1.trans hw.1.le,hw.2.le.trans hv.2⟩
      ⟨hu.1.trans hz.le,hz'.le.trans ht.2.le⟩ ew
    exact (hz'.trans hw.1).ne e.symm
  apply star_of_cover hs {c.f '' Ioo u t,c.f '' Ioo t v} _ _
    (by simp [ne,c.clean t ⟨at',ht.2⟩])
  · simp [left,right]
  · apply mem_of_superset ((c.op u v hu.1 hv.2).mem_nhds
      (show c.f t ∈ c.f '' Ioo u v from ⟨t,⟨ut,tv⟩,rfl⟩))
    rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    rcases lt_trichotomy z t with h|rfl|h
    · exact Or.inr (mem_iUnion₂.mpr ⟨_,Finset.mem_insert_self _ _,⟨z,⟨hz,h⟩,rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr (mem_iUnion₂.mpr ⟨_,Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _),⟨z,⟨h,hz'⟩,rfl⟩⟩)

omit [T2Space X] in
lemma Edge.ends (hx : x ∈ S) (h : Edge S x U) :
    ∃ y ∈ S, x ≠ y ∧ ∀ z ∈ S, Edge S z U ↔ z = x ∨ z = y := by
  obtain ⟨y,hy,ne,cy,sub⟩ := h.2.2.2.2
  refine ⟨y,hy,ne,fun z hz => ⟨fun k => ?_,?_⟩⟩
  · rcases sub k.2.2.2.1 with hu|hu
    · exact (h.2.2.1 z hu hz).elim
    · simpa using hu
  · rintro (rfl|rfl)
    · exact h
    · exact ⟨h.1,h.2.1,h.2.2.1,cy,_,hx,ne.symm,h.2.2.2.1,by rwa [Set.pair_comm]⟩

omit [T2Space X] in
theorem even_of_stars (inc : B ⊆ S) (hs : ∀ x ∈ S, Star S B x) : Even B.ncard := by
  choose! F spec card using hs
  let T := S.biUnion F
  let weight := fun x U => if U ∈ F x then (1 : ZMod 2) else 0
  have row (x) (hx : x ∈ S) :
      ∑ U ∈ T, weight x U = if x ∈ B then 1 else 0 := by
    have sub : F x ⊆ T := fun U h => Finset.mem_biUnion.mpr ⟨x,hx,h⟩
    rw [← Finset.sum_subset sub (fun U _ hu => ite_eq_right hu : ∀ U ∈ T, U ∉ F x → weight x U = 0)]
    calc
      _ = ∑ _U ∈ F x, (1 : ZMod 2) := Finset.sum_congr rfl fun _ h => ite_eq_left h
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,card x hx]; split <;> norm_num; decide
  have col (U) (hu : U ∈ T) : ∑ x ∈ S, weight x U = 0 := by
    obtain ⟨x,hx,ex⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨y,hy,ne,ends⟩ := Edge.ends hx ((spec x hx U).mp ex)
    have sub : ({x,y} : Finset X) ⊆ S := by intro z hz; simp at hz; rcases hz with rfl|rfl <;> assumption
    rw [← Finset.sum_subset sub]
    · have ey := (spec y hy U).mpr ((ends y hy).mpr (.inr rfl))
      rw [Finset.sum_pair ne]; simp [weight,ex,ey]; decide
    · intro z hz h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      exact ite_eq_right (fun e => h ((ends z hz).mp ((spec z hz U).mp e)))
  have bz : ((S.filter (· ∈ B)).card : ZMod 2) = 0 := by
    calc
      _ = ∑ _x ∈ S.filter (· ∈ B), (1 : ZMod 2) := by simp
      _ = ∑ x ∈ S, ∑ U ∈ T, weight x U := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun x hx => (row x hx).symm
      _ = 0 := by rw [Finset.sum_comm]; exact Finset.sum_eq_zero col
  have eq : B = ↑(S.filter (· ∈ B)) := by ext x; simp; exact fun h => inc h
  rw [eq,Set.ncard_coe_finset,even_iff_two_dvd]
  exact (ZMod.natCast_eq_zero_iff _ _).mp bz

def Arc.patch (c : Arc B) : Set X :=
  c.f '' {t | t ∈ Ico c.a c.b ∧ (c.a = t → c.f t ∈ B)}

theorem even_boundary [CompactSpace X]
    (cover : ∀ x : X, ∃ c : Arc B, c.patch ∈ 𝓝 x) : Even B.ncard := by
  choose c hc using cover
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => _root_.interior (c x).patch) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hc x)⟩)
  let S := s.biUnion fun i => {(c i).f (c i).a, (c i).f (c i).b}
  have piece (x : X) : ∃ a : Arc B, a.f a.a ∈ S ∧ a.f a.b ∈ S ∧ x ∈ a.patch := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨c i,Finset.mem_biUnion.mpr ⟨i,hi,by simp⟩,
      Finset.mem_biUnion.mpr ⟨i,hi,by simp⟩,interior_subset hx⟩
  apply even_of_stars (S := S)
  · intro x hx
    obtain ⟨a,ha,_,t,⟨ht,_⟩,rfl⟩ := piece x
    rcases ht.1.eq_or_lt with rfl|h
    · exact ha
    exact (a.clean t ⟨h,ht.2⟩ hx).elim
  · intro x hx
    obtain ⟨a,ha,hb,t,⟨ht,k⟩,rfl⟩ := piece x
    exact a.star ha hb t ht hx k

def model (B : Set X) (x : X) : Set ℝ := if x ∈ B then Ici 0 else univ

def LineChart (B : Set X) (x : X) : Prop :=
  ∃ (f : ℝ → X) (g : X → ℝ), f 0 = x ∧
    (∀ᶠ t in 𝓝[model B x] 0, ContinuousWithinAt f (model B x) t ∧
      g (f t) = t ∧ (f t ∈ B → t = 0 ∧ x ∈ B)) ∧
    ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧ f (g y) = y ∧ g y ∈ model B x

omit [T2Space X] in
lemma LineChart.arc (h : LineChart B x) : ∃ c : Arc B, c.patch ∈ 𝓝 x := by
  obtain ⟨f,g,h0,hf,hg⟩ := h
  have m : (0 : ℝ) ∈ model B x := by simp [model]
  obtain ⟨U,sub,op,hx⟩ := mem_nhds_iff.mp hg
  have good := hf.and ((hf.self_of_nhdsWithin m).1.eventually
    (op.eventually_mem (h0.symm ▸ hx : f 0 ∈ U)))
  obtain ⟨r,hr,sm⟩ := Metric.mem_nhdsWithin_iff.mp good
  let a : ℝ := if x ∈ B then 0 else -(r/2)
  let b := r/2
  have bp : 0 < b := half_pos hr
  have an : a ≤ 0 := by unfold a; split <;> linarith
  have bounds : Icc a b ⊆ Metric.ball 0 r ∩ model B x := by
    intro t ht
    obtain ⟨l,u⟩ := ht
    change t ≤ r/2 at u
    refine ⟨?_,?_⟩
    · rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      unfold a at l
      split at l <;> constructor <;> linarith
    · by_cases h : x ∈ B
      · simpa [model,h] using (show (0 : ℝ) ≤ t by simpa [a,h] using l)
      · simp [model,h]
  have inj : InjOn f (Icc a b) := by
    intro t ht z hz e
    exact (sm (bounds ht)).1.2.1.symm.trans ((congrArg g e).trans (sm (bounds hz)).1.2.1)
  have nh (t) (ht : t ∈ Icc a b) (s : Set ℝ) (hs : s ∈ 𝓝[model B x] t) :
      f '' s ∈ 𝓝 (f t) := by
    have mem := (sm (bounds ht)).2
    have htg := sub mem
    have tend : Tendsto g (𝓝 (f t)) (𝓝[model B x] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by have k := htg.1.tendsto; rwa [(sm (bounds ht)).1.2.1] at k, (op.eventually_mem mem).mono fun y hy =>
        (sub hy).2.2⟩
    filter_upwards [tend hs,op.mem_nhds mem] with y hy hy'
    exact ⟨g y,hy,(sub hy').2.1⟩
  have co : ContinuousOn f (Icc a b) :=
    fun t ht => (sm (bounds ht)).1.1.mono (fun _ h => (bounds h).2)
  have opened (u v) (hu : a ≤ u) (hv : v ≤ b) : IsOpen (f '' Ioo u v) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact nh t ⟨hu.trans ht.1.le,ht.2.le.trans hv⟩ _
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2))
  have bd (t) (ht : t ∈ Icc a b) (ht' : f t ∈ B) : a = t ∧ x ∈ B := by
    obtain ⟨e,k⟩ := (sm (bounds ht)).1.2.2 ht'
    exact ⟨by simp [a,k,e],k⟩
  have lt := an.trans_lt bp
  have clean (t) (ht : t ∈ Ioo a b) : f t ∉ B :=
    fun h => ht.1.ne (bd t (Ioo_subset_Icc_self ht) h).1
  have half (ha : f a ∈ B) (v) (hv : v ∈ Ioc a b) : f '' Ico a v ∈ 𝓝 (f a) := by
    have k := (bd a (left_mem_Icc.mpr lt.le) ha).2
    apply nh a (left_mem_Icc.mpr lt.le)
    have eq : model B x = Ici a := by simp [model,a,k]
    rw [eq]
    exact Ico_mem_nhdsGE hv.1
  let c : Arc B := ⟨a,b,lt,f,co,inj,opened,clean,half⟩
  refine ⟨c,?_⟩
  by_cases k : x ∈ B
  · have ea : a = 0 := by simp [a,k]
    have ex : f a = x := by rw [ea,h0]
    apply mem_of_superset (show f '' Ico a b ∈ 𝓝 x by
      simpa only [ex] using half (ex.symm ▸ k) b ⟨lt,le_rfl⟩)
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,⟨ht,fun e => by rw [← e]; change f a ∈ B; rw [ex]; exact k⟩,rfl⟩
  · have neg : a < 0 := by simp [a,k,hr]
    apply mem_of_superset ((opened a b le_rfl le_rfl).mem_nhds ⟨0,⟨neg,bp⟩,h0⟩)
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,⟨⟨ht.1.le,ht.2⟩,fun e => (ht.1.ne e).elim⟩,rfl⟩

theorem even_of_charts [CompactSpace X] (h : ∀ x, LineChart B x) : Even B.ncard :=
  even_boundary (fun x => (h x).arc)

open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Identification of a neighborhood with a level set in coordinates.
The functions outside the relevant neighborhoods are arbitrary. -/
def Level (B : Set X) (x : X) (z : E) (H : E → F) (R : Set E) (face : Set E) : Prop :=
  ∃ (read : X → E) (write : E → X), read x = z ∧
    (∀ᶠ y in 𝓝 x, ContinuousAt read y ∧ write (read y) = y ∧
      H (read y) = H z ∧ read y ∈ R) ∧
    ∀ᶠ w in 𝓝 z, H w = H z → w ∈ R →
      ContinuousWithinAt write ({v | H v = H z} ∩ R) w ∧ read (write w) = w ∧
      (write w ∈ B → w ∈ face)

omit [T2Space X] in
lemma Level.chart [CompleteSpace E] [CompleteSpace F] {H : E → F} {z : E} {R face : Set E}
    (h : Level B x z H R face) (l : E →L[ℝ] ℝ)
    (region : ∀ w, w ∈ R ↔ l w - l z ∈ model B x)
    (bd : ∀ w ∈ face, l w = l z ∧ x ∈ B)
    (sm : ContDiffAt ℝ ∞ H z)
    (iso : Function.Bijective ((fderiv ℝ H z).prod l)) : LineChart B x := by
  obtain ⟨r,w,eq,hr,hw⟩ := h
  let J := fun v => (H v,l v - l z)
  let M := (fderiv ℝ H z).prod l
  let e := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr iso.1)
    (LinearMap.range_eq_top.mpr iso.2)
  have der : HasFDerivAt J (e : E →L[ℝ] F × ℝ) z :=
    (sm.differentiableAt (by simp)).hasFDerivAt.prodMk (l.hasFDerivAt.sub_const (l z))
  have sj : ContDiffAt ℝ ∞ J z := sm.prodMk (l.contDiff.contDiffAt.sub contDiffAt_const)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let p := sj.toOpenPartialHomeomorph J der hn
  have src : z ∈ p.source := sj.mem_toOpenPartialHomeomorph_source der hn
  have ez : p z = (H z,0) := Prod.ext rfl (sub_self _)
  let γ := fun t : ℝ => p.symm (H z,t)
  have start : γ 0 = z := by unfold γ; rw [← ez,p.left_inv src]
  have valid : ∀ᶠ t : ℝ in 𝓝 0, (H z,t) ∈ p.target :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (p.open_target.eventually_mem (show (H z,(0 : ℝ)) ∈ p.target by rw [← ez]; exact p.map_source src))
  have cg (t : ℝ) (ht : (H z,t) ∈ p.target) : ContinuousAt γ t :=
    (p.continuousAt_symm ht).comp (continuous_const.prodMk continuous_id).continuousAt
  have tr : Tendsto γ (𝓝 0) (𝓝 z) := by simpa only [start] using (cg _ valid.self_of_nhds).tendsto
  have rx := hr.self_of_nhds
  refine ⟨w ∘ γ,fun y => l (r y) - l z,by rw [Function.comp_apply,start,← eq,rx.2.1],?_,?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds valid,
      mem_nhdsWithin_of_mem_nhds (tr.eventually hw),self_mem_nhdsWithin] with t ht hwt mt
    have pair (u : ℝ) (hu : (H z,u) ∈ p.target) : H (γ u) = H z ∧ l (γ u) - l z = u :=
      Prod.mk.inj (show (H (γ u),l (γ u) - l z) = (H z,u) from p.right_inv hu)
    have mem (u : ℝ) (hu : (H z,u) ∈ p.target) (mu : u ∈ model B x) : γ u ∈ R :=
      (region _).mpr (by rwa [(pair u hu).2])
    obtain ⟨c,i,b⟩ := hwt (pair t ht).1 (mem t ht mt)
    refine ⟨c.comp_of_preimage_mem_nhdsWithin (cg t ht).continuousWithinAt ?_,?_,?_⟩
    · have vu : ∀ᶠ u : ℝ in 𝓝 t, (H z,u) ∈ p.target :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (p.open_target.eventually_mem ht)
      filter_upwards [mem_nhdsWithin_of_mem_nhds vu,self_mem_nhdsWithin] with u hu mu
      exact ⟨(pair u hu).1,mem u hu mu⟩
    · rw [Function.comp_apply,i]; exact (pair t ht).2
    · intro h
      obtain ⟨k,k'⟩ := bd _ (b h)
      exact ⟨(pair t ht).2.symm.trans (sub_eq_zero.mpr k),k'⟩
  · have rt : Tendsto r (𝓝 x) (𝓝 z) := by rw [← eq]; exact rx.1
    filter_upwards [hr,rt (p.open_source.mem_nhds src)] with y hy sy
    refine ⟨(l.continuous.continuousAt.comp hy.1).sub continuousAt_const,?_,(region _).mp hy.2.2.2⟩
    have ef : (H z,l (r y) - l z) = p (r y) := Prod.ext hy.2.2.1.symm rfl
    change w (p.symm (H z,l (r y) - l z)) = y
    rw [ef,p.left_inv sy,hy.2.1]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma supplement (A : E →L[ℝ] F) (sur : Function.Surjective A)
    (dim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    ∃ l : E →L[ℝ] ℝ, Function.Bijective (A.prod l) := by
  have bad : ¬Function.Injective A := by
    intro h
    have k := LinearMap.finrank_le_finrank_of_injective (f := A.toLinearMap) h
    omega
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨u,w,e,n⟩ := bad
  let v := u-w
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr n)
  have hz : A v = 0 := by simp [v,e]
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ v hv
  have nz : l v ≠ 0 := hl.symm ▸ hv
  have s : Function.Surjective (A.prod l) := by
    rintro ⟨y,t⟩
    obtain ⟨b,rfl⟩ := sur y
    refine ⟨b + ((t-l b)/l v) • v,?_⟩
    rw [ContinuousLinearMap.prod_apply,map_add,map_smul,hz,smul_zero,add_zero,
      map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,add_sub_cancel]
  have de : Module.finrank ℝ E = Module.finrank ℝ (F × ℝ) := by
    rw [Module.finrank_prod,Module.finrank_self]; exact dim
  exact ⟨l,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank de
    (f := (A.prod l).toLinearMap)).mpr s,s⟩

omit [T2Space X] in
lemma Level.regular {H : E → F} {z : E}
    (h : Level B x z H univ ∅) (hx : x ∉ B)
    (dim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (sm : ContDiffAt ℝ ∞ H z) (sur : Function.Surjective (fderiv ℝ H z)) :
    LineChart B x := by
  obtain ⟨l,iso⟩ := supplement (fderiv ℝ H z) sur dim
  exact h.chart l (by simp [model,hx]) (by simp) sm iso

omit [T2Space X] in
lemma Level.endpoint {H : E → F} {z : E}
    (l : E →L[ℝ] ℝ) (hz : l z = 0)
    (h : Level B x z H {w | 0 ≤ l w} {w | l w = 0}) (hx : x ∈ B)
    (dim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (sm : ContDiffAt ℝ ∞ H z)
    (trans : ∀ u : E, l u = 0 → fderiv ℝ H z u = 0 → u = 0) :
    LineChart B x := by
  have de : Module.finrank ℝ E = Module.finrank ℝ (F × ℝ) := by
    rw [Module.finrank_prod,Module.finrank_self]; exact dim
  apply h.chart l (by simp [model,hx,hz]) (by simp [hx,hz]) sm
  let A := (fderiv ℝ H z).prod l
  have inj : Function.Injective A.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    exact trans u (congrArg Prod.snd hu) (congrArg Prod.fst hu)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank de).mp inj⟩

end Cut

lemma dimension : Module.finrank ℝ (Vars d) = Module.finrank ℝ (W d × ℝ) + 1 := by
  simp only [Vars, Base, V, W, E, Module.finrank_prod, Module.finrank_pi,
    Fintype.card_fin, Module.finrank_self]
  rw [d.j.dim,d.l.dim,← d.dim]
  omega

def time : Vars d →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (V d)).comp (ContinuousLinearMap.fst ℝ _ _)

def initial : V d × V d →L[ℝ] Vars d :=
  ((0 : V d × V d →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)

section Assembly
variable {X : Type} [TopologicalSpace X] {B : Set X} {y : X}

/-- A level presentation at time zero needs only the germ of the original
derivative in the preferred charts. No time derivative is prescribed. -/
theorem endpointChart (hd : Generic d) (he : Extends d)
    (x : d.X) (hx : x ∈ drops d) (hy : y ∈ B)
    (l : V d →L[ℝ] ℝ) (v : V d) (hv : incidence d x l (center d x,v) = (0,1))
    (H : Vars d → W d × ℝ)
    (sm : ContDiffAt ℝ ∞ H (initial d (center d x,v)))
    (slice : H ∘ initial d =ᶠ[𝓝 (center d x,v)] incidence d x l)
    (loc : Cut.Level B y (initial d (center d x,v)) H
      {w | 0 ≤ time d w} {w | time d w = 0}) : Cut.LineChart B y := by
  simp only [incidence,matrix_center,Prod.mk.injEq] at hv
  apply loc.endpoint (time d) rfl hy (dimension d) sm
  rintro ⟨⟨t,b⟩,u⟩ ht hu
  change t = 0 at ht
  subst t
  have der := (sm.differentiableAt (by simp)).hasFDerivAt.comp (center d x,v)
    (initial d).hasFDerivAt
  have eq := der.fderiv.symm.trans (slice.fderiv_eq (𝕜 := ℝ))
  have hz : fderiv ℝ (incidence d x l) (center d x,v) (b,u) = 0 := by
    rw [← eq]
    exact hu
  have e := (regular d hd he x hx v hv.1 l hv.2).1 (hz.trans (map_zero _).symm)
  exact congrArg (initial d) e |>.trans (map_zero _)


open JointTopology.DJetAtlas
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι : Type} [Countable ι]

/-- Local presentations for the projective kernel space at a fixed parameter.
The marked subset consists of one point per original rank drop. -/
def Presented (A : ι → P × Base d → V d →L[ℝ] W d) (l : ι → V d →L[ℝ] ℝ)
    (U : ι → Set (P × Base d)) (p : P) (mark : ↥(drops d) ↪ X) : Prop :=
  (∀ x : ↥(drops d), ∃ (m : V d →L[ℝ] ℝ) (v : V d) (H : Vars d → W d × ℝ),
    incidence d x m (center d x,v) = (0,1) ∧
    ContDiffAt ℝ ∞ H (initial d (center d x,v)) ∧
    H ∘ initial d =ᶠ[𝓝 (center d x,v)] incidence d x m ∧
    Cut.Level (range mark) (mark x) (initial d (center d x,v)) H
      {w | 0 ≤ time d w} {w | time d w = 0}) ∧
  ∀ y ∉ range mark, ∃ i, ∃ b : Vars d, (p,b.1) ∈ U i ∧
    equations d (A i) (l i) (p,b) = 0 ∧
    Cut.Level (range mark) y b (fun u => equations d (A i) (l i) (p,u)) univ ∅

theorem even_of_presentations (hd : Generic d) (he : Extends d)
    (A : ι → P × Base d → V d →L[ℝ] W d) (l : ι → V d →L[ℝ] ℝ)
    (U : ι → Set (P × Base d))
    (hs : ∀ i, ∀ z ∈ U i, Local (A i) z)
    (ha : ∀ i, ∀ z ∈ U i, Function.Surjective (fun p : P => fderiv ℝ (A i) z (p,0)))
    (hp : ∀ᶠ p in 𝓝 (0 : P), (∀ i b, (p,b) ∈ U i → Simple d (A i (p,b))) →
      ∃ (Y : Type) (_ : TopologicalSpace Y)
      (_ : T2Space Y) (_ : CompactSpace Y) (m : ↥(drops d) ↪ Y), Presented d A l U p m) :
    Even (drops d).ncard := by
  obtain ⟨p,sur,build⟩ :=
    ((regularParameter d A l U hs ha).and_eventually hp).exists
  obtain ⟨Y,top,t2,comp,m,bd,inside⟩ := build (fun i => (sur i).1)
  rw [← Nat.card_coe_set_eq,← Set.ncard_range_of_injective m.injective]
  apply Cut.even_of_charts
  intro y
  by_cases hy : y ∈ range m
  · obtain ⟨x,rfl⟩ := hy
    obtain ⟨n,v,H,hv,sm,sl,loc⟩ := bd x
    exact endpointChart d hd he x x.property (mem_range_self _) n v hv H sm sl loc
  obtain ⟨i,b,hb,eq,loc⟩ := inside y hy
  apply loc.regular hy (dimension d) _ ((sur i).2 b hb eq)
  have sm := (totalRegular d (A i) (l i) (p,b) eq (hs i _ hb) (ha i _ hb)).1.atPoint
  exact sm.comp b (contDiffAt_const.prodMk contDiffAt_id)
end Assembly
namespace Cut
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
lemma leftInverseNear (A : E →L[ℝ] F) (h : Function.Injective A) :
    ∃ g : (E →L[ℝ] F) → F →L[ℝ] E,
      ∀ᶠ C in 𝓝 A, ContinuousAt g C ∧ Function.LeftInverse (g C) C := by
  obtain ⟨b,hb⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let B := b.toContinuousLinearMap
  let M := fun C : E →L[ℝ] F => B.comp C
  have cm : Continuous M := continuous_const.clm_comp continuous_id
  have id : M A = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hb v
  refine ⟨fun C => (Ring.inverse (M C)).comp B,?_⟩
  have unit : IsUnit (M A) := id.symm ▸ isUnit_one
  filter_upwards [cm.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds unit)] with C hc
  constructor
  · have c : ContinuousAt Ring.inverse (M C) := by
      obtain ⟨u,e⟩ := (show IsUnit (M C) from hc)
      rw [← e]
      exact NormedRing.inverse_continuousAt u
    exact (c.comp cm.continuousAt).clm_comp continuousAt_const
  · intro v
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel (M C) hc) v

lemma kernelNear (A : E →L[ℝ] F) (l : E →L[ℝ] ℝ) (h : Function.Injective (A.prod l)) :
    ∃ g : (E →L[ℝ] F) → E, ∀ᶠ C in 𝓝 A, ContinuousAt g C ∧
      (∀ v, C v = 0 → l v = 1 → g C = v) ∧
      (¬ Function.Injective C → C (g C) = 0 ∧ l (g C) = 1) := by
  obtain ⟨r,hr⟩ := leftInverseNear _ h
  let G := fun C : E →L[ℝ] F => r (C.prod l) (0,1)
  have co : Continuous (fun C : E →L[ℝ] F => C.prod l) :=
    (ContinuousLinearMap.prodₗᵢ (E := E) (𝕜 := ℝ) (F := F) (G := ℝ) ℝ).continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨G,?_⟩
  filter_upwards [co.continuousAt.eventually hr] with C hc
  have unique (v) (hz : C v = 0) (hu : l v = 1) : G C = v := by
    have e : C.prod l v = (0,1) := Prod.ext hz hu
    exact (congrArg (r (C.prod l)) e.symm).trans (hc.2 v)
  refine ⟨(hc.1.comp (f := fun C : E →L[ℝ] F => C.prod l) co.continuousAt).clm_apply continuousAt_const,unique,?_⟩
  intro hn
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨u,w,e,ne⟩ := hn
  let b := u-w
  have hb : C b = 0 := by simp [b,e]
  have lb : l b ≠ 0 := by
    intro eq
    exact sub_ne_zero.mpr ne (hc.2.injective ((show C.prod l b = 0 from
      Prod.ext hb eq).trans (map_zero _).symm))
  let v := (l b)⁻¹ • b
  have hv : C v = 0 := by simp [v,hb]
  have lv : l v = 1 := by simp [v,lb]
  rw [unique v hv lv]
  exact ⟨hv,lv⟩
variable {X : Type} [TopologicalSpace X]
variable {D : Type} [NormedAddCommGroup D] {B : Set X} {x : X}
lemma liftLevel {z : D} {R face : Set D} {v : E}
    (A : D → E →L[ℝ] F) (l : E →L[ℝ] ℝ)
    (reg : Function.Injective ((A z).prod l)) (hv : A z v = 0) (hl : l v = 1)
    (co : ∀ᶠ b in 𝓝 z, ContinuousAt A b)
    (h : Level B x z (fun b => ¬Function.Injective (A b)) R face)
    (H : D × E → F × ℝ)
    (eq : ∀ b u, H (b,u) = H (z,v) ↔ A b u = 0 ∧ l u = 1) :
    Level B x (z,v) H (Prod.fst ⁻¹' R) (Prod.fst ⁻¹' face) := by
  obtain ⟨r,w,e,hr,hw⟩ := h
  obtain ⟨g,hg⟩ := kernelNear _ l reg
  have bad (b : D) (u : E) (hu : A b u = 0) (h1 : l u = 1) : ¬Function.Injective (A b) := by
    intro hi
    have ze := hi (hu.trans (map_zero _).symm)
    rw [ze,map_zero] at h1
    exact zero_ne_one h1
  have bz := bad z v hv hl
  have tr : Tendsto r (𝓝 x) (𝓝 z) := by rw [← e]; exact hr.self_of_nhds.1
  have cg := co.and (co.self_of_nhds.eventually hg)
  refine ⟨fun y => (r y,g (A (r y))),w ∘ Prod.fst,?_,?_,?_⟩
  · simp only [e,hg.self_of_nhds.2.1 v hv hl]
  · filter_upwards [hr,tr.eventually cg] with y hy cy
    have non : ¬ Function.Injective (A (r y)) := hy.2.2.1.symm ▸ bz
    exact ⟨hy.1.prodMk ((cy.2.1.comp cy.1).comp hy.1),hy.2.1,
      (eq _ _).mpr (cy.2.2.2 non),hy.2.2.2⟩
  · filter_upwards [continuousAt_fst.eventually (hw.and cg)] with p hp
    intro ep rp
    obtain ⟨h0,h1⟩ := (eq p.1 p.2).mp ep
    obtain ⟨cw,ew,bw⟩ := hp.1 (propext (iff_of_true (bad _ _ h0 h1) bz)) rp
    refine ⟨cw.comp continuousAt_fst.continuousWithinAt ?_,?_,bw⟩
    · rintro ⟨b,u⟩ ⟨hu,hb⟩
      obtain ⟨h0',h1'⟩ := (eq b u).mp hu
      exact ⟨propext (iff_of_true (bad b u h0' h1') bz),hb⟩
    · simp only [Function.comp_apply,ew,hp.2.2.2.1 p.2 h0 h1]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma injective_augmented (A : E →L[ℝ] F) (l : E →L[ℝ] ℝ)
    (v : E) (h0 : A v = 0) (h1 : l v = 1)
    (unique : ∀ w, A w = 0 → l w = 1 → w = v) : Function.Injective (A.prod l) := by
  change Function.Injective (A.prod l).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  have ha : A w = 0 := congrArg Prod.fst hw
  have hl : l w = 0 := congrArg Prod.snd hw
  exact add_left_cancel ((unique (v+w) (by simp [ha,h0]) (by simp [hl,h1])).trans
    (add_zero v).symm)
end Cut

section BaseCharts
open JointTopology.DJetAtlas
variable {X : Type} [TopologicalSpace X] {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {ι : Type}

/-- Coordinate description directly on the singular locus in time times source. -/
def BasePresentation (A : ι → P × Base d → V d →L[ℝ] W d)
    (U : ι → Set (P × Base d)) (p : P) (mark : ↥(drops d) ↪ X) : Prop :=
  (∀ x : ↥(drops d), ∃ C : Base d → V d →L[ℝ] W d,
    Local C (0,center d x) ∧
    (∀ᶠ b in 𝓝 (center d x), C (0,b) = matrix d x b) ∧
    Cut.Level (range mark) (mark x) (0,center d x) (fun b => ¬Function.Injective (C b))
      {b | 0 ≤ b.1} {b | b.1 = 0}) ∧
  ∀ y ∉ range mark, ∃ i b, (p,b) ∈ U i ∧ ¬Function.Injective (A i (p,b)) ∧
    Cut.Level (range mark) y b (fun a => ¬Function.Injective (A i (p,a))) univ ∅

lemma simpleVector (A : V d →L[ℝ] W d) (h : Simple d A) (bad : ¬Function.Injective A) :
    ∃ (i : Fin d.X.dim) (v : V d), A v = 0 ∧ Two.col i v = 1 ∧
      Function.Injective (A.prod (Two.col i)) := by
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨a,b,e,n⟩ := bad
  let u := a - b
  have hn : u ≠ 0 := sub_ne_zero.mpr n
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h'
    exact hn (funext h')
  let v := (u i)⁻¹ • u
  have hz : A v = 0 := by simp [v,u,e]
  have hv : v i = 1 := by simp [v,hi]
  refine ⟨i,v,hz,hv,Cut.injective_augmented _ _ v hz hv ?_⟩
  intro w hw h1
  change w i = 1 at h1
  exact (Two.unique A h v hz i hv w hw).trans (by rw [h1,one_smul])

lemma BasePresentation.lift (hd : Generic d) (he : Extends d)
    {A : ι → P × Base d → V d →L[ℝ] W d} {U : ι → Set (P × Base d)}
    {p : P} {mark : ↥(drops d) ↪ X} (h : BasePresentation d A U p mark)
    (hs : ∀ i, ∀ z ∈ U i, Local (A i) z)
    (simple : ∀ i b, (p,b) ∈ U i → Simple d (A i (p,b))) :
    Presented d (fun i : ι × Fin d.X.dim => A i.1) (fun i => Two.col i.2)
      (fun i => U i.1) p mark := by
  constructor
  · intro x
    obtain ⟨C,sm,eq,loc⟩ := h.1 x
    obtain ⟨l,v,hv,unique,_,_⟩ := normalizedDrop d hd he x x.property
    let H := fun w : Vars d => (C w.1 w.2,l w.2)
    refine ⟨l,v,H,hv,?_,?_,?_⟩
    · exact ((sm.atPoint.comp (initial d (center d x,v)) contDiffAt_fst).clm_apply contDiffAt_snd).prodMk
        (l.contDiff.contDiffAt.comp (initial d (center d x,v)) contDiffAt_snd)
    · filter_upwards [continuousAt_fst.eventually eq] with w hw
      exact Prod.ext (DFunLike.congr_fun hw w.2) rfl
    · have c0 := eq.self_of_nhds
      simp only [incidence,Prod.mk.injEq,← c0] at hv unique
      have inj := Cut.injective_augmented (C (0,center d x)) l v hv.1 hv.2
        (fun w hw hw' => unique w ⟨hw,hw'⟩)
      apply Cut.liftLevel C l inj hv.1 hv.2
        (sm.eventually.mono fun _ k => k.atPoint.continuousAt) loc H
      intro b u
      simp only [H,hv.1,hv.2,Prod.mk.injEq]
  · intro y hy
    obtain ⟨i,b,hb,bad,loc⟩ := h.2 y hy
    obtain ⟨j,v,hv,hj,inj⟩ := simpleVector d _ (simple i b hb) bad
    refine ⟨(i,j),(b,v),hb,Prod.ext hv (sub_eq_zero.mpr hj),?_⟩
    have co : ∀ᶠ a in 𝓝 b, ContinuousAt (fun z => A i (p,z)) a := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hs i _ hb).eventually] with a ha
      exact ha.atPoint.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    apply Cut.liftLevel (fun a => A i (p,a)) (Two.col j) inj hv hj co loc
      (fun u => equations d (A i) (Two.col j) (p,u))
    intro a w
    simp only [equations,hv,hj,sub_self,Prod.mk.injEq,sub_eq_zero]

/-- Reduction to families of local matrices describing the same compact
singular locus, before making any transversality assumption on a slice. -/
theorem even_of_base [FiniteDimensional ℝ P] [Countable ι]
    (hd : Generic d) (he : Extends d)
    (A : ι → P × Base d → V d →L[ℝ] W d) (U : ι → Set (P × Base d))
    (hs : ∀ i, ∀ z ∈ U i, Local (A i) z)
    (ha : ∀ i, ∀ z ∈ U i, Function.Surjective (fun p : P => fderiv ℝ (A i) z (p,0)))
    (hp : ∀ᶠ p in 𝓝 (0 : P), ∃ (Y : Type) (_ : TopologicalSpace Y)
      (_ : T2Space Y) (_ : CompactSpace Y) (m : ↥(drops d) ↪ Y), BasePresentation d A U p m) :
    Even (drops d).ncard := by
  apply even_of_presentations d hd he (fun i : ι × Fin d.X.dim => A i.1)
    (fun i => Two.col i.2) (fun i => U i.1) (fun i => hs i.1) (fun i => ha i.1)
  filter_upwards [hp] with p h
  obtain ⟨Y,top,t2,comp,m,k⟩ := h
  intro simple
  have pos : 0 < d.X.dim := by rw [d.j.dim]; omega
  refine ⟨Y,top,t2,comp,m,BasePresentation.lift d hd he k hs ?_⟩
  exact fun i => simple (i,⟨0,pos⟩)
end BaseCharts

namespace Cut
variable {E X : Type} [NormedAddCommGroup E] [TopologicalSpace X]
lemma subtypeLevel {S : Set X} {x : S} (B : Set S) (r : X → E) (w : E → X)
    (H : E → Prop) (R face : Set E) (hz : H (r x))
    (hr : ∀ᶠ y in 𝓝 x.val, ContinuousAt r y ∧ w (r y) = y ∧
      (y ∈ S ↔ H (r y) ∧ r y ∈ R))
    (hw : ∀ᶠ u in 𝓝 (r x), ContinuousAt w u ∧ r (w u) = u)
    (hb : ∀ᶠ y in 𝓝 x, y ∈ B → r y ∈ face) :
    Level B x (r x) H R face := by
  let write : E → S := fun u => if h : w u ∈ S then ⟨w u,h⟩ else x
  have val (u) (hu : w u ∈ S) : (write u).val = w u := by simp [write,hu]
  refine ⟨r ∘ Subtype.val,write,rfl,?_,?_⟩
  · filter_upwards [continuous_subtype_val.continuousAt.eventually hr] with y hy
    obtain ⟨h,k⟩ := hy.2.2.mp y.property
    refine ⟨hy.1.comp continuous_subtype_val.continuousAt,Subtype.ext ?_,
      propext (iff_of_true h hz),k⟩
    exact (val _ (hy.2.1.symm ▸ y.property)).trans hy.2.1
  have tr : Tendsto w (𝓝 (r x)) (𝓝 x.val) := by
    have cw := hw.self_of_nhds.1.tendsto
    rwa [hr.self_of_nhds.2.1] at cw
  have good := hw.and (tr.eventually hr)
  let T := {u | H u = H (r x)} ∩ R
  have cw : ∀ᶠ u in 𝓝 (r x), u ∈ T →
      ContinuousWithinAt write T u ∧ r (write u) = u := by
    filter_upwards [good,eventually_eventually_nhds.mpr good] with u hu near m
    have ok : ∀ᶠ t in 𝓝[T] u, (write t).val = w t := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with t ht mt
      apply val
      apply ht.2.2.2.mpr
      rw [ht.1.2]
      exact ⟨Eq.mpr mt.1 hz,mt.2⟩
    refine ⟨?_,by rw [ok.self_of_nhdsWithin m,hu.1.2]⟩
    apply Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr
    exact hu.1.1.continuousWithinAt.congr_of_eventuallyEq ok (ok.self_of_nhdsWithin m)
  have mem : r x ∈ T := ⟨rfl,(hr.self_of_nhds.2.2.mp x.property).2⟩
  have tw := (cw.self_of_nhds mem).1.tendsto
  have ex : write (r x) = x := Subtype.ext ((val _ (hr.self_of_nhds.2.1.symm ▸ x.property)).trans
    hr.self_of_nhds.2.1)
  rw [ex] at tw
  have bound := eventually_nhdsWithin_iff.mp (tw.eventually hb)
  filter_upwards [cw,bound] with u hu bu
  intro e m
  obtain ⟨c,i⟩ := hu ⟨e,m⟩
  exact ⟨c,i,fun h => i ▸ bu ⟨e,m⟩ h⟩
end Cut

abbrev coords (a : d.X) (q : ℝ × d.X) : Base d :=
  (q.1,extChartAt d.X.model a q.2)

lemma locusLevel {S : Set (ℝ × d.X)} {q : S} (B : Set S)
    (a : d.X) (ha : q.val.2 ∈ (extChartAt d.X.model a).source)
    (hi : q.val.2 ∈ d.X.model.interior d.X)
    (H : Base d → Prop) (R face : Set (Base d)) (hz : H (coords d a q))
    (loc : ∀ᶠ y in 𝓝 q.val, y ∈ S ↔ H (coords d a y) ∧ coords d a y ∈ R)
    (hb : ∀ᶠ y in 𝓝 q, y ∈ B → coords d a y ∈ face) :
    Cut.Level B q (coords d a q) H R face := by
  let e := extChartAt d.X.model a
  apply Cut.subtypeLevel B (coords d a) (fun z => (z.1,e.symm z.2)) H R face hz _ _ hb
  · filter_upwards [loc,continuousAt_snd.preimage_mem_nhds
      (extChartAt_source_mem_nhds' ha)] with y hy sy
    exact ⟨continuousAt_fst.prodMk ((continuousAt_extChartAt' sy).comp continuousAt_snd),
      Prod.ext rfl (e.left_inv sy),hy⟩
  · have target : e.target ∈ 𝓝 (e q.val.2) := by
      have h := (d.X.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
        (chart_mem_atlas _ a) (x := q.val.2) (by simpa only [extChartAt_source] using ha)).mp hi
      exact mem_interior_iff_mem_nhds.mp h
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr target))] with z hz'
    have mem : z.2 ∈ e.target := interior_subset hz'
    have co : ContinuousAt e.symm z.2 := (continuousOn_extChartAt_symm a).continuousAt
      (mem_interior_iff_mem_nhds.mp hz')
    exact ⟨continuousAt_fst.prodMk (co.comp continuousAt_snd),Prod.ext rfl (e.right_inv mem)⟩

section Locus
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}
open JointTopology.DJetAtlas

def Locus (A : ι → P × Base d → V d →L[ℝ] W d) (U : ι → Set (P × Base d))
    (p : P) (S : Set (ℝ × d.X)) : Prop :=
  IsCompact S ∧ (∀ x, ((0 : ℝ),x) ∈ S ↔ x ∈ drops d) ∧
  (∀ x ∈ drops d, ∃ C : Base d → V d →L[ℝ] W d,
    Local C (0,center d x) ∧
    (∀ᶠ b in 𝓝 (center d x), C (0,b) = matrix d x b) ∧
    ∀ᶠ y in 𝓝 ((0 : ℝ),x), y ∈ S ↔ ¬Function.Injective (C (coords d x y)) ∧ 0 ≤ y.1) ∧
  ∀ q ∈ S, q.1 ≠ 0 → q.2 ∈ d.X.model.interior d.X ∧
    ∃ i a, q.2 ∈ (extChartAt d.X.model a).source ∧ (p,coords d a q) ∈ U i ∧
      ∀ᶠ y in 𝓝 q, y ∈ S ↔ ¬Function.Injective (A i (p,coords d a y))

theorem even_of_loci [FiniteDimensional ℝ P] [Countable ι]
    (hd : Generic d) (he : Extends d)
    (A : ι → P × Base d → V d →L[ℝ] W d) (U : ι → Set (P × Base d))
    (hs : ∀ i, ∀ z ∈ U i, Local (A i) z)
    (ha : ∀ i, ∀ z ∈ U i, Function.Surjective (fun p : P => fderiv ℝ (A i) z (p,0)))
    (hp : ∀ᶠ p in 𝓝 (0 : P), ∃ S, Locus d A U p S) : Even (drops d).ncard := by
  apply even_of_base d hd he A U hs ha
  filter_upwards [hp] with p h
  obtain ⟨S,comp,zero,bd,inside⟩ := h
  let m : ↥(drops d) ↪ S :=
    ⟨fun x => ⟨(0,x.val),(zero _).mpr x.property⟩, fun x y e =>
      Subtype.ext (congrArg (fun q : S => q.val.2) e)⟩
  have marked (y : S) : y ∈ range m ↔ y.val.1 = 0 := by
    constructor
    · rintro ⟨x,rfl⟩; rfl
    · intro e
      have hy : (0,y.val.2) ∈ S := by rw [← e]; exact y.property
      exact ⟨⟨y.val.2,(zero _).mp hy⟩,Subtype.ext (Prod.ext e.symm rfl)⟩
  refine ⟨S,inferInstance,inferInstance,isCompact_iff_compactSpace.mp comp,m,?_,?_⟩
  · intro x
    obtain ⟨C,sm,eq,loc⟩ := bd x x.property
    refine ⟨C,sm,eq,?_⟩
    exact locusLevel d (q := m x) (range m) x (mem_extChartAt_source _)
      (interior d he x.property) (fun b => ¬ Function.Injective (C b))
      {b | 0 ≤ b.1} {b | b.1 = 0}
      ((loc.self_of_nhds.mp (m x).property).1) loc
      (Eventually.of_forall fun y => (marked y).mp)
  · intro y hy
    have ne := mt (marked y).mpr hy
    obtain ⟨hi,i,a,ha',mem,loc⟩ := inside y y.property ne
    have bad := loc.self_of_nhds.mp y.property
    refine ⟨i,coords d a y,mem,bad,locusLevel d (q := y) (range m) a ha' hi
      (fun b => ¬Function.Injective (A i (p,b))) univ ∅ bad ?_ ?_⟩
    · simpa using loc
    · filter_upwards [((continuous_fst.comp continuous_subtype_val).continuousAt.eventually
        (eventually_ne_nhds ne))] with z hz
      exact fun k => (hz ((marked z).mp k)).elim
end Locus

section Approximation
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Smooth the coefficients of a continuous displacement in a family of
spanning fields. Only local continuous lifts of the displacement are needed. -/
theorem smoothCoefficients (R : d.X → P →L[ℝ] V d →L[ℝ] W d)
    (A : d.X → V d →L[ℝ] W d)
    (lift : ∀ x : d.X, ∃ a : d.X → P, ContinuousAt a x ∧
      ∀ᶠ y in 𝓝 x, R y (a y) = A y - D d y)
    (safe : ∀ x : d.X, ∀ᶠ z : P × d.X in 𝓝 (0,x),
      Function.Injective (A z.2 + R z.2 z.1))
    (bd : ∀ x ∈ d.X.model.boundary d.X, A x = D d x) :
    ∃ q : d.X → P, ContMDiff d.X.model 𝓘(ℝ,P) ∞ q ∧
      ∀ᶠ p in 𝓝 (0 : P), (∀ x, Function.Injective (D d x + R x (q x + p))) ∧
        ∀ x ∈ d.X.model.boundary d.X, ∀ t ∈ Icc (0 : ℝ) 1,
          Function.Injective (D d x + t • R x (q x + p)) := by
  let := d.compact
  have h := JointTopology.DJetTest.tube (x := (0 : P)) (K := (univ : Set d.X))
    (P := fun p x => Function.Injective (A x + R x p)) isCompact_univ (fun x _ => safe x)
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp h
  let B := Metric.ball (0 : P) (r/2)
  have convex : Convex ℝ B := convex_ball _ _
  let T := fun x : d.X => {p : P | ∃ a, R x a = A x - D d x ∧ p - a ∈ B}
  have ct (x : d.X) : Convex ℝ (T x) := by
    rintro p ⟨a,ha,pa⟩ q ⟨b,hb,qb⟩ s t hs ht st
    refine ⟨s • a + t • b,?_,?_⟩
    · rw [map_add,map_smul,map_smul,ha,hb,← add_smul,st,one_smul]
    · rw [add_sub_add_comm,← smul_sub,← smul_sub]
      exact convex pa qb hs ht st
  have near (x : d.X) : ∃ c : P, ∀ᶠ y in 𝓝 x, c ∈ T y := by
    obtain ⟨a,co,e⟩ := lift x
    refine ⟨a x,?_⟩
    filter_upwards [e,co.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr))]
      with y hy my
    exact ⟨a y,hy,by simpa [B,Metric.mem_ball,dist_eq_norm_sub,norm_sub_rev (a y) (a x)]
      using my⟩
  obtain ⟨q,hq⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    d.X.model (n := ⊤) ct near
  refine ⟨q,q.contMDiff,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : P) (half_pos hr)] with p hp
  have good (x : d.X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Function.Injective (A x + t • (R x (q x + p) - (A x - D d x))) := by
    obtain ⟨a,ha,ma⟩ := hq x
    have bound : ‖q x + p - a‖ < r := by
      rw [add_sub_right_comm]
      have g : ‖q x - a‖ < r/2 := by simpa [B,Metric.mem_ball] using ma
      have k : ‖p‖ < r/2 := by simpa [Metric.mem_ball] using hp
      exact (norm_add_le _ _).trans_lt ((add_lt_add g k).trans_eq (add_halves r))
    have m : t • (q x + p - a) ∈ Metric.ball (0 : P) r := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt bound
    have result := ball m x (mem_univ _)
    change Function.Injective (A x + R x (t • (q x + p - a))) at result
    rwa [map_smul,map_sub,ha] at result
  constructor
  · intro x
    have k := good x 1 (right_mem_Icc.mpr zero_le_one)
    rw [one_smul] at k
    convert k using 2 <;> abel
  · intro x hx t ht
    simpa only [bd x hx,sub_self,sub_zero] using good x t ht
end Approximation
namespace Cut
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
lemma rightInverseNear (A : E →L[ℝ] F) (h : Function.Surjective A) :
    ∃ g : (E →L[ℝ] F) → F →L[ℝ] E,
      ∀ᶠ C in 𝓝 A, ContinuousAt g C ∧ Function.RightInverse (g C) C := by
  obtain ⟨b,hb⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  let B := b.toContinuousLinearMap
  let M := fun C : E →L[ℝ] F => C.comp B
  have cm : Continuous M := continuous_id.clm_comp continuous_const
  have id : M A = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hb v
  refine ⟨fun C => B.comp (Ring.inverse (M C)),?_⟩
  have unit : IsUnit (M A) := id.symm ▸ isUnit_one
  filter_upwards [cm.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds unit)] with C hc
  constructor
  · have c : ContinuousAt Ring.inverse (M C) := by
      obtain ⟨u,e⟩ := (show IsUnit (M C) from hc)
      rw [← e]
      exact NormedRing.inverse_continuousAt u
    exact continuousAt_const.clm_comp (c.comp cm.continuousAt)
  · intro v
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel (M C) hc) v
end Cut

/-- In a trivialization, the extension, differential and spanning fields
give three continuous matrices. Equality and injectivity are invariant
under the simultaneous source and target changes of basis. -/
theorem smoothFromCharts {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (R : d.X → P →L[ℝ] V d →L[ℝ] W d)
    (A : d.X → V d →L[ℝ] W d)
    (charts : ∀ x : d.X, ∃ (a b : d.X → V d →L[ℝ] W d)
        (r : d.X → P →L[ℝ] V d →L[ℝ] W d),
      ContinuousAt a x ∧ ContinuousAt b x ∧ ContinuousAt r x ∧
      Function.Injective (a x) ∧ Function.Surjective (r x) ∧
      ∀ᶠ y in 𝓝 x, ∀ p, (r y p = a y - b y → R y p = A y - D d y) ∧
        (Function.Injective (a y + r y p) → Function.Injective (A y + R y p)))
    (bd : ∀ x ∈ d.X.model.boundary d.X, A x = D d x) :
    ∃ q : d.X → P, ContMDiff d.X.model 𝓘(ℝ,P) ∞ q ∧
      ∀ᶠ p in 𝓝 (0 : P), (∀ x, Function.Injective (D d x + R x (q x + p))) ∧
        ∀ x ∈ d.X.model.boundary d.X, ∀ t ∈ Icc (0 : ℝ) 1,
          Function.Injective (D d x + t • R x (q x + p)) := by
  apply smoothCoefficients d R A _ _ bd
  · intro x
    obtain ⟨a,b,r,ca,cb,cr,_,sur,eq⟩ := charts x
    obtain ⟨g,hg⟩ := Cut.rightInverseNear _ sur
    refine ⟨fun y => g (r y) (a y - b y),
      (hg.self_of_nhds.1.comp cr).clm_apply (ca.sub cb),?_⟩
    filter_upwards [cr.eventually hg,eq] with y hy ey
    exact (ey _).1 (hy.2 _)
  · intro x
    obtain ⟨a,b,r,ca,_,cr,inj,_,eq⟩ := charts x
    obtain ⟨g,hg⟩ := Cut.leftInverseNear _ inj
    have co : ContinuousAt (fun z : P × d.X => a z.2 + r z.2 z.1) (0,x) :=
      (ca.comp continuousAt_snd).add ((cr.comp continuousAt_snd).clm_apply continuousAt_fst)
    have t : Tendsto (fun z : P × d.X => a z.2 + r z.2 z.1) (𝓝 (0,x)) (𝓝 (a x)) := by
      simpa only [map_zero,add_zero] using co.tendsto
    filter_upwards [t.eventually hg,continuousAt_snd.eventually eq] with z hz ez
    exact (ez z.1).2 hz.2.injective


namespace Global
abbrev Mat := V d →L[ℝ] W d
def patch (a : d.X) : Set d.X := (extChartAt d.X.model a).source ∩
  d.f ⁻¹' (extChartAt d.M.model (d.f a)).source

lemma opened (a : d.X) : IsOpen (patch d a) :=
  (isOpen_extChartAt_source _).inter
    ((isOpen_extChartAt_source _).preimage (ContMDiff.continuous d.smooth))

lemma own (a : d.X) : a ∈ patch d a :=
  ⟨mem_extChartAt_source _,mem_extChartAt_source _⟩

def move (a b x : d.X) : Mat d →L[ℝ] Mat d :=
  ((ContinuousLinearMap.compL ℝ (V d) (W d) (W d))
    (tangentCoordChange d.M.model (d.f a) (d.f b) (d.f x))).comp
    ((ContinuousLinearMap.compL ℝ (V d) (V d) (W d)).flip
      (tangentCoordChange d.X.model b a x))

variable {d}
lemma move_self {a x : d.X} (h : x ∈ patch d a) (T : Mat d) : move d a a x T = T := by
  apply ContinuousLinearMap.ext
  intro v
  change tangentCoordChange d.M.model (d.f a) (d.f a) (d.f x)
    (T (tangentCoordChange d.X.model a a x v)) = T v
  rw [tangentCoordChange_self h.1,tangentCoordChange_self h.2]

lemma move_comp {a b c x : d.X} (ha : x ∈ patch d a) (hb : x ∈ patch d b)
    (hc : x ∈ patch d c) (T : Mat d) :
    move d b c x (move d a b x T) = move d a c x T := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [move,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]
  rw [tangentCoordChange_comp (I := d.X.model) (w := c) (x := b) (y := a)
    ⟨⟨hc.1,hb.1⟩,ha.1⟩,tangentCoordChange_comp (I := d.M.model)
    (w := d.f a) (x := d.f b) (y := d.f c) ⟨⟨ha.2,hb.2⟩,hc.2⟩]

lemma change_smooth {X : Space} {a b x : X}
    (ha : x ∈ (extChartAt X.model a).source) (hb : x ∈ (extChartAt X.model b).source) :
    ContMDiffAt X.model 𝓘(ℝ,E X.dim →L[ℝ] E X.dim) ∞
      (tangentCoordChange X.model a b) x := by
  have : IsManifold X.model (∞ + 1) X.carrier := by simpa using X.regular
  let : (tangentBundleCore X.model X).IsContMDiff X.model ∞ :=
    tangentBundleCore.isContMDiff
  apply ((tangentBundleCore X.model X).contMDiffOn_coordChange X.model
    (achart _ a) (achart _ b)).contMDiffAt
  simpa only [tangentBundleCore_baseSet,coe_achart,extChartAt_source] using
    inter_mem (extChartAt_source_mem_nhds' ha) (extChartAt_source_mem_nhds' hb)

lemma move_smooth {a b x : d.X} (ha : x ∈ patch d a) (hb : x ∈ patch d b) :
    ContMDiffAt d.X.model 𝓘(ℝ,Mat d →L[ℝ] Mat d) ∞ (move d a b) x := by
  have s := change_smooth (X := d.X) hb.1 ha.1
  have t := (change_smooth (X := d.M) ha.2 hb.2).comp x (d.smooth x)
  let L := ContinuousLinearMap.compL ℝ (V d) (W d) (W d)
  let R := (ContinuousLinearMap.compL ℝ (V d) (V d) (W d)).flip
  exact ((contMDiff_iff_contDiff.mpr L.contDiff).contMDiffAt.comp x t).clm_comp
    ((contMDiff_iff_contDiff.mpr R.contDiff).contMDiffAt.comp x s)

lemma inj_move {a b x : d.X} (ha : x ∈ patch d a) (hb : x ∈ patch d b)
    (T : Mat d) (ht : Function.Injective T) : Function.Injective (move d a b x T) := by
  intro v w eq
  let X := tangentCoordChange (M := d.X) d.X.model
  let Y := tangentCoordChange (M := d.M) d.M.model
  change Y (d.f a) (d.f b) (d.f x) (T (X b a x v)) =
    Y (d.f a) (d.f b) (d.f x) (T (X b a x w)) at eq
  have inv {M : Space} {c e z : M} (h : z ∈ (extChartAt M.model c).source)
      (k : z ∈ (extChartAt M.model e).source) :
      Function.Injective (tangentCoordChange M.model c e z) := by
    apply Function.LeftInverse.injective (g := tangentCoordChange M.model e c z)
    intro u
    rw [tangentCoordChange_comp ⟨⟨h,k⟩,h⟩,tangentCoordChange_self h]
  exact inv (M := d.X) hb.1 ha.1 (ht (inv (M := d.M) ha.2 hb.2 eq))

lemma inj_iff {a x : d.X} (ha : x ∈ patch d a) (T : Mat d) :
    Function.Injective (move d x a x T) ↔ Function.Injective T := by
  refine ⟨fun h => ?_,inj_move (own d x) ha T⟩
  have k := inj_move ha (own d x) _ h
  rwa [move_comp (own d x) ha (own d x),move_self (own d x)] at k

variable (d)
def localD (a x : d.X) := move d x a x (D d x)

lemma localD_smooth {a x : d.X} (ha : x ∈ patch d a) :
    ContMDiffAt d.X.model 𝓘(ℝ,Mat d) ∞ (localD d a) x := by
  have md := (d.smooth x).mfderiv_const (m := ∞) (by simp)
  apply ((move_smooth (own d x) ha).clm_apply md).congr_of_eventuallyEq
  filter_upwards [(opened d x).mem_nhds (own d x),(opened d a).mem_nhds ha] with y hy ky
  have e : inTangentCoordinates d.X.model d.M.model id d.f
      (mfderiv d.X.model d.M.model d.f) x y = move d y x y (D d y) := by
    rw [inTangentCoordinates_eq _ _ _ (by simpa only [id_eq,extChartAt_source] using hy.1)
      (by simpa only [mem_preimage,extChartAt_source] using hy.2)]
    rfl
  rw [e,move_comp (own d y) hy ky]
  rfl

lemma matrix_eq {a x : d.X} (ha : x ∈ patch d a) :
    localD d a x = matrix d a (extChartAt d.X.model a x) := by
  let e := extChartAt d.X.model a
  let g := extChartAt d.M.model (d.f a)
  have sx : x ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace d.X.dim d.X.kind) a).source := by simpa only [extChartAt_source] using ha.1
  have tx : d.f x ∈ (chartAt (SmoothManifolds.ModelData.ModelSpace d.M.dim d.M.kind) (d.f a)).source := by simpa only [extChartAt_source,mem_preimage] using ha.2
  have it : localD d a x = inTangentCoordinates d.X.model d.M.model id d.f
      (mfderiv d.X.model d.M.model d.f) a x := by
    rw [inTangentCoordinates_eq _ _ _ sx tx]
    rfl
  have dx := (d.smooth x).mdifferentiableAt (by simp)
  have dg : MDifferentiableAt d.M.model 𝓘(ℝ,W d) g (d.f x) :=
    mdifferentiableAt_extChartAt tx
  have de : MDifferentiableWithinAt 𝓘(ℝ,V d) d.X.model e.symm (range d.X.model) (e x) :=
    mdifferentiableWithinAt_extChartAt_symm (e.map_source ha.1)
  have ue : UniqueMDiffWithinAt 𝓘(ℝ,V d) (range d.X.model) (e x) :=
    d.X.model.uniqueDiffWithinAt_image.uniqueMDiffWithinAt
  have df : MDifferentiableWithinAt 𝓘(ℝ,V d) d.M.model (d.f ∘ e.symm)
      (range d.X.model) (e x) :=
    (show MDifferentiableAt d.X.model d.M.model d.f (e.symm (e x)) by
      rwa [e.left_inv ha.1]).comp_mdifferentiableWithinAt _ de
  erw [it,inTangentCoordinates_eq_mfderiv_comp_abuse sx tx,
    ← mfderiv_comp_mfderivWithin_of_eq dx de ue (e.left_inv ha.1),
    ← mfderiv_comp_mfderivWithin_of_eq dg df ue (congrArg d.f (e.left_inv ha.1))]
  exact mfderivWithin_eq_fderivWithin
structure Cover where
  s : Finset d.X
  b : d.X → d.X → ℝ
  smooth : ∀ a, ContMDiff d.X.model 𝓘(ℝ,ℝ) ∞ (b a)
  off : ∀ a x, x ∉ patch d a → ∀ᶠ y in 𝓝 x, b a y = 0
  full : ∀ x, ∃ a ∈ s, x ∈ patch d a ∧ b a x = 1

lemma cover_exists : Nonempty (Cover d) := by
  let := d.compact
  have bumps (a : d.X) : ∃ b : d.X → ℝ, ContMDiff d.X.model 𝓘(ℝ,ℝ) ∞ b ∧
      (∀ x ∉ patch d a, ∀ᶠ y in 𝓝 x, b y = 0) ∧ ∀ᶠ y in 𝓝 a, b y = 1 := by
    obtain ⟨b,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
      d.X.model (n := ⊤) (opened d a).isClosed_compl (isClosed_singleton (x := a))
      (disjoint_singleton_right.mpr (not_not.mpr (own d a)))
    exact ⟨b,b.contMDiff,fun x hx => h0.filter_mono (nhds_le_nhdsSet hx),
      h1.filter_mono (nhds_le_nhdsSet (mem_singleton a))⟩
  choose b sm off atOne using bumps
  let U := fun a => patch d a ∩ _root_.interior {x | b a x = 1}
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun a => (opened d a).inter isOpen_interior)
    (fun a _ => mem_iUnion.mpr ⟨a,own d a,mem_interior_iff_mem_nhds.mpr (atOne a)⟩)
  refine ⟨⟨s,b,sm,off,fun x => ?_⟩⟩
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨a,ha,hx.1,interior_subset (s := {z | b a z = 1}) hx.2⟩

namespace Cover
variable {d} (c : Cover d)
abbrev Params := ↥c.s → Mat d
def R (x : d.X) : c.Params →L[ℝ] Mat d :=
  ∑ i : ↥c.s, c.b i x • ((move d i x x).comp (ContinuousLinearMap.proj i))
def localR (a x : d.X) : c.Params →L[ℝ] Mat d :=
  (move d x a x).comp (c.R x)
end Cover

lemma fromChart (X : Space) (a : X) (v : E X.dim) :
    ContinuousAt (fun y : X => (⟨y,tangentCoordChange X.model a y y v⟩ :
      TangentBundle X.model X)) a := by
  let e := (trivializationAt (E X.dim) (TangentSpace X.model) a).toOpenPartialHomeomorph
  have he : (a,v) ∈ e.target := by
    change (a,v) ∈ (trivializationAt (E X.dim) (TangentSpace X.model) a).target
    rw [TangentBundle.trivializationAt_target]
    exact ⟨mem_chart_source _ a,trivial⟩
  have c : ContinuousAt (fun y : X => (y,v)) a := continuousAt_id.prodMk continuousAt_const
  exact (e.continuousAt_symm he).comp (f := fun y : X => (y,v)) c

lemma toChart (X : Space) (a : X) (z : TangentBundle X.model X) (h : z.1 = a) :
    ContinuousAt (fun w : TangentBundle X.model X =>
      tangentCoordChange X.model w.1 a w.1 w.2) z := by
  let e := (trivializationAt (E X.dim) (TangentSpace X.model) a).toOpenPartialHomeomorph
  have he : z ∈ e.source := by
    change z ∈ (trivializationAt (E X.dim) (TangentSpace X.model) a).source
    rw [TangentBundle.trivializationAt_source,mem_preimage]
    change z.1 ∈ _
    rw [h]
    exact mem_chart_source _ _
  exact (e.continuousAt he).snd

lemma localA_cont (A : d.X → Mat d)
    (co : Continuous (fun z : TangentBundle d.X.model d.X =>
      (⟨d.f z.1,A z.1 z.2⟩ : TangentBundle d.M.model d.M))) (x : d.X) :
    ContinuousAt (fun y => move d y x y (A y)) x := by
  apply continuousAt_clm_apply.mpr
  intro v
  let F := fun z : TangentBundle d.X.model d.X =>
    (⟨d.f z.1,A z.1 z.2⟩ : TangentBundle d.M.model d.M)
  let H := fun y : d.X => (⟨y,tangentCoordChange d.X.model x y y v⟩ :
    TangentBundle d.X.model d.X)
  have c : ContinuousAt (F ∘ H) x := (show Continuous F from co).continuousAt.comp
    (fromChart d.X x v)
  exact (toChart d.M (d.f x) (F (H x)) rfl).comp (f := F ∘ H) c

namespace Cover
variable {d : Data} (c : Cover d)
def term (a : d.X) (i : ↥c.s) (x : d.X) : c.Params →L[ℝ] Mat d :=
  c.b i x • ((move d i a x).comp (ContinuousLinearMap.proj i))

lemma localR_eq {x a : d.X} (ha : x ∈ patch d a) :
    c.localR a x = ∑ i : ↥c.s, c.term a i x := by
  apply ContinuousLinearMap.ext
  intro p
  simp only [localR,R,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,map_sum,map_smul,term]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x ∈ patch d i
  · rw [move_comp hi (own d x) ha]
  · rw [(c.off _ x hi).self_of_nhds,zero_smul,zero_smul]

lemma localR_smooth {x a : d.X} (ha : x ∈ patch d a) :
    ContMDiffAt d.X.model 𝓘(ℝ,c.Params →L[ℝ] Mat d) ∞ (c.localR a) x := by
  have sm (i : ↥c.s) : ContMDiffAt d.X.model 𝓘(ℝ,c.Params →L[ℝ] Mat d) ∞
      (c.term a i) x := by
    by_cases hi : x ∈ patch d i
    · exact (c.smooth i x).smul ((move_smooth hi ha).clm_comp contMDiffAt_const)
    · apply (contMDiffAt_const (c := (0 : c.Params →L[ℝ] Mat d))).congr_of_eventuallyEq
      filter_upwards [c.off i x hi] with y hy
      apply ContinuousLinearMap.ext; intro p; simp [term,hy]
  have sum : ContMDiffAt d.X.model 𝓘(ℝ,c.Params →L[ℝ] Mat d) ∞
      (fun y => ∑ i : ↥c.s, c.term a i y) x :=
    contMDiffAt_finsetSum (fun i _ => sm i)
  apply sum.congr_of_eventuallyEq
  filter_upwards [(opened d a).mem_nhds ha] with y hy
  exact c.localR_eq hy

lemma localR_onto {x a : d.X} (ha : x ∈ patch d a) :
    Function.Surjective (c.localR a x) := by
  intro T
  obtain ⟨i,hi,hx,one⟩ := c.full x
  let j : ↥c.s := ⟨i,hi⟩
  let p : c.Params := Pi.single j (move d a i x T)
  refine ⟨p,?_⟩
  rw [c.localR_eq ha,ContinuousLinearMap.sum_apply,Finset.sum_eq_single j]
  · change c.b i x • move d i a x (p j) = _
    rw [show p j = move d a i x T by simp [p],one,one_smul,move_comp ha hx ha,
      move_self ha]
  · intro k _ hk
    change c.b k x • move d k a x (p k) = 0
    rw [show p k = 0 from Pi.single_eq_of_ne hk _,map_zero,smul_zero]
  · simp

open JointTopology.DJetAtlas
def hom (q : d.X → c.Params) (p : c.Params) (t : ℝ) (x : d.X) :=
  D d x + t • c.R x (q x + p)

def Safe (q : d.X → c.Params) (p : c.Params) :=
  (∀ x, Function.Injective (c.hom q p 1 x)) ∧
    ∀ x ∈ d.X.model.boundary d.X, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (c.hom q p t x)

lemma approximation (A : d.X → Mat d) (inj : ∀ x, Function.Injective (A x))
    (co : Continuous (fun z : TangentBundle d.X.model d.X =>
      (⟨d.f z.1,A z.1 z.2⟩ : TangentBundle d.M.model d.M)))
    (bd : ∀ x ∈ d.X.model.boundary d.X, A x = D d x) :
    ∃ q : d.X → c.Params, ContMDiff d.X.model 𝓘(ℝ,c.Params) ∞ q ∧
      ∀ᶠ p in 𝓝 (0 : c.Params), c.Safe q p := by
  have charts (x : d.X) := localA_cont d A co x
  obtain ⟨q,sq,hq⟩ := smoothFromCharts d c.R A (by
    intro x
    have hx := own d x
    refine ⟨fun y => move d y x y (A y),localD d x,c.localR x,charts x,
      (localD_smooth d hx).continuousAt,(c.localR_smooth hx).continuousAt,
      (inj_iff hx _).mpr (inj x),c.localR_onto hx,?_⟩
    filter_upwards [(opened d x).mem_nhds hx] with y hy
    intro p
    change (move d y x y (c.R y p) = move d y x y (A y) - move d y x y (D d y) → _) ∧
      (Function.Injective (move d y x y (A y) + move d y x y (c.R y p)) → _)
    rw [← map_sub,← map_add]
    refine ⟨fun k => ?_,(inj_iff hy _).mp⟩
    have z := congrArg (move d x y y) k
    rwa [move_comp (own d y) hy (own d y),move_comp (own d y) hy (own d y),
      move_self (own d y),move_self (own d y)] at z) bd
  refine ⟨q,sq,?_⟩
  filter_upwards [hq] with p hp
  exact ⟨fun x => by simpa only [hom,one_smul] using hp.1 x,hp.2⟩

def read (a : d.X) (z : V d) := (extChartAt d.X.model a).symm z

def domain (a : d.X) : Set (V d) :=
  _root_.interior (extChartAt d.X.model a).target ∩ read a ⁻¹' patch d a

lemma domain_open (a : d.X) : IsOpen (domain a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact inter_mem (isOpen_interior.mem_nhds hz.1)
    ((continuousAt_extChartAt_symm'' (interior_subset hz.1)).preimage_mem_nhds
      ((opened d a).mem_nhds hz.2))

lemma domain_mem {a x : d.X} (ha : x ∈ patch d a) (hi : x ∈ d.X.model.interior d.X) :
    extChartAt d.X.model a x ∈ domain a := by
  refine ⟨(d.X.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ a) (x := x) (by simpa only [extChartAt_source] using ha.1)).mp hi,?_⟩
  change (extChartAt d.X.model a).symm (extChartAt d.X.model a x) ∈ patch d a
  rwa [(extChartAt d.X.model a).left_inv ha.1]

def offset (q : d.X → c.Params) (a : d.X) (b : Base d) :=
  let y := read a b.2
  localD d a y + b.1 • c.localR a y (q y)

def fields (a : d.X) (b : Base d) := b.1 • c.localR a (read a b.2)

def family (q : d.X → c.Params) (a : d.X) (z : c.Params × Base d) : Mat d :=
  c.offset q a z.2 + c.fields a z.2 z.1

lemma family_eq (q : d.X → c.Params) (a : d.X) (p : c.Params) (b : Base d) :
    c.family q a (p,b) =
      move d (read a b.2) a (read a b.2) (c.hom q p b.1 (read a b.2)) := by
  simp only [family,offset,fields,hom,localR,localD,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,map_add,map_smul,smul_add,add_assoc]
open JointTopology.DJetAtlas

lemma readSmooth {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : d.X} {z : V d} (hz : z ∈ domain a)
    {g : d.X → G} (h : ContMDiffAt d.X.model 𝓘(ℝ,G) ∞ g (read a z)) :
    ContDiffAt ℝ ∞ (g ∘ read a) z := by
  have he : ContMDiffAt 𝓘(ℝ,V d) d.X.model ∞ (read a) z :=
    (contMDiffOn_extChartAt_symm (I := d.X.model) (n := ∞) a z
      (interior_subset hz.1)).contMDiffAt (mem_interior_iff_mem_nhds.mp hz.1)
  exact contMDiffAt_iff_contDiffAt.mp (h.comp z he)

variable {q : d.X → c.Params}
lemma family_smooth (hq : ContMDiff d.X.model 𝓘(ℝ,c.Params) ∞ q)
    (a : d.X) {z : c.Params × Base d} (hz : z.2.2 ∈ domain a) :
    ContDiffAt ℝ ∞ (c.family q a) z := by
  have hp : read a z.2.2 ∈ patch d a := hz.2
  have pr : ContDiffAt ℝ ∞ (fun k : c.Params × Base d => k.2.2) z :=
    contDiffAt_snd.snd
  have t : ContDiffAt ℝ ∞ (fun k : c.Params × Base d => k.2.1) z :=
    contDiffAt_snd.fst
  have b := (readSmooth hz (localD_smooth d hp)).comp z pr
  have r := (readSmooth hz (c.localR_smooth hp)).comp z pr
  have u := (readSmooth hz (hq _)).comp z pr
  exact (b.add (t.smul (r.clm_apply u))).add (t.smul (r.clm_apply contDiffAt_fst))

lemma family_local (hq : ContMDiff d.X.model 𝓘(ℝ,c.Params) ∞ q)
    (a : d.X) {z : c.Params × Base d} (hz : z.2.2 ∈ domain a) :
    Local (c.family q a) z := by
  exact ⟨{k | k.2.2 ∈ domain a},(domain_open a).preimage
    (continuous_snd.comp continuous_snd),hz,fun y hy =>
      (c.family_smooth hq a hy).contDiffWithinAt⟩

def active (a : d.X) : Set (c.Params × Base d) := {z | z.2.2 ∈ domain a ∧ z.2.1 ≠ 0}

lemma onto (hq : ContMDiff d.X.model 𝓘(ℝ,c.Params) ∞ q) (a : d.X)
    (z : c.Params × Base d) (hz : z ∈ c.active a) :
    Function.Surjective (fun p : c.Params => fderiv ℝ (c.family q a) z (p,0)) := by
  apply affineResponse d (c.offset q a) (c.fields a) z.1 z.2 (c.family_local hq a hz.1)
  intro T
  obtain ⟨p,hp⟩ := c.localR_onto (x := read a z.2.2) (a := a) hz.1.2
    (z.2.1⁻¹ • T)
  exact ⟨p,by change z.2.1 • c.localR a (read a z.2.2) p = T; rw [hp,smul_inv_smul₀ hz.2]⟩

lemma family_coords (q : d.X → c.Params) (p : c.Params) {a : d.X} {z : ℝ × d.X}
    (ha : z.2 ∈ patch d a) :
    Function.Injective (c.family q a (p,coords d a z)) ↔
      Function.Injective (c.hom q p z.1 z.2) := by
  have h : read a (coords d a z).2 = z.2 := (extChartAt d.X.model a).left_inv ha.1
  rw [family_eq,h]
  exact inj_iff ha _

def singular (q : d.X → c.Params) (p : c.Params) : Set (ℝ × d.X) :=
  {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ ¬Function.Injective (c.hom q p z.1 z.2)}

lemma compact_singular (hq : ContMDiff d.X.model 𝓘(ℝ,c.Params) ∞ q) (p : c.Params) :
    IsCompact (c.singular q p) := by
  let := d.compact
  let O := {z : ℝ × d.X | Function.Injective (c.hom q p z.1 z.2)}
  have op : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    let a := z.2
    let F := fun w : ℝ × d.X => localD d a w.2 +
      w.1 • (c.localR a w.2) (q w.2 + p)
    have cf : ContinuousAt F z := by
      have co := (c.localR_smooth (own d a)).continuousAt.comp
        (continuousAt_snd (p := z))
      exact ((localD_smooth d (own d a)).continuousAt.comp continuousAt_snd).add
        (continuousAt_fst.smul (co.clm_apply
          (((hq a).continuousAt.comp continuousAt_snd).add continuousAt_const)))
    have eq (w : ℝ × d.X) : F w = move d w.2 a w.2 (c.hom q p w.1 w.2) := by
      simp only [F,hom,localD,localR,ContinuousLinearMap.comp_apply,map_add,map_smul]
    obtain ⟨g,hg⟩ := Cut.leftInverseNear (F z) (by
      rw [eq]; exact (inj_iff (own d a) _).mpr hz)
    filter_upwards [cf.eventually hg,continuousAt_snd.preimage_mem_nhds
      ((opened d a).mem_nhds (own d a))] with w hw hm
    apply (inj_iff hm _).mp
    rw [← eq]
    exact hw.2.injective
  exact (isCompact_Icc.prod (isCompact_univ (X := d.X.carrier))).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter op.isClosed_compl)
    (fun z hz => ⟨hz.1,trivial⟩)

lemma zero (q : d.X → c.Params) (p : c.Params) (x : d.X) :
    ((0 : ℝ),x) ∈ c.singular q p ↔ x ∈ drops d := by
  simp [singular,hom,drops]

lemma slice (hq : ContMDiff d.X.model 𝓘(ℝ,c.Params) ∞ q)
    (p : c.Params) {x : d.X} (hi : x ∈ d.X.model.interior d.X) :
    Local (fun b => c.family q x (p,b)) (0,center d x) ∧
    ∀ᶠ b in 𝓝 (center d x), c.family q x (p,0,b) = matrix d x b := by
  have hm := domain_mem (own d x) hi
  constructor
  · refine ⟨{b | b.2 ∈ domain x},(domain_open x).preimage continuous_snd,hm,?_⟩
    intro b hb
    exact ((c.family_smooth hq x (z := (p,b)) hb).comp b
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · filter_upwards [(domain_open x).mem_nhds hm] with b hb
    have h := matrix_eq d (x := read x b) (a := x) hb.2
    have e : extChartAt d.X.model x (read x b) = b :=
      (extChartAt d.X.model x).right_inv (interior_subset hb.1)
    rw [e] at h
    rw [family_eq]
    change move d (read x b) x (read x b) (c.hom q p 0 (read x b)) = _
    simpa only [localD,hom,zero_smul,add_zero] using h

lemma locus (hi : drops d ⊆ d.X.model.interior d.X)
    (hq : ContMDiff d.X.model 𝓘(ℝ,c.Params) ∞ q)
    (p : c.Params) (hp : c.Safe q p) :
    Locus d (fun i : ↥c.s => c.family q i) (fun i => c.active i) p (c.singular q p) := by
  refine ⟨c.compact_singular hq p,c.zero q p,?_,?_⟩
  · intro x hx
    obtain ⟨sm,eq⟩ := c.slice hq p (hi hx)
    refine ⟨fun b => c.family q x (p,b),sm,eq,?_⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
      continuousAt_snd.preimage_mem_nhds ((opened d x).mem_nhds (own d x))] with y hy hx'
    change (y.1 ∈ Icc 0 1 ∧ ¬Function.Injective (c.hom q p y.1 y.2)) ↔
      ¬Function.Injective (c.family q x (p,coords d x y)) ∧ 0 ≤ y.1
    have lt : y.1 < 1 := hy
    rw [c.family_coords q p hx',mem_Icc,and_iff_left lt.le,and_comm]
  · intro z hz nz
    have hx : z.2 ∈ d.X.model.interior d.X := by
      apply (d.X.model.isInteriorPoint_iff_not_isBoundaryPoint z.2).mpr
      exact fun h => hz.2 (hp.2 _ h _ hz.1)
    obtain ⟨a,ha,hax,_⟩ := c.full z.2
    refine ⟨hx,⟨a,ha⟩,a,hax.1,⟨domain_mem hax hx,nz⟩,?_⟩
    have lt : z.1 < 1 := hz.1.2.lt_of_ne fun e => hz.2 (by rw [e]; exact hp.1 _)
    have pos : 0 < z.1 := hz.1.1.lt_of_ne nz.symm
    filter_upwards [continuousAt_fst.preimage_mem_nhds (Ioo_mem_nhds pos lt),
      continuousAt_snd.preimage_mem_nhds ((opened d a).mem_nhds hax)] with y hy h
    change (y.1 ∈ Icc 0 1 ∧ ¬Function.Injective (c.hom q p y.1 y.2)) ↔
      ¬Function.Injective (c.family q a (p,coords d a y))
    rw [c.family_coords q p h,and_iff_right (Ioo_subset_Icc_self hy)]

end Cover
end Global

/-- Count rank defects by the boundary of a transverse family of bundle
maps. The argument works with the full track differential and does not
use a choice of cell decomposition or a restriction on the source model. -/
theorem parityOfExtension : DoubleTraceSpec.parity := by
  intro d hd he
  obtain ⟨c⟩ := Global.cover_exists d
  have hi := interior d he
  obtain ⟨A,inj,co,bd⟩ := he
  obtain ⟨q,hq,safe⟩ := c.approximation A inj co bd
  refine even_of_loci d hd ⟨A,inj,co,bd⟩ (fun i : ↥c.s => c.family q i)
    (fun i => c.active i) (fun i z hz => c.family_local hq i hz.1)
    (fun i => c.onto hq i) ?_
  exact safe.mono fun p hp => ⟨c.singular q p,c.locus hi hq p hp⟩

theorem parity : DoubleTraceParitySpec.parity := fun _ => parityOfExtension

end IndexGeometry.TOP08.DoubleTraceParity
