import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJetChartChange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJetParameterJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.HahnBanach
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DJetTest
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MultiJet
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
namespace IndexGeometry.TOP08.MultiJet
open JetSpec

variable {X Y M : Space}

/-- Dimension of the normal space to a matrix rank stratum. -/
theorem normalDimension (A : E X →ₗ[ℝ] E M) :
    Module.finrank ℝ (Normal (X := X) (Y := M) A) =
    (X.dim - Module.finrank ℝ (LinearMap.range A)) *
    (M.dim - Module.finrank ℝ (LinearMap.range A)) := by
  have h := A.finrank_range_add_finrank_ker
  have k := (LinearMap.range A).finrank_quotient_add_finrank
  rw [show Module.finrank ℝ (E X) = X.dim by simp [E]] at h
  rw [show Module.finrank ℝ (E M) = M.dim by simp [E]] at k
  unfold Normal
  rw [Module.finrank_linearMap]
  exact congrArg₂ Nat.mul (by omega) (by omega)

theorem injective_of_rank_transverse (A : E X →ₗ[ℝ] E M)
    (L : E X →ₗ[ℝ] Normal (X := X) (Y := M) A)
    (h : Function.Surjective L) (hd : 2 * X.dim < M.dim) :
    Function.Injective A := by
  have bound := LinearMap.finrank_le_finrank_of_surjective h
  rw [normalDimension (X := X) (M := M) A, show Module.finrank ℝ (E X) = X.dim by simp [E]] at bound
  have k := A.finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ (E X) = X.dim by simp [E]] at k
  by_contra hn
  have pos := Submodule.one_le_finrank_iff.mpr (mt LinearMap.ker_eq_bot.mp hn)
  have lt : X.dim < M.dim - Module.finrank ℝ (LinearMap.range A) := by omega
  have hp : 1 ≤ X.dim - Module.finrank ℝ (LinearMap.range A) := by omega
  exact (not_le.mpr lt) ((Nat.le_mul_of_pos_left _ hp).trans bound)

theorem pair_obstruction (A : E X →ₗ[ℝ] E M) (B : E Y →ₗ[ℝ] E M)
    (hd : X.dim + Y.dim < M.dim)
    (h : ∀ w : E M, ∃ u v, A u - B v = w) : False := by
  let L : E X × E Y →ₗ[ℝ] E M := A.comp (LinearMap.fst _ _ _) - B.comp (LinearMap.snd _ _ _)
  have sur : Function.Surjective L := by
    intro w
    obtain ⟨u,v,hv⟩ := h w
    exact ⟨(u,v),hv⟩
  have he := LinearMap.finrank_le_finrank_of_surjective sur
  simp [E, Module.finrank_prod] at he
  omega

variable {n : ℕ} {P : Fin n → Space} {g : MapsAt P M false} {C : Fixed P false}

private theorem zero_mem : (0 : Time false) ∈ cube false :=
  ⟨le_rfl, fun i => Fin.elim0 i⟩

private theorem static_velocity (i : Fin n) (x : P i) (u : Time false) (v : E (P i)) :
    velocity g 0 i x u v = spatial g 0 i x v := by
  have hu : u = 0 := funext fun i => Fin.elim0 i
  let L : Time false →L[ℝ] E M := mfderivWithin 𝓘(ℝ,Time false) M.model (fun s => g i (s,x)) (cube false) 0
  change L u + _ = _
  rw [hu, map_zero, zero_add]

theorem free_immersion (hg : General C 2 g) (i : Fin n) (x : P i)
    (hx : (0,x) ∉ C i) (hd : 2 * (P i).dim < M.dim) :
    Function.Injective (spatial g 0 i x) := by
  have test := hg 0 zero_mem 1 (by decide) (fun _ => i) (fun _ => x)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => rfl) univ
  have reg := test (by
    intro a h
    exact ⟨0,0,0,fun j hj => False.elim (hx hj)⟩)
  apply injective_of_rank_transverse (X := P i) (M := M) (spatial g 0 i x)
    ((rankD g 0 i x).comp (LinearMap.inr ℝ (Time false) (E (P i)))) _ hd
  intro h
  obtain ⟨u,w,v,hv⟩ := reg 0 (fun _ => h)
  have hu : u = 0 := funext fun i => Fin.elim0 i
  subst u
  exact ⟨v 0, (hv 0 trivial).2 trivial⟩

/-- A single fixed branch imposes no restriction modulo common translation. -/
theorem one_fixed {q : ℕ} (i : Fin q → Fin n) (x : ∀ j, P (i j))
    (J : Set (Fin q)) (k : Fin q) (hj : ∀ j ∈ J, j = k) :
    Onto g 0 i x ∅ J := by
  intro a h
  refine ⟨0,-a k,0,?_⟩
  intro j hm
  rw [hj j hm]
  exact ⟨by simp [static_velocity], fun e => False.elim e⟩

theorem no_coincidence (hg : General C 2 g) (z : Fin 2 → Σ i, P i)
    (hz : Function.Injective z)
    (hd : (P (z 0).1).dim + (P (z 1).1).dim < M.dim)
    (free : ¬ ((0,(z 0).2) ∈ C (z 0).1 ∧ (0,(z 1).2) ∈ C (z 1).1))
    (hit : ∀ j k, g (z j).1 (0,(z j).2) = g (z k).1 (0,(z k).2)) : False := by
  have test := hg 0 zero_mem 2 le_rfl (fun j => (z j).1) (fun j => (z j).2) hz hit ∅
  have reg := test (by
    by_cases hf : (0,(z 0).2) ∈ C (z 0).1
    · apply one_fixed _ _ _ 0
      intro j hj
      fin_cases j
      · rfl
      · exact False.elim (free ⟨hf,hj⟩)
    · apply one_fixed _ _ _ 1
      intro j hj
      fin_cases j
      · exact False.elim (hf hj)
      · rfl)
  apply pair_obstruction (X := P (z 0).1) (Y := P (z 1).1) (M := M)
    (spatial g 0 (z 0).1 (z 0).2) (spatial g 0 (z 1).1 (z 1).2) hd
  intro a
  obtain ⟨u,w,v,hv⟩ := reg (fun j => if j = 0 then a else 0) 0
  have h₀ := (hv 0 trivial).1
  have h₁ := (hv 1 trivial).1
  simp only [static_velocity, ite_true, one_ne_zero, ite_false, zero_add] at h₀ h₁
  exact ⟨v 0,v 1,by rw [h₀,h₁,add_sub_cancel_right]⟩

theorem embedding : JetSpec.embedding := by
  intro n P inst M g C had hg hd hfix hi
  have inj : Function.Injective (fun p : Σ i, P i => g p.1 (0,p.2)) := by
    intro p q he
    by_contra hn
    let z : Fin 2 → Σ i, P i := fun j => if j = 0 then p else q
    have hz : Function.Injective z := by
      intro j k hj
      fin_cases j <;> fin_cases k <;> simp_all only [z, Fin.zero_eta, Fin.reduceFinMk,
        ite_true, one_ne_zero, ite_false, Ne.symm hn]
    apply no_coincidence hg z hz
    · have hp := hd p.1
      have hq := hd q.1
      change (P p.1).dim + (P q.1).dim < M.dim
      omega
    · exact fun h => hn (hi h.1 h.2 he)
    · intro j k
      fin_cases j <;> fin_cases k
      · rfl
      · exact he
      · exact he.symm
      · rfl
  refine ⟨fun i => ?_,inj⟩
  have sm := ((had i).2 0 zero_mem).1
  have single : Function.Injective (fun x => g i (0,x)) := by
    intro x y he
    exact eq_of_heq (Sigma.mk.inj (inj (a₁ := ⟨i,x⟩) (a₂ := ⟨i,y⟩) he)).2
  refine ⟨⟨sm, fun x => ?_⟩,(ContMDiff.continuous sm).isClosedEmbedding single |>.isEmbedding⟩
  by_cases h : (0,x) ∈ C i
  · exact hfix i x h
  · exact free_immersion hg i x h (hd i)


open MeasureTheory JointTopology.DJetTest
section Parameters
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

/-- Near a bad incidence choose configuration coordinates and a regular
system of equations for the total family. The equations only have to
describe the bad locus on one stratum at a time. -/
def LocalFailure {Z : Type} [TopologicalSpace Z] (A : Set (D × Z)) (z : D × Z) :=
  ∃ (B V : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B)
    (_ : FiniteDimensional ℝ B) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (c : D × Z → B) (H : D × B → V),
    ContinuousAt c z ∧ JointTopology.DJetAtlas.Local H (z.1,c z) ∧
    H (z.1,c z) = 0 ∧ Function.Surjective (fderiv ℝ H (z.1,c z)) ∧
    ∀ᶠ y in 𝓝 z, y ∈ A → H (y.1,c y) = 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun b => H (y.1,b)) (c y))

theorem exceptional_null {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z]
    (A : Set (D × Z)) (h : ∀ z ∈ A, LocalFailure A z) :
    volume ((coord D ∘ Prod.fst) '' A) = 0 := by
  let := JointTopology.DJetAtlas.finite_second D
  apply SmoothManifolds.Ch04.SardVanishingLayer.image_null_of_locally_image_null
  intro z hz
  obtain ⟨B,V,gb,nb,fb,gv,nv,fv,c,H,hc,hs,h0,ho,hbad⟩ := h z hz
  obtain ⟨N,hn,he⟩ := slice_null hs h0 ho
  have near := (continuousAt_fst.prodMk_nhds hc).eventually he
  obtain ⟨U,hu,op,mem⟩ := mem_nhds_iff.mp (near.and hbad)
  refine ⟨U,op,mem,measure_mono_null ?_ hn⟩
  rintro _ ⟨y,⟨hy,hU⟩,rfl⟩
  obtain ⟨reg,bad⟩ := hu hU
  exact by_contra fun hn' => (bad hy).2 (reg (bad hy).1 hn').2

/-- Countably many incidence strata can be handled on a common ray.
Rescale the exceptional sets, not the configurations. -/
theorem regular_ray (N : Set (Fin (Module.finrank ℝ D) → ℝ)) (hn : volume N = 0) :
    ∃ p : D, ∃ᶠ a in 𝓝[>] (0 : ℝ), coord D (a • p) ∉ N := by
  let t := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity⟩
  have null : volume (⋃ k, (fun x => t k • x) ⁻¹' N) = 0 := by
    apply measure_iUnion_null
    intro k
    rw [Measure.addHaar_preimage_smul volume (show t k ≠ 0 by unfold t; positivity) N,
      hn, mul_zero]
  obtain ⟨v,hv⟩ := (ae_iff.mpr (show volume {x | ¬ x ∉ ⋃ k, (fun y => t k • y) ⁻¹' N} = 0 by
    simpa only [not_not, ofPred_mem_eq] using null)).exists
  refine ⟨(coord D).symm v,ht.frequently (Eventually.frequently (Eventually.of_forall ?_))⟩
  intro k
  rw [map_smul,ContinuousLinearEquiv.apply_symm_apply]
  exact fun h => hv (mem_iUnion.mpr ⟨k,h⟩)

variable {b : Bool} {f : MapsAt P M b} {K : Fixed P b} {r qmax : ℕ}
  {s : Fin r → PositionSpec.Stratum M}

/-- Suffices to cover all failures by countably many local critical-value
problems. This accommodates noncompact distinct-point configuration spaces. -/
theorem select_variation (F : D → MapsAt P M b) (h0 : F 0 = f)
    (hs : ∀ i, ContMDiffOn (𝓘(ℝ,D).prod (𝓘(ℝ,Time b).prod (P i).model)) M.model ∞
      (fun p => F p.1 i p.2) (univ ×ˢ (cube b ×ˢ univ)))
    (ha : ∀ p, Admissible (F p) ∧ Stationary K f (F p))
    {ι : Type} [Countable ι] (Z : ι → Type) [∀ j, TopologicalSpace (Z j)]
    [∀ j, SecondCountableTopology (Z j)] (A : ∀ j, Set (D × Z j))
    (hl : ∀ j z, z ∈ A j → LocalFailure (A j) z)
    (hc : ∀ p, (∀ j x, (p,x) ∉ A j) → General K qmax (F p) ∧ Sheets K s (F p)) :
    ∃ H : ℝ → MapsAt P M b, H 0 = f ∧
      (∀ i, ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Time b).prod (P i).model)) M.model ∞
        (fun p => H p.1 i p.2) (univ ×ˢ (cube b ×ˢ univ))) ∧
      (∀ a, Admissible (H a) ∧ Stationary K f (H a)) ∧
      ∃ᶠ a in 𝓝[>] (0 : ℝ), General K qmax (H a) ∧ Sheets K s (H a) := by
  obtain ⟨p,hp⟩ := regular_ray (D := D) _ (measure_iUnion_null fun j =>
    exceptional_null (A j) (hl j))
  refine ⟨fun a => F (a • p), by simpa using h0, ?_, fun a => ha _, ?_⟩
  · intro i
    have sm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ (fun a : ℝ => a • p) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
    exact (hs i).comp ((sm.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun _ h => ⟨trivial,h.2⟩)
  · exact hp.mono fun a h => hc _ fun j x hx =>
      h (mem_iUnion.mpr ⟨j,(a • p,x),hx,rfl⟩)
end Parameters

section Interpolation
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

structure Variations (U V : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  D : Type
  [group : NormedAddCommGroup D]
  [space : NormedSpace ℝ D]
  [finite : FiniteDimensional ℝ D]
  eval : D →ₗ[ℝ] (U → V)
  smooth : ContDiff ℝ ∞ (fun p : D × U => eval p.1 p.2)

attribute [instance] Variations.group Variations.space Variations.finite

def affine : Variations U V where
  D := (U →L[ℝ] V) × V
  eval := {
    toFun := fun p x => p.1 x + p.2
    map_add' := by intros; ext; simp [add_add_add_comm]
    map_smul' := by intros; ext; simp [smul_add] }
  smooth := (contDiff_fst.fst.clm_apply contDiff_snd).add contDiff_fst.snd

namespace Variations
variable (A : Variations U V)

def raiseDegree : Variations U V where
  D := (U × ℝ) →L[ℝ] A.D
  eval := {
    toFun := fun p x => A.eval (p (x,1)) x
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  smooth := A.smooth.comp ((contDiff_fst.clm_apply
    (contDiff_snd.prodMk contDiff_const)).prodMk contDiff_snd)

omit [FiniteDimensional ℝ V] in
theorem multiply (L : U × ℝ →L[ℝ] ℝ) (d : A.D) :
    ∃ p : A.raiseDegree.D, A.raiseDegree.eval p = fun x => L (x,1) • A.eval d x := by
  refine ⟨L.smulRight d,?_⟩
  funext x
  change A.eval (L (x,1) • d) x = _
  simp

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
theorem smoothAt (d : A.D) (x : U) : DifferentiableAt ℝ (A.eval d) x :=
  (A.smooth.comp (contDiff_const (c := d) |>.prodMk contDiff_id)).differentiable
    (by simp) x

/-- Prescribe the first jet after multiplying by an arbitrary nonzero
cutoff at x, killing the first jets of the unweighted variation on S. -/
def Interpolates (k : ℕ) : Prop :=
  ∀ (S : Finset U), S.card ≤ k → ∀ x ∉ S, ∀ b : U → ℝ, DifferentiableAt ℝ b x →
    b x ≠ 0 → ∀ (v : V) (T : U →L[ℝ] V), ∃ d : A.D,
      b x • A.eval d x = v ∧ HasFDerivAt (b • A.eval d) T x ∧
      ∀ y ∈ S, A.eval d y = 0 ∧ HasFDerivAt (A.eval d) (0 : U →L[ℝ] V) y

theorem affine_interpolates : (affine (U := U) (V := V)).Interpolates 0 := by
  intro S hs x hx b hb hn v T
  let w := (b x)⁻¹ • v
  let L := (b x)⁻¹ • (T - (fderiv ℝ b x).smulRight w)
  let d : (affine (U := U) (V := V)).D := (L,w - L x)
  have he : affine.eval d x = w := add_sub_cancel _ _
  have hd : HasFDerivAt (affine.eval d) L x :=
    L.hasFDerivAt.add_const (w - L x)
  refine ⟨d,by rw [he]; exact smul_inv_smul₀ hn _,?_,?_⟩
  · have h := hb.hasFDerivAt.smul hd
    rw [he,show b x • L = T - (fderiv ℝ b x).smulRight w from smul_inv_smul₀ hn _,
      sub_add_cancel] at h
    exact h
  · simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]

omit [FiniteDimensional ℝ U] in
private theorem separate {k : ℕ} (S : Finset U) (hs : S.card ≤ k + 1) (x : U) (hx : x ∉ S) :
    ∃ (T : Finset U) (L : U × ℝ →L[ℝ] ℝ), T ⊆ S ∧ T.card ≤ k ∧ L (x,1) ≠ 0 ∧
      ∀ y ∈ S, y ∉ T → L (y,1) = 0 := by
  classical
  by_cases he : S = ∅
  · subst S
    exact ⟨∅,ContinuousLinearMap.snd _ _ _,by simp,by simp,one_ne_zero,by simp⟩
  obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ (x-y) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  let L := l.comp (ContinuousLinearMap.fst ℝ U ℝ) -
    (ContinuousLinearMap.snd ℝ U ℝ).smulRight (l y)
  have e (z : U) : L (z,1) = l (z-y) := by simp [L]
  refine ⟨S.erase y,L,Finset.erase_subset _ _,?_,?_,?_⟩
  · rw [Finset.card_erase_of_mem hy]; omega
  · rw [e,hl]; exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  · intro z hz h
    have eq : z = y := by simpa [hz] using h
    simp [e,eq]

omit [FiniteDimensional ℝ V] in
theorem step {k : ℕ} (ha : A.Interpolates k) :
    A.raiseDegree.raiseDegree.Interpolates (k+1) := by
  intro S hs x hx b hb hn v L
  obtain ⟨T,l,ht,hk,hl,he⟩ := separate S hs x hx
  let c := fun z : U => l (z,1)
  have dc (z : U) : DifferentiableAt ℝ c z :=
    (l.differentiable.comp (differentiable_id.prodMk (differentiable_const _))) z
  obtain ⟨d,hd,hd',hz⟩ := ha T hk x (fun h => hx (ht h)) (b * (c*c))
    (hb.mul ((dc x).mul (dc x))) (mul_ne_zero hn (mul_ne_zero hl hl)) v L
  obtain ⟨p,hp⟩ := A.multiply l d
  obtain ⟨q,hq⟩ := A.raiseDegree.multiply l p
  have eq : A.raiseDegree.raiseDegree.eval q = (c*c) • A.eval d := by
    rw [hq,hp]
    ext z
    exact (mul_smul (c z) (c z) _).symm
  refine ⟨q,?_,?_,?_⟩
  · rw [eq,Pi.smul_apply',← mul_smul]; exact hd
  · rw [eq,← mul_smul]; exact hd'
  · intro y hy
    rw [eq,Pi.smul_apply']
    have deriv := (dc y).hasFDerivAt.mul (dc y).hasFDerivAt
    by_cases h : y ∈ T
    · obtain ⟨e,de⟩ := hz y h
      exact ⟨by simp [e], by simpa [e] using deriv.smul de⟩
    · have e : c y = 0 := he y hy h
      exact ⟨by simp [e],by simpa [e] using deriv.smul (A.smoothAt d y).hasFDerivAt⟩

theorem existence (k : ℕ) : ∃ A : Variations U V, A.Interpolates k := by
  induction k with
  | zero => exact ⟨affine,affine_interpolates⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih
    exact ⟨_,A.step hA⟩

/- The same finite-dimensional space works on the entire distinct-point
space, with no lower bound on separations. Each summand corrects one jet. -/
omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
theorem simultaneous {k : ℕ} (ha : A.Interpolates k) (S : Finset U) (hs : S.card ≤ k+1)
    (b : U → ℝ) (hb : ∀ x ∈ S, DifferentiableAt ℝ b x) (hn : ∀ x ∈ S, b x ≠ 0)
    (v : U → V) (L : U → U →L[ℝ] V) :
    ∃ d : A.D, ∀ x ∈ S, b x • A.eval d x = v x ∧ HasFDerivAt (b • A.eval d) (L x) x := by
  classical
  have single (y : U) (hy : y ∈ S) := ha (S.erase y)
    (by rw [Finset.card_erase_of_mem hy]; omega) y (Finset.notMem_erase _ _)
      b (hb y hy) (hn y hy) (v y) (L y)
  choose! d hd using single
  refine ⟨∑ y ∈ S, d y,?_⟩
  intro x hx
  have off (y : U) (hy : y ∈ S) (hne : y ≠ x) :=
    (hd y hy).2.2 x (Finset.mem_erase.mpr ⟨hne.symm,hx⟩)
  rw [map_sum]
  constructor
  · rw [Finset.sum_apply,Finset.sum_eq_single_of_mem x hx (fun y hy h => (off y hy h).1)]
    exact (hd x hx).1
  · have each (y : U) (hy : y ∈ S) :
        HasFDerivAt (b • A.eval (d y)) (if y = x then L x else 0) x := by
      by_cases he : y = x
      · subst y; simpa using (hd x hx).2.1
      · obtain ⟨h0,h1⟩ := off y hy he
        simpa [he,h0] using (hb x hx).hasFDerivAt.smul h1
    rw [Finset.smul_sum]
    simpa [hx] using HasFDerivAt.sum each

end Variations
end Interpolation

def projectNormal (A B : E X →ₗ[ℝ] E M) : Normal (X := X) (Y := M) A :=
  (LinearMap.range A).mkQ.comp (B.comp (LinearMap.ker A).subtype)

theorem projectNormal_surjective (A : E X →ₗ[ℝ] E M) :
    Function.Surjective (projectNormal (X := X) (M := M) A) := by
  intro h
  obtain ⟨L,hL⟩ := (LinearMap.range A).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  obtain ⟨B,hB⟩ := (L.comp h).exists_extend
  exact ⟨B,by unfold projectNormal; rw [hB,← LinearMap.comp_assoc,hL,LinearMap.id_comp]⟩

/-- For the total family, solve on the fixed subtuple first. Independent
parameter derivatives of the free spatial jets then correct the residual
without changing that solution or the common time velocity. -/
theorem mixed_onto {b : Bool} {f : MapsAt P M b} {t : Time b} {q : ℕ}
    {i : Fin q → Fin n} {x : ∀ j, P (i j)} {R J : Set (Fin q)}
    (fixed : Onto f t i x R J)
    {D : Type} (value : D → Fin q → E M)
    (matrix : D → ∀ j, E (P (i j)) →ₗ[ℝ] E M)
    (free : ∀ (a : Fin q → E M) (B : ∀ j, E (P (i j)) →ₗ[ℝ] E M),
      ∃ p, (∀ j ∈ J, value p j = 0 ∧ matrix p j = 0) ∧
        (∀ j ∉ J, value p j = a j ∧ matrix p j = B j))
    (a : Fin q → E M)
    (h : ∀ j, Normal (X := P (i j)) (Y := M) (spatial f t (i j) (x j))) :
    ∃ (p : D) (u : Time b) (w : E M) (v : ∀ j, E (P (i j))), ∀ j,
      velocity f t (i j) (x j) u (v j) + value p j = a j + w ∧
      (j ∈ R → rankD f t (i j) (x j) (u,v j) +
        projectNormal (X := P (i j)) (M := M) (spatial f t (i j) (x j)) (matrix p j) = h j) := by
  obtain ⟨u,w,v,hv⟩ := fixed a h
  choose B hB using fun j => projectNormal_surjective (X := P (i j)) (M := M)
    (spatial f t (i j) (x j)) (h j - rankD f t (i j) (x j) (u,v j))
  obtain ⟨p,zero,hit⟩ := free (fun j => a j + w - velocity f t (i j) (x j) u (v j)) B
  refine ⟨p,u,w,v,?_⟩
  intro j
  by_cases hj : j ∈ J
  · obtain ⟨e,d⟩ := zero j hj
    rw [e,d,add_zero]
    refine ⟨(hv j hj).1,fun hr => ?_⟩
    rw [(hv j hj).2 hr]
    simp [projectNormal]
  · obtain ⟨e,d⟩ := hit j hj
    rw [e,d,hB,add_sub_cancel,add_sub_cancel]
    exact ⟨rfl,fun _ => rfl⟩


section Incidence
variable {b : Bool} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] {r : ℕ}

/-- Separate rank strata before applying Sard. Distinct-point
configurations are indexed by the list of source components. -/
abbrev TestIndex (n r qmax : ℕ) :=
  (Σ q : Fin (qmax+1), (Fin q.val → Fin n) × Set (Fin q.val) × (Fin q.val → ℕ)) ⊕
    (Fin n × Fin r)

variable (P) (b) (s : Fin r → PositionSpec.Stratum M) {qmax : ℕ}

def Configuration : TestIndex n r qmax → Type
  | .inl ⟨_,i,_,_⟩ => Time b × (∀ j, P (i j))
  | .inr (i,j) => Time b × P i × (s j).domain

instance confTopology (j : TestIndex n r qmax) :
    TopologicalSpace (Configuration P b s j) := by
  rcases j with ⟨q,i,R,l⟩ | ⟨i,j⟩ <;> unfold Configuration <;> infer_instance

instance confCountable (j : TestIndex n r qmax) :
    SecondCountableTopology (Configuration P b s j) := by
  rcases j with ⟨q,i,R,l⟩ | ⟨i,j⟩ <;> unfold confTopology Configuration <;> infer_instance

variable {P b} (K : Fixed P b) (F : D → MapsAt P M b)

def failures : ∀ j : TestIndex n r qmax, Set (D × Configuration P b s j)
  | .inl ⟨_,i,R,l⟩ => {z | let t := z.2.1; let x := z.2.2; let f := F z.1
                            t ∈ cube b ∧
                            Function.Injective (fun j => (⟨i j,x j⟩ : Σ k, P k)) ∧
                            (∀ j k, f (i j) (t,x j) = f (i k) (t,x k)) ∧
                            (∀ j, Module.finrank ℝ (LinearMap.range (spatial f t (i j) (x j))) = l j) ∧
                            Onto f t i x R {j | (t,x j) ∈ K (i j)} ∧ ¬ Onto f t i x R univ}
  | .inr (i,j) => {z | let t := z.2.1; let x := z.2.2.1; let y := z.2.2.2
                        t ∈ cube b ∧ (t,x) ∉ K i ∧ F z.1 i (t,x) = (s j).incl y ∧
                        ¬ ∀ a : E M, ∃ u v, ∃ w : E (s j).domain,
                          velocity (F z.1) t i x u v +
                            @id (E M) (mfderiv (s j).domain.model M.model (s j).incl y w) = a}

omit [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] in
theorem regular_of_no_failures (p : D)
    (h : ∀ j x, (p,x) ∉ failures (qmax := qmax) s K F j) :
    General K qmax (F p) ∧ Sheets K s (F p) := by
  constructor
  · intro t ht q hq i x hd he R hr
    let l := fun j => Module.finrank ℝ (LinearMap.range (spatial (F p) t (i j) (x j)))
    exact by_contra fun hn => h (.inl ⟨⟨q,by omega⟩,i,R,l⟩) (t,x)
      ⟨ht,hd,he,fun j => rfl,hr,hn⟩
  · intro i t ht x hx j y he
    exact by_contra fun hn => h (.inr (i,j)) (t,x,y) ⟨ht,hx,he,hn⟩

theorem select_for_tests {f : MapsAt P M b} (h0 : F 0 = f)
    (hs : ∀ i, ContMDiffOn (𝓘(ℝ,D).prod (𝓘(ℝ,Time b).prod (P i).model)) M.model ∞
      (fun p => F p.1 i p.2) (univ ×ˢ (cube b ×ˢ univ)))
    (ha : ∀ p, Admissible (F p) ∧ Stationary K f (F p))
    (hl : ∀ j : TestIndex n r qmax, ∀ z ∈ failures s K F j,
       LocalFailure (failures s K F j) z) :
    ∃ H : ℝ → MapsAt P M b, H 0 = f ∧
      (∀ i, ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Time b).prod (P i).model)) M.model ∞
        (fun p => H p.1 i p.2) (univ ×ˢ (cube b ×ˢ univ))) ∧
      (∀ a, Admissible (H a) ∧ Stationary K f (H a)) ∧
      ∃ᶠ a in 𝓝[>] (0 : ℝ), General K qmax (H a) ∧ Sheets K s (H a) :=
  select_variation F h0 hs ha (Configuration P b s) (failures s K F) hl
    (regular_of_no_failures s K F)

end Incidence

section Patches
variable {b : Bool}

/-- Use powers of these cutoff functions for chart perturbations.
The closure of each support on the slab stays in a single chart pair. -/
structure Patch (X M : Space) (b : Bool) (f : Time b × X → M) (C : Set (Time b × X)) where
  src : X
  tgt : M
  weight : Time b × X → ℝ
  smooth : ContMDiff (𝓘(ℝ,Time b).prod X.model) 𝓘(ℝ,ℝ) ∞ weight
  fixed : ∀ p ∈ C, weight p = 0
  safe : ∀ p ∈ tsupport weight, p.1 ∈ cube b →
    p.2 ∈ (extChartAt X.model src).source ∧
    f p ∈ (extChartAt M.model tgt).source ∧
    extChartAt M.model tgt (f p) ∈ interior (extChartAt M.model tgt).target

theorem patch_cover [CompactSpace X] (f : Time b × X → M) (C : Set (Time b × X))
    (hc : IsClosed C) (hf : ContinuousOn f (cube b ×ˢ univ))
    (hi : ∀ t ∈ cube b, ∀ x, f (t,x) ∈ M.model.interior M) :
    ∃ S : Finset (Patch X M b f C), ∀ p : Time b × X, p.1 ∈ cube b → p ∉ C →
      ∃ j ∈ S, j.weight p ≠ 0 := by
  classical
  let K : Set (Time b × X) := cube b ×ˢ univ
  have hk : IsCompact K := isCompact_Icc.prod isCompact_univ
  have localPatch (p : K) : ∃ (j : Patch X M b f C) (W : Set (Time b × X)), IsOpen W ∧
      p.val ∈ W ∧ ∀ y ∈ W, y ∉ C → j.weight y ≠ 0 := by
    let e := extChartAt M.model (f p.val)
    have ht : e (f p.val) ∈ interior e.target :=
      M.model.isInteriorPoint_iff.mp (hi _ p.property.1 _)
    have nh : {z | f z ∈ e.source ∧ e (f z) ∈ interior e.target} ∈ 𝓝[K] p.val :=
      hf _ p.property (inter_mem ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
        ((continuousAt_extChartAt _) (isOpen_interior.mem_nhds ht)))
    obtain ⟨U,hu,uo,pu⟩ := mem_nhdsWithin.mp nh
    have src := (isOpen_extChartAt_source (I := X.model) p.val.2).preimage
      (continuous_snd : Continuous (Prod.snd : Time b × X → X))
    obtain ⟨A,ha,cl,sub⟩ := exists_mem_nhds_isClosed_subset
      ((hu.inter src).mem_nhds (show p.val ∈ U ∩ _ from ⟨uo,mem_extChartAt_source _⟩))
    obtain ⟨w,hw,sm,_⟩ := (isOpen_interior.sdiff hc).exists_contMDiff_support_eq
      (𝓘(ℝ,Time b).prod X.model) (n := ⊤) (s := interior A \ C)
    have supp : tsupport w ⊆ A := by
      rw [tsupport,hw]
      exact closure_minimal (fun _ h => interior_subset h.1) cl
    refine ⟨⟨p.val.2,f p.val,w,sm,?_,?_⟩, interior A,isOpen_interior,
      mem_interior_iff_mem_nhds.mpr ha,?_⟩
    · intro y hy
      exact Function.notMem_support.mp (by rw [hw]; exact fun h => h.2 hy)
    · intro y hy hy'
      exact ⟨(sub (supp hy)).2,pu ⟨(sub (supp hy)).1,hy',trivial⟩⟩
    · intro y hy hn
      exact (show y ∈ Function.support w by rw [hw]; exact ⟨hy,hn⟩)
  choose j W ho hp h using localPatch
  obtain ⟨T,hT⟩ := hk.elim_finite_subcover W ho (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hp _⟩)
  refine ⟨T.image j,fun p ht hn => ?_⟩
  obtain ⟨a,ha,hw⟩ := mem_iUnion₂.mp (hT (show p ∈ K from ⟨ht,trivial⟩))
  exact ⟨j a,Finset.mem_image_of_mem _ ha,h a p hw hn⟩

end Patches

/-- A finite-dimensional family of motions defined smoothly near its zero
section. Points admitting local right inverses can be moved independently
once the parameter is allowed to depend on the source point. -/
structure Motion (M : Space) where
  V : Type
  [group : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  move : V × M → M
  zero : ∀ y, move (0,y) = y
  smooth : ∀ y, ∀ᶠ z in 𝓝 ((0 : V),y),
    ContMDiffAt (𝓘(ℝ,V).prod M.model) M.model ∞ move z

attribute [instance] Motion.group Motion.space Motion.finite
namespace Motion
variable (A B : Motion M)

def Active (y : M) : Prop :=
  ∃ g : M → A.V, g y = 0 ∧ ContMDiffAt M.model 𝓘(ℝ,A.V) ∞ g y ∧
    ∀ᶠ z in 𝓝 y, A.move (g z,y) = z

def still (M : Space) : Motion M where
  V := ℝ
  move := Prod.snd
  zero := fun _ => rfl
  smooth := fun _ => Eventually.of_forall fun _ => contMDiffAt_snd

def combine : Motion M where
  V := A.V × B.V
  move := fun z => B.move (z.1.2,A.move (z.1.1,z.2))
  zero := by intro y; simp [A.zero,B.zero]
  smooth := by
    intro y
    let I := 𝓘(ℝ,A.V × B.V).prod M.model
    let f : (A.V × B.V) × M → A.V × M := fun z => (z.1.1,z.2)
    let g : (A.V × B.V) × M → B.V × M := fun z => (z.1.2,A.move (f z))
    have dp : ContMDiff I 𝓘(ℝ,A.V × B.V) ∞ (Prod.fst : (A.V × B.V) × M → _) :=
      contMDiff_fst
    have d₁ : ContMDiff I 𝓘(ℝ,A.V) ∞ (fun z : (A.V × B.V) × M => z.1.1) :=
      (contMDiff_iff_contDiff.mpr contDiff_fst).comp dp
    have d₂ : ContMDiff I 𝓘(ℝ,B.V) ∞ (fun z : (A.V × B.V) × M => z.1.2) :=
      (contMDiff_iff_contDiff.mpr contDiff_snd).comp dp
    have df : ContMDiff I (𝓘(ℝ,A.V).prod M.model) ∞ f := d₁.prodMk contMDiff_snd
    have near := (df.continuous.tendsto (0,y)).eventually (A.smooth y)
    have dg : ∀ᶠ z in 𝓝 ((0 : A.V × B.V),y),
        ContMDiffAt I (𝓘(ℝ,B.V).prod M.model) ∞ g z :=
      near.mono fun z hz => (d₂ z).prodMk (hz.comp z (df z))
    have cb : Tendsto g (𝓝 ((0 : A.V × B.V),y)) (𝓝 (0,y)) := by
      have h := dg.self_of_nhds.continuousAt.tendsto
      rwa [show g (0,y) = (0,y) from Prod.ext rfl (A.zero y)] at h
    filter_upwards [dg,cb.eventually (B.smooth y)] with z hz hz'
    exact hz'.comp z hz

theorem combine_active {y : M} (h : A.Active y ∨ B.Active y) :
    (A.combine B).Active y := by
  rcases h with ⟨g,hg,dg,eg⟩ | ⟨g,hg,dg,eg⟩
  · refine ⟨fun z => (g z,(0 : B.V)),Prod.ext hg rfl,?_,?_⟩
    · exact (contMDiff_iff_contDiff.mpr
        (contDiff_id.prodMk (contDiff_const (c := (0 : B.V))))).contMDiffAt.comp y dg
    · filter_upwards [eg] with z hz
      change B.move (0,A.move (g z,y)) = z
      rw [B.zero,hz]
  · refine ⟨fun z => ((0 : A.V),g z),Prod.ext rfl hg,?_,?_⟩
    · exact (contMDiff_iff_contDiff.mpr
        ((contDiff_const (c := (0 : A.V))).prodMk contDiff_id)).contMDiffAt.comp y dg
    · filter_upwards [eg] with z hz
      change B.move (g z,A.move (0,y)) = z
      rw [A.zero,hz]


private theorem chart_motion (a : M) (ha : a ∈ M.model.interior M) :
    ∃ A : Motion M, ∀ᶠ y in 𝓝 a, A.Active y := by
  classical
  let e := extChartAt M.model a
  let W := e.source ∩ e ⁻¹' interior e.target
  have op : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem ((isOpen_extChartAt_source a).mem_nhds hy.1)
      ((continuousAt_extChartAt' hy.1) (isOpen_interior.mem_nhds hy.2))
  have aw : a ∈ W := ⟨mem_extChartAt_source _,M.model.isInteriorPoint_iff.mp ha⟩
  have := M.model.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) M
  obtain ⟨b,hb,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model (n := ⊤)
    op.isClosed_compl (isClosed_singleton (x := a))
    (disjoint_singleton_right.mpr (not_not.mpr aw))
  let F := fun z : E M × M => e z.2 + b z.2 • z.1
  let G := fun z : E M × M => if z.2 ∈ W then e.symm (F z) else z.2
  have off (z : E M × M) (h : b z.2 = 0) : G z = z.2 := by
    by_cases hz : z.2 ∈ W
    · simp [G,hz,F,h,e.left_inv hz.1]
    · simp [G,hz]
  have zero (y : M) : G (0,y) = y := by
    by_cases hy : y ∈ W
    · simp [G,hy,F,e.left_inv hy.1]
    · simp [G,hy]
  let I := 𝓘(ℝ,E M).prod M.model
  have chart (y : M) (hy : y ∈ W) : ContMDiffAt M.model 𝓘(ℝ,E M) ∞ e y :=
    contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hy.1)
  have df (z : E M × M) (hz : z.2 ∈ W) : ContMDiffAt I 𝓘(ℝ,E M) ∞ F z :=
    ((chart _ hz).comp z contMDiffAt_snd).add
      (((b.contMDiff _).comp z contMDiffAt_snd).smul contMDiffAt_fst)
  have smooth (y : M) : ∀ᶠ z in 𝓝 ((0 : E M),y), ContMDiffAt I M.model ∞ G z := by
    by_cases hy : y ∈ W
    · have hF : F (0,y) ∈ interior e.target := by simpa [F] using hy.2
      filter_upwards [(continuous_snd.tendsto (0,y)) (op.mem_nhds hy),
        (df (0,y) hy).continuousAt (isOpen_interior.mem_nhds hF)] with z hz hf
      have d := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a (F z)
        (interior_subset hf)).contMDiffAt (mem_interior_iff_mem_nhds.mp hf)
      apply (d.comp z (df z hz)).congr_of_eventuallyEq
      filter_upwards [(continuous_snd.tendsto z) (op.mem_nhds hz)] with p hp
      exact ite_eq_left hp
    · have h : ∀ᶠ z in 𝓝 ((0 : E M),y), G z = z.2 :=
        ((continuous_snd.tendsto (0,y)).eventually
          (hb.filter_mono (nhds_le_nhdsSet hy))).mono off
      exact h.eventually_nhds.mono fun _ hz => contMDiffAt_snd.congr_of_eventuallyEq hz
  refine ⟨⟨E M,G,zero,smooth⟩,?_⟩
  filter_upwards [op.mem_nhds aw,h1.filter_mono (nhds_le_nhdsSet (mem_singleton a))] with y hy by1
  refine ⟨fun z => e z - e y,sub_self _,(chart y hy).sub contMDiffAt_const,?_⟩
  filter_upwards [op.mem_nhds hy] with z hz
  simp [G,F,hy,by1,e.left_inv hz.1]

theorem of_compact {K : Set M} (hk : IsCompact K) (hi : K ⊆ M.model.interior M) :
    ∃ A : Motion M, ∀ y ∈ K, A.Active y := by
  have patches (a : K) : ∃ A : Motion M, a.val ∈ interior {y | A.Active y} := by
    obtain ⟨A,hA⟩ := chart_motion a.val (hi a.property)
    exact ⟨A,mem_interior_iff_mem_nhds.mpr hA⟩
  choose a ha using patches
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun i => interior {y | (a i).Active y})
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,ha _⟩)
  classical
  have joint (t : Finset K) : ∃ A : Motion M, ∀ i ∈ t, ∀ x, (a i).Active x → A.Active x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨still M,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨A,hA⟩ := ih
      refine ⟨A.combine (a i),fun j hj x hx => combine_active _ _ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact Or.inr hx
      · exact Or.inl (hA j h x hx)
  obtain ⟨A,hA⟩ := joint s
  refine ⟨A,fun y hy => ?_⟩
  obtain ⟨i,hi',h⟩ := mem_iUnion₂.mp (hs hy)
  exact hA i hi' y (interior_subset (s := {y | (a i).Active y}) h)


private theorem chart_smooth {a y : M} (h : y ∈ (extChartAt M.model a).source) :
    ContMDiffAt M.model 𝓘(ℝ,E M) ∞ (extChartAt M.model a) y :=
  contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using h)

private theorem inv_smooth {a : M} {u : E M} (h : u ∈ interior (extChartAt M.model a).target) :
    ContMDiffAt 𝓘(ℝ,E M) M.model ∞ (extChartAt M.model a).symm u :=
  (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a u
    (interior_subset h)).contMDiffAt (mem_interior_iff_mem_nhds.mp h)

theorem active_onto {y : M} (hy : y ∈ M.model.interior M) (h : A.Active y) :
    Function.Surjective (fderiv ℝ (fun p : A.V => extChartAt M.model y (A.move (p,y))) 0) := by
  obtain ⟨g,hg,dg,eg⟩ := h
  let e := extChartAt M.model y
  let f := fun p : A.V => e (A.move (p,y))
  let k := g ∘ e.symm
  have he : e.symm (e y) = y := e.left_inv (mem_extChartAt_source _)
  have ht : e y ∈ interior e.target := M.model.isInteriorPoint_iff.mp hy
  have hk : k (e y) = 0 := by simp [k,he,hg]
  have dk : DifferentiableAt ℝ k (e y) :=
    (contMDiffAt_iff_contDiffAt.mp ((show ContMDiffAt M.model 𝓘(ℝ,A.V) ∞ g (e.symm (e y))
      by rwa [he]).comp _ (inv_smooth ht))).differentiableAt (by simp)
  have df : DifferentiableAt ℝ f (k (e y)) := by
    rw [hk]
    have hs : A.move (0,y) ∈ e.source := by rw [A.zero]; exact mem_extChartAt_source _
    have dp : ContMDiffAt 𝓘(ℝ,A.V) (𝓘(ℝ,A.V).prod M.model) ∞
        (fun p : A.V => (p,y)) 0 := contMDiffAt_id.prodMk contMDiffAt_const
    have d : ContMDiffAt 𝓘(ℝ,A.V) M.model ∞ (fun p : A.V => A.move (p,y)) 0 :=
      (A.smooth y).self_of_nhds.comp (0 : A.V) dp
    exact (contMDiffAt_iff_contDiffAt.mp ((chart_smooth hs).comp (0 : A.V) d)).differentiableAt (by simp)
  have eq : f ∘ k =ᶠ[𝓝 (e y)] id := by
    have t : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      have h : Tendsto e.symm (𝓝 (e y)) (𝓝 (e.symm (e y))) := (inv_smooth ht).continuousAt.tendsto
      rwa [he] at h
    filter_upwards [t.eventually eg,mem_interior_iff_mem_nhds.mp ht] with u hu hu'
    change e (A.move (g (e.symm u),y)) = u
    rw [hu,e.right_inv hu']
  have de := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ df dk,hk,fderiv_id] at de
  exact fun v => ⟨fderiv ℝ k (e y) v,DFunLike.congr_fun de v⟩

section
variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private theorem partial_onto_near {f : U × V → W} {z : U × V}
    (hf : ContDiffAt ℝ ∞ f z)
    (ho : Function.Surjective (fderiv ℝ (fun u => f (u,z.2)) z.1)) :
    ∀ᶠ y in 𝓝 z, Function.Surjective (fderiv ℝ (fun u => f (u,y.2)) y.1) := by
  let L := ContinuousLinearMap.inl ℝ U V
  have eq (y : U × V) (hy : DifferentiableAt ℝ f y) :
      fderiv ℝ (fun u => f (u,y.2)) y.1 = (fderiv ℝ f y).comp L :=
    (hy.hasFDerivAt.comp (f := fun u => (u,y.2)) y.1
      (show HasFDerivAt (fun u => (u,y.2)) L y.1 from
        (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))).fderiv
  rw [eq z (hf.differentiableAt (by simp))] at ho
  have cont : ContinuousAt (fun y => (fderiv ℝ f y).comp L) z :=
    (hf.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  filter_upwards [cont.eventually (onto_near ho),
    (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y h hy
  rwa [eq y (hy.differentiableAt (by simp))]
end

def Regular (p : A.V × M) : Prop :=
  ContMDiffAt (𝓘(ℝ,A.V).prod M.model) M.model ∞ A.move p ∧
  A.move p ∈ M.model.interior M ∧
  ∃ a : M, A.move p ∈ (extChartAt M.model a).source ∧
    Function.Surjective (fderiv ℝ (fun v => extChartAt M.model a (A.move (v,p.2))) p.1)

theorem regular_near {y : M} (hy : y ∈ M.model.interior M) (ha : A.Active y) :
    ∀ᶠ p in 𝓝 ((0 : A.V),y), A.Regular p := by
  let e := extChartAt M.model y
  let z : A.V × E M := (0,e y)
  let H := fun w : A.V × E M => (w.1,e.symm w.2)
  have hz : H z = (0,y) := Prod.ext rfl (e.left_inv (mem_extChartAt_source _))
  have ht : e y ∈ interior e.target := M.model.isInteriorPoint_iff.mp hy
  have dH : ContMDiffAt 𝓘(ℝ,A.V × E M) (𝓘(ℝ,A.V).prod M.model) ∞ H z :=
    (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt.prodMk
      ((inv_smooth ht).comp z (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt)
  have dA := (A.smooth y).self_of_nhds
  have dA' : ContMDiffAt (𝓘(ℝ,A.V).prod M.model) M.model ∞ A.move (H z) := hz ▸ dA
  have he : A.move (H z) ∈ e.source := by rw [hz,A.zero]; exact mem_extChartAt_source _
  let F := e ∘ A.move ∘ H
  have dF : ContDiffAt ℝ ∞ F z := contMDiffAt_iff_contDiffAt.mp
    ((chart_smooth he).comp z (dA'.comp z dH))
  have onto : Function.Surjective (fderiv ℝ (fun u => F (u,z.2)) z.1) := by
    have he' : e.symm (e y) = y := e.left_inv (mem_extChartAt_source _)
    simpa only [F,H,z,Function.comp_apply,he',e] using A.active_onto hy ha
  have cp : Tendsto (fun w : A.V × M => (w.1,e w.2)) (𝓝 ((0 : A.V),y)) (𝓝 z) :=
    continuousAt_fst.prodMk_nhds ((continuousAt_extChartAt (I := M.model) y).comp (f := (Prod.snd : A.V × M → M)) continuousAt_snd)
  have hs : A.move (0,y) ∈ e.source := by rw [A.zero]; exact mem_extChartAt_source _
  have hi : A.move (0,y) ∈ M.model.interior M := by rw [A.zero]; exact hy
  filter_upwards [A.smooth y,cp.eventually (partial_onto_near dF onto),
    (continuous_snd.tendsto ((0 : A.V),y)) ((isOpen_extChartAt_source (I := M.model) y).mem_nhds
      (mem_extChartAt_source (I := M.model) y)),dA.continuousAt ((isOpen_extChartAt_source (I := M.model) y).mem_nhds hs),
    dA.continuousAt ((M.model.isOpen_interior (n := ∞) (by simp)).mem_nhds hi)]
    with w dw ow hw hs' hi'
  refine ⟨dw,hi',y,hs',?_⟩
  simpa only [F,H,Function.comp_apply,e.left_inv hw] using ow

end Motion

section Fields
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A single linear family of vector-valued functions on the whole source.
Interpolation here is for the spatial derivative and includes half charts. -/
structure Fields (X : Space) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  D : Type
  [group : NormedAddCommGroup D]
  [space : NormedSpace ℝ D]
  [finite : FiniteDimensional ℝ D]
  eval : D →ₗ[ℝ] (X → V)
  smooth : ContMDiff (𝓘(ℝ,D).prod X.model) 𝓘(ℝ,V) ∞
    (fun p : D × X => eval p.1 p.2)

attribute [instance] Fields.group Fields.space Fields.finite
namespace Fields

def Ample (A : Fields X V) (q : ℕ) : Prop :=
  ∀ S : Finset X, S.card ≤ q → ∀ (v : X → V) (L : X → E X →L[ℝ] V),
    ∃ d, ∀ x ∈ S, A.eval d x = v x ∧
      mvfderiv X.model (A.eval d) x = L x

theorem exists_ample [CompactSpace X] (q : ℕ) : ∃ A : Fields X V, A.Ample q := by
  classical
  obtain ⟨n,e,de,inj,di⟩ := exists_embedding_euclidean_of_compact (I := X.model) (M := X)
  let U := EuclideanSpace ℝ (Fin n)
  obtain ⟨B,hB⟩ := Variations.existence (U := U) (V := V) q
  let A : Fields X V := {
    D := B.D
    eval := {
      toFun := fun d => B.eval d ∘ e
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    smooth := (contMDiff_iff_contDiff.mpr B.smooth).comp
        (contMDiff_fst.prodMk_space (de.comp contMDiff_snd)) }
  refine ⟨A,?_⟩
  intro S hs v L
  have lift (x : X) : ∃ T : U →L[ℝ] V, T.comp (mvfderiv X.model e x) = L x := by
    let D : E X →L[ℝ] U := mvfderiv X.model e x
    obtain ⟨G,hG⟩ := D.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (di x))
    refine ⟨(L x).comp G.toContinuousLinearMap,?_⟩
    ext w
    exact congrArg (L x) (DFunLike.congr_fun hG w)
  choose T hT using lift
  let v' := Function.extend e v 0
  let T' := Function.extend e T 0
  obtain ⟨d,hd⟩ := B.simultaneous hB (S.image e) (by
    exact Finset.card_image_le.trans (Nat.le_succ_of_le hs)) (fun _ => 1)
    (fun _ _ => differentiableAt_const _) (fun _ _ => one_ne_zero) v' T'
  refine ⟨d,fun x hx => ?_⟩
  obtain ⟨h1,h2⟩ := hd (e x) (Finset.mem_image_of_mem _ hx)
  simp only [v',T',inj.injective.extend_apply,one_smul] at h1 h2
  refine ⟨h1,?_⟩
  have dh : fderiv ℝ (B.eval d) (e x) = T x := by
    simpa only [show (fun _ : U => (1 : ℝ)) = (1 : U → ℝ) from rfl,one_smul] using h2.fderiv
  change mfderiv X.model 𝓘(ℝ,V) (B.eval d ∘ e) x = _
  rw [mfderiv_comp _ (B.smoothAt d (e x)).mdifferentiableAt
    ((de x).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,dh]
  exact hT x
end Fields
end Fields

section Construction
variable {b : Bool}
abbrev slab (b : Bool) (X : Space) : Set (Time b × X) := cube b ×ˢ univ
abbrev slabModel (b : Bool) (X : Space) := 𝓘(ℝ,Time b).prod X.model

/-- Data for one source. The parameter enters the motion through
a spatial field multiplied by the cube of the relative cutoff. -/
structure Perturb (X M : Space) (b : Bool) (f : Time b × X → M) (K : Set (Time b × X))
    (q : ℕ) where
  smooth : ContMDiffOn (slabModel b X) M.model ∞ f (slab b X)
  action : Motion M
  regular : ∀ p ∈ slab b X, ∀ᶠ z in 𝓝 ((0 : action.V),f p), action.Regular z
  field : Fields X action.V
  ample : field.Ample (q+1)
  weight : Time b × X → ℝ
  diff : ContMDiff (slabModel b X) 𝓘(ℝ,ℝ) ∞ weight
  vanishes : ∀ p, weight p = 0 ↔ p ∈ K

namespace Perturb
variable {f : Time b × X → M} {K : Set (Time b × X)} {q : ℕ}

theorem exists_data [CompactSpace X]
    (hf : ContMDiffOn (slabModel b X) M.model ∞ f (slab b X))
    (hi : ∀ p ∈ slab b X, f p ∈ M.model.interior M) (hc : IsClosed K) (q : ℕ) :
    Nonempty (Perturb X M b f K q) := by
  have hk : IsCompact (slab b X) := isCompact_Icc.prod isCompact_univ
  obtain ⟨A,hA⟩ := Motion.of_compact (M := M) (hk.image_of_continuousOn hf.continuousOn)
    (image_subset_iff.mpr (fun p hp => hi p hp))
  obtain ⟨B,hB⟩ := Fields.exists_ample (X := X) (V := A.V) (q+1)
  obtain ⟨w,hw,dw,_⟩ := hc.isOpen_compl.exists_contMDiff_support_eq (slabModel b X) (n := ⊤)
  refine ⟨⟨hf,A,fun p hp => A.regular_near (hi p hp) (hA _ (mem_image_of_mem _ hp)),
    B,hB,w,dw,fun p => ?_⟩⟩
  rw [← Function.notMem_support,hw,mem_compl_iff,not_not]

variable (T : Perturb X M b f K q)
abbrev D := T.field.D

def input (z : T.D × (Time b × X)) : T.action.V :=
  (T.weight z.2 * (T.weight z.2 * T.weight z.2)) • T.field.eval z.1 z.2.2

def family (p : T.D) (x : Time b × X) := T.action.move (T.input (p,x),f x)

theorem start : T.family 0 = f := by
  funext x
  simp [family,input,T.action.zero]

theorem fixed (p : T.D) : EqOn (T.family p) f K := by
  intro x hx
  simp [family,input,(T.vanishes x).mpr hx,T.action.zero]

theorem input_smooth : ContMDiff (𝓘(ℝ,T.D).prod (slabModel b X)) 𝓘(ℝ,T.action.V) ∞ T.input := by
  let I := 𝓘(ℝ,T.D).prod (slabModel b X)
  have db : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun z : T.D × (Time b × X) => T.weight z.2) :=
    T.diff.comp contMDiff_snd
  have df : ContMDiff I 𝓘(ℝ,T.action.V) ∞
      (fun z : T.D × (Time b × X) => T.field.eval z.1 z.2.2) :=
    T.field.smooth.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
  intro z
  exact ((db z).mul ((db z).mul (db z))).smul (df z)

def Good (p : T.D) := ∀ x ∈ slab b X, T.action.Regular (T.input (p,x),f x)

theorem good_near [CompactSpace X] : ∀ᶠ p in 𝓝 (0 : T.D), T.Good p := by
  let Y := ↥(slab b X)
  have hk : IsCompact (slab b X) := isCompact_Icc.prod isCompact_univ
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hk
  let R : Set (T.D × Y) := {z | T.action.Regular (T.input (z.1,z.2.val), f z.2.val)}
  have hr : R ∈ 𝓝 (0 : T.D) ×ˢ 𝓝ˢ (univ : Set Y) := by
    apply isCompact_univ.mem_prod_nhdsSet_of_forall
    intro x _
    rw [← nhds_prod_eq]
    have c : Continuous (fun z : T.D × Y => (T.input (z.1,z.2.val), f z.2.val)) :=
      (T.input_smooth.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk
        (T.smooth.continuousOn.domRestrict.comp continuous_snd)
    have h := c.tendsto (0,x)
    rw [show T.input (0,x.val) = 0 by simp [input]] at h
    exact h.eventually (T.regular x.val x.property)
  obtain ⟨U,hu,W,hw,sub⟩ := mem_prod_iff.mp hr
  exact mem_of_superset hu fun p hp x hx =>
    sub (show (p,(⟨x,hx⟩ : Y)) ∈ U ×ˢ W from ⟨hp,subset_of_mem_nhdsSet hw trivial⟩)

theorem smooth_family {U : Set T.D} (hu : ∀ p ∈ U, T.Good p) :
    ContMDiffOn (𝓘(ℝ,T.D).prod (slabModel b X)) M.model ∞
      (fun z : T.D × (Time b × X) => T.family z.1 z.2) (U ×ˢ slab b X) := by
  have h := T.smooth.comp (contMDiff_snd (I := 𝓘(ℝ,T.D))).contMDiffOn
    (show U ×ˢ slab b X ⊆ Prod.snd ⁻¹' slab b X from fun _ hz => hz.2)
  intro z hz
  have a := ((T.input_smooth z).contMDiffWithinAt (s := U ×ˢ slab b X)).prodMk (h z hz)
  exact (hu _ hz.1 _ hz.2).1.comp_contMDiffWithinAt z a

theorem smooth_slice {p : T.D} (hp : T.Good p) {t : Time b} (ht : t ∈ cube b) :
    Smooth X M (fun x => T.family p (t,x)) := by
  have d : ContMDiff X.model (𝓘(ℝ,T.D).prod (slabModel b X)) ∞
      (fun x : X => (p,t,x)) := contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)
  exact (T.smooth_family (U := {p}) (by simpa)).comp_contMDiff d
    (fun _ => ⟨rfl,ht,trivial⟩)

end Perturb

variable {f : MapsAt P M b} {K : Fixed P b} {q : ℕ}
abbrev System (f : MapsAt P M b) (K : Fixed P b) (q : ℕ) :=
  ∀ i, Perturb (P i) M b (f i) (K i) q

theorem system_exists [∀ i, CompactSpace (P i)] (hf : Admissible f) (hk : Relative K) (q : ℕ) :
    Nonempty (System f K q) :=
  ⟨fun i => Classical.choice (Perturb.exists_data ((hf i).1)
    (fun p hp => ((hf i).2 p.1 hp.1).2 p.2) (hk i).1 q)⟩

namespace System
variable (S : System f K q)
abbrev Params := ∀ i, (S i).D
def vary (p : S.Params) : MapsAt P M b := fun i => (S i).family (p i)

theorem start : S.vary 0 = f := funext fun i => (S i).start

def Good (p : S.Params) := ∀ i, (S i).Good (p i)

theorem good_near [∀ i, CompactSpace (P i)] : ∀ᶠ p in 𝓝 (0 : S.Params), S.Good p :=
  eventually_all.mpr fun i => ((continuous_apply i).tendsto (0 : S.Params)).eventually
    (S i).good_near

theorem smooth_vary (i : Fin n) :
    ContMDiffOn (𝓘(ℝ,S.Params).prod (slabModel b (P i))) M.model ∞
      (fun z : S.Params × (Time b × P i) => S.vary z.1 i z.2)
      ({p | S.Good p} ×ˢ slab b (P i)) := by
  have d : ContMDiff 𝓘(ℝ,S.Params) 𝓘(ℝ,(S i).D) ∞ (fun p : S.Params => p i) :=
    contMDiff_iff_contDiff.mpr (show S.Params →L[ℝ] (S i).D from ContinuousLinearMap.proj i).contDiff
  exact ((S i).smooth_family (U := {p | (S i).Good p}) (fun _ h => h)).comp
    ((d.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn (fun z hz => ⟨hz.1 i,hz.2⟩)

theorem admissible {p : S.Params} (hp : S.Good p) : Admissible (S.vary p) := by
  intro i
  have h := (S i).smooth_family (U := {(p i)}) (by simpa using hp i)
  refine ⟨h.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun z hz => ⟨rfl,hz⟩),fun t ht =>
      ⟨(S i).smooth_slice (hp i) ht,fun x => (hp i (t,x) ⟨ht,trivial⟩).2.1⟩⟩


/-- Cut the ray off in a parameter neighborhood on which all the motions
are smooth. This avoids any assumptions on the motion far from zero. -/
theorem short_ray [∀ i, CompactSpace (P i)] (p : S.Params) :
    ∃ c : ℝ → S.Params, ContDiff ℝ ∞ c ∧ (∀ a, S.Good (c a)) ∧ c =ᶠ[𝓝 0] (· • p) := by
  have h : Tendsto (fun t : ℝ => t • p) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.smul_apply',id_eq,zero_smul] using!
      (continuous_id.smul (continuous_const (y := p)) : Continuous (fun t : ℝ => t • p)).tendsto 0
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (h.eventually S.good_near)
  let w : ContDiffBump (0 : ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun t => (w t * t) • p,(w.contDiff.mul contDiff_id).smul contDiff_const,?_,?_⟩
  · intro t
    apply sub
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg w.nonneg]
    by_cases ht : |t| < r
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) w.le_one) ht
    · rw [w.zero_of_le_dist (show w.rOut ≤ dist t 0 by simpa [w,Real.dist_eq] using le_of_not_gt ht),
        zero_mul]
      exact hr
  · filter_upwards [w.eventuallyEq_one] with a ha
    rw [show w a = 1 from ha,one_mul]

/-- The two outstanding differential calculations are fixed-jet agreement
and local equations for the failures of transversality. -/
theorem select [∀ i, CompactSpace (P i)] {r : ℕ} (s : Fin r → PositionSpec.Stratum M)
    (stationary : ∀ p, S.Good p → Stationary K f (S.vary p))
    (null : ∀ j : TestIndex n r q, volume ((coord S.Params ∘ Prod.fst) ''
      {z ∈ failures s K S.vary j | z.1 ∈ interior {p | S.Good p}}) = 0) :
    ∃ H : ℝ → MapsAt P M b, H 0 = f ∧
      (∀ i, ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Time b).prod (P i).model)) M.model ∞
        (fun p => H p.1 i p.2) (univ ×ˢ (cube b ×ˢ univ))) ∧
      (∀ a, Admissible (H a) ∧ Stationary K f (H a)) ∧
      ∃ᶠ a in 𝓝[>] (0 : ℝ), General K q (H a) ∧ Sheets K s (H a) := by
  obtain ⟨p,hp⟩ := regular_ray (D := S.Params) _ (measure_iUnion_null null)
  obtain ⟨c,dc,hc,ec⟩ := S.short_ray p
  refine ⟨fun a => S.vary (c a),?_,?_,fun a => ⟨S.admissible (hc a),stationary _ (hc a)⟩,?_⟩
  · change S.vary (c 0) = f; rw [ec.eq_of_nhds,zero_smul,S.start]
  · intro i
    exact (S.smooth_vary i).comp
      (((contMDiff_iff_contDiff.mpr dc).comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun z h => ⟨hc z.1,h.2⟩)
  · have near : ∀ᶠ y in 𝓝 (c 0), y ∈ interior {p | S.Good p} := by
      rw [ec.eq_of_nhds,zero_smul]
      exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr S.good_near)
    have good := (dc.continuous.tendsto 0).eventually near
    apply (hp.and_eventually ((ec.and good).filter_mono nhdsWithin_le_nhds)).mono
    intro a h
    apply regular_of_no_failures s K S.vary
    intro j x hx
    exact h.1 (mem_iUnion.mpr ⟨j,(c a,x),⟨hx,h.2.2⟩,congrArg (coord S.Params) h.2.1⟩)

end System
end Construction

section Flat
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set U} {x : U}

private theorem deriv_near {g : U → V} (hg : ContDiffWithinAt ℝ ∞ g s x) (hx : x ∈ s) :
    ∀ᶠ y in 𝓝[s] x, DifferentiableWithinAt ℝ g s y := by
  have h := (hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  rw [insert_eq_of_mem hx] at h
  exact h.mono fun _ hd => hd.differentiableWithinAt (by simp)

private theorem cubic_flat {w : U → ℝ} (hw : ContDiffWithinAt ℝ ∞ w s x)
    (hx : x ∈ s) (hs : UniqueDiffOn ℝ s) (hz : w x = 0) :
    fderivWithin ℝ (w ^ 3) s x = 0 ∧
      HasFDerivWithinAt (fderivWithin ℝ (w ^ 3) s)
        (0 : U →L[ℝ] (U →L[ℝ] ℝ)) s x := by
  have dw := (hw.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have d2 := (hw.fderivWithin_right hs (m := 1) (by simp) hx).differentiableWithinAt (by simp)
  have d : HasFDerivWithinAt (fun y => (3 : ℝ) * w y ^ 2) (0 : U →L[ℝ] ℝ) s x := by
    simpa [hz,Pi.pow_apply] using (dw.pow 2).const_mul (3 : ℝ)
  constructor
  · rw [fderivWithin_pow (hs _ hx) 3 dw.differentiableWithinAt]; simp [hz]
  · have h : HasFDerivWithinAt (fun y => ((3 : ℝ) * w y ^ 2) • fderivWithin ℝ w s y)
        (0 : U →L[ℝ] (U →L[ℝ] ℝ)) s x := by
      simpa [hz] using! d.smul d2.hasFDerivWithinAt
    refine h.congr_of_eventuallyEq ?_ ?_ 
    · filter_upwards [self_mem_nhdsWithin,deriv_near hw hx] with y hy dy
      rw [fderivWithin_pow (hs y hy) 3 dy]
      simp [nsmul_eq_mul]
    · rw [fderivWithin_pow (hs x hx) 3 dw.differentiableWithinAt]; simp [hz]

private theorem flat_graph {w : U → ℝ} (hw : ContDiffWithinAt ℝ ∞ w s x)
    (hx : x ∈ s) (hs : UniqueDiffOn ℝ s) (hz : w x = 0) :
    let g := fun y => (w y ^ 3,y)
    fderivWithin ℝ g s x = ContinuousLinearMap.inr ℝ ℝ U ∧
    HasFDerivWithinAt (fderivWithin ℝ g s)
      (0 : U →L[ℝ] (U →L[ℝ] (ℝ × U))) s x := by
  let L := ContinuousLinearMap.inl ℝ ℝ U
  let R := ContinuousLinearMap.inr ℝ ℝ U
  let g := fun y => (w y ^ 3,y)
  have eq : fderivWithin ℝ g s =ᶠ[𝓝[s] x]
      (fun y => L.comp (fderivWithin ℝ (w ^ 3) s y) + R) := by
    filter_upwards [self_mem_nhdsWithin,deriv_near hw hx] with y hy dy
    have e := ((dy.pow 3).hasFDerivWithinAt.prodMk
      (hasFDerivWithinAt_id (𝕜 := ℝ) (s := s) (x := y))).fderivWithin (hs _ hy)
    refine e.trans ?_
    ext <;> simp [L,R]
  obtain ⟨h1,h2⟩ := cubic_flat hw hx hs hz
  constructor
  · change fderivWithin ℝ g s x = R
    rw [eq.eq_of_nhdsWithin hx,h1]; simp
  · have h := ((hasFDerivWithinAt_const L x s (𝕜 := ℝ)).clm_comp h2).add_const R
    apply HasFDerivWithinAt.congr_of_eventuallyEq _ eq (eq.eq_of_nhdsWithin hx)
    simpa using! h

/-- The first and second derivatives of the composition are independent
of the vanishing cutoff. The full derivative is computed within s. -/
private theorem graph_jet {w : U → ℝ} (hw : ContDiffWithinAt ℝ ∞ w s x)
    (hx : x ∈ s) (hs : UniqueDiffOn ℝ s) (hz : w x = 0)
    {H : ℝ × U → V} (hH : ContDiffWithinAt ℝ ∞ H (univ ×ˢ s) (0,x)) :
    let g := fun y => (w y ^ 3,y)
    let R := ContinuousLinearMap.inr ℝ ℝ U
    let DH := fderivWithin ℝ H (univ ×ˢ s)
    fderivWithin ℝ (H ∘ g) s x = (DH (0,x)).comp R ∧
    fderivWithin ℝ (fderivWithin ℝ (H ∘ g) s) s x =
      ((ContinuousLinearMap.compL ℝ U (ℝ × U) V).flip R).comp
        ((fderivWithin ℝ DH (univ ×ˢ s) (0,x)).comp R) := by
  let g := fun y => (w y ^ 3,y)
  let R := ContinuousLinearMap.inr ℝ ℝ U
  let DH := fderivWithin ℝ H (univ ×ˢ s)
  have hg : ContDiffWithinAt ℝ ∞ g s x := (hw.pow 3).prodMk contDiffWithinAt_id
  have gx : g x = (0,x) := by simp [g,hz]
  have map : MapsTo g s (univ ×ˢ s) := fun _ h => ⟨trivial,h⟩
  have cg := hg.continuousWithinAt.tendsto_nhdsWithin map
  have hh : ContDiffWithinAt ℝ ∞ H (univ ×ˢ s) (g x) := by rwa [gx]
  have eq : fderivWithin ℝ (H ∘ g) s =ᶠ[𝓝[s] x]
      fun y => (DH (g y)).comp (fderivWithin ℝ g s y) := by
    filter_upwards [self_mem_nhdsWithin,deriv_near hg hx,
      cg.eventually (deriv_near hh (map hx))] with y hy dy dy'
    exact fderivWithin_comp y dy' dy map (hs y hy)
  obtain ⟨dg,d2g⟩ := flat_graph hw hx hs hz
  have dDH : DifferentiableWithinAt ℝ DH (univ ×ˢ s) (g x) :=
    (hh.fderivWithin_right (uniqueDiffOn_univ.prod hs) (m := 1) (by simp)
      (map hx)).differentiableWithinAt (by simp)
  have d := (dDH.hasFDerivWithinAt.comp x
    (hg.differentiableWithinAt (by simp)).hasFDerivWithinAt map).clm_comp d2g
  have dd := (d.congr_of_eventuallyEq eq (eq.eq_of_nhdsWithin hx)).fderivWithin (hs _ hx)
  change fderivWithin ℝ g s x = R at dg
  exact ⟨by rw [eq.eq_of_nhdsWithin hx,gx,dg],by simpa only [gx,dg,show fderivWithin ℝ (fun y => (w y ^ 3,y)) s x = R from dg,
    ContinuousLinearMap.comp_zero,zero_add] using! dd⟩

theorem same_two_jets {w : U → ℝ} (hw : ContDiffWithinAt ℝ ∞ w s x)
    (hx : x ∈ s) (hs : UniqueDiffOn ℝ s) (hz : w x = 0)
    {H : ℝ × U → V} (hH : ContDiffWithinAt ℝ ∞ H (univ ×ˢ s) (0,x)) :
    let a := fun y => H (w y ^ 3,y)
    let b := fun y => H (0,y)
    fderivWithin ℝ a s x = fderivWithin ℝ b s x ∧
    fderivWithin ℝ (fderivWithin ℝ a s) s x =
      fderivWithin ℝ (fderivWithin ℝ b s) s x := by
  obtain ⟨h,h'⟩ := graph_jet hw hx hs hz hH
  obtain ⟨k,k'⟩ := graph_jet (w := fun _ => 0) contDiffWithinAt_const hx hs rfl hH
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at k k'
  exact ⟨h.trans k.symm,h'.trans k'.symm⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {t : Set W} {z : W × U}

def partialSpace (f : W × U → V) (s : Set U) (z : W × U) :=
  fderivWithin ℝ (fun u => f (z.1,u)) s z.2

theorem partialSpace_eq {f : W × U → V} (hs : UniqueDiffOn ℝ s)
    (hz : z ∈ t ×ˢ s) (df : DifferentiableWithinAt ℝ f (t ×ˢ s) z) :
    partialSpace f s z = (fderivWithin ℝ f (t ×ˢ s) z).comp (ContinuousLinearMap.inr ℝ W U) := by
  have di : HasFDerivAt (fun u => (z.1,u)) (ContinuousLinearMap.inr ℝ W U) z.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact (df.hasFDerivWithinAt.comp (f := fun u => (z.1,u)) z.2 di.hasFDerivWithinAt
    (fun _ hu => ⟨hz.1,hu⟩)).fderivWithin (hs _ hz.2)

theorem partialTime_eq {f : W × U → V} (ht : UniqueDiffOn ℝ t)
    (hz : z ∈ t ×ˢ s) (df : DifferentiableWithinAt ℝ f (t ×ˢ s) z) :
    fderivWithin ℝ (fun a => f (a,z.2)) t z.1 =
      (fderivWithin ℝ f (t ×ˢ s) z).comp (ContinuousLinearMap.inl ℝ W U) := by
  have di : HasFDerivAt (fun a => (a,z.2)) (ContinuousLinearMap.inl ℝ W U) z.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact (df.hasFDerivWithinAt.comp (f := fun a => (a,z.2)) z.1 di.hasFDerivWithinAt
    (fun _ hu => ⟨hu,hz.2⟩)).fderivWithin (ht _ hz.1)

theorem partialSpace_deriv {f : W × U → V} (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) (hz : z ∈ t ×ˢ s) (df : ContDiffWithinAt ℝ ∞ f (t ×ˢ s) z) :
    fderivWithin ℝ (partialSpace f s) (t ×ˢ s) z =
    ((ContinuousLinearMap.compL ℝ U (W × U) V).flip (ContinuousLinearMap.inr ℝ W U)).comp
      (fderivWithin ℝ (fderivWithin ℝ f (t ×ˢ s)) (t ×ˢ s) z) := by
  let L := (ContinuousLinearMap.compL ℝ U (W × U) V).flip (ContinuousLinearMap.inr ℝ W U)
  have d := (df.fderivWithin_right (ht.prod hs) (m := 1) (by simp) hz).differentiableWithinAt
    (by simp)
  have e : partialSpace f s =ᶠ[𝓝[t ×ˢ s] z] L ∘ fderivWithin ℝ f (t ×ˢ s) := by
    filter_upwards [self_mem_nhdsWithin,deriv_near df hz] with y hy dy
    exact partialSpace_eq hs hy dy
  rw [e.fderivWithin_eq (e.eq_of_nhdsWithin hz)]
  exact (L.hasFDerivAt.comp_hasFDerivWithinAt z d.hasFDerivWithinAt).fderivWithin
    ((ht.prod hs) z hz)
end Flat

theorem cube_unique (b : Bool) : UniqueDiffOn ℝ (cube b) := by
  apply uniqueDiffOn_convex (convex_Icc _ _)
  refine ⟨fun _ => 1/2,mem_interior_iff_mem_nhds.mpr ?_⟩
  have h (i : Fin b.toNat) : ∀ᶠ x : Time b in 𝓝 (fun _ => 1/2), x i ∈ Ioo (0 : ℝ) 1 :=
    (continuous_apply i).continuousAt (isOpen_Ioo.mem_nhds (by norm_num))
  exact (eventually_all.mpr h).mono fun x hx => ⟨fun i => (hx i).1.le,fun i => (hx i).2.le⟩


section Charts
variable {b : Bool} {t : Time b} {x : X} {q : ℕ}
abbrev chartSlab (b : Bool) (X : Space) := cube b ×ˢ range X.model
def localMap (x : X) (y : M) (f : Time b × X → M) (p : Time b × E X) :=
  extChartAt M.model y (f (p.1,(extChartAt X.model x).symm p.2))

def back (b : Bool) (x : X) (p : Time b × E X) : Time b × X :=
  (p.1,(extChartAt X.model x).symm p.2)

abbrev center (t : Time b) (x : X) := (t,extChartAt X.model x x)

theorem back_smooth (t : Time b) (x : X) :
    ContMDiffWithinAt 𝓘(ℝ,Time b × E X) (slabModel b X) ∞
      (back b x) (chartSlab b X) (center t x) := by
  exact (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt.contMDiffWithinAt.prodMk
    ((contMDiffWithinAt_extChartAt_symm_range_self (I := X.model) x).comp (center t x)
      (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt.contMDiffWithinAt (fun _ h => h.2))

theorem localMap_smooth {f : Time b × X → M}
    (df : ContMDiffOn (slabModel b X) M.model ∞ f (slab b X)) (ht : t ∈ cube b)
    (x : X) : ContDiffWithinAt ℝ ∞ (localMap x (f (t,x)) f)
      (chartSlab b X) (center t x) := by
  have e : back b x (center t x) = (t,x) :=
    Prod.ext rfl ((extChartAt X.model x).left_inv (mem_extChartAt_source _))
  have d := (df (t,x) ⟨ht,trivial⟩).comp_of_eq (back_smooth t x)
    (fun _ h => ⟨h.1,trivial⟩) e
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp
    ((Motion.chart_smooth (M := M) (mem_extChartAt_source _)).comp_contMDiffWithinAt_of_eq
      d (congrArg f e))

variable {f : Time b × X → M} {K : Set (Time b × X)} (T : Perturb X M b f K q)

theorem Perturb.fixed_jets (p : T.D) (ht : t ∈ cube b) (hk : (t,x) ∈ K) :
    let F := localMap x (f (t,x)) (T.family p)
    let G := localMap x (f (t,x)) f
    let s := chartSlab b X
    fderivWithin ℝ F s (center t x) = fderivWithin ℝ G s (center t x) ∧
    fderivWithin ℝ (fderivWithin ℝ F s) s (center t x) =
      fderivWithin ℝ (fderivWithin ℝ G s) s (center t x) := by
  let s := chartSlab b X
  let z := center t x
  let w := T.weight ∘ back b x
  let d := T.field.eval p
  let e := extChartAt M.model (f (t,x))
  let H := fun a : ℝ × (Time b × E X) =>
    e (T.action.move (a.1 • d (back b x a.2).2, f (back b x a.2)))
  have hx : z ∈ s := ⟨ht,mem_range_self _⟩
  have he : back b x z = (t,x) :=
    Prod.ext rfl ((extChartAt X.model x).left_inv (mem_extChartAt_source _))
  have hw : ContDiffWithinAt ℝ ∞ w s z :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp
      (T.diff.contMDiffAt.comp_contMDiffWithinAt z (back_smooth t x))
  have hz : w z = 0 := by simp only [w,Function.comp_apply,he,(T.vanishes _).mpr hk]
  have dd : ContMDiff X.model 𝓘(ℝ,T.action.V) ∞ d :=
    T.field.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  let I := 𝓘(ℝ,ℝ × (Time b × E X))
  have db : ContMDiffWithinAt I (slabModel b X) ∞ (back b x ∘ Prod.snd) (univ ×ˢ s) ((0 : ℝ),z) :=
    (back_smooth t x).comp ((0 : ℝ),z)
      (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt.contMDiffWithinAt (fun _ h => h.2)
  have df := (T.smooth (t,x) ⟨ht,trivial⟩).comp_of_eq db (fun _ h => ⟨h.2.1,trivial⟩) he
  have da := dd.contMDiffAt.comp_contMDiffWithinAt _ (contMDiffAt_snd.comp_contMDiffWithinAt _ db)
  have ds := (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt.contMDiffWithinAt.smul da
  have dm := (T.action.smooth (f (t,x))).self_of_nhds.comp_contMDiffWithinAt_of_eq
    (ds.prodMk df) (by simp [he])
  have dh : ContDiffWithinAt ℝ ∞ H (univ ×ˢ s) (0,z) :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp
      ((Motion.chart_smooth (M := M) (mem_extChartAt_source (f (t,x)))).comp_contMDiffWithinAt_of_eq
        dm (by simp [he,T.action.zero]))
  have h := same_two_jets hw hx ((cube_unique b).prod X.model.uniqueDiffOn) hz dh
  have h1 : (fun a => H (w a ^ 3,a)) = localMap x (f (t,x)) (T.family p) := by
    funext a
    simp only [H,w,back,Function.comp_apply,Perturb.family,Perturb.input,pow_succ,pow_zero,
      one_mul,localMap,d,e,mul_assoc]
  have h2 : (fun a => H (0,a)) = localMap x (f (t,x)) f := by
    funext a
    simp [H,T.action.zero,localMap,e,back]
  dsimp only at h
  rwa [h1,h2] at h


variable {F G : MapsAt P M b} {C' : Fixed P b}

theorem spatial_in_chart (hF : Admissible F) (ht : t ∈ cube b) (i : Fin n) (x : P i) :
    spatial F t i x =
      ((fderivWithin ℝ (localMap x (F i (t,x)) (F i)) (chartSlab b (P i)) (center t x)).comp
        (ContinuousLinearMap.inr ℝ (Time b) (E (P i)))).toLinearMap := by
  have hx : center t x ∈ chartSlab b (P i) := ⟨ht,mem_range_self _⟩
  have h := (localMap_smooth (hF i).1 ht x).differentiableWithinAt (by simp)
  rw [← partialSpace_eq (P i).model.uniqueDiffOn hx h]
  unfold spatial
  rw [((((hF i).2 t ht).1 x).mdifferentiableAt (by simp)).mfderiv_abuse]
  rfl

theorem time_in_chart (hF : Admissible F) (ht : t ∈ cube b) (i : Fin n) (x : P i) :
    (mfderivWithin 𝓘(ℝ,Time b) M.model (fun s => F i (s,x)) (cube b) t :
      Time b →L[ℝ] E M) =
      (fderivWithin ℝ (localMap x (F i (t,x)) (F i)) (chartSlab b (P i)) (center t x)).comp
        (ContinuousLinearMap.inl ℝ (Time b) (E (P i))) := by
  have hx : center t x ∈ chartSlab b (P i) := ⟨ht,mem_range_self _⟩
  have h := (localMap_smooth (hF i).1 ht x).differentiableWithinAt (by simp)
  rw [← partialTime_eq (cube_unique b) hx h]
  have ds : ContMDiffOn 𝓘(ℝ,Time b) M.model ∞ (fun s => F i (s,x)) (cube b) :=
    (hF i).1.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ h => ⟨h,trivial⟩)
  rw [((ds t ht).mdifferentiableWithinAt (by simp)).mfderivWithin_abuse]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_symm,
    PartialEquiv.refl_coe,preimage_id,modelWithCornersSelf_coe,range_id,inter_univ,
    localMap,extChartAt_to_inv]
  rfl

def normalMap (A : E X →ₗ[ℝ] E M)
    (D : (Time b × E X) →L[ℝ] (E X →L[ℝ] E M)) :
    (Time b × E X) →ₗ[ℝ] Normal (X := X) (Y := M) A :=
  { toFun := fun v => (LinearMap.range A).mkQ.comp
      ((D v).toLinearMap.comp (LinearMap.ker A).subtype)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

theorem stationary_of_jets (hF : Admissible F) (hG : Admissible G)
    (eq : ∀ i, EqOn (G i) (F i) (C' i))
    (jets : ∀ i t, t ∈ cube b → ∀ x, (t,x) ∈ C' i →
      let a := localMap x (F i (t,x)) (G i)
      let d := localMap x (F i (t,x)) (F i)
      let s := chartSlab b (P i)
      fderivWithin ℝ a s (center t x) = fderivWithin ℝ d s (center t x) ∧
      fderivWithin ℝ (fderivWithin ℝ a s) s (center t x) =
        fderivWithin ℝ (fderivWithin ℝ d s) s (center t x)) : Stationary C' F G := by
  intro i
  refine ⟨eq i,?_⟩
  intro t ht x hx
  have e : G i (t,x) = F i (t,x) := eq i hx
  obtain ⟨d,d2⟩ := jets i t ht x hx
  have sp : spatial G t i x = spatial F t i x := by
    rw [spatial_in_chart hG ht,spatial_in_chart hF ht,e,d]
  refine ⟨sp,?_,?_⟩
  · funext u v
    unfold velocity
    rw [sp]
    have dt := time_in_chart hG ht i x
    have df := time_in_chart hF ht i x
    rw [e,d] at dt
    exact congrArg (fun z : E M => z + spatial F t i x v) (DFunLike.congr_fun (dt.trans df.symm) u)
  · let s := chartSlab b (P i)
    let z := center t x
    let D := fun H : MapsAt P M b =>
      fderivWithin ℝ (partialSpace (localMap x (H i (t,x)) (H i)) (range (P i).model)) s z
    have hz : z ∈ s := ⟨ht,mem_range_self _⟩
    have ed : D G = D F := by
      unfold D
      rw [partialSpace_deriv (P i).model.uniqueDiffOn (cube_unique b) hz
        (localMap_smooth (hG i).1 ht x),
        partialSpace_deriv (P i).model.uniqueDiffOn (cube_unique b) hz
        (localMap_smooth (hF i).1 ht x),e,d2]
    change HEq (normalMap (X := P i) (M := M) (b := b) (spatial G t i x) (D G))
      (normalMap (X := P i) (M := M) (b := b) (spatial F t i x) (D F))
    rw [sp,ed]

theorem System.stationary (S : System F C' q) (hF : Admissible F) (p : S.Params)
    (hp : S.Good p) : Stationary C' F (S.vary p) :=
  stationary_of_jets hF (S.admissible hp) (fun i => (S i).fixed _)
    (fun i _ ht _ hx => (S i).fixed_jets _ ht hx)

end Charts

section Values
variable {b : Bool} {q : ℕ} {F : MapsAt P M b} {K : Fixed P b} (S : System F K q)

theorem Motion.vertical {A : Motion M} {v : A.V} {y : M} (h : A.Regular (v,y)) :
    Function.Surjective (mfderiv 𝓘(ℝ,A.V) M.model (fun p => A.move (p,y)) v) := by
  obtain ⟨ds,_,a,ha,ho⟩ := h
  have dm : ContMDiffAt 𝓘(ℝ,A.V) M.model ∞ (fun p : A.V => A.move (p,y)) v :=
    ds.comp v (contMDiffAt_id.prodMk contMDiffAt_const)
  have eq := mfderiv_comp v (g := extChartAt M.model a)
    ((Motion.chart_smooth ha).mdifferentiableAt (by simp)) (dm.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  intro w
  obtain ⟨p,hp⟩ := ho (mfderiv M.model 𝓘(ℝ,E M) (extChartAt M.model a) (A.move (v,y)) w)
  exact ⟨p,(isInvertible_mfderiv_extChartAt ha).injective
    ((DFunLike.congr_fun eq p).symm.trans hp)⟩

def System.evaluate (i : Fin n) (z : Time b × P i) : S.Params →ₗ[ℝ] (S i).action.V where
  toFun := fun p => (S i).input (p i,z)
  map_add' := by intros; simp [Perturb.input,smul_add]
  map_smul' := by
    intros
    simp only [Perturb.input,Pi.smul_apply,map_smul,RingHom.id_apply]
    exact smul_comm _ _ _

theorem System.evaluate_onto (i : Fin n) (z : Time b × P i)
    (hz : z ∉ K i) : Function.Surjective (S.evaluate i z) := by
  classical
  intro v
  let b := (S i).weight z
  have hb : b ≠ 0 := fun h => hz (((S i).vanishes z).mp h)
  let c := b * (b * b)
  have hc : c ≠ 0 := mul_ne_zero hb (mul_ne_zero hb hb)
  obtain ⟨d,h⟩ := (S i).ample {z.2} (by simp) (fun _ => c⁻¹ • v) 0
  refine ⟨Function.update 0 i d,?_⟩
  change c • (S i).field.eval (Function.update (β := fun i => (S i).D) 0 i d i) z.2 = _
  rw [Function.update_self,(h _ (Finset.mem_singleton_self _)).1,smul_inv_smul₀ hc]

theorem System.submersive (i : Fin n) (z : Time b × P i)
    (hz : z ∉ K i) (ht : z.1 ∈ cube b) {p : S.Params} (hp : S.Good p) :
    Function.Surjective (mfderiv 𝓘(ℝ,S.Params) M.model (fun u => S.vary u i z) p) := by
  let T := S i
  let L := (S.evaluate i z).toContinuousLinearMap
  let g := fun v : T.action.V => T.action.move (v,F i z)
  have h : T.action.Regular (L p,F i z) := hp i z ⟨ht,trivial⟩
  have dg : ContMDiffAt 𝓘(ℝ,T.action.V) M.model ∞ g (L p) :=
    h.1.comp (L p) (contMDiffAt_id.prodMk contMDiffAt_const)
  change Function.Surjective (mfderiv 𝓘(ℝ,S.Params) M.model (g ∘ L) p)
  rw [mfderiv_comp _ (dg.mdifferentiableAt (by simp)) L.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv,L.hasFDerivAt.fderiv]
  exact (Motion.vertical h).comp (S.evaluate_onto i z hz)

theorem System.smooth_at_free (hK : Relative K) (i : Fin n) (z : Time b × P i)
    (hz : z ∉ K i) (ht : z.1 ∈ cube b) {p : S.Params}
    (hp : p ∈ interior {p | S.Good p}) :
    ∀ᶠ w in 𝓝 (p,z), ContMDiffAt (𝓘(ℝ,S.Params).prod (slabModel b (P i))) M.model ∞
      (fun a : S.Params × (Time b × P i) => S.vary a.1 i a.2) w := by
  have ti : z.1 ∈ interior (cube b) :=
    by_contra fun h => hz ((hK i).2 z.1 ht z.2 (Or.inr ⟨subset_closure ht,h⟩))
  have op := isOpen_interior (s := {p | S.Good p}) |>.prod
    ((isOpen_interior (s := cube b)).prod (isOpen_univ (X := (P i).carrier)))
  have sub : interior {p | S.Good p} ×ˢ (interior (cube b) ×ˢ univ) ⊆
      {p | S.Good p} ×ˢ slab b (P i) :=
    fun _ h => ⟨interior_subset h.1,interior_subset h.2.1,trivial⟩
  filter_upwards [op.mem_nhds (show (p,z) ∈ _ from ⟨hp,ti,trivial⟩)] with w hw
  exact ((S.smooth_vary i).mono sub _ hw).contMDiffAt (op.mem_nhds hw)
end Values

section IncidenceChart
variable {D U Z Y : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [TopologicalSpace Y] [TopologicalSpace Z] [ChartedSpace Y Z]
  {I : ModelWithCorners ℝ U Y} [IsManifold I ∞ Z]

/- Test a coincidence in an output chart. -/
omit [FiniteDimensional ℝ U] [IsManifold I ∞ Z] in
private theorem slice_test {a : M} {f g : Z → M} {z : Z}
    (df : MDifferentiableAt I M.model f z) (dg : MDifferentiableAt I M.model g z)
    (h : f z = g z) (ha : f z ∈ (extChartAt M.model a).source)
    (hs : Function.Surjective (mvfderiv I
      (fun y => extChartAt M.model a (f y) - extChartAt M.model a (g y)) z)) :
    ∀ w : E M, ∃ u : U, @id (E M) (mfderiv I M.model f z u) -
      @id (E M) (mfderiv I M.model g z u) = w := by
  let e := extChartAt M.model a
  have de := (Motion.chart_smooth ha).mdifferentiableAt (by simp)
  have dh : MDifferentiableAt M.model 𝓘(ℝ,E M) e (g z) := h ▸ de
  have sub := mvfderiv_sub (de.comp z df) (dh.comp z dg)
  intro w
  obtain ⟨v,hv⟩ := hs (mvfderiv M.model e (f z) w)
  change mvfderiv I ((e ∘ f) - (e ∘ g)) z v = _ at hv
  rw [sub] at hv
  have cf := mfderiv_comp z de df
  have cg := mfderiv_comp_of_eq de dg h.symm
  refine ⟨v,(isInvertible_mfderiv_extChartAt ha).injective ?_⟩
  erw [map_sub]
  change mfderiv M.model 𝓘(ℝ,E M) e (f z) (mfderiv I M.model f z v) -
    mfderiv M.model 𝓘(ℝ,E M) e (f z) (mfderiv I M.model g z v) = _
  change @id (E M) (mfderiv I 𝓘(ℝ,E M) (e ∘ f) z v) - @id (E M) (mfderiv I 𝓘(ℝ,E M) (e ∘ g) z v) = _ at hv
  rw [cf,cg] at hv
  let D : M → E M →L[ℝ] E M := fun y : M => (mfderiv M.model 𝓘(ℝ,E M) e y : E M →L[ℝ] E M)
  change D (f z) (mfderiv I M.model f z v) - D (g z) (mfderiv I M.model g z v) = D (f z) w at hv
  rw [← h] at hv
  exact hv

/-- A regular parameter direction forces all bad coincidence slices
into a local set of critical values. -/
private theorem coincidence_local (I : ModelWithCorners ℝ U Y) [IsManifold I ∞ Z]
    (F : D × Z → M) (g : Z → M) (A : Set (D × Z)) (p : D) (x : Z)
    (hx : x ∈ I.interior Z) (he : F (p,x) = g x)
    (df : ∀ᶠ z in 𝓝 (p,x), ContMDiffAt (𝓘(ℝ,D).prod I) M.model ∞ F z)
    (dg : ContMDiff I M.model ∞ g)
    (onto : Function.Surjective (mfderiv 𝓘(ℝ,D) M.model (fun u => F (u,x)) p))
    (bad : ∀ᶠ z in 𝓝 (p,x), z ∈ A → F z = g z.2 ∧ ¬ ∀ w : E M, ∃ v : U,
      @id (E M) (mfderiv I M.model (fun y => F (z.1,y)) z.2 v) -
      @id (E M) (mfderiv I M.model g z.2 v) = w) :
    LocalFailure A (p,x) := by
  let e := extChartAt I x
  let a := F (p,x)
  let d := extChartAt M.model a
  let c := fun z : D × Z => e z.2
  let H := fun z : D × U => d (F (z.1,e.symm z.2)) - d (g (e.symm z.2))
  have ex : e.symm (e x) = x := e.left_inv (mem_extChartAt_source _)
  have ht : e x ∈ interior e.target := I.isInteriorPoint_iff.mp hx
  have dinv (v : U) (hv : v ∈ interior e.target) :
      ContMDiffAt 𝓘(ℝ,U) I ∞ e.symm v :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x v (interior_subset hv)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hv)
  have near : ∀ᶠ z in 𝓝 (p,x), ContMDiffAt (𝓘(ℝ,D).prod I) M.model ∞ F z ∧
      F z ∈ d.source ∧ g z.2 ∈ d.source := by
    have ho : IsOpen d.source := isOpen_extChartAt_source _
    have ha : F (p,x) ∈ d.source := mem_extChartAt_source _
    filter_upwards [df,df.self_of_nhds.continuousAt (ho.mem_nhds ha),
      ((dg.continuous.comp continuous_snd).tendsto (p,x))
        (ho.mem_nhds (show g x ∈ d.source from he ▸ ha))] with z h1 h2 h3
    exact ⟨h1,h2,h3⟩
  have smooth : ∀ᶠ z in 𝓝 (p,e x), ContDiffAt ℝ ∞ H z := by
    have t : Tendsto (fun z : D × U => (z.1,e.symm z.2)) (𝓝 (p,e x)) (𝓝 (p,x)) := by
      have h := (continuousAt_fst.prodMk_nhds
        ((dinv (e x) ht).continuousAt.comp (f := (Prod.snd : D × U → U))
          (continuousAt_snd (p := (p,e x)))))
      simpa only [Function.comp_apply,ex] using! h
    filter_upwards [t.eventually near,(continuous_snd.tendsto (p,e x))
      (isOpen_interior.mem_nhds ht)] with z hz hv
    have dy : ContMDiffAt 𝓘(ℝ,D × U) I ∞ (fun u : D × U => e.symm u.2) z :=
      (dinv _ hv).comp z (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt
    have d1 := (Motion.chart_smooth hz.2.1).comp z
      (hz.1.comp z ((contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt.prodMk dy))
    have d2 := (Motion.chart_smooth hz.2.2).comp z ((dg _).comp z dy)
    exact contMDiffAt_iff_contDiffAt.mp (d1.sub d2)
  refine ⟨U,E M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,c,H,(continuousAt_extChartAt (I := I) x).comp (f := Prod.snd) continuousAt_snd,
    ?_,?_,?_,?_⟩
  · obtain ⟨W,hW,op,mem⟩ := mem_nhds_iff.mp smooth
    exact ⟨W,op,mem,fun z hz => (show ContDiffAt ℝ ∞ H z from hW hz).contDiffWithinAt⟩
  · simp [H,c,ex,he]
  · have hf : MDifferentiableAt 𝓘(ℝ,D) M.model (fun u => F (u,x)) p :=
      (df.self_of_nhds.mdifferentiableAt (by simp)).comp p
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have hde := (Motion.chart_smooth near.self_of_nhds.2.1).mdifferentiableAt (by simp)
    have sur : Function.Surjective (fderiv ℝ (fun u => d (F (u,x))) p) := by
      have h := mfderiv_comp p hde hf
      rw [mfderiv_eq_fderiv] at h
      rw [show fderiv ℝ (fun u => d (F (u,x))) p = _ from h]
      exact (isInvertible_mfderiv_extChartAt near.self_of_nhds.2.1).surjective.comp onto
    have di : HasFDerivAt (fun u => (u,e x)) (ContinuousLinearMap.inl ℝ D U) p :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have dh := ((smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun u => (u,e x)) p di).fderiv
    have eq : H ∘ (fun u => (u,e x)) = fun u => d (F (u,x)) - d (g x) := by
      funext u; simp [H,ex]
    rw [eq,fderiv_sub_const] at dh
    intro w
    obtain ⟨v,hv⟩ := sur w
    exact ⟨(v,0),(DFunLike.congr_fun dh v).symm.trans hv⟩
  · have ec : ContinuousAt c (p,x) :=
      (continuousAt_extChartAt (I := I) x).comp (f := Prod.snd) continuousAt_snd
    filter_upwards [bad,near,ec (isOpen_interior.mem_nhds ht),
      (continuous_snd.tendsto (p,x)) ((isOpen_extChartAt_source (I := I) x).mem_nhds
        (mem_extChartAt_source x))] with z hbad hz ht' hs
    intro h
    obtain ⟨hit,hn⟩ := hbad h
    have ec' : e.symm (c z) = z.2 := e.left_inv hs
    refine ⟨by simp [H,ec',hit],?_⟩
    intro sur
    have fm : MDifferentiableAt I M.model (fun y => F (z.1,y)) z.2 :=
      (hz.1.mdifferentiableAt (by simp)).comp z.2
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have gm := (dg z.2).mdifferentiableAt (by simp)
    apply hn
    apply slice_test fm gm hit hz.2.1
    let K := fun y => d (F (z.1,y)) - d (g y)
    have dk : MDifferentiableAt I 𝓘(ℝ,E M) K z.2 :=
      (((Motion.chart_smooth hz.2.1).mdifferentiableAt (by simp)).comp z.2 fm).sub
        (((Motion.chart_smooth hz.2.2).mdifferentiableAt (by simp)).comp z.2 gm)
    have eq := mfderiv_comp_of_eq dk ((dinv _ ht').mdifferentiableAt (by simp)) ec'
    rw [mfderiv_eq_fderiv,ec'] at eq
    intro w
    obtain ⟨v,hv⟩ := sur w
    exact ⟨mfderiv 𝓘(ℝ,U) I e.symm (c z) v,(DFunLike.congr_fun eq v).symm.trans hv⟩
end IncidenceChart

section Sheets
variable {b : Bool} {q r : ℕ} {F : MapsAt P M b} {K : Fixed P b} (S : System F K q)

theorem velocity_eq (G : MapsAt P M b) (i : Fin n) (t : Time b) (x : P i)
    (ht : cube b ∈ 𝓝 t) (df : MDifferentiableAt (slabModel b (P i)) M.model (G i) (t,x))
    (v : Time b × E (P i)) :
    velocity G t i x v.1 v.2 = mfderiv (slabModel b (P i)) M.model (G i) (t,x) v := by
  unfold velocity
  rw [mfderivWithin_of_mem_nhds ht,mfderiv_prod_eq_add_comp df]
  rfl

set_option maxHeartbeats 800000 in
theorem System.sheet_local (hK : Relative K)
    (s : Fin r → PositionSpec.Stratum M) (i : Fin n) (j : Fin r)
    (z : S.Params × Configuration P b s (qmax := q) (.inr (i,j)))
    (hz : z ∈ failures s K S.vary (.inr (i,j))) (hp : z.1 ∈ interior {p | S.Good p}) :
    LocalFailure (failures s K S.vary (qmax := q) (.inr (i,j))) z := by
  let X := P i
  let Y := (s j).domain
  let Z := Time b × X × Y
  let I := 𝓘(ℝ,Time b).prod (X.model.prod Y.model)
  let π : Z → Time b × X := fun y => (y.1,y.2.1)
  let ρ : Z → Y := fun y => y.2.2
  let g := (s j).incl ∘ ρ
  let f := fun w : S.Params × Z => S.vary w.1 i (π w.2)
  let A : Set (S.Params × Z) := failures s K S.vary (qmax := q) (.inr (i,j))
  have dπ : ContMDiff I (slabModel b X) ∞ π :=
    contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
  have dρ : ContMDiff I Y.model ∞ ρ := contMDiff_snd.comp contMDiff_snd
  have dj : ContMDiff Y.model M.model ∞ (s j).incl := (s j).embedded.1.1
  have dg : ContMDiff I M.model ∞ g := dj.comp dρ
  have interior_time (y : Time b × X) (ht : y.1 ∈ cube b) (hy : y ∉ K i) :
      cube b ∈ 𝓝 y.1 := mem_interior_iff_mem_nhds.mp
    (by_contra fun h => hy ((hK i).2 _ ht y.2 (Or.inr ⟨subset_closure ht,h⟩)))
  have hi : z.2 ∈ I.interior Z := by
    unfold I Z
    rw [ModelWithCorners.interior_prod,ModelWithCorners.interior_prod,
      ModelWithCorners.interior_eq_univ]
    exact ⟨trivial,(X.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
      (fun h => hz.2.1 ((hK i).2 _ hz.1 _ (Or.inl h))),
      (Y.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr (show z.2.2.2 ∉ Y.model.boundary Y by
        rw [show Y.model.boundary Y = ∅ from (s j).closedFace]; simp)⟩
  have dr : ContMDiff (𝓘(ℝ,S.Params).prod I) (𝓘(ℝ,S.Params).prod (slabModel b X)) ∞
      (fun w : S.Params × Z => (w.1,π w.2)) := contMDiff_fst.prodMk (dπ.comp contMDiff_snd)
  have near := (dr.continuous.tendsto (z.1,z.2)).eventually
    (S.smooth_at_free hK i (π z.2) hz.2.1 hz.1 hp)
  apply coincidence_local I f g A z.1 z.2 hi hz.2.2.1
    (near.mono fun w hw => hw.comp (f := fun z : S.Params × Z => (z.1,π z.2)) w (dr w)) dg
    (S.submersive i _ hz.2.1 hz.1 (interior_subset hp))
  filter_upwards [near] with w hw
  intro h
  refine ⟨h.2.2.1,fun sur => h.2.2.2 ?_⟩
  intro a
  obtain ⟨v,hv⟩ := sur a
  have dm : MDifferentiableAt (slabModel b X) M.model (S.vary w.1 i) (π w.2) :=
    (hw.mdifferentiableAt (by simp)).comp (π w.2)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  let u : Time b × E X := mfderiv I (slabModel b X) π w.2 v
  let l : E Y := mfderiv I Y.model ρ w.2 v
  refine ⟨u.1,u.2,-l,?_⟩
  have ev := velocity_eq (S.vary w.1) i w.2.1 w.2.2.1
    (interior_time (π w.2) h.1 h.2.1) dm u
  have cp := mfderiv_comp w.2 dm ((dπ _).mdifferentiableAt (by simp))
  have cr := mfderiv_comp w.2 ((dj _).mdifferentiableAt (by simp)) ((dρ _).mdifferentiableAt (by simp))
  change @id (E M) (mfderiv I M.model (S.vary w.1 i ∘ π) w.2 v) -
    @id (E M) (mfderiv I M.model ((s j).incl ∘ ρ) w.2 v) = a at hv
  rw [cp,cr] at hv
  rw [ev]
  erw [map_neg]
  exact (sub_eq_add_neg _ _).symm.trans hv
end Sheets

section Reduction
variable {b : Bool} {q r : ℕ} {F : MapsAt P M b} {K : Fixed P b} (S : System F K q)

def System.exceptional (s : Fin r → PositionSpec.Stratum M) (j : TestIndex n r q) :=
  {z ∈ failures s K S.vary j | z.1 ∈ interior {p | S.Good p}}

theorem System.sheet_null (hK : Relative K) (s : Fin r → PositionSpec.Stratum M)
    (i : Fin n) (j : Fin r) :
    volume ((coord S.Params ∘ Prod.fst) '' S.exceptional s (.inr (i,j))) = 0 := by
  apply exceptional_null
  intro z hz
  obtain ⟨B,V,gb,nb,fb,gv,nv,fv,c,H,hc,hs,h0,ho,hbad⟩ :=
    S.sheet_local hK s i j z hz.1 hz.2
  exact ⟨B,V,gb,nb,fb,gv,nv,fv,c,H,hc,hs,h0,ho,hbad.mono fun _ h hy => h hy.1⟩

theorem System.free_slot (s : Fin r → PositionSpec.Stratum M)
    (k : Fin (q+1)) (i : Fin k.val → Fin n) (R : Set (Fin k.val)) (l : Fin k.val → ℕ)
    {z : S.Params × (Time b × (∀ j, P (i j)))}
    (hz : z ∈ S.exceptional s (.inl ⟨k,i,R,l⟩)) :
    ∃ j, (z.2.1,z.2.2 j) ∉ K (i j) := by
  by_contra! hc
  obtain ⟨_,_,_,_,fixed,fail⟩ := hz.1
  apply fail
  have e : {j | (z.2.1,z.2.2 j) ∈ K (i j)} = univ := eq_univ_of_forall hc
  rwa [← e]

/-- Only nonempty configurations with at least one free slot need a
critical-value argument. In particular the common time lies in the interior. -/
theorem System.select_multijet [∀ i, CompactSpace (P i)] (hF : Admissible F)
    (hK : Relative K) (s : Fin r → PositionSpec.Stratum M)
    (hn : ∀ k : Fin (q+1), 0 < k.val → ∀ i R l,
      volume ((coord S.Params ∘ Prod.fst) '' S.exceptional s (.inl ⟨k,i,R,l⟩)) = 0) :
    ∃ H : ℝ → MapsAt P M b, H 0 = F ∧
      (∀ i, ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Time b).prod (P i).model)) M.model ∞
        (fun p => H p.1 i p.2) (univ ×ˢ (cube b ×ˢ univ))) ∧
      (∀ a, Admissible (H a) ∧ Stationary K F (H a)) ∧
      ∃ᶠ a in 𝓝[>] (0 : ℝ), General K q (H a) ∧ Sheets K s (H a) := by
  apply S.select s (S.stationary hF)
  rintro (⟨k,i,R,l⟩ | ⟨i,j⟩)
  · by_cases hk : 0 < k.val
    · exact hn k hk i R l
    · have e : S.exceptional s (.inl ⟨k,i,R,l⟩) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨j,_⟩ := S.free_slot s k i R l hz
        exact hk (Nat.zero_lt_of_lt j.isLt)
      change volume ((coord S.Params ∘ Prod.fst) '' S.exceptional s (.inl ⟨k,i,R,l⟩)) = 0
      rw [e,image_empty,measure_empty]
  · exact S.sheet_null hK s i j

theorem relative_sheets [∀ i, CompactSpace (P i)] (hF : Admissible F)
    (hK : Relative K) (s : Fin r → PositionSpec.Stratum M) :
    ∃ H : ℝ → MapsAt P M b, H 0 = F ∧
      (∀ i, ContMDiffOn (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Time b).prod (P i).model)) M.model ∞
        (fun p => H p.1 i p.2) (univ ×ˢ (cube b ×ˢ univ))) ∧
      (∀ a, Admissible (H a) ∧ Stationary K F (H a)) ∧
      ∃ᶠ a in 𝓝[>] (0 : ℝ), General K 0 (H a) ∧ Sheets K s (H a) := by
  obtain ⟨T⟩ := system_exists hF hK 0
  exact T.select_multijet hF hK s (fun k hk => by omega)
end Reduction

section Lift
variable {D Z : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [TopologicalSpace Z] [SecondCountableTopology Z]

/-- One may add auxiliary unknowns to the local system of equations.
They can be chosen separately at each incidence, with no continuity of
the choice. This permits the use of moving kernel frames. -/
theorem exceptional_null_of_lifts {A : Set (D × Z)}
    (loc : ∀ z ∈ A, ∃ (W : Type) (_ : TopologicalSpace W) (_ : SecondCountableTopology W)
        (B : Set (D × (Z × W))),
      (∀ᶠ y in 𝓝 z, y ∈ A → ∃ w, (y.1,y.2,w) ∈ B) ∧
      (∀ y ∈ B, LocalFailure B y)) :
    volume ((coord D ∘ Prod.fst) '' A) = 0 := by
  let := JointTopology.DJetAtlas.finite_second D
  apply SmoothManifolds.Ch04.SardVanishingLayer.image_null_of_locally_image_null
  intro z hz
  obtain ⟨W,tw,sw,B,hB,h⟩ := loc z hz
  obtain ⟨U,hu,op,mem⟩ := mem_nhds_iff.mp hB
  refine ⟨U,op,mem,measure_mono_null ?_ (exceptional_null B h)⟩
  rintro _ ⟨y,⟨hy,hy'⟩,rfl⟩
  obtain ⟨w,hw⟩ := hu hy' hy
  exact ⟨(y.1,y.2,w),hw,rfl⟩

variable {k : ℕ} (A : E X →ₗ[ℝ] E M)
  (B : Module.Basis (Fin k) ℝ (LinearMap.ker A))

/-- The equations on a kernel frame are A bᵢ = 0. Varying bᵢ absorbs
exactly the part of the infinitesimal equation in the image of A. -/
theorem frame_equations (T : E X →ₗ[ℝ] E M) (r : Fin k → E M) :
    (∃ v : Fin k → E X, ∀ i, T (B i) + A (v i) = r i) ↔
    projectNormal (X := X) (M := M) A T =
      B.constr ℝ (fun i => (LinearMap.range A).mkQ (r i)) := by
  constructor
  · rintro ⟨v,h⟩
    apply B.ext
    intro i
    rw [Module.Basis.constr_basis,← h i,map_add]
    have hz : (LinearMap.range A).mkQ (A (v i)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    rw [hz,add_zero]
    rfl
  · intro h
    have solve (i : Fin k) : ∃ v, T (B i) + A v = r i := by
      have hi := DFunLike.congr_fun h (B i)
      rw [Module.Basis.constr_basis] at hi
      change (LinearMap.range A).mkQ (T (B i)) = _ at hi
      have mem : r i - T (B i) ∈ LinearMap.range A := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change (LinearMap.range A).mkQ (r i - T (B i)) = 0
        rw [map_sub,hi,sub_self]
      obtain ⟨v,hv⟩ := mem
      exact ⟨v,by rw [hv,add_sub_cancel]⟩
    exact Classical.axiomOfChoice solve

theorem frame_rhs_onto :
    Function.Surjective (fun r : Fin k → E M =>
      B.constr ℝ (fun i => (LinearMap.range A).mkQ (r i))) := by
  intro T
  choose r hr using fun i => (LinearMap.range A).mkQ_surjective (T (B i))
  refine ⟨r,B.ext fun i => ?_⟩
  rw [Module.Basis.constr_basis,hr]
end Lift

section Independent
variable {b : Bool} {q k : ℕ} {F : MapsAt P M b} {K : Fixed P b} (S : System F K q)

/-- Independent jets for the unweighted fields on different sources.
Dependent slot data are extended from the injective configuration to
the entire disjoint union before using the interpolation theorem. -/
theorem System.independent (hk : k ≤ q) (i : Fin k → Fin n) (x : ∀ j, P (i j))
    (hinj : Function.Injective (fun j => (⟨i j,x j⟩ : Σ a, P a)))
    (a : ∀ j, (S (i j)).action.V)
    (L : ∀ j, E (P (i j)) →L[ℝ] (S (i j)).action.V) :
    ∃ p : S.Params, ∀ j,
      (S (i j)).field.eval (p (i j)) (x j) = a j ∧
      mvfderiv (P (i j)).model ((S (i j)).field.eval (p (i j))) (x j) = L j := by
  classical
  let z : Fin k → Σ j, P j := fun j => ⟨i j,x j⟩
  let jets := fun y : Σ j, P j =>
    (S y.1).action.V × (E (P y.1) →L[ℝ] (S y.1).action.V)
  let data : ∀ j, jets (z j) := fun j => (a j,L j)
  let f : ∀ y, jets y := fun y =>
    if h : ∃ j, z j = y then h.choose_spec ▸ data h.choose else (0,0)
  have ok (j) : f (z j) = data j := by
    have h : ∃ l, z l = z j := ⟨j,rfl⟩
    have trans (l : Fin k) (e : z l = z j) : (e ▸ data l : jets (z j)) = data j := by
      have el : l = j := hinj e
      subst l
      rfl
    simp only [f,dite_eq_left h]
    exact trans _ _
  let T := fun m : Fin n => (Finset.univ.image z).preimage
    (Sigma.mk (β := fun m => (P m).carrier) m) sigma_mk_injective.injOn
  have hc (m) : (T m).card ≤ q+1 := by
    have le : (T m).card ≤ (Finset.univ.image z).card := by
      rw [← Finset.card_image_of_injective _ (sigma_mk_injective (i := m)
        (β := fun m => (P m).carrier))]
      apply Finset.card_le_card
      intro y hy
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_preimage.mp hv
    exact le.trans (Finset.card_image_le.trans (by simpa using Nat.le_succ_of_le hk))
  choose p hp using fun m => (S m).ample (T m) (hc m)
    (fun y => (f ⟨m,y⟩).1) (fun y => (f ⟨m,y⟩).2)
  refine ⟨p,fun j => ?_⟩
  have hh := hp (i j) (x j) (Finset.mem_preimage.mpr (Finset.mem_image_of_mem z
    (Finset.mem_univ j)))
  rw [show f ⟨i j,x j⟩ = data j from ok j] at hh
  exact hh
end Independent

section Extend
open SmoothManifolds.ModelData IndexGeometry.GEO12.Support.AtlasComparison
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def splitFin (m n : ℕ) : Euclidean (m+n) ≃L[ℝ] Euclidean m × Euclidean n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun f => (fun i => f (Fin.castAdd n i),fun i => f (Fin.natAdd m i))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun _ => Fin.append_castAdd_natAdd
      right_inv := by intro p; ext <;> simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

private theorem split_model (n : ℕ) (k : SmoothManifolds.ModelKind) :
    ∃ (d : ℕ) (l : SmoothManifolds.ModelKind) (L : Euclidean d ≃L[ℝ] U × Euclidean n),
      ∀ z, z ∈ modelSet d l ↔ (L z).2 ∈ modelSet n k := by
  let m := Module.finrank ℝ U
  let R : Euclidean m ≃L[ℝ] U := ContinuousLinearEquiv.ofFinrankEq (by simp [m,Euclidean])
  let L := (splitFin m n).trans (R.prodCongr (ContinuousLinearEquiv.refl ℝ (Euclidean n)))
  cases k with
  | euclidean => exact ⟨m+n,.euclidean,L,fun _ => iff_of_true trivial trivial⟩
  | halfSpace =>
    cases n with
    | zero => exact ⟨m+0,.euclidean,L,fun _ => iff_of_true trivial trivial⟩
    | succ n =>
      refine ⟨m+(n+1),.halfSpace,L,fun z => ?_⟩
      change 0 ≤ z (Fin.last (m+n)) ↔ 0 ≤ z (Fin.natAdd m (Fin.last n))
      rw [show Fin.natAdd m (Fin.last n) = Fin.last (m+n) by ext; rfl]

/-- Smooth extension across one source face with arbitrary Euclidean
parameters. The last coordinate stays last under the splitting. -/
theorem extend_with_parameters {p : U × E X} {f : U × E X → V}
    (hf : ∀ᶠ z in 𝓝[univ ×ˢ range X.model] p,
      ContDiffWithinAt ℝ ∞ f (univ ×ˢ range X.model) z) :
    ∃ g, JointTopology.DJetAtlas.Local g p ∧ g =ᶠ[𝓝[univ ×ˢ range X.model] p] f := by
  let S : Set (U × E X) := univ ×ˢ range X.model
  obtain ⟨d,k,L,hL⟩ := split_model (U := U) X.dim X.kind
  let T := modelSet d k
  have eq (z) : z ∈ T ↔ L z ∈ S := by
    unfold S
    rw [modelRange]
    exact (hL z).trans (show _ ↔ L z ∈ univ ×ˢ modelSet X.dim X.kind from ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩)
  have map : MapsTo L T S := fun z h => (eq z).mp h
  have map' : MapsTo L.symm S T := fun z h => (eq _).mpr (by rwa [L.apply_symm_apply])
  obtain ⟨W,hW,ho,hp⟩ := mem_nhdsWithin.mp hf
  have hd : ContDiffOn ℝ ∞ f (W ∩ S) := fun z hz =>
    (show ContDiffWithinAt ℝ ∞ f S z from hp hz).mono inter_subset_right
  have nd : (L ⁻¹' W ∩ T) ∈ 𝓝[T] (L.symm p) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds ((hW.preimage L.continuous).mem_nhds (by simpa using ho))) self_mem_nhdsWithin
  have hd' : ContDiffOn ℝ ∞ (f ∘ L) (L ⁻¹' W ∩ T) :=
    hd.comp L.contDiff.contDiffOn (fun _ h => ⟨h.1,map h.2⟩)
  obtain ⟨O,op,mem,g,hg,eg⟩ :=
    allModels Seeley.halfSpaceExtension d k (L.symm p) V (f ∘ L) _ nd hd'
  refine ⟨g ∘ L.symm,⟨L.symm ⁻¹' O,op.preimage L.symm.continuous,mem,
    hg.comp L.symm.contDiff.contDiffOn (fun _ h => h)⟩,?_⟩
  filter_upwards [(L.symm.continuous.continuousWithinAt.tendsto_nhdsWithin map').eventually eg]
    with z hz
  simpa only [Function.comp_apply,L.apply_symm_apply] using hz
end Extend

section Slot
variable {b : Bool} {q : ℕ} {F : MapsAt P M b} {K : Fixed P b} (S : System F K q)

def System.slot (i : Fin n) (x : P i) (a : M) (w : (S.Params × Time b) × E (P i)) :=
  extChartAt M.model a (S.vary w.1.1 i (w.1.2,(extChartAt (P i).model x).symm w.2))

theorem System.slot_extension (i : Fin n) (x : P i) (a : M) {p : S.Params} {t : Time b}
    (hp : p ∈ interior {p | S.Good p}) (ht : t ∈ interior (cube b))
    (ha : S.vary p i (t,x) ∈ (extChartAt M.model a).source) :
    let z := ((p,t),extChartAt (P i).model x x)
    ∃ G, JointTopology.DJetAtlas.Local G z ∧
      G =ᶠ[𝓝[univ ×ˢ range (P i).model] z] S.slot i x a := by
  let X := P i
  let D := (S.Params × Time b) × E X
  let e := extChartAt X.model x
  let z : D := ((p,t),e x)
  let R : Set D := univ ×ˢ range X.model
  let L := fun w : D => (w.1.1,w.1.2,e.symm w.2)
  let H := fun w : S.Params × (Time b × X) => S.vary w.1 i w.2
  let J := 𝓘(ℝ,S.Params).prod (slabModel b X)
  have smoothL (w : D) (hw : w.2 ∈ e.target) :
      ContMDiffWithinAt 𝓘(ℝ,D) J ∞ L R w := by
    have d₁ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,S.Params) ∞ (fun y : D => y.1.1) :=
      contMDiff_iff_contDiff.mpr contDiff_fst.fst
    have d₂ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,Time b) ∞ (fun y : D => y.1.2) :=
      contMDiff_iff_contDiff.mpr contDiff_fst.snd
    exact (d₁ w).contMDiffWithinAt.prodMk ((d₂ w).contMDiffWithinAt.prodMk
      ((contMDiffWithinAt_extChartAt_symm_range x hw).comp w
        (contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt.contMDiffWithinAt (fun _ h => h.2)))
  have op := (isOpen_interior (s := {p | S.Good p})).prod
    ((isOpen_interior (s := cube b)).prod (isOpen_univ (X := X.carrier)))
  have he : L z = (p,t,x) := Prod.ext rfl (Prod.ext rfl (e.left_inv (mem_extChartAt_source _)))
  have nh : ∀ᶠ y in 𝓝 (L z), ContMDiffAt J M.model ∞ H y := by
    rw [he]
    filter_upwards [op.mem_nhds (show (p,t,x) ∈ _ from ⟨hp,ht,trivial⟩)] with y hy
    exact ((S.smooth_vary i).mono
      (fun _ h => ⟨interior_subset h.1,interior_subset h.2.1,trivial⟩) _ hy).contMDiffAt
      (op.mem_nhds hy)
  have hz : H (L z) ∈ (extChartAt M.model a).source := by rw [he]; exact ha
  have tend := (smoothL z (e.map_source (mem_extChartAt_source _))).continuousWithinAt
  have tg : Tendsto (fun y : D => y.2) (𝓝[R] z) (𝓝[range X.model] (e x)) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h.2)
  apply extend_with_parameters (X := P i)
  filter_upwards [tend.eventually nh,
    tend.eventually (nh.self_of_nhds.continuousAt.eventually
      ((isOpen_extChartAt_source a).eventually_mem hz)),
    tg (extChartAt_target_mem_nhdsWithin x)] with w hw hd he'
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp
    ((Motion.chart_smooth hd).comp_contMDiffWithinAt w (hw.comp_contMDiffWithinAt w
      (smoothL w he')))
end Slot

section Products
variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- For a parameter variation L(x)h(x), prescribe the value of h
first and correct the resulting derivative by choosing its linear part. -/
theorem prescribe_product_jet [FiniteDimensional ℝ U]
    (L : W →L[ℝ] V) (h : Function.Surjective L) (dL : U →L[ℝ] W →L[ℝ] V)
    (a : V) (T : U →ₗ[ℝ] V) :
    ∃ (w : W) (J : U →L[ℝ] W), L w = a ∧ ∀ u, dL u w + L (J u) = T u := by
  obtain ⟨w,hw⟩ := h a
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective L.toLinearMap
    (LinearMap.range_eq_top.mpr h)
  refine ⟨w,(R.comp (T - (dL.flip w).toLinearMap)).toContinuousLinearMap,hw,fun u => ?_⟩
  have e : L (R (T u - dL u w)) = T u - dL u w :=
    DFunLike.congr_fun hR (T u - dL u w)
  exact (congrArg (dL u w + ·) e).trans (add_sub_cancel _ _)
end Products

section Weighted
variable {b : Bool} {q k : ℕ} {F : MapsAt P M b} {K : Fixed P b} (S : System F K q)

/-- Simultaneous interpolation after applying point-dependent linear maps.
No condition is needed on the coefficient or its derivative at fixed slots. -/
theorem System.weighted_independent (hk : k ≤ q) (i : Fin k → Fin n) (x : ∀ j, P (i j))
    (hinj : Function.Injective (fun j => (⟨i j,x j⟩ : Σ a, P a)))
    (J : Set (Fin k))
    (L : ∀ j, (S (i j)).action.V →L[ℝ] E M)
    (dL : ∀ j, E (P (i j)) →L[ℝ] (S (i j)).action.V →L[ℝ] E M)
    (onto : ∀ j ∉ J, Function.Surjective (L j))
    (a : Fin k → E M) (T : ∀ j, E (P (i j)) →ₗ[ℝ] E M) :
    ∃ p : S.Params, ∀ j,
      let g := (S (i j)).field.eval (p (i j))
      let v := L j (g (x j))
      let D := fun u => dL j u (g (x j)) + L j (mvfderiv (P (i j)).model g (x j) u)
      (j ∈ J → v = 0 ∧ ∀ u, D u = 0) ∧
      (j ∉ J → v = a j ∧ ∀ u, D u = T j u) := by
  classical
  have solve (j : Fin k) :
      ∃ (w : (S (i j)).action.V) (B : E (P (i j)) →L[ℝ] (S (i j)).action.V),
        (j ∈ J → L j w = 0 ∧ ∀ u, dL j u w + L j (B u) = 0) ∧
        (j ∉ J → L j w = a j ∧ ∀ u, dL j u w + L j (B u) = T j u) := by
    by_cases h : j ∈ J
    · exact ⟨0,0,by simp [h]⟩
    obtain ⟨w,B,e⟩ := prescribe_product_jet (L j) (onto j h) (dL j) (a j) (T j)
    exact ⟨w,B,fun h' => (h h').elim,fun _ => e⟩
  choose w B h using solve
  obtain ⟨p,hp⟩ := S.independent hk i x hinj w B
  refine ⟨p,fun j => ?_⟩
  dsimp only
  rw [(hp j).1,(hp j).2]
  exact h j
end Weighted
open scoped Classical
open MeasureTheory JointTopology.DJetTest JointTopology.DJetAtlas
namespace Incidence
variable {D B V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def Critical (H : D × B → V) (p : D) (u : B) :=
  Local H (p,u) ∧ H (p,u) = 0 ∧ Function.Surjective (fderiv ℝ H (p,u)) ∧
    ¬ Function.Surjective (fderiv ℝ (fun y => H (p,y)) u)

theorem null_of_equations {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z]
    (A : Set (D × Z))
    (h : ∀ z ∈ A, ∃ H : D × B → V, ∀ᶠ y in 𝓝 z, y ∈ A → ∃ u, Critical H y.1 u) :
    volume ((coord D ∘ Prod.fst) '' A) = 0 := by
  let := finite_second D
  let := finite_second B
  apply SmoothManifolds.Ch04.SardVanishingLayer.image_null_of_locally_image_null
  intro z hz
  obtain ⟨H,hH⟩ := h z hz
  obtain ⟨U,hu,op,mem⟩ := mem_nhds_iff.mp hH
  let C := {y : D × B | Critical H y.1 y.2}
  have loc : ∀ y ∈ C, LocalFailure C y := by
    intro y hy
    exact ⟨B,V,_,_,inferInstance,_,_,inferInstance,Prod.snd,H,continuousAt_snd,hy.1,hy.2.1,hy.2.2.1,
      Eventually.of_forall fun _ h' => ⟨h'.2.1,h'.2.2.2⟩⟩
  refine ⟨U,op,mem,measure_mono_null ?_ (exceptional_null C loc)⟩
  rintro _ ⟨y,⟨hy,hy'⟩,rfl⟩
  obtain ⟨u,hh⟩ := hu hy' hy
  exact ⟨(y.1,u),hh,rfl⟩

variable {k : ℕ} {b : Bool} (i : Fin k → Fin n) (R : Set (Fin k)) (m : Fin k → ℕ)

abbrev Frames (P : Fin n → Space) := ∀ j : R, Fin (m j) → E (P (i j))
abbrev Vars (P : Fin n → Space) (M : Space) (b : Bool) :=
  Time b × E M × (∀ j, E (P (i j))) × Frames i R m P
abbrev RHS (M : Space) := (Fin k → E M) × (∀ j : R, Fin (m j) → E M)
abbrev Branch (D : Type) (b : Bool) (X : Space) := (D × Time b) × E X
abbrev Family (D : Type) (P : Fin n → Space) (M : Space) (b : Bool) :=
  ∀ j, Branch D b (P (i j)) → E M

variable {i R m}
def matrix (g : Branch D b X → E M) (x : Branch D b X) :=
  (fderiv ℝ g x).comp (ContinuousLinearMap.inr ℝ (D × Time b) (E X))

abbrev point (z : D × Vars i R m P M b) (j : Fin k) : Branch D b (P (i j)) :=
  ((z.1,z.2.1),z.2.2.2.1 j)

def equations (g : Family i D P M b) (z : D × Vars i R m P M b) : RHS R m M :=
  (fun j => g j (point z j) - z.2.2.1,
   fun j a => matrix (X := P (i j)) (M := M) (g j) (point z j) (z.2.2.2.2 j a))

omit [FiniteDimensional ℝ D] in
theorem matrix_smooth {g : Branch D b X → E M} {x : Branch D b X}
    (h : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (matrix (X := X) (M := M) g) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

variable {g : Family i D P M b} {z : D × Vars i R m P M b}

omit [FiniteDimensional ℝ D] in
theorem smooth (h : ∀ j, Local (g j) (point z j)) :
    Local (equations g) z := by
  classical
  have near : ∀ᶠ y in 𝓝 z, ∀ j, Local (g j) (point y j) :=
    eventually_all.mpr fun j =>
      (show Continuous (fun y : D × Vars i R m P M b => point y j) by
        unfold point; fun_prop).continuousAt.eventually (h j).eventually
  obtain ⟨U,hU,op,mem⟩ := mem_nhds_iff.mp near
  refine ⟨U,op,mem,fun y hy => ContDiffAt.contDiffWithinAt ?_⟩
  have d (j : Fin k) : ContDiffAt ℝ ∞ (fun y : D × Vars i R m P M b => point y j) y := by
    unfold point; fun_prop
  unfold equations
  apply ContDiffAt.prodMk
  · exact contDiffAt_pi.mpr fun j => ((hU hy j).atPoint.comp y (d j)).sub (by fun_prop)
  · refine contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun a => ?_
    have dm := ((matrix_smooth (X := P (i j)) (M := M) (hU hy j).atPoint).comp y
      (d j))
    have db : ContDiffAt ℝ ∞ (fun z : D × Vars i R m P M b => z.2.2.2.2 j a) y := by fun_prop
    exact dm.clm_apply db

def linearized (g : Family i D P M b) (z v : D × Vars i R m P M b) : RHS R m M :=
  (fun j => fderiv ℝ (g j) (point z j) (point v j) - v.2.2.1,
   fun j a =>
    let A := matrix (X := P (i j)) (M := M) (g j)
    A (point z j) (v.2.2.2.2 j a) + fderiv ℝ A (point z j) (point v j) (z.2.2.2.2 j a))

omit [FiniteDimensional ℝ D] in
theorem deriv (h : ∀ j, Local (g j) (point z j)) (v : D × Vars i R m P M b) :
    fderiv ℝ (equations g) z v = linearized g z v := by
  classical
  have d := ((smooth h).atPoint.differentiableAt (by simp)).hasFDerivAt
  have dz := hasFDerivAt_id (𝕜 := ℝ) z
  have dp (j : Fin k) := (dz.fst.prodMk dz.snd.fst).prodMk
    ((hasFDerivAt_apply j z.2.2.2.1).comp z dz.snd.snd.snd.fst)
  apply Prod.ext
  · funext j
    have lhs := hasFDerivAt_pi'.mp d.fst j
    have rhs := ((((h j).atPoint.differentiableAt (by simp)).hasFDerivAt).comp z
      (dp j)).sub dz.snd.snd.fst
    exact DFunLike.congr_fun (lhs.unique rhs) v
  · funext j a
    have lhs := hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp d.snd j) a
    have db := (hasFDerivAt_apply a (z.2.2.2.2 j)).comp z
      ((hasFDerivAt_apply j z.2.2.2.2).comp z dz.snd.snd.snd.snd)
    have rhs := ((((matrix_smooth (X := P (i j)) (M := M) (h j).atPoint).differentiableAt
      (by simp)).hasFDerivAt).comp z (dp j)).clm_apply db
    exact DFunLike.congr_fun (lhs.unique rhs) v

omit [FiniteDimensional ℝ D] in
theorem critical_iff (h : ∀ j, Local (g j) (point z j)) (hz : equations g z = 0) :
    Critical (equations (R := R) (m := m) g) z.1 z.2 ↔
    Function.Surjective (linearized g z) ∧
      ¬ Function.Surjective (fun u => linearized g z (0,u)) := by
  have d := ((smooth h).atPoint.differentiableAt (by simp)).hasFDerivAt
  have e : fderiv ℝ (fun y => equations g (z.1,y)) z.2 =
      (fderiv ℝ (equations g) z).comp (ContinuousLinearMap.inr ℝ D (Vars i R m P M b)) :=
    (d.comp (f := fun y => (z.1,y)) z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv
  unfold Critical
  rw [e,Prod.mk.eta]
  simp only [smooth h,hz, true_and]
  change Function.Surjective (fderiv ℝ (equations g) z) ∧ ¬ Function.Surjective (fun u : Vars i R m P M b => fderiv ℝ (equations g) z (0,u)) ↔ _
  rw [show (fderiv ℝ (equations g) z : D × Vars i R m P M b → RHS R m M) =
    linearized g z from funext (deriv h)]


variable {q : ℕ} {F : MapsAt P M b} {K : Fixed P b}

/-- Data comparing a branch in fixed coordinates to its intrinsic
velocity and rank normal. The isomorphism T is shared by all branches. -/
structure Comparison (S : System F K q) (p : S.Params) (t : Time b) (j : Fin n) (x : P j)
    (G : Branch S.Params b (P j) → E M) (T : E M ≃ₗ[ℝ] E M) (y : E M) (l : ℕ) where
  pos : E (P j)
  frame : Fin l → E (P j)
  src : E (P j) ≃ₗ[ℝ] E (P j)
  rhs : (Fin l → E M) → Normal (X := P j) (Y := M) (spatial (S.vary p) t j x)
  hit : Function.Surjective rhs
  sm : Local G ((p,t),pos)
  eq : G ((p,t),pos) = y
  ker : ∀ a, matrix (X := P j) (M := M) G ((p,t),pos) (frame a) = 0
  value : S.Params →ₗ[ℝ] E M
  change : S.Params →ₗ[ℝ] (E (P j) →ₗ[ℝ] E M)
  L : (S j).action.V →L[ℝ] E M
  dL : E (P j) →L[ℝ] (S j).action.V →L[ℝ] E M
  onto : (t,x) ∉ K j → Function.Surjective L
  factor : ∀ d : S.Params, let g := (S j).field.eval (d j)
    value d = L (g x) ∧ ∀ u, change d u = dL u (g x) + L (mvfderiv (P j).model g x u)
  vel : ∀ d u v, fderiv ℝ G ((p,t),pos) ((d,u),src v) =
    T (velocity (S.vary p) t j x u v + value d)
  normal : ∀ d u v r,
    (∃ w : Fin l → E (P j), ∀ a,
      let A := matrix (X := P j) (M := M) G
      A ((p,t),pos) (w a) + fderiv ℝ A ((p,t),pos) ((d,u),src v) (frame a) = r a) ↔
    rankD (S.vary p) t j x (u,v) +
      projectNormal (X := P j) (M := M) (spatial (S.vary p) t j x) (change d) = rhs r

variable {S : System F K q} {p : S.Params} {t : Time b} {x : ∀ j, P (i j)}
  {G : Family i S.Params P M b} {T : E M ≃ₗ[ℝ] E M} {y : E M}

abbrev CompareAll (S : System F K q) (p : S.Params) (t : Time b) (i : Fin k → Fin n)
    (x : ∀ j, P (i j)) (G : Family i S.Params P M b)
    (T : E M ≃ₗ[ℝ] E M) (y : E M) (m : Fin k → ℕ) :=
  ∀ j, Comparison S p t (i j) (x j) (G j) T y (m j)

variable (cmp : CompareAll S p t i x G T y m)

def liftVars (cmp : CompareAll S p t i x G T y m) (R : Set (Fin k)) : Vars i R m P M b :=
  (t,y,fun j => (cmp j).pos, fun j => (cmp j).frame)

include cmp in
theorem param_free (hk : k ≤ q)
    (hi : Function.Injective (fun j => (⟨i j,x j⟩ : Σ a, P a)))
    (a : Fin k → E M) (B : ∀ j, E (P (i j)) →ₗ[ℝ] E M) :
    ∃ d : S.Params,
      (∀ j ∈ {j | (t,x j) ∈ K (i j)}, (cmp j).value d = 0 ∧ (cmp j).change d = 0) ∧
      (∀ j ∉ {j | (t,x j) ∈ K (i j)}, (cmp j).value d = a j ∧ (cmp j).change d = B j) := by
  obtain ⟨d,hd⟩ := S.weighted_independent hk i x hi {j | (t,x j) ∈ K (i j)}
    (fun j => (cmp j).L) (fun j => (cmp j).dL) (fun j => (cmp j).onto) a B
  refine ⟨d,fun j hj => ?_,fun j hj => ?_⟩
  · obtain ⟨e,f⟩ := (hd j).1 hj
    exact ⟨((cmp j).factor d).1.trans e,LinearMap.ext fun u =>
      (((cmp j).factor d).2 u).trans (f u)⟩
  · obtain ⟨e,f⟩ := (hd j).2 hj
    exact ⟨((cmp j).factor d).1.trans e,LinearMap.ext fun u =>
      (((cmp j).factor d).2 u).trans (f u)⟩

include cmp in
theorem total (hk : k ≤ q)
    (hi : Function.Injective (fun j => (⟨i j,x j⟩ : Σ a, P a)))
    (fixed : Onto (S.vary p) t i x R {j | (t,x j) ∈ K (i j)}) :
    Function.Surjective (linearized G (p,liftVars cmp R)) := by
  rintro ⟨a,r⟩
  let b' : ∀ j, Fin (m j) → E M := fun j => if h : j ∈ R then r ⟨j,h⟩ else 0
  obtain ⟨d,u,w,v,hv⟩ := mixed_onto fixed (fun d j => (cmp j).value d)
    (fun d j => (cmp j).change d) (param_free cmp hk hi)
    (fun j => T.symm (a j)) (fun j => (cmp j).rhs (b' j))
  have solve (j : R) := ((cmp j).normal d u (v j) (b' j)).mpr ((hv j).2 j.property)
  choose W hW using solve
  refine ⟨(d,u,T w,fun j => (cmp j).src (v j),W),Prod.ext ?_ ?_⟩
  · funext j
    change fderiv ℝ (G j) ((p,t),(cmp j).pos) ((d,u),(cmp j).src (v j)) - T w = a j
    rw [(cmp j).vel,(hv j).1,map_add,T.apply_symm_apply,add_sub_cancel_right]
  · funext j l
    exact (hW j l).trans (by simp [b',j.property])

include cmp in
theorem slice (hs : Function.Surjective (fun u => linearized G (p,liftVars cmp R) (0,u))) :
    Onto (S.vary p) t i x R univ := by
  intro a h
  choose r hr using fun j => (cmp j).hit (h j)
  obtain ⟨⟨u,w,v,W⟩,e⟩ := hs (fun j => T (a j),fun j => r j)
  let v' := fun j => (cmp j).src.symm (v j)
  refine ⟨u,T.symm w,v',fun j _ => ⟨?_,fun hj => ?_⟩⟩
  · have ev := congrFun (congrArg Prod.fst e) j
    change fderiv ℝ (G j) ((p,t),(cmp j).pos) ((0,u),v j) - w = T (a j) at ev
    rw [← (cmp j).src.apply_symm_apply (v j),(cmp j).vel,map_zero,add_zero] at ev
    apply T.injective
    rw [map_add,T.apply_symm_apply]
    exact sub_eq_iff_eq_add.mp ev
  · have hn := ((cmp j).normal 0 u (v' j) (r j)).mp (by
      refine ⟨W ⟨j,hj⟩,fun l => ?_⟩
      simp only [v',LinearEquiv.apply_symm_apply]
      exact congrFun (congrFun (congrArg Prod.snd e) ⟨j,hj⟩) l)
    rw [map_zero,hr] at hn
    have ez : projectNormal (X := P (i j)) (M := M) (spatial (S.vary p) t (i j) (x j)) 0 = 0 :=
      by ext; simp [projectNormal]
    rwa [ez,add_zero] at hn

include cmp in
theorem critical (hk : k ≤ q)
    (hi : Function.Injective (fun j => (⟨i j,x j⟩ : Σ a, P a)))
    (fixed : Onto (S.vary p) t i x R {j | (t,x j) ∈ K (i j)})
    (bad : ¬ Onto (S.vary p) t i x R univ) :
    Critical (equations G) p (liftVars cmp R) := by
  have hz : equations G (p,liftVars cmp R) = 0 :=
    Prod.ext (funext fun j => sub_eq_zero.mpr (cmp j).eq)
      (funext fun j => funext (cmp j).ker)
  exact (critical_iff (fun j => (cmp j).sm) hz).mpr
    ⟨total cmp hk hi fixed,fun h => bad (slice cmp h)⟩

def chartLinear (a x : X) : E X ≃ₗ[ℝ] E X :=
  if h : x ∈ (extChartAt X.model a).source then
    LinearEquiv.ofBijective (mfderiv X.model 𝓘(ℝ,E X) (extChartAt X.model a) x).toLinearMap
      (isInvertible_mfderiv_extChartAt h).bijective
  else LinearEquiv.refl _ _

def AtSlot (S : System F K q) (j : Fin n) (c : P j) (a : M)
    (G : Branch S.Params b (P j) → E M) (p : S.Params) (t : Time b) (x : P j) : Prop :=
  let z := ((p,t),extChartAt (P j).model c x)
  p ∈ interior {p | S.Good p} ∧ t ∈ interior (cube b) ∧
  x ∈ (extChartAt (P j).model c).source ∧ S.vary p j (t,x) ∈ (extChartAt M.model a).source ∧
  Local G z ∧ G =ᶠ[𝓝[univ ×ˢ range (P j).model] z] S.slot j c a

theorem nearby (S : System F K q) {p : S.Params} (j : Fin n) (c : P j) (a : M)
    (hp : p ∈ interior {p | S.Good p}) (ht : t ∈ interior (cube b))
    (ha : S.vary p j (t,c) ∈ (extChartAt M.model a).source) :
    ∃ G, ∀ᶠ w in 𝓝 (p,t,c), AtSlot S j c a G w.1 w.2.1 w.2.2 := by
  obtain ⟨G,hg,eg⟩ := S.slot_extension j c a hp ht ha
  let e := extChartAt (P j).model c
  let f := fun w : S.Params × Time b × P j => ((w.1,w.2.1),e w.2.2)
  let v := fun w : S.Params × Time b × P j => S.vary w.1 j w.2
  have df : ContinuousAt f (p,t,c) :=
    (continuousAt_fst.prodMk_nhds continuousAt_snd.fst).prodMk_nhds
      ((continuousAt_extChartAt (I := (P j).model) c).comp (f := fun w : S.Params × Time b × P j => w.2.2)
        continuousAt_snd.snd)
  have dv : ContinuousAt v (p,t,c) :=
    ((S.smooth_vary j).continuousOn _ ⟨interior_subset hp,interior_subset ht,trivial⟩).continuousAt
      (prod_mem_nhds (mem_interior_iff_mem_nhds.mp hp)
        (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht) univ_mem))
  obtain ⟨W,op,mem,sub⟩ := mem_nhdsWithin.mp eg
  refine ⟨G,?_⟩
  filter_upwards [df.eventually hg.eventually,df (op.mem_nhds mem),
    continuousAt_fst (isOpen_interior.mem_nhds hp),
    continuousAt_snd.fst (isOpen_interior.mem_nhds ht),
    continuousAt_snd.snd ((isOpen_extChartAt_source (I := (P j).model) c).mem_nhds (mem_extChartAt_source (I := (P j).model) c)),
    dv ((isOpen_extChartAt_source a).mem_nhds ha)] with w hw hw' hp' ht' hc' ha'
  exact ⟨hp',ht',hc',ha',hw,mem_nhdsWithin.mpr ⟨W,op,hw',sub⟩⟩

def BranchLemma (S : System F K q) : Prop :=
  ∀ (j : Fin n) (c : P j) (a : M) (G : Branch S.Params b (P j) → E M)
    (p : S.Params) (t : Time b) (x : P j), AtSlot S j c a G p t x →
    ∀ l, Module.finrank ℝ (LinearMap.range (spatial (S.vary p) t j x)) = l →
    Nonempty (Comparison S p t j x G (chartLinear (X := M) a (S.vary p j (t,x)))
      (extChartAt M.model a (S.vary p j (t,x))) ((P j).dim - l))

theorem multi_null (S : System F K q) (hK : Relative K) (h : BranchLemma S)
    {r : ℕ} (s : Fin r → PositionSpec.Stratum M) (k : Fin (q+1))
    (i : Fin k.val → Fin n) (R : Set (Fin k.val)) (l : Fin k.val → ℕ) :
    volume ((coord S.Params ∘ Prod.fst) '' S.exceptional s (.inl ⟨k,i,R,l⟩)) = 0 := by
  let m := fun j => (P (i j)).dim - l j
  let Z := Time b × (∀ j, P (i j))
  let A : Set (S.Params × Z) := S.exceptional s (.inl ⟨k,i,R,l⟩)
  change volume ((coord S.Params ∘ Prod.fst) '' A) = 0
  apply null_of_equations (B := Vars i R m P M b) (V := RHS R m M)
  intro z hz
  obtain ⟨j,hj⟩ := S.free_slot s k i R l hz
  obtain ⟨ht,_,eq,_,_,_⟩ := hz.1
  have ti : z.2.1 ∈ interior (cube b) := by
    by_contra he
    exact hj ((hK (i j)).2 _ ht _ (Or.inr ⟨subset_closure ht,he⟩))
  let a := S.vary z.1 (i j) (z.2.1,z.2.2 j)
  have ha (d : Fin k.val) : S.vary z.1 (i d) (z.2.1,z.2.2 d) ∈ (extChartAt M.model a).source :=
    (eq d j).symm ▸ mem_extChartAt_source a
  choose G hG using fun d => nearby S (i d) (z.2.2 d) a hz.2 ti (ha d)
  refine ⟨equations G,?_⟩
  have near : ∀ᶠ w in 𝓝 z, ∀ d, AtSlot S (i d) (z.2.2 d) a (G d) w.1 w.2.1 (w.2.2 d) :=
    eventually_all.mpr fun d =>
      (show Continuous (fun w : S.Params × Z => (w.1,w.2.1,w.2.2 d)) by
        unfold Z; fun_prop).continuousAt.eventually (hG d)
  filter_upwards [near] with w hw
  intro hw'
  obtain ⟨_,hi,he,hl,hf,hb⟩ := hw'.1
  let y := S.vary w.1 (i j) (w.2.1,w.2.2 j)
  have comp (d : Fin k.val) : Nonempty (Comparison S w.1 w.2.1 (i d) (w.2.2 d)
      (G d) (chartLinear (X := M) a y) (extChartAt M.model a y) (m d)) := by
    have e := h _ _ _ _ _ _ _ (hw d) _ (hl d)
    rw [he d j] at e
    exact e
  let C : CompareAll S w.1 w.2.1 i w.2.2 G (chartLinear (X := M) a y) (extChartAt M.model a y) m :=
    fun d => Classical.choice (comp d)
  exact ⟨liftVars C R,critical C (Nat.le_of_lt_succ k.isLt) hi hf hb⟩

theorem perturbation_of_branches
    (h : ∀ {n : ℕ} {P : Fin n → Space} {M : Space} {b : Bool} {q : ℕ}
      {F : MapsAt P M b} {K : Fixed P b} (S : System F K q), BranchLemma S) :
    JetSpec.perturbation := by
  intro n P inst M b F K hF hK q r s
  obtain ⟨S⟩ := system_exists hF hK q
  exact S.select_multijet hF hK s (fun k _ => multi_null S hK (h S) s k)
end Incidence

namespace Incidence
open JointTopology.DJetAtlas
variable {b : Bool} {q : ℕ} {F : MapsAt P M b} {K : Fixed P b}
    {S : System F K q} {p : S.Params} {t : Time b} {j : Fin n} {x : P j}
    {H : Branch S.Params b (P j) → E M}

abbrev base (p : S.Params) (t : Time b) (x : P j) :=
  ((p,t),extChartAt (P j).model x x)

abbrev mat (H : Branch S.Params b (P j) → E M) :=
  matrix (X := P j) (M := M) H

section Preferred
variable (h : AtSlot S j x (S.vary p j (t,x)) H p t x)

include h in
theorem preferred_deriv :
    let f := S.vary p
    let A := mat (S := S) (j := j) H
    let z := base (S := S) (j := j) p t x
    (A z).toLinearMap = spatial f t j x ∧
    (∀ u v, fderiv ℝ H z ((0,u),v) = velocity f t j x u v) ∧
    (∀ u v, projectNormal (X := P j) (M := M) (spatial f t j x)
        (fderiv ℝ A z ((0,u),v)).toLinearMap = rankD f t j x (u,v)) := by
  let X := P j
  let f := S.vary p
  let a := f j (t,x)
  let z := center t x
  let s := chartSlab b X
  let g := localMap x a (f j)
  let L := fun w : Time b × E X => ((p,w.1),w.2)
  let J : Time b × E X →L[ℝ] Branch S.Params b X :=
    ((0 : Time b × E X →L[ℝ] S.Params).prod (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  have dL (w) : HasFDerivAt L J w :=
    ((hasFDerivAt_const p w).prodMk (ContinuousLinearMap.fst ℝ (Time b) (E X)).hasFDerivAt).prodMk (ContinuousLinearMap.snd ℝ (Time b) (E X)).hasFDerivAt
  have ht : t ∈ cube b := interior_subset h.2.1
  have hz : z ∈ s := ⟨ht,mem_range_self _⟩
  have hs : UniqueDiffOn ℝ s := (cube_unique b).prod X.model.uniqueDiffOn
  have had := S.admissible (interior_subset h.1)
  have hg : ContDiffWithinAt ℝ ∞ g s z := localMap_smooth (had j).1 ht x
  obtain ⟨sm,eg⟩ := h.2.2.2.2
  have e : H ∘ L =ᶠ[𝓝[s] z] g :=
    ((dL z).continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (s := s) (t := univ ×ˢ range X.model) (fun _ hw => ⟨trivial,hw.2⟩)).eventually eg
  have near : ∀ᶠ w in 𝓝[s] z, Local H (L w) :=
    (dL z).continuousAt.continuousWithinAt.eventually sm.eventually
  have main : ∀ᶠ w in 𝓝[s] z, fderivWithin ℝ g s w = (fderiv ℝ H (L w)).comp J := by
    filter_upwards [e.fderivWithin (𝕜 := ℝ),near,self_mem_nhdsWithin] with w ew dw hw
    exact ew.symm.trans (((dw.atPoint.differentiableAt (by simp)).hasFDerivAt.comp w
      (dL w)).hasFDerivWithinAt.fderivWithin (hs w hw))
  have d := main.self_of_nhdsWithin hz
  have sp : (matrix (X := X) (M := M) H (L z)).toLinearMap = spatial f t j x := by
    rw [spatial_in_chart had ht j x,d]
    rfl
  refine ⟨sp,fun u v => ?_,fun u v => ?_⟩
  · have dt := time_in_chart had ht j x
    rw [d] at dt
    change fderiv ℝ H (L z) ((0,u),v) = _ + spatial f t j x v
    rw [← sp]
    have ee := DFunLike.congr_fun dt u
    change fderiv ℝ H (L z) ((0,u),v) =
      @id (E M) (mfderivWithin 𝓘(ℝ,Time b) M.model (fun s => f j (s,x)) (cube b) t u) +
        fderiv ℝ H (L z) ((0,0),v)
    refine Eq.trans ?_ (congrArg (fun r : E M => r + fderiv ℝ H (L z) ((0,0),v)) ee.symm)
    exact (map_add (fderiv ℝ H (L z)) ((0,u),0) ((0,0),v) |>.symm.trans
      (congrArg (fderiv ℝ H (L z)) (by simp))).symm
  · let A := matrix (X := X) (M := M) H
    have part : partialSpace g (range X.model) =ᶠ[𝓝[s] z] A ∘ L := by
      filter_upwards [main,self_mem_nhdsWithin,deriv_near hg hz] with w hw hw' dw
      rw [partialSpace_eq X.model.uniqueDiffOn hw' dw,hw]
      rfl
    have dd := ((matrix_smooth (X := X) (M := M) sm.atPoint).differentiableAt
      (by simp)).hasFDerivAt
    have eq : fderivWithin ℝ (partialSpace g (range X.model)) s z =
        (fderiv ℝ A (L z)).comp J :=
      (part.fderivWithin_eq_of_mem hz).trans
        ((dd.comp z (dL z)).hasFDerivWithinAt.fderivWithin (hs z hz))
    change _ = normalMap (X := X) (M := M) (b := b) (spatial f t j x)
      (fderivWithin ℝ (partialSpace g (range X.model)) s z) (u,v)
    rw [eq]
    rfl
end Preferred

section Transport
variable {l : ℕ} (A : E X →ₗ[ℝ] E M)
    (B : Module.Basis (Fin l) ℝ (LinearMap.ker A))
    (T : E M ≃ₗ[ℝ] E M) (U : E X ≃ₗ[ℝ] E X)

def frameTarget (r : Fin l → E M) : Normal (X := X) (Y := M) A :=
  B.constr ℝ (fun a => (LinearMap.range A).mkQ (T.symm (r a)))

theorem frameTarget_surjective :
    Function.Surjective (frameTarget (X := X) (M := M) A B T) := by
  intro h
  obtain ⟨r,hr⟩ := frame_rhs_onto (X := X) (M := M) A B h
  refine ⟨fun a => T (r a),?_⟩
  simpa only [frameTarget,LinearEquiv.symm_apply_apply] using hr

theorem transport (D C J : E X →ₗ[ℝ] E M) (e : ∀ v, C (U v) = T (A v))
    (h : ∀ v, A v = 0 → ∃ w, J (U v) + C w = T (D v)) (r : Fin l → E M) :
    (∃ w : Fin l → E X, ∀ a, C (w a) + J (U (B a)) = r a) ↔
    projectNormal (X := X) (M := M) A D = frameTarget (X := X) (M := M) A B T r := by
  unfold frameTarget
  rw [← frame_equations (X := X) (M := M) A B D (fun a => T.symm (r a))]
  choose w hw using fun a => h (B a) (B a).property
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun a => U.symm (v a - w a),fun a => T.injective ?_⟩
    rw [map_add,← hw,← e,U.apply_symm_apply,map_sub,T.apply_symm_apply,← hv]
    abel
  · rintro ⟨v,hv⟩
    refine ⟨fun a => w a + U (v a),fun a => ?_⟩
    have hh := congrArg T (hv a)
    rw [map_add,← hw,T.apply_symm_apply] at hh
    rw [map_add,e,← hh]
    abel
end Transport
end Incidence

/-- Multiplication by a nonzero cutoff preserves vertical surjectivity in
the preferred chart at the moving point. -/
theorem Motion.scaled_onto {A : Motion M} {v : A.V} {c : ℝ} {y : M}
    (h : A.Regular (c • v,y)) (hc : c ≠ 0) :
    let e := extChartAt M.model (A.move (c • v,y))
    Function.Surjective (fderiv ℝ (fun w => e (A.move (c • w,y))) v) := by
  let e := extChartAt M.model (A.move (c • v,y))
  let g := fun w : A.V => A.move (w,y)
  let L : A.V →L[ℝ] A.V := c • ContinuousLinearMap.id ℝ A.V
  have hl : Function.Surjective L := fun w => ⟨c⁻¹ • w,smul_inv_smul₀ hc w⟩
  have he : g (L v) ∈ e.source := mem_extChartAt_source _
  have dg : ContMDiffAt 𝓘(ℝ,A.V) M.model ∞ g (L v) :=
    h.1.comp (L v) (contMDiffAt_id.prodMk contMDiffAt_const)
  have eq := mfderiv_comp (L v) (g := e) ((Motion.chart_smooth he).mdifferentiableAt
    (by simp)) (dg.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  have d : DifferentiableAt ℝ (e ∘ g) (L v) :=
    (contMDiffAt_iff_contDiffAt.mp ((Motion.chart_smooth he).comp (L v) dg)).differentiableAt
      (by simp)
  change Function.Surjective (fderiv ℝ ((e ∘ g) ∘ L) v)
  rw [fderiv_comp _ d L.differentiableAt,L.hasFDerivAt.fderiv]
  intro u
  obtain ⟨w,hw⟩ := (isInvertible_mfderiv_extChartAt he).surjective u
  obtain ⟨w',hw'⟩ := Motion.vertical h w
  obtain ⟨w'',hw''⟩ := hl w'
  refine ⟨w'',?_⟩
  rw [ContinuousLinearMap.comp_apply,hw'']
  exact (DFunLike.congr_fun eq w').trans
    ((congrArg (mfderiv M.model 𝓘(ℝ,E M) e (g (L v))) hw').trans hw)

namespace Incidence
open JointTopology.DJetAtlas
variable {b : Bool} {q : ℕ} {F : MapsAt P M b} {K : Fixed P b}
    {S : System F K q} {p : S.Params} {t : Time b} {j : Fin n} {x : P j}
    {H G : Branch S.Params b (P j) → E M} {a : M} {c : P j}

def fieldMap (S : System F K q) (j : Fin n) :
    S.Params →ₗ[ℝ] (P j → (S j).action.V) :=
  (S j).field.eval.comp (LinearMap.proj j)

theorem fieldMap_smooth (S : System F K q) (j : Fin n) :
    ContMDiff (𝓘(ℝ,S.Params).prod (P j).model) 𝓘(ℝ,(S j).action.V) ∞
      (fun w : S.Params × P j => fieldMap S j w.1 w.2) := by
  have dp : ContMDiff 𝓘(ℝ,S.Params) 𝓘(ℝ,(S j).D) ∞ (fun d : S.Params => d j) :=
    contMDiff_iff_contDiff.mpr (show S.Params →L[ℝ] (S j).D from ContinuousLinearMap.proj j).contDiff
  exact (S j).field.smooth.comp ((dp.comp contMDiff_fst).prodMk contMDiff_snd)

def response (S : System F K q) (j : Fin n) (p : S.Params) (t : Time b) (x : P j)
    (z : (S j).action.V × P j) : E M :=
  let w := (S j).weight (t,z.2)
  extChartAt M.model (S.vary p j (t,x)) ((S j).action.move
    ((w * (w * w)) • z.1,F j (t,z.2)))

theorem response_smooth (hp : S.Good p) (ht : t ∈ cube b) (x : P j) :
    ContMDiffAt (𝓘(ℝ,(S j).action.V).prod (P j).model) 𝓘(ℝ,E M) ∞ (response S j p t x)
      (fieldMap S j p x,x) := by
  let T := S j
  let I := 𝓘(ℝ,T.action.V).prod (P j).model
  let z := (fieldMap S j p x,x)
  let l : T.action.V × P j → Time b × P j := fun w => (t,w.2)
  have dl : ContMDiff I (slabModel b (P j)) ∞ l := contMDiff_const.prodMk contMDiff_snd
  have df : ContMDiff I M.model ∞ (F j ∘ l) :=
    T.smooth.comp_contMDiff dl (fun _ => ⟨ht,trivial⟩)
  have dw := (T.diff.comp dl) z
  have ds := (dw.mul (dw.mul dw)).smul
    (show ContMDiffAt I 𝓘(ℝ,T.action.V) ∞ Prod.fst z from contMDiffAt_fst)
  have dm := (hp j (t,x) ⟨ht,trivial⟩).1.comp z (ds.prodMk (df z))
  have de := (Motion.chart_smooth (M := M) (mem_extChartAt_source (S.vary p j (t,x)))).comp z dm
  exact de

theorem parameter_derivatives (h : AtSlot S j x (S.vary p j (t,x)) H p t x) :
    let z := base (S := S) (j := j) p t x
    let A := mat (S := S) (j := j) H
    ∃ (L : (S j).action.V →L[ℝ] E M) (dL : E (P j) →L[ℝ] (S j).action.V →L[ℝ] E M),
      ((t,x) ∉ K j → Function.Surjective L) ∧
      ∀ d : S.Params, let g := (S j).field.eval (d j)
        fderiv ℝ H z ((d,0),0) = L (g x) ∧
        ∀ u, fderiv ℝ A z ((d,0),0) u =
          dL u (g x) + L (mvfderiv (P j).model g x u) := by
  have hp : S.Good p := interior_subset h.1
  have ht := interior_subset h.2.1
  let e := extChartAt (P j).model x
  let R := response S j p t x
  let D : Set (S.Params × E (P j)) := univ ×ˢ range (P j).model
  let i := fun w : S.Params × E (P j) => ((w.1,t),w.2)
  have di : Tendsto i (𝓝[D] (p,e x)) (𝓝[univ ×ˢ range (P j).model] ((p,t),e x)) :=
    (show Continuous i by unfold i; fun_prop).continuousWithinAt.tendsto_nhdsWithin
      (fun _ hu => ⟨trivial,hu.2⟩)
  obtain ⟨dL,hd⟩ := MultiJetParameterJet.factor (X := P j) (M := M) (b := b) p t x
    (fieldMap S j) R H (fieldMap_smooth S j) (response_smooth hp ht x) h.2.2.2.2.1
    (di.eventually h.2.2.2.2.2)
  refine ⟨fderiv ℝ (fun w => R (w,x)) (fieldMap S j p x),dL,fun hk => ?_,hd⟩
  let T := S j
  let r := T.weight (t,x)
  have hr : r ≠ 0 := fun e => hk ((T.vanishes _).mp e)
  exact Motion.scaled_onto (A := T.action) (v := fieldMap S j p x) (c := r * (r * r))
    (y := F j (t,x)) (hp j (t,x) ⟨ht,trivial⟩) (mul_ne_zero hr (mul_ne_zero hr hr))

theorem chartLinear_apply {c x : X} (hc : x ∈ (extChartAt X.model c).source) (v : E X) :
    chartLinear (X := X) c x v = MultiJetChartChange.chartD (X := X) c x v := by
  erw [chartLinear,dite_eq_left hc]
  rfl

/-- At an incidence, changing charts carries the kernel of the spatial
matrix to the new kernel. On these vectors the derivative of the source
transition is absorbed by a variation w of the frame. -/
theorem chart_derivatives (h : AtSlot S j x (S.vary p j (t,x)) H p t x)
    (g : AtSlot S j c a G p t x) :
    let z := base (S := S) (j := j) p t x
    let z' := ((p,t),extChartAt (P j).model c x)
    let AH := mat (S := S) (j := j) H
    let AG := mat (S := S) (j := j) G
    let U := chartLinear (X := P j) c x
    let T := chartLinear (X := M) a (S.vary p j (t,x))
    ∀ (r : S.Params × Time b) (v : E (P j)),
      fderiv ℝ G z' (r,U v) = T (fderiv ℝ H z (r,v)) ∧
      ∀ k, AH z k = 0 → ∃ w, fderiv ℝ AG z' (r,U v) (U k) + AG z' w =
        T (fderiv ℝ AH z (r,v) k) := by
  let f := fun w : S.Params × Time b × P j => S.vary w.1 j w.2
  have hf : ContinuousAt f (p,t,x) :=
    ((S.smooth_vary j).continuousOn _ ⟨interior_subset h.1,interior_subset h.2.1,trivial⟩).continuousAt
      (prod_mem_nhds (mem_interior_iff_mem_nhds.mp h.1)
        (prod_mem_nhds (mem_interior_iff_mem_nhds.mp h.2.1) univ_mem))
  obtain ⟨_,_,hc,ha,sg,eg⟩ := g
  obtain ⟨sh,eh⟩ := h.2.2.2.2
  have tr := MultiJetChartChange.transfer (X := P j) (M := M) (b := b)
    (f := f) (H := H) (G := G) (c := c) (a := a) (x := x) (t := t) (p := p)
    hf hc ha sh sg eh eg
  dsimp only
  intro r v
  simp only [chartLinear_apply hc,chartLinear_apply ha]
  exact tr r v

theorem projected_sum (A D D' : E X →ₗ[ℝ] E M) :
    projectNormal (X := X) (M := M) A (D + D') =
      projectNormal (X := X) (M := M) A D + projectNormal (X := X) (M := M) A D' := by
  ext v
  simp [projectNormal]

def paramValue (H : Branch S.Params b (P j) → E M) (z : Branch S.Params b (P j)) :
    S.Params →ₗ[ℝ] E M where
  toFun d := fderiv ℝ H z ((d,0),0)
  map_add' := by
    intro d d'
    simpa using map_add (fderiv ℝ H z) ((d,0),0) ((d',0),0)
  map_smul' := by
    intro r d
    simpa using map_smul (fderiv ℝ H z) r ((d,0),0)

def paramChange (H : Branch S.Params b (P j) → E M) (z : Branch S.Params b (P j)) :
    S.Params →ₗ[ℝ] (E (P j) →ₗ[ℝ] E M) where
  toFun d := (fderiv ℝ (mat (S := S) (j := j) H) z ((d,0),0)).toLinearMap
  map_add' := by
    intro d d'
    have h := map_add (fderiv ℝ (mat (S := S) (j := j) H) z) ((d,0),0) ((d',0),0)
    simp only [Prod.mk_add_mk,add_zero] at h
    rw [h]
    rfl
  map_smul' := by
    intro r d
    have h := map_smul (fderiv ℝ (mat (S := S) (j := j) H) z) r ((d,0),0)
    simp only [Prod.smul_mk,smul_zero] at h
    rw [h]
    rfl

theorem split_derivatives (h : AtSlot S j x (S.vary p j (t,x)) H p t x)
    (d : S.Params) (u : Time b) (v : E (P j)) :
    let z := base (S := S) (j := j) p t x
    let A := mat (S := S) (j := j) H
    let f := S.vary p
    fderiv ℝ H z ((d,u),v) =
      velocity f t j x u v + paramValue (S := S) (j := j) H z d ∧
    projectNormal (X := P j) (M := M) (spatial f t j x)
      (fderiv ℝ A z ((d,u),v)).toLinearMap =
      rankD f t j x (u,v) + projectNormal (X := P j) (M := M) (spatial f t j x)
        (paramChange (S := S) (j := j) H z d) := by
  obtain ⟨_,dv,dn⟩ := preferred_deriv h
  have e : ((d,u),v) = ((0,u),v) + ((d,0),0) := by simp
  dsimp only
  rw [e,map_add,dv,map_add]
  refine ⟨rfl,?_⟩
  let z := base (S := S) (j := j) p t x
  let A := mat (S := S) (j := j) H
  exact (projected_sum (X := P j) (M := M) (spatial (S.vary p) t j x)
    (fderiv ℝ A z ((0,u),v)).toLinearMap (fderiv ℝ A z ((d,0),0)).toLinearMap).trans
      (congrArg (· + projectNormal (X := P j) (M := M) (spatial (S.vary p) t j x)
        (fderiv ℝ A z ((d,0),0)).toLinearMap) (dn u v))

/-- The preferred coordinates identify the intrinsic velocity and normal
map. A kernel basis in those coordinates can be carried into the fixed
chart used by the local Sard equation. -/
theorem comparison_of_preferred (g : AtSlot S j c a G p t x)
    (h : AtSlot S j x (S.vary p j (t,x)) H p t x)
    {m : ℕ} (B : Module.Basis (Fin m) ℝ (LinearMap.ker (spatial (S.vary p) t j x))) :
    Nonempty (Comparison S p t j x G (chartLinear (X := M) a (S.vary p j (t,x)))
      (extChartAt M.model a (S.vary p j (t,x))) m) := by
  let f := S.vary p
  let y := f j (t,x)
  let e := extChartAt (P j).model c
  let z := base (S := S) (j := j) p t x
  let z' := ((p,t),e x)
  let U := chartLinear (X := P j) c x
  let T := chartLinear (X := M) a y
  let A := spatial f t j x
  let AH := mat (S := S) (j := j) H
  let AG := mat (S := S) (j := j) G
  let C := (AG z').toLinearMap
  obtain ⟨L,dL,onto,factor⟩ := parameter_derivatives h
  have tr := chart_derivatives h g
  have sp : (AH z).toLinearMap = A := (preferred_deriv h).1
  have ac (v) : C (U v) = T (A v) := by
    rw [← sp]
    exact (tr 0 v).1
  have val : G z' = extChartAt M.model a y := by
    have he := g.2.2.2.2.2.eq_of_nhdsWithin (show z' ∈ univ ×ˢ range (P j).model from
      ⟨trivial,mem_range_self _⟩)
    change G z' = extChartAt M.model a (f j (t,e.symm (e x))) at he
    rwa [e.left_inv g.2.2.1] at he
  refine ⟨{
    pos := e x
    frame := fun i => U (B i)
    src := U
    rhs := frameTarget (X := P j) (M := M) A B T
    hit := frameTarget_surjective (X := P j) (M := M) A B T
    sm := g.2.2.2.2.1
    eq := val
    ker := ?_
    value := paramValue (S := S) (j := j) H z
    change := paramChange (S := S) (j := j) H z
    L := L
    dL := dL
    onto := onto
    factor := factor
    vel := ?_
    normal := ?_
  }⟩
  · intro i
    change C (U (B i)) = 0
    rw [ac,show A (B i) = 0 from (B i).property,map_zero]
  · intro d u v
    exact (tr (d,u) v).1.trans (congrArg T (split_derivatives h d u v).1)
  · intro d u v r
    let D := (fderiv ℝ AH z ((d,u),v)).toLinearMap
    let J := (fderiv ℝ AG z' ((d,u),U v)).toLinearMap
    have hn (k) (hk : A k = 0) : ∃ w, J (U k) + C w = T (D k) := by
      rw [← sp] at hk
      exact (tr (d,u) v).2 k hk
    exact (transport (X := P j) (M := M) A B T U D C J ac hn r).trans
      (iff_of_eq (congrArg (· = frameTarget (X := P j) (M := M) A B T r)
        (split_derivatives h d u v).2))

theorem branches (S : System F K q) : BranchLemma S := by
  intro j c a G p t x g l hl
  let y := S.vary p j (t,x)
  obtain ⟨H,sm,eq⟩ := S.slot_extension j x y g.1 g.2.1 (mem_extChartAt_source _)
  have h : AtSlot S j x y H p t x :=
    ⟨g.1,g.2.1,mem_extChartAt_source _,mem_extChartAt_source _,sm,eq⟩
  let A := spatial (S.vary p) t j x
  have hd : Module.finrank ℝ (LinearMap.ker A) = (P j).dim - l := by
    have e := A.finrank_range_add_finrank_ker
    change Module.finrank ℝ (LinearMap.range A) = l at hl
    rw [hl,show Module.finrank ℝ (E (P j)) = (P j).dim by simp [E]] at e
    omega
  exact comparison_of_preferred g h (Module.finBasisOfFinrankEq ℝ _ hd)

end Incidence

theorem perturbation : JetSpec.perturbation :=
  Incidence.perturbation_of_branches (fun S => Incidence.branches S)
end IndexGeometry.TOP08.MultiJet
