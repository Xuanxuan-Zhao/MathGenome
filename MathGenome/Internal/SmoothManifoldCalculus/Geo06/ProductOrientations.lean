import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProductOrientations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentBundleStructure
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.RingTheory.TensorProduct.Finite
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldOrientations
/-! Product orientations and local diffeomorphism signs for GEO-06 C05.01.

The pointwise exterior-power arguments adapt the corresponding proofs in
MathGenome's M09.02. The geometric arguments use the GEO-06 chart and
differential interfaces.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct Topology

namespace Geo06.ProductOrientations

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData SmoothManifolds.TangentBundleData
  SmoothManifolds.ProductData SmoothManifolds.BoundaryData SmoothManifolds.OrientationData
  SmoothManifolds.OrientationProductData
open Module Set Filter
open Specs.Geo06.ProductOrientations
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open Specs.Geo06.TangentDifferential (differentialValue)

local notation "tangent_dimension" => Geo06.TangentDerivations.tangent_dimension
local notation "differential_exists" => Geo06.TangentDifferential.differential_exists
local notation "differential_comp" => Geo06.TangentDifferential.differential_comp
local notation "differential_jacobian" => Geo06.TangentDifferential.differential_jacobian
local notation "manifoldContDiff_comp" => Geo06.ManifoldMaps.manifoldContDiff_comp

open private manifoldContDiffAt_congr from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
open private productMapProperty productMapProperty_changeFactors from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
open private projectionDifferential_surjective from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces
open private scalar_comp_at from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

universe u v w

@[simp] theorem determinantMap_trans {V : Type u} {W : Type v} {X : Type w}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup X] [Module ℝ X] (n : ℕ) (E : V ≃ₗ[ℝ] W) (F : W ≃ₗ[ℝ] X) :
    determinantMap n (E.trans F) = (determinantMap n E).trans (determinantMap n F) := by
  apply LinearEquiv.toLinearMap_injective
  exact exteriorPower.map_comp E.toLinearMap F.toLinearMap

@[simp] theorem rayMap_trans {V : Type u} {W : Type v} {X : Type w}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup X] [Module ℝ X] (E : V ≃ₗ[ℝ] W) (F : W ≃ₗ[ℝ] X)
    (r : Module.Ray ℝ V) :
    Module.Ray.map (E.trans F) r = Module.Ray.map F (Module.Ray.map E r) := by
  induction r using Module.Ray.ind with | h v hv => simp

/-- The exterior product of an ordered basis is nonzero, including the empty
basis. This follows by evaluating its determinant, whose value is one. -/
theorem basisWedge_ne_zero {V : Type u} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (b : Basis (Fin n) ℝ V) : exteriorPower.ιMulti ℝ n b ≠ 0 := by
  intro h
  have hx := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h
  simpa only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero,
    Basis.det_self, one_ne_zero] using hx

/-- The algebraic convention really concatenates the first basis before the
second, without a hidden permutation from boundary coordinate rearrangements. -/
theorem orderedWedge_basis {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {m n : ℕ}
    (v : Fin m → V) (w : Fin n → W) :
    orderedWedge m n V W (exteriorPower.ιMulti ℝ m v) (exteriorPower.ιMulti ℝ n w) =
      exteriorPower.ιMulti ℝ (m+n)
        (Fin.append (fun i => (v i, 0)) (fun j => (0, w j))) := by
  simp only [orderedWedge, LinearMap.compl₁₂_apply, exteriorPower.map_apply_ιMulti]
  apply Subtype.ext
  exact ExteriorAlgebra.ιMulti_mul_ιMulti _ _

theorem orderedWedge_nonzero {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {m n : ℕ}
    (b : Basis (Fin m) ℝ V) (c : Basis (Fin n) ℝ W) :
    orderedWedge m n V W (exteriorPower.ιMulti ℝ m b)
      (exteriorPower.ιMulti ℝ n c) ≠ 0 := by
  rw [orderedWedge_basis]
  convert basisWedge_ne_zero ((b.prod c).reindex (finSumFinEquiv)) using 1
  congr 1
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [Basis.reindex_apply, Basis.prod_apply]
  · intro j
    simp [Basis.reindex_apply, Basis.prod_apply]

/-- Direct sum determinant lines are genuinely isomorphic. -/
theorem determinantSumMap_bijective (m n : ℕ) (V W : Type u)
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hm : finrank ℝ V = m) (hn : finrank ℝ W = n) :
    Function.Bijective (determinantSumMap m n V W) := by
  let b := Module.finBasisOfFinrankEq ℝ V hm
  let c := Module.finBasisOfFinrankEq ℝ W hn
  have hne : determinantSumMap m n V W ≠ 0 := by
    intro h
    have hv := congrArg (fun L => L ((exteriorPower.ιMulti ℝ m b) ⊗ₜ[ℝ]
      (exteriorPower.ιMulti ℝ n c))) h
    exact orderedWedge_nonzero b c (by simpa [determinantSumMap] using hv)
  have hdim : finrank ℝ (⋀[ℝ]^(m+n) (V × W)) = 1 := by
    simp [exteriorPower.finrank_eq, Module.finrank_prod, hm, hn]
  have hs : Function.Surjective (determinantSumMap m n V W) := by
    apply surjective_of_nonzero_of_finrank_eq_one (K := ℝ) (A := ℝ)
      (V := (⋀[ℝ]^m V) ⊗[ℝ] (⋀[ℝ]^n W))
      (W := ⋀[ℝ]^(m+n) (V × W)) hdim
    exact hne
  refine ⟨?_, hs⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (V := (⋀[ℝ]^m V) ⊗[ℝ] (⋀[ℝ]^n W))
    (V₂ := ⋀[ℝ]^(m+n) (V × W)) (by
    simp [Module.finrank_tensorProduct, exteriorPower.finrank_eq, hm, hn, hdim])).mpr hs

/-- Positive changes of generators multiply the ordered wedge by a positive
scalar. This is the pointwise independence argument, in every dimension. -/
theorem orderedWedge_pos_rescale {V W : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (m n : ℕ) (v : ⋀[ℝ]^m V) (w : ⋀[ℝ]^n W) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    0 < a * b ∧ orderedWedge m n V W (a • v) (b • w) =
      (a*b) • orderedWedge m n V W v w := by
  exact ⟨mul_pos ha hb, by simp [smul_smul, mul_comm a b]⟩

/-- No nonzero determinant generator is lost by concatenation. -/
theorem orderedWedge_ne_zero {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {m n : ℕ} (hm : finrank ℝ V = m) (hn : finrank ℝ W = n)
    {v : ⋀[ℝ]^m V} {w : ⋀[ℝ]^n W} (hv : v ≠ 0) (hw : w ≠ 0) :
    orderedWedge m n V W v w ≠ 0 := by
  let b := Module.finBasisOfFinrankEq ℝ V hm
  let c := Module.finBasisOfFinrankEq ℝ W hn
  have hdV : finrank ℝ (⋀[ℝ]^m V) = 1 := by simp [exteriorPower.finrank_eq, hm]
  have hdW : finrank ℝ (⋀[ℝ]^n W) = 1 := by simp [exteriorPower.finrank_eq, hn]
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hdV (basisWedge_ne_zero b) v
  obtain ⟨d, hd⟩ := exists_smul_eq_of_finrank_eq_one hdW (basisWedge_ne_zero c) w
  have ha0 : a ≠ 0 := by intro h; apply hv; rw [← ha, h, zero_smul]
  have hd0 : d ≠ 0 := by intro h; apply hw; rw [← hd, h, zero_smul]
  rw [← ha, ← hd]
  have heq : orderedWedge m n V W (a • exteriorPower.ιMulti ℝ m b)
      (d • exteriorPower.ιMulti ℝ n c) =
      (a*d) • orderedWedge m n V W (exteriorPower.ιMulti ℝ m b)
        (exteriorPower.ιMulti ℝ n c) := by simp [smul_smul, mul_comm a d]
  rw [heq]
  exact smul_ne_zero (mul_ne_zero ha0 hd0) (orderedWedge_nonzero b c)

/-- The product of two determinant rays, before checking variation in the base. -/
def orderedProductRay {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {m n : ℕ} (hm : finrank ℝ V = m) (hn : finrank ℝ W = n)
    (r : Module.Ray ℝ (⋀[ℝ]^m V)) (s : Module.Ray ℝ (⋀[ℝ]^n W)) :
    Module.Ray ℝ (⋀[ℝ]^(m+n) (V × W)) :=
  rayOfNeZero ℝ (orderedWedge m n V W r.someVector s.someVector)
    (orderedWedge_ne_zero hm hn r.someVector_ne_zero s.someVector_ne_zero)

/-- The resulting ray is independent of both chosen positive generators. -/
theorem orderedProductRay_positive {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {m n : ℕ} (hm : finrank ℝ V = m) (hn : finrank ℝ W = n)
    (r : Module.Ray ℝ (⋀[ℝ]^m V)) (s : Module.Ray ℝ (⋀[ℝ]^n W))
    {v : ⋀[ℝ]^m V} {w : ⋀[ℝ]^n W} (hv : IsPositive r v) (hw : IsPositive s w) :
    IsPositive (orderedProductRay hm hn r s) (orderedWedge m n V W v w) := by
  obtain ⟨hv0, hv⟩ := hv
  obtain ⟨hw0, hw⟩ := hw
  have hrv : SameRay ℝ r.someVector v :=
    (ray_eq_iff r.someVector_ne_zero hv0).mp (r.someVector_ray.trans hv.symm)
  have hsw : SameRay ℝ s.someVector w :=
    (ray_eq_iff s.someVector_ne_zero hw0).mp (s.someVector_ray.trans hw.symm)
  obtain ⟨a, ha, hav⟩ := hrv.exists_pos_left r.someVector_ne_zero hv0
  obtain ⟨b, hb, hbw⟩ := hsw.exists_pos_left s.someVector_ne_zero hw0
  refine ⟨orderedWedge_ne_zero hm hn hv0 hw0, ?_⟩
  unfold orderedProductRay
  apply (ray_eq_iff _ _).mpr
  rw [← hav, ← hbw, (orderedWedge_pos_rescale m n _ _ a b ha hb).2]
  exact (SameRay.refl (R := ℝ) _).pos_smul_left (mul_pos ha hb)

/-- Two rays in a real line are equal or opposite. -/
theorem rays_eq_or_neg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (hd : finrank ℝ V = 1) (r s : Module.Ray ℝ V) : r = s ∨ r = -s := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd s.someVector_ne_zero r.someVector
  have hc0 : c ≠ 0 := by
    intro h
    have : r.someVector = 0 := by simpa [h] using hc.symm
    exact r.someVector_ne_zero this
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · right
    have hv : (-c) • (-s.someVector) = r.someVector := by simpa using hc
    rw [← r.someVector_ray, ← s.someVector_ray, neg_rayOfNeZero]
    rw [ray_eq_iff]
    rw [← hv]
    exact (SameRay.refl (R := ℝ) _).pos_smul_left (neg_pos.mpr hneg)
  · left
    rw [← r.someVector_ray, ← s.someVector_ray, ray_eq_iff, ← hc]
    exact (SameRay.refl (R := ℝ) _).pos_smul_left hpos

/-- Pointwise meaning of the sign, prior to its local-constancy theorem. -/
theorem orientationSign_rays
    (lineRank : Specs.Geo06.ManifoldOrientations.determinant_finrankType.{u}) {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold n b N} {f : M → N}
    (o : Orientation S) (q : Orientation T)
    (E : ∀ p, TangentSpace S p ≃ₗ[ℝ] TangentSpace T (f p)) (p : M) :
    Module.Ray.map (determinantMap n (E p)) (o.val p) =
      if orientationSign o q E p then q.val (f p) else -q.val (f p) := by
  by_cases h : Module.Ray.map (determinantMap n (E p)) (o.val p) = q.val (f p)
  · simpa [orientationSign, h] using h
  · simpa [orientationSign, h] using
      (rays_eq_or_neg (lineRank T (f p)) _ _).resolve_left h

/-- Local diffeomorphisms are globally smooth in the specified structures. -/
private theorem localDiffeomorphism_smooth {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold n b N} {f : M → N}
    (hf : IsLocalDiffeomorphism S T f) : IsSmoothMap S T f := by
  intro p
  obtain ⟨e, hp, he, hs, _⟩ := hf p
  apply manifoldContDiffAt_congr (hs p hp)
  filter_upwards [e.open_source.mem_nhds hp] with x hx
  exact he hx

/-- The chain rule determines the composite differential, independent of every
choice of local inverse used to obtain the linear equivalences. -/
theorem differential_equiv_comp {n : ℕ} {a b c : ModelKind} {M N Q : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
    {S : SmoothManifold n a M} {T : SmoothManifold n b N}
    {R : SmoothManifold n c Q} {f : M → N} {g : N → Q}
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap T R g)
    (E : ∀ p, TangentSpace S p ≃ₗ[ℝ] TangentSpace T (f p))
    (F : ∀ p, TangentSpace T p ≃ₗ[ℝ] TangentSpace R (g p))
    (H : ∀ p, TangentSpace S p ≃ₗ[ℝ] TangentSpace R ((g ∘ f) p))
    (hE : ∀ p, IsDifferential S T f p (E p).toLinearMap)
    (hF : ∀ p, IsDifferential T R g p (F p).toLinearMap)
    (hH : ∀ p, IsDifferential S R (g ∘ f) p (H p).toLinearMap) (p : M) :
    H p = (E p).trans (F (f p)) := by
  apply LinearEquiv.toLinearMap_injective
  exact (differential_exists S R (g ∘ f)
    (manifoldContDiff_comp _ _ _ _ T.smoothStructure.property.1.1 f g hf hg) p).unique
      (hH p) (differential_comp S T R f g hf hg p _ _ (hE p) (hF (f p)))


/-- A smooth local inverse gives enough scalar germs to detect every source
derivation, hence forces dF to be injective. No global inverse is used. -/
theorem local_differential_injective {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold n b N} {f : M → N}
    (hf : IsLocalDiffeomorphism S T f) (p : M)
    (L : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p))
    (hL : IsDifferential S T f p L) : Function.Injective L := by
  obtain ⟨e, hp, he, _, hinv⟩ := hf p
  have hfp : f p ∈ e.target := by rw [← he hp]; exact e.map_source hp
  have hleft : e.symm (f p) = p := by rw [← he hp]; exact e.left_inv hp
  intro v w hvw
  apply Subtype.ext
  apply LinearMap.ext
  intro k
  obtain ⟨r, hr, hrk⟩ := (Geo06.TangentDerivations.mem_smoothGermAlgebra_iff S p k.val).mp k.property
  have hr' : SmoothManifolds.PartitionData.ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val r
      (e.symm (f p)) := hleft.symm ▸ hr
  let j : SmoothGerm T (f p) := ⟨Germ.ofFun (r ∘ e.symm),
    Algebra.subset_adjoin ⟨r ∘ e.symm, scalar_comp_at (hinv (f p) hfp) hr', rfl⟩⟩
  have hcomp : Germ.ofFun ((r ∘ e.symm) ∘ f) = k.val := by
    rw [hrk]
    apply Quotient.sound
    filter_upwards [e.open_source.mem_nhds hp] with x hx
    change r (e.symm (f x)) = r x
    rw [← he hx, e.left_inv hx]
  exact (hL v j k (r ∘ e.symm) rfl hcomp).symm.trans
    ((congrArg (fun z : TangentSpace T (f p) => z.val j) hvw).trans
      (hL w j k (r ∘ e.symm) rfl hcomp))

/-- The intrinsic differential of a local diffeomorphism is a uniquely
specified family of linear equivalences. -/
theorem local_differential_conditional : local_differentialType.{u} := by
  intro n a b M N _ _ S T f hf
  have hs := localDiffeomorphism_smooth hf
  have hex (p : M) : ∃ E : TangentSpace S p ≃ₗ[ℝ] TangentSpace T (f p),
      IsDifferential S T f p E.toLinearMap := by
    obtain ⟨L, hL, _⟩ := differential_exists S T f hs p
    obtain ⟨hfiniteS, hdimS⟩ := tangent_dimension S p
    obtain ⟨hfiniteT, hdimT⟩ := tangent_dimension T (f p)
    letI := hfiniteS
    letI := hfiniteT
    have hi := local_differential_injective hf p L hL
    have hb : Function.Bijective L := ⟨hi,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (V := TangentSpace S p) (V₂ := TangentSpace T (f p))
        (hdimS.trans hdimT.symm) (f := L)).mp hi⟩
    exact ⟨LinearEquiv.ofBijective L hb, hL⟩
  choose E hE using hex
  refine ⟨E, hE, ?_⟩
  intro F hF
  funext p
  apply LinearEquiv.toLinearMap_injective
  exact (differential_exists S T f hs p).unique (hF p) (hE p)

/-- Multiplicativity is a consequence of the chain rule on actual exterior
powers and the two possible rays in a real line. -/
theorem sign_comp_conditional
    (lineRank : Specs.Geo06.ManifoldOrientations.determinant_finrankType.{u}) : sign_compType.{u} := by
  intro n a b c M N Q _ _ _ S T R f g hf hg o q r E F H hE hF hH p
  have htrans := differential_equiv_comp (localDiffeomorphism_smooth hf)
    (localDiffeomorphism_smooth hg) E F H hE hF hH p
  have h1 := orientationSign_rays lineRank o q E p
  have h2 := orientationSign_rays lineRank q r F (f p)
  have hmap : Module.Ray.map (determinantMap n (H p)) (o.val p) =
      Module.Ray.map (determinantMap (V := TangentSpace T (f p))
        (W := TangentSpace R (g (f p))) n (F (f p)))
        (if orientationSign o q E p then q.val (f p) else -q.val (f p)) := by
    rw [htrans, determinantMap_trans (V := TangentSpace S p)
      (W := TangentSpace T (f p)) (X := TangentSpace R (g (f p))) n (E p) (F (f p))]
    rw [rayMap_trans (V := DeterminantLine S p) (W := DeterminantLine T (f p))
      (X := DeterminantLine R (g (f p))), h1]
  cases hs : orientationSign o q E p
  all_goals cases ht : orientationSign q r F (f p)
  all_goals simp only [hs, ht, Bool.false_eq_true, ite_false, ite_true,
    Module.Ray.map_neg, h2, neg_neg] at hmap
  · have hp : Module.Ray.map (determinantMap n (H p)) (o.val p) = r.val (g (f p)) :=
      hmap.trans (neg_neg (r.val (g (f p))))
    have hsign : orientationSign o r H p = true := if_pos hp
    rw [hsign]
    norm_num [signValue]
  · have hne : Module.Ray.map (determinantMap n (H p)) (o.val p) ≠ r.val (g (f p)) := by
      rw [hmap]
      exact (Module.Ray.ne_neg_self (r.val (g (f p)))).symm
    have hsign : orientationSign o r H p = false := if_neg hne
    rw [hsign]
    norm_num [signValue]
  · have hne : Module.Ray.map (determinantMap n (H p)) (o.val p) ≠ r.val (g (f p)) := by
      rw [hmap]
      exact (Module.Ray.ne_neg_self (r.val (g (f p)))).symm
    have hsign : orientationSign o r H p = false := if_neg hne
    rw [hsign]
    norm_num [signValue]
  · have hsign : orientationSign o r H p = true := if_pos hmap
    rw [hsign]
    norm_num [signValue]

/-- Exterior multiplication respects the two ordered factor maps. -/
theorem orderedWedge_natural {V W : Type u} {V' W' : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
    (m n : ℕ) (A : V ≃ₗ[ℝ] V') (B : W ≃ₗ[ℝ] W')
    (v : ⋀[ℝ]^m V) (w : ⋀[ℝ]^n W) :
    determinantMap (m+n) (A.prodCongr B) (orderedWedge m n V W v w) =
      orderedWedge m n V' W' (determinantMap m A v) (determinantMap n B w) := by
  have h : (orderedWedge m n V W).compr₂
      (determinantMap (m+n) (A.prodCongr B)).toLinearMap =
      (orderedWedge m n V' W').compl₁₂ (determinantMap m A).toLinearMap
        (determinantMap n B).toLinearMap := by
    apply exteriorPower.linearMap_ext (M := V) (N := (⋀[ℝ]^n W) →ₗ[ℝ] (⋀[ℝ]^(m+n) (V' × W')))
    apply AlternatingMap.ext
    intro v
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.compr₂_apply,
      LinearMap.compl₁₂_apply, orderedWedge_basis]
    change exteriorPower.map (m+n) (A.prodCongr B).toLinearMap
        (exteriorPower.ιMulti ℝ (m+n) _) =
        orderedWedge m n V' W' (exteriorPower.map m A.toLinearMap (exteriorPower.ιMulti ℝ m v))
          (exteriorPower.map n B.toLinearMap (exteriorPower.ιMulti ℝ n w))
    simp only [exteriorPower.map_apply_ιMulti]
    rw [orderedWedge_basis]
    congr 1
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [Function.comp_def]
    · intro j
      simp [Function.comp_def]
  exact congrArg (fun L => L v w) h

/-- The top exterior power of an endomorphism is multiplication by its
ordinary determinant, including the zeroth power. -/
theorem topExterior_map_eq_smul {n : ℕ} (A : Euclidean n →ₗ[ℝ] Euclidean n)
    (v : ⋀[ℝ]^n (Euclidean n)) :
    exteriorPower.map n A v = A.det • v := by
  let b := Pi.basisFun ℝ (Fin n)
  let t := exteriorPower.ιMulti ℝ n b
  let d : (⋀[ℝ]^n (Euclidean n)) →ₗ[ℝ] ℝ :=
    exteriorPower.alternatingMapLinearEquiv b.det
  have hdim : finrank ℝ (⋀[ℝ]^n (Euclidean n)) = 1 := by
    simp [exteriorPower.finrank_eq, Module.finrank_pi]
  have hdt : d t = 1 := by
    simpa only [d, t, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] using b.det_self
  have hi : Function.Injective d := by
    intro x y hxy
    obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim (basisWedge_ne_zero b) x
    obtain ⟨s, hs⟩ := exists_smul_eq_of_finrank_eq_one hdim (basisWedge_ne_zero b) y
    have hrs : r = s := by
      have := hxy
      rw [← hr, ← hs, map_smul, map_smul, hdt] at this
      simpa using this
    rw [← hr, ← hs, hrs]
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim (basisWedge_ne_zero b) v
  rw [← hr]
  simp only [map_smul]
  rw [← smul_comm r A.det]
  congr 1
  apply hi
  simp only [t, exteriorPower.map_apply_ιMulti, d,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_smul]
  simpa only [Basis.det_self, mul_one, smul_eq_mul] using b.det_comp A b

/-- The action on either determinant ray depends only on the sign of the
ordinary determinant. -/
theorem topExterior_ray_map {n : ℕ} (A : Euclidean n ≃ₗ[ℝ] Euclidean n)
    (r : Module.Ray ℝ (⋀[ℝ]^n (Euclidean n))) :
    Module.Ray.map (determinantMap n A) r =
      if 0 < A.toLinearMap.det then r else -r := by
  induction r using Module.Ray.ind with | h v hv =>
    rw [Module.Ray.map_apply]
    change rayOfNeZero ℝ (exteriorPower.map n A.toLinearMap v) _ = _
    by_cases h : 0 < A.toLinearMap.det
    · rw [if_pos h]
      apply (ray_eq_iff _ _).mpr
      rw [topExterior_map_eq_smul]
      exact SameRay.sameRay_pos_smul_left v h
    · rw [if_neg h, neg_rayOfNeZero]
      apply (ray_eq_iff _ _).mpr
      rw [topExterior_map_eq_smul]
      have hd : A.toLinearMap.det < 0 :=
        lt_of_le_of_ne (le_of_not_gt h) (by simpa only [LinearEquiv.coe_det] using A.det.ne_zero)
      have heq : A.toLinearMap.det • v = (-A.toLinearMap.det) • (-v) := by simp
      rw [heq]
      exact SameRay.sameRay_pos_smul_left (-v) (neg_pos.mpr hd)

/-- Coordinate transport commutes with the actual exterior differential. -/
theorem determinantRay_conjugate {V W : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {n : ℕ} (U : V ≃ₗ[ℝ] Euclidean n) (Z : W ≃ₗ[ℝ] Euclidean n)
    (E : V ≃ₗ[ℝ] W) (r : Module.Ray ℝ (⋀[ℝ]^n V)) :
    Module.Ray.map (determinantMap n Z) (Module.Ray.map (determinantMap n E) r) =
      Module.Ray.map (determinantMap n (U.symm.trans (E.trans Z)))
        (Module.Ray.map (determinantMap n U) r) := by
  rw [← rayMap_trans, ← determinantMap_trans, ← rayMap_trans, ← determinantMap_trans]
  have he : U.trans (U.symm.trans (E.trans Z)) = E.trans Z := by
    ext v
    simp
  rw [he]

/-- A continuous family of invertible coordinate matrices transports locally
constant rays to locally constant rays. No topology on chosen representatives
of a ray is used. -/
theorem coordinateRayTransport_locallyConstant {X : Type u} [TopologicalSpace X]
    {n : ℕ} (A : X → Euclidean n ≃ₗ[ℝ] Euclidean n)
    (hA : Continuous (fun x => (A x).toLinearMap.det))
    (r : X → Module.Ray ℝ (⋀[ℝ]^n (Euclidean n))) (hr : IsLocallyConstant r) :
    IsLocallyConstant (fun x => Module.Ray.map (determinantMap n (A x)) (r x)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hd : ∀ᶠ y in 𝓝 x, (0 < (A y).toLinearMap.det ↔ 0 < (A x).toLinearMap.det) := by
    by_cases hx : 0 < (A x).toLinearMap.det
    · filter_upwards [hA.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx)] with y hy
      exact iff_of_true hy hx
    · have hx' : (A x).toLinearMap.det < 0 := lt_of_le_of_ne (le_of_not_gt hx)
        (by simpa only [LinearEquiv.coe_det] using (A x).det.ne_zero)
      filter_upwards [hA.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hx')] with y hy
      exact iff_of_false (not_lt_of_ge hy.le) hx
  filter_upwards [hr.eventually_eq x, hd] with y hyr hyd
  simp only [topExterior_ray_map, hyr, hyd]

theorem determinantRay_eq_iff {V W : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {n : ℕ} (U : V ≃ₗ[ℝ] Euclidean n) (Z : W ≃ₗ[ℝ] Euclidean n)
    (E : V ≃ₗ[ℝ] W) (r : Module.Ray ℝ (⋀[ℝ]^n V))
    (s : Module.Ray ℝ (⋀[ℝ]^n W)) :
    Module.Ray.map (determinantMap n E) r = s ↔
      Module.Ray.map (determinantMap n (U.symm.trans (E.trans Z)))
          (Module.Ray.map (determinantMap n U) r) =
        Module.Ray.map (determinantMap n Z) s := by
  rw [← determinantRay_conjugate U Z E r]
  exact (Module.Ray.map (determinantMap n Z)).injective.eq_iff.symm

lemma positive_map {V : Type u} {W : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r : Module.Ray ℝ V} {v : V} (h : IsPositive r v) (E : V ≃ₗ[ℝ] W) :
    IsPositive (Module.Ray.map E r) (E v) := by
  obtain ⟨hv, hr⟩ := h
  refine ⟨E.map_ne_zero_iff.mpr hv, ?_⟩
  rw [← hr, Module.Ray.map_apply]

lemma positive_ray_eq {V : Type u} [AddCommGroup V] [Module ℝ V]
    {r s : Module.Ray ℝ V} {v : V} (hr : IsPositive r v) (hs : IsPositive s v) : r = s :=
  hr.2.symm.trans hs.2

lemma orderedProductRay_natural {V W : Type u} {V' W' : Type v}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ V'] [FiniteDimensional ℝ W']
    {m n : ℕ} (hm : finrank ℝ V = m) (hn : finrank ℝ W = n)
    (hm' : finrank ℝ V' = m) (hn' : finrank ℝ W' = n)
    (E : V ≃ₗ[ℝ] V') (F : W ≃ₗ[ℝ] W')
    (r : Module.Ray ℝ (⋀[ℝ]^m V)) (s : Module.Ray ℝ (⋀[ℝ]^n W)) :
    Module.Ray.map (determinantMap (m+n) (E.prodCongr F)) (orderedProductRay hm hn r s) =
      orderedProductRay hm' hn' (Module.Ray.map (determinantMap m E) r)
        (Module.Ray.map (determinantMap n F) s) := by
  have hp := positive_map (orderedProductRay_positive hm hn r s
    ⟨r.someVector_ne_zero, r.someVector_ray⟩ ⟨s.someVector_ne_zero, s.someVector_ray⟩)
    (determinantMap (m+n) (E.prodCongr F))
  rw [orderedWedge_natural] at hp
  exact positive_ray_eq hp (orderedProductRay_positive hm' hn' _ _
    (positive_map (show IsPositive r r.someVector from ⟨r.someVector_ne_zero, r.someVector_ray⟩)
      (determinantMap m E))
    (positive_map (show IsPositive s s.someVector from ⟨s.someVector_ne_zero, s.someVector_ray⟩)
      (determinantMap n F)))

lemma productDifferential_unique {m n : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold m a M} {T : SmoothManifold n b N}
    {P : SmoothManifold (m+n) k (M × N)}
    (hf : IsSmoothMap P S Prod.fst) (hg : IsSmoothMap P T Prod.snd)
    (p : M × N) (E F : TangentSpace P p ≃ₗ[ℝ] (TangentSpace S p.1 × TangentSpace T p.2))
    (hE : IsProductDifferential S T P p E) (hF : IsProductDifferential S T P p F) : E = F := by
  apply LinearEquiv.ext
  intro v
  exact Prod.ext
    (congrArg (fun L => L v) ((differential_exists P S Prod.fst hf p).unique hE.1 hF.1))
    (congrArg (fun L => L v) ((differential_exists P T Prod.snd hg p).unique hE.2 hF.2))

def productRayField {m n : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold m a M} {T : SmoothManifold n b N}
    {P : SmoothManifold (m+n) k (M × N)}
    (E : ∀ p, TangentSpace P p ≃ₗ[ℝ] (TangentSpace S p.1 × TangentSpace T p.2))
    (o : Orientation S) (q : Orientation T) : RayField P := fun p =>
  letI := (tangent_dimension S p.1).1
  letI := (tangent_dimension T p.2).1
  Module.Ray.map (determinantMap (m+n) (E p).symm)
    (orderedProductRay (tangent_dimension S p.1).2 (tangent_dimension T p.2).2
      (o.val p.1) (q.val p.2))

lemma productRayField_positive {m n : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold m a M} {T : SmoothManifold n b N}
    {P : SmoothManifold (m+n) k (M × N)}
    (E : ∀ p, TangentSpace P p ≃ₗ[ℝ] (TangentSpace S p.1 × TangentSpace T p.2))
    (o : Orientation S) (q : Orientation T) (p : M × N)
    (v : DeterminantLine S p.1) (w : DeterminantLine T p.2)
    (hv : IsPositive (o.val p.1) v) (hw : IsPositive (q.val p.2) w) :
    IsPositive (productRayField (S := S) (T := T) (P := P) E o q p) (productVector (S := S) (T := T) (P := P) (p := p) (E p) v w) := by
  letI := (tangent_dimension S p.1).1
  letI := (tangent_dimension T p.2).1
  exact positive_map (V := ⋀[ℝ]^(m+n) (SmoothManifolds.TangentData.TangentSpace S p.1 × SmoothManifolds.TangentData.TangentSpace T p.2))
    (W := DeterminantLine P p)
    (orderedProductRay_positive (V := SmoothManifolds.TangentData.TangentSpace S p.1)
    (W := SmoothManifolds.TangentData.TangentSpace T p.2) (tangent_dimension S p.1).2
    (tangent_dimension T p.2).2 (o.val p.1) (q.val p.2) hv hw)
    (determinantMap (m+n) (E p).symm)

lemma productOrientation_unique {m n : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold m a M} {T : SmoothManifold n b N}
    {P : SmoothManifold (m+n) k (M × N)}
    (E : ∀ p, TangentSpace P p ≃ₗ[ℝ] (TangentSpace S p.1 × TangentSpace T p.2))
    (hE : ∀ p, IsProductDifferential S T P p (E p))
    (o : Orientation S) (q : Orientation T) (r : Orientation P)
    (hr : IsProductOrientation o q r) : r.val = productRayField (S := S) (T := T) (P := P) E o q := by
  funext p
  exact positive_ray_eq (hr p (E p) (hE p) (o.val p.1).someVector (q.val p.2).someVector
    ⟨(o.val p.1).someVector_ne_zero, (o.val p.1).someVector_ray⟩
    ⟨(q.val p.2).someVector_ne_zero, (q.val p.2).someVector_ray⟩)
      (productRayField_positive (S := S) (T := T) (P := P) E o q p _ _
        ⟨(o.val p.1).someVector_ne_zero, (o.val p.1).someVector_ray⟩
        ⟨(q.val p.2).someVector_ne_zero, (q.val p.2).someVector_ray⟩)
lemma productOrientation_of_continuous {m n : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold m a M} {T : SmoothManifold n b N}
    {P : SmoothManifold (m+n) k (M × N)}
    (hf : IsSmoothMap P S Prod.fst) (hg : IsSmoothMap P T Prod.snd)
    (E : ∀ p, TangentSpace P p ≃ₗ[ℝ] (TangentSpace S p.1 × TangentSpace T p.2))
    (hE : ∀ p, IsProductDifferential S T P p (E p))
    (o : Orientation S) (q : Orientation T)
    (hcont : IsContinuousRayField (productRayField (S := S) (T := T) (P := P) E o q)) :
    ∃! r : Orientation P, IsProductOrientation o q r := by
  refine ⟨⟨productRayField (S := S) (T := T) (P := P) E o q, hcont⟩, ?_, ?_⟩
  · intro p F hF v w hv hw
    have hFE := productDifferential_unique hf hg p F (E p) hF (hE p)
    subst F
    exact productRayField_positive (S := S) (T := T) (P := P) E o q p v w hv hw
  · intro r hr
    apply Subtype.ext
    exact productOrientation_unique E hE o q r hr

theorem determinant_directSum_conditional : determinant_directSumType.{u} := by
  intro m n V W _ _ _ _ _ _ hm hn
  exact determinantSumMap_bijective m n V W hm hn


/-- A single smooth ambient representative supplies the coordinate derivative
on an open neighborhood, including when its center is a boundary point. -/
private theorem continuousCoordinateDerivative {m n : ℕ} {a b : ModelKind}
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (f : M → N) (hf : IsSmoothMap S T f)
    (L : ∀ p, TangentSpace S p →ₗ[ℝ] TangentSpace T (f p))
    (hL : ∀ p, IsDifferential S T f p (L p))
    (K : FiberCoordinates S) (J : FiberCoordinates T)
    (c : ModelChart m a M) (d : ModelChart n b N)
    (hc : c ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (p : M) (hp : p ∈ c.source) (hfp : f p ∈ d.source) :
    ∃ O : Set M, IsOpen O ∧ p ∈ O ∧
      ∃ (hs : O ⊆ c.source) (ht : O ⊆ f ⁻¹' d.source)
        (A : O → Euclidean m →L[ℝ] Euclidean n),
        Continuous A ∧ ∀ x v,
          J.equiv d hd (f x.val) (ht x.property) (L x.val v) =
            A x (K.equiv c hc x.val (hs x.property) v) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).1)
  obtain ⟨U, hU, hpU, F, hF, hFeq⟩ := (hf p).2 c hc d hd hp hfp
  obtain ⟨V, hVeq, hV, hpV⟩ := mem_nhds_iff.mp hFeq
  let O := (c.source ∩ (fun x => (c x).val) ⁻¹' U) ∩ f ⁻¹' d.source ∩ V
  have hcu : IsOpen (c.source ∩ (fun x => (c x).val) ⁻¹' U) :=
    (continuous_subtype_val.comp_continuousOn c.continuousOn).isOpen_inter_preimage c.open_source hU
  refine ⟨O, (hcu.inter (d.open_source.preimage hfc)).inter hV,
    ⟨⟨⟨hp, hpU⟩, hfp⟩, hpV⟩, fun _ hx => hx.1.1.1, fun _ hx => hx.1.2,
    fun x => fderiv ℝ F (c x.val).val, ?_, ?_⟩
  · have hcc : Continuous (fun x : O => (c x.val).val) :=
      continuous_subtype_val.comp
        (c.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property.1.1.1))
    have hder : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) U :=
      hF.fderiv_of_isOpen hU (by simp)
    exact hder.continuousOn.comp_continuous hcc
      (fun x => x.property.1.1.2)
  · intro x v
    exact differential_jacobian S T f hf x.val (L x.val) (hL x.val) c d hc hd
      x.property.1.1.1 x.property.1.2 _ _
      (K.isCoordinates c hc _ _) (J.isCoordinates d hd _ _)
      U F hU x.property.1.1.2 hF
      (Filter.mem_of_superset (hV.mem_nhds x.property.2) hVeq) v

private theorem eventually_eq_of_openSubtype {X : Type u} {Y : Type v} [TopologicalSpace X]
    {O : Set X} (hO : IsOpen O) {p : X} (hp : p ∈ O) {f : X → Y}
    (h : IsLocallyConstant (fun x : O => f x.val)) :
    ∀ᶠ x in 𝓝 p, f x = f p := by
  have hEq := h.eventually_eq ⟨p, hp⟩
  have hWithin : ∀ᶠ x in 𝓝[O] p, f x = f p := by
    rwa [← map_nhds_subtype_val ⟨p, hp⟩]
  rwa [hO.nhdsWithin_eq hp] at hWithin

private theorem localSign_locallyConstant {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N) (f : M → N)
    (hf : IsSmoothMap S T f) (o : Orientation S) (q : Orientation T)
    (E : ∀ p, TangentSpace S p ≃ₗ[ℝ] TangentSpace T (f p))
    (hE : ∀ p, IsDifferential S T f p (E p).toLinearMap) :
    IsLocallyConstant (orientationSign o q E) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun p => (hf p).1)
  obtain ⟨K⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists S
  obtain ⟨J⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists T
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨d, hd, hfp⟩ := T.smoothStructure.property.1.1 (f p)
  obtain ⟨O, hO, hpO, hs, ht, A, hA, hJac⟩ :=
    continuousCoordinateDerivative S T f hf (fun x => (E x).toLinearMap) hE K J c d hc hd p hp hfp
  let C (x : O) := K.equiv c hc x.val (hs x.property)
  let D (x : O) := J.equiv d hd (f x.val) (ht x.property)
  let B (x : O) := (C x).symm.trans ((E x.val).trans (D x))
  have hB (x : O) : (B x).toLinearMap = (A x).toLinearMap := by
    apply LinearMap.ext
    intro v
    have hx : D x (E x.val ((C x).symm v)) = A x (C x ((C x).symm v)) :=
      hJac x ((C x).symm v)
    change D x (E x.val ((C x).symm v)) = A x v
    rw [LinearEquiv.apply_symm_apply] at hx
    exact hx
  have hdet : Continuous (fun x => (B x).toLinearMap.det) := by
    simp_rw [hB]
    exact ContinuousLinearMap.continuous_det.comp hA
  let ro (x : O) := Module.Ray.map (determinantMap n (C x)) (o.val x.val)
  let rq (x : O) := Module.Ray.map (determinantMap n (D x)) (q.val (f x.val))
  have hro : IsLocallyConstant ro :=
    (o.property K c hc).comp_continuous
      (f := fun x : O => (⟨x.val, hs x.property⟩ : c.source))
      (continuous_subtype_val.subtype_mk _)
  have hrq : IsLocallyConstant rq :=
    (q.property J d hd).comp_continuous
      (f := fun x : O => (⟨f x.val, ht x.property⟩ : d.source))
      ((hfc.comp continuous_subtype_val).subtype_mk _)
  have hsign := (coordinateRayTransport_locallyConstant B hdet ro hro).comp₂ hrq
    (fun r s => if r = s then true else false)
  have heq (x : O) : orientationSign o q E x.val =
      (if Module.Ray.map (determinantMap n (B x)) (ro x) = rq x then true else false) := by
    have hiff := determinantRay_eq_iff (C x) (D x) (E x.val) (o.val x.val) (q.val (f x.val))
    simp only [orientationSign, hiff]
    rfl
  apply eventually_eq_of_openSubtype hO hpO
  simpa only [heq] using hsign

theorem local_sign_conditional
    (lineRank : Specs.Geo06.ManifoldOrientations.determinant_finrankType.{u}) :
    local_signType.{u} := by
  intro n a b M N _ _ S T f hf o q E hE
  exact ⟨localSign_locallyConstant S T f (localDiffeomorphism_smooth hf) o q E hE,
    fun p => orientationSign_rays lineRank o q E p⟩


private theorem continuousInverseDeterminant {X : Type u} [TopologicalSpace X]
    {d : ℕ} (A : X → Euclidean d ≃ₗ[ℝ] Euclidean d)
    (hA : Continuous (fun x => (A x).toLinearMap.det)) :
    Continuous (fun x => (A x).symm.toLinearMap.det) := by
  have h (x : X) : (A x).symm.toLinearMap.det = ((A x).toLinearMap.det)⁻¹ := by
    rw [← LinearEquiv.coe_inv_det, Units.val_inv_eq_inv_val, LinearEquiv.coe_det]
  simp_rw [h]
  exact hA.inv₀ (fun x => by simpa only [LinearEquiv.coe_det] using (A x).det.ne_zero)

private theorem transportProductRayCoordinates {V W X : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {m n : ℕ} (hm : finrank ℝ V = m) (hn : finrank ℝ W = n)
    (E : X ≃ₗ[ℝ] V × W) (C : X ≃ₗ[ℝ] Euclidean (m + n))
    (D : V ≃ₗ[ℝ] Euclidean m) (F : W ≃ₗ[ℝ] Euclidean n)
    (H : (Euclidean m × Euclidean n) ≃ₗ[ℝ] Euclidean (m + n))
    (r : Module.Ray ℝ (⋀[ℝ]^m V)) (s : Module.Ray ℝ (⋀[ℝ]^n W)) :
    Module.Ray.map (determinantMap (m + n) C)
        (Module.Ray.map (determinantMap (m + n) E.symm) (orderedProductRay hm hn r s)) =
      Module.Ray.map (determinantMap (m + n) (C.symm.trans ((E.trans (D.prodCongr F)).trans H)).symm)
        (Module.Ray.map (determinantMap (m + n) H)
          (orderedProductRay (by simp) (by simp)
            (Module.Ray.map (determinantMap m D) r)
            (Module.Ray.map (determinantMap n F) s))) := by
  let Z := C.symm.trans ((E.trans (D.prodCongr F)).trans H)
  have hfactor : E.symm.trans C = (D.prodCongr F).trans (H.trans Z.symm) := by
    apply LinearEquiv.ext
    intro v
    apply Z.injective
    simp [Z]
  have hnatural := orderedProductRay_natural hm hn
    (by simp) (by simp) D F r s
  rw [← rayMap_trans, ← determinantMap_trans, hfactor]
  simp only [determinantMap_trans, rayMap_trans, hnatural, Z]

set_option maxHeartbeats 2000000 in
/-- In a product, the two coordinate Jacobians of the projections give a
continuous matrix from product-chart coordinates to the concatenated factor
coordinates. Inverting that matrix transports the locally constant ray of
the ordered wedge back to the product chart. -/
private theorem productRayField_continuous {m n : ℕ} {a b k : ModelKind}
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (P : SmoothManifold (m + n) k (M × N))
    (hf : IsSmoothMap P S Prod.fst) (hg : IsSmoothMap P T Prod.snd)
    (E : ∀ p, TangentSpace P p ≃ₗ[ℝ] (TangentSpace S p.1 × TangentSpace T p.2))
    (hE : ∀ p, IsProductDifferential S T P p (E p))
    (o : Orientation S) (q : Orientation T) :
    IsContinuousRayField (productRayField (S := S) (T := T) (P := P) E o q) := by
  obtain ⟨K⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists S
  obtain ⟨J⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists T
  intro L c hc
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  obtain ⟨d, hd, hp₁⟩ := S.smoothStructure.property.1.1 p.val.1
  obtain ⟨e, he, hp₂⟩ := T.smoothStructure.property.1.1 p.val.2
  obtain ⟨U, hU, hpU, hUc, hUd, A, hA, hJac₁⟩ :=
    continuousCoordinateDerivative P S Prod.fst hf
      (fun x => (LinearMap.fst ℝ _ _).comp (E x).toLinearMap)
      (fun x => (hE x).1) L K c d hc hd p.val p.property hp₁
  obtain ⟨V, hV, hpV, _, hVe, B, hB, hJac₂⟩ :=
    continuousCoordinateDerivative P T Prod.snd hg
      (fun x => (LinearMap.snd ℝ _ _).comp (E x).toLinearMap)
      (fun x => (hE x).2) L J c e hc he p.val p.property hp₂
  let W : Set c.source := Subtype.val ⁻¹' (U ∩ V)
  have hW : IsOpen W := (hU.inter hV).preimage continuous_subtype_val
  have hpW : p ∈ W := ⟨hpU, hpV⟩
  let π (x : W) : M × N := x.val.val
  let i (x : W) : U := ⟨π x, x.property.1⟩
  let j (x : W) : V := ⟨π x, x.property.2⟩
  have hπ : Continuous π := continuous_subtype_val.comp continuous_subtype_val
  have hi : Continuous i := hπ.subtype_mk _
  have hj : Continuous j := hπ.subtype_mk _
  let C (x : W) := L.equiv c hc (π x) x.val.property
  let D (x : W) := K.equiv d hd (π x).1 (hUd (i x).property)
  let F (x : W) := J.equiv e he (π x).2 (hVe (j x).property)
  let H := SmoothManifolds.appendCoordinates m n
  let Z (x : W) : Euclidean (m + n) ≃ₗ[ℝ] Euclidean (m + n) :=
    (C x).symm.trans (((E (π x)).trans ((D x).prodCongr (F x))).trans H.toLinearEquiv)
  have hZ (x : W) : (Z x).toLinearMap =
      (H.toContinuousLinearMap.comp ((A (i x)).prod (B (j x)))).toLinearMap := by
    apply LinearMap.ext
    intro v
    change H (D x (E (π x) ((C x).symm v)).1, F x (E (π x) ((C x).symm v)).2) =
      H (A (i x) v, B (j x) v)
    have h₁ := hJac₁ (i x) ((C x).symm v)
    have h₂ := hJac₂ (j x) ((C x).symm v)
    have h₁' : D x (E (π x) ((C x).symm v)).1 = A (i x) v := by
      have hx : D x (E (π x) ((C x).symm v)).1 = A (i x) (C x ((C x).symm v)) := h₁
      rwa [LinearEquiv.apply_symm_apply] at hx
    have h₂' : F x (E (π x) ((C x).symm v)).2 = B (j x) v := by
      have hx : F x (E (π x) ((C x).symm v)).2 = B (j x) (C x ((C x).symm v)) := h₂
      rwa [LinearEquiv.apply_symm_apply] at hx
    rw [h₁', h₂']
  have hdet : Continuous (fun x => (Z x).toLinearMap.det) := by
    simp_rw [hZ]
    apply ContinuousLinearMap.continuous_det.comp
    exact continuous_const.clm_comp
      ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((hA.comp hi).prodMk (hB.comp hj)))
  have hdetInv := continuousInverseDeterminant Z hdet
  let rD (x : W) := Module.Ray.map (determinantMap m (D x)) (o.val (π x).1)
  let rF (x : W) := Module.Ray.map (determinantMap n (F x)) (q.val (π x).2)
  have hrD : IsLocallyConstant rD :=
    (o.property K d hd).comp_continuous
      (f := fun x : W => (⟨(π x).1, hUd (i x).property⟩ : d.source))
      ((continuous_fst.comp hπ).subtype_mk _)
  have hrF : IsLocallyConstant rF :=
    (q.property J e he).comp_continuous
      (f := fun x : W => (⟨(π x).2, hVe (j x).property⟩ : e.source))
      ((continuous_snd.comp hπ).subtype_mk _)
  let rSum (x : W) : Module.Ray ℝ (⋀[ℝ]^(m + n) (Euclidean (m + n))) :=
    Module.Ray.map (determinantMap (m + n) H.toLinearEquiv)
      (orderedProductRay (by simp) (by simp) (rD x) (rF x))
  have hrSum : IsLocallyConstant rSum := hrD.comp₂ hrF (fun r s =>
    Module.Ray.map (determinantMap (m + n) H.toLinearEquiv)
      (orderedProductRay (by simp) (by simp) r s))
  have hLoc := coordinateRayTransport_locallyConstant (fun x => (Z x).symm) hdetInv rSum hrSum
  have hEq (x : W) :
      Module.Ray.map (determinantCoordinates L c hc x.val)
        (productRayField (S := S) (T := T) (P := P) E o q (π x)) =
      Module.Ray.map (determinantMap (m + n) (Z x).symm) (rSum x) := by
    let : FiniteDimensional ℝ (TangentSpace S (π x).1) := (tangent_dimension S (π x).1).1
    let : FiniteDimensional ℝ (TangentSpace T (π x).2) := (tangent_dimension T (π x).2).1
    have htransport := transportProductRayCoordinates (m := m) (n := n)
      (V := TangentSpace S (π x).1) (W := TangentSpace T (π x).2)
      (X := TangentSpace P (π x)) (tangent_dimension S (π x).1).2
      (tangent_dimension T (π x).2).2 (E (π x)) (C x) (D x) (F x)
      H.toLinearEquiv (o.val (π x).1) (q.val (π x).2)
    exact htransport
  apply eventually_eq_of_openSubtype hW hpW
  simpa only [← hEq] using hLoc

private theorem productSplitting {m n : ℕ} {a b k : ModelKind}
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (P : SmoothManifold (m + n) k (M × N))
    (h : ProductMapProperty.{u,u,u} S T P) (p : M × N) :
    ∃ E, IsProductDifferential S T P p E := by
  let fstₗ := differentialValue P S Prod.fst h.1 p
  let sndₗ := differentialValue P T Prod.snd h.2.1 p
  let L := fstₗ.prod sndₗ
  have hsurj : Function.Surjective L :=
    projectionDifferential_surjective Geo06.TangentDifferential.differential_comp_eq
      Geo06.TangentDifferential.differential_id_eq
      Geo06.TangentDifferential.differential_germ_formula S T P h p
  obtain ⟨hfiniteS, hdimS⟩ := tangent_dimension S p.1
  obtain ⟨hfiniteT, hdimT⟩ := tangent_dimension T p.2
  obtain ⟨hfiniteP, hdimP⟩ := tangent_dimension P p
  let : FiniteDimensional ℝ (TangentSpace S p.1) := hfiniteS
  let : FiniteDimensional ℝ (TangentSpace T p.2) := hfiniteT
  let : FiniteDimensional ℝ (TangentSpace P p) := hfiniteP
  let : Module.Free ℝ (TangentSpace S p.1) := Module.Free.of_divisionRing ℝ (TangentSpace S p.1)
  let : Module.Free ℝ (TangentSpace T p.2) := Module.Free.of_divisionRing ℝ (TangentSpace T p.2)
  have hdim : finrank ℝ (TangentSpace P p) =
      finrank ℝ (TangentSpace S p.1 × TangentSpace T p.2) := by
    rw [hdimP, Module.finrank_prod, hdimS, hdimT]
  let bS := Module.finBasisOfFinrankEq ℝ (TangentSpace S p.1) hdimS
  let bT := Module.finBasisOfFinrankEq ℝ (TangentSpace T p.2) hdimT
  let : FiniteDimensional ℝ (TangentSpace S p.1 × TangentSpace T p.2) :=
    Module.Finite.of_basis (bS.prod bT)
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := TangentSpace P p) (V₂ := TangentSpace S p.1 × TangentSpace T p.2)
      hdim (f := L)).mpr hsurj
  let E := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  refine ⟨E, ?_⟩
  change IsDifferential P S Prod.fst p fstₗ ∧ IsDifferential P T Prod.snd p sndₗ
  exact ⟨Geo06.TangentDifferential.differential_spec P S Prod.fst h.1 p,
    Geo06.TangentDifferential.differential_spec P T Prod.snd h.2.1 p⟩

private theorem productOrientation_of_productMaps {m n : ℕ} {a b k : ModelKind}
    {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (P : SmoothManifold (m + n) k (M × N)) (h : ProductMapProperty.{u,u,u} S T P)
    (o : Orientation S) (q : Orientation T) :
    ∃! r : Orientation P, IsProductOrientation o q r := by
  choose E hE using productSplitting S T P h
  exact productOrientation_of_continuous h.1 h.2.1 E hE o q
    (productRayField_continuous S T P h.1 h.2.1 E hE o q)

theorem product_orientation_conditional : product_orientationType.{u} := by
  intro m n a b k M N _ _ S T C P hP o q
  exact productOrientation_of_productMaps S T P (productMapProperty S T C P hP) o q

theorem ordinary_product_orientation_conditional : ordinary_product_orientationType.{u} := by
  intro m n a b k M N _ _ S T P hP o q
  exact productOrientation_of_productMaps S T P hP.1 o q

theorem ordinary_product_conditional : ordinary_productType.{u} := by
  intro m n a b M N _ _ S T o q h
  have existsProduct : ∃ k, ∃ P : SmoothManifold (m + n) k (M × N),
      ProductMapProperty.{u,u,u} S T P := by
    rcases h with hS | hT
    · obtain ⟨E, hSE, hES, C, P, _, hPmax⟩ :=
        SmoothManifolds.exists_product_leftBoundaryless S T hS
      have hTT : IsSmoothMap T T id :=
        Geo06.ManifoldMaps.manifoldContDiff_id _ _ T.smoothStructure.property.1
      exact ⟨_, P, productMapProperty_changeFactors hSE hES hTT hTT
        (productMapProperty E T C P hPmax)⟩
    · obtain ⟨F, hTF, hFT, C, P, _, _, _, _, hP⟩ :=
        Geo06.OpenSubmanifoldsAndProducts.exists_product_rightBoundaryless.{u,u,u} S T hT
      exact ⟨_, P, hP⟩
  obtain ⟨k, P, hP⟩ := existsProduct
  refine ⟨k, P, hP.1, hP.2.1, ?_, productSplitting S T P hP,
    productOrientation_of_productMaps S T P hP o q⟩
  intro l c Q _ R f g hf hg
  exact (hP.2.2 R (fun x => (f x, g x))).mpr ⟨hf, hg⟩

end Geo06.ProductOrientations

universe v8_closure_56dffe612c458a66_u0
theorem _root_.«Geo06».«ProductOrientations».«determinant_directSum» : _root_.«Specs».«Geo06».«ProductOrientations».«determinant_directSumType».{v8_closure_56dffe612c458a66_u0} :=
  @_root_.«Geo06».«ProductOrientations».«determinant_directSum_conditional».{v8_closure_56dffe612c458a66_u0}
theorem _root_.«Geo06».«ProductOrientations».«local_differential» : _root_.«Specs».«Geo06».«ProductOrientations».«local_differentialType».{v8_closure_56dffe612c458a66_u0} :=
  @_root_.«Geo06».«ProductOrientations».«local_differential_conditional».{v8_closure_56dffe612c458a66_u0}
theorem _root_.«Geo06».«ProductOrientations».«local_sign» : _root_.«Specs».«Geo06».«ProductOrientations».«local_signType».{v8_closure_56dffe612c458a66_u0} :=
  @_root_.«Geo06».«ProductOrientations».«local_sign_conditional».{v8_closure_56dffe612c458a66_u0} (@_root_.«Geo06».«ManifoldOrientations».«determinant_finrank».{v8_closure_56dffe612c458a66_u0})
theorem _root_.«Geo06».«ProductOrientations».«ordinary_product» : _root_.«Specs».«Geo06».«ProductOrientations».«ordinary_productType».{v8_closure_56dffe612c458a66_u0} :=
  @_root_.«Geo06».«ProductOrientations».«ordinary_product_conditional».{v8_closure_56dffe612c458a66_u0}
theorem _root_.«Geo06».«ProductOrientations».«ordinary_product_orientation» : _root_.«Specs».«Geo06».«ProductOrientations».«ordinary_product_orientationType».{v8_closure_56dffe612c458a66_u0} :=
  @_root_.«Geo06».«ProductOrientations».«ordinary_product_orientation_conditional».{v8_closure_56dffe612c458a66_u0}
theorem _root_.«Geo06».«ProductOrientations».«product_orientation» : _root_.«Specs».«Geo06».«ProductOrientations».«product_orientationType».{v8_closure_56dffe612c458a66_u0} :=
  @_root_.«Geo06».«ProductOrientations».«product_orientation_conditional».{v8_closure_56dffe612c458a66_u0}
theorem _root_.«Geo06».«ProductOrientations».«sign_comp» : _root_.«Specs».«Geo06».«ProductOrientations».«sign_compType».{v8_closure_56dffe612c458a66_u0} :=
  @_root_.«Geo06».«ProductOrientations».«sign_comp_conditional».{v8_closure_56dffe612c458a66_u0} (@_root_.«Geo06».«ManifoldOrientations».«determinant_finrank».{v8_closure_56dffe612c458a66_u0})
