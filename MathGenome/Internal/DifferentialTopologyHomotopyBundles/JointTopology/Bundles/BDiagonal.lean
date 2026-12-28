import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNormalOrder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiagonalVertical
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiagonalCross
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiagonalProjection
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.VCompare
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDiagonal
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BDiagonal
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
namespace JointTopology.BDiagonal
set_option linter.style.haveILetI false
open BDiagonalSpec

variable (X : Type) [AddCommGroup X] [Module ℝ X]

def shear : (X × X) ≃ₗ[ℝ] (X × X) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp
  map_add' := by rintro ⟨x,y⟩ ⟨z,w⟩; simp [add_add_add_comm]
  map_smul' := by simp [smul_add]

/-- Doubling the vertical factor conjugates the shear to its square. -/
theorem shear_det : LinearEquiv.det (shear X) = 1 := by
  let A := shear X
  let B := (LinearEquiv.refl ℝ X).prodCongr (LinearEquiv.smulOfNeZero ℝ X 2 two_ne_zero)
  have h : A.trans B = B.trans (A.trans A) := by
    apply LinearEquiv.ext
    rintro ⟨u,v⟩
    change (u,(2:ℝ) • (u+v)) = (u,u+(u+(2:ℝ) • v))
    rw [smul_add,two_smul,add_assoc]
  have e := congrArg LinearEquiv.det h
  simp only [LinearEquiv.det_trans] at e
  rw [mul_comm (LinearEquiv.det B)] at e
  exact (mul_left_cancel ((mul_one (LinearEquiv.det A)).trans (mul_right_cancel e))).symm

theorem signs : signsType := by
  intro V _ _ _ d hd he
  refine ⟨(he.mul_right d).neg_one_pow, ⟨LinearEquiv.neg ℝ, fun _ _ => neg_sub _ _, ?_⟩,
    shear V, fun _ _ => rfl, by rw [shear_det]; rfl⟩
  have e : (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V).toLinearMap =
      (-1 : ℝ) • LinearMap.id := by ext; simp
  rw [LinearEquiv.coe_det, e, LinearMap.det_smul, hd, he.neg_one_pow,
    LinearMap.det_id, one_mul]

variable {X} {Y : Type} [AddCommGroup Y] [Module ℝ Y]

/-- Inverse to the difference map is the class of the vertical lift. -/
theorem quotientDifference (i : X →ₗ[ℝ] Y) (E : Y ≃ₗ[ℝ] X × X)
    (hi : ∀ u, E (i u) = (u,u)) :
    ∃ F : (Y ⧸ LinearMap.range i) ≃ₗ[ℝ] X,
      (∀ v, F ((LinearMap.range i).mkQ v) = (E v).2 - (E v).1) ∧
      (∀ z, F.symm z = (LinearMap.range i).mkQ (E.symm (0,z))) := by
  let f := (LinearMap.snd ℝ X X - LinearMap.fst ℝ X X).comp E.toLinearMap
  have h : LinearMap.range i ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    change (E (i x)).2 - (E (i x)).1 = 0
    rw [hi,sub_self]
  let q := (LinearMap.range i).mkQ
  let g := (LinearMap.range i).liftQ f h
  let j := q.comp (E.symm.toLinearMap.comp (LinearMap.inr ℝ X X))
  have gq (v : Y) : g (q v) = (E v).2 - (E v).1 := rfl
  have gj : g.comp j = LinearMap.id := by
    ext z
    change g (q (E.symm (0,z))) = z
    rw [gq,E.apply_symm_apply,sub_zero]
  have jg : j.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro a
    obtain ⟨y,rfl⟩ := (LinearMap.range i).mkQ_surjective a
    change q (E.symm (0,g (q y))) = q y
    rw [gq, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨-(E y).1,E.injective ?_⟩
    rw [hi,map_sub,E.apply_symm_apply]
    apply Prod.ext <;> simp [sub_eq_add_neg,add_assoc]
  exact ⟨LinearEquiv.ofLinearMap g j gj jg, gq, fun _ => rfl⟩

open SmoothManifolds ModelData AtlasData TangentData ProductData
  BundleOperationsData FiniteRegularityData

variable {d : ℕ} {M : Type} [TopologicalSpace M] (S : Manifold d .euclidean M)
  (P : Manifold (d+d) .euclidean (M × M))

private def toRange (M : Type) [TopologicalSpace M] : M ≃ₜ Set.range (diag M) where
  toFun x := ⟨_,x,rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv := by rintro ⟨_,x,rfl⟩; rfl
  continuous_toFun := (diag M).continuous.subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

set_option maxHeartbeats 800000 in
theorem embedding (h : Diagonal.Product S S P) :
    IsSmoothEmbedding S P (diag M) ∧ IsClosed (Set.range (diag M)) := by
  letI := S.topologicalManifold.hausdorff
  have hid : IsSmooth S S id := manifoldContDiff_id ⊤ _ S.smoothStructure.property.1
  have hs : IsSmooth S P (diag M) := DDiagonal.pair h hid hid
  have hf := (DDiagonal.projections h).1
  have eq : Set.range (diag M) = Set.diagonal M := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨z,hz⟩
      exact (congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz)
    · intro e
      exact ⟨x,Prod.ext rfl e⟩
  refine ⟨⟨hs,fun _ _ he => congrArg Prod.fst he,?_,toRange M,fun _ => rfl⟩,
    eq.symm ▸ isClosed_diagonal⟩
  intro x
  obtain ⟨F⟩ := (DCoordinates.differential S P (diag M) hs x).1
  obtain ⟨G⟩ := (DCoordinates.differential P S Prod.fst hf (x,x)).1
  letI := F.group
  letI := F.module
  letI := G.group
  letI := G.module
  obtain ⟨A,ha,_⟩ := (DCoordinates.differential S P (diag M) hs x).2 F G
  obtain ⟨B,hb,_⟩ := (DCoordinates.differential P S Prod.fst hf (x,x)).2 G F
  have hba := (DCoordinates.chain S P S (diag M) Prod.fst hs hf).2 x F G F A B ha hb
  have hi : HasDifferential S S id x F F LinearMap.id :=
    ⟨manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hid x,
      FiniteRegularity.coordinateDifferential_id ⊤ le_top _ S.smoothStructure.property.1 x F⟩
  have e := ((DCoordinates.differential S S id hid x).2 F F).unique hba hi
  refine ⟨ha.1,F,G,A,ha.2,?_⟩
  exact Function.LeftInverse.injective (g := B) (fun v => DFunLike.congr_fun e v)

set_option maxHeartbeats 800000 in
theorem productData :
    ∃ P : Manifold (d+d) .euclidean (M × M), Diagonal.Product S S P ∧
      IsSmoothEmbedding S P (diag M) ∧ IsClosed (Set.range (diag M)) ∧
      ∀ N : NormalBundle S P (diag M), ∀ x,
        ∃ E, OrientationProductData.IsProductDifferential S S P (x,x) E ∧
          ∀ u, E (N.differential x u) = (u,u) := by
  obtain ⟨C⟩ := exists_euclidean_productCoordinates d d
  obtain ⟨Q,_,hq⟩ := exists_product_smoothManifold S S C
  have hi : IsSmooth S S id := manifoldContDiff_id ⊤ _ S.smoothStructure.property.1
  have h : Diagonal.Product S S Q := ⟨S,S,hi,hi,hi,hi,C,hq⟩
  obtain ⟨he,hc⟩ := embedding S Q h
  refine ⟨Q,h,he,hc,?_⟩
  intro N x
  obtain ⟨E,hf,hg⟩ := (differential_product S S C Q hq).2.2 (x,x)
  refine ⟨E,⟨hf,hg⟩,?_⟩
  have e := (differential_pair S S S C Q hq id id hi hi).2 x _ _ (N.differential x) E
    (differential_id S x) (differential_id S x) (N.isDifferential x) hf hg
  exact fun v => DFunLike.congr_fun e v

open AbstractTubularData
attribute [local instance] normalTopology

private theorem verticalEquiv {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (i : X →ₗ[ℝ] Y) (E : Y ≃ₗ[ℝ] X × X) (hi : ∀ u, E (i u) = (u,u))
    (a : (Y ⧸ LinearMap.range i) ≃ₗ[ℝ] Z) :
    ∃ e : X ≃ₗ[ℝ] Z, ∀ v, a ((LinearMap.range i).mkQ v) = e ((E v).2 - (E v).1) := by
  obtain ⟨F,hF,_⟩ := quotientDifference i E hi
  refine ⟨F.symm.trans a,fun v => ?_⟩
  rw [← hF,LinearEquiv.trans_apply,F.symm_apply_apply]

omit [TopologicalSpace M] in
private theorem family {U V W : M → Type}
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    (i : ∀ x, U x →ₗ[ℝ] V x) (E : ∀ x, V x ≃ₗ[ℝ] U x × U x)
    (hi : ∀ x u, E x (i x u) = (u,u))
    (a : ∀ x, QuotientData.QuotientFiber (E := V) (fun y => LinearMap.range (i y)) x ≃ₗ[ℝ] W x) :
    ∃ e : ∀ x, U x ≃ₗ[ℝ] W x, ∀ x v,
      a x (QuotientData.quotientProjection (E := V) (fun y => LinearMap.range (i y)) x v) =
        e x ((E x v).2 - (E x v).1) := by
  exact Classical.axiomOfChoice (fun x => verticalEquiv (i x) (E x) (hi x) (a x))

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000 in
theorem normalFibers (N : NormalBundle S P (diag M))
    (D : Comparison.Presentation (normalBundle N))
    (h : ∀ x, ∃ E, OrientationProductData.IsProductDifferential S S P (x,x) E ∧
      ∀ u, E (N.differential x u) = (u,u)) :
    ∃ e : ∀ x, TangentData.TangentSpace S x ≃ₗ[ℝ] D.V.E x,
      ∀ x, ∃ E, OrientationProductData.IsProductDifferential S S P (x,x) E ∧
        (∀ u, E (N.differential x u) = (u,u)) ∧
        ∀ v : TangentData.TangentSpace P (diag M x), D.e x (quot N x v) = e x ((E v).2 - (E v).1) := by
  let E := fun x => Classical.choose (h x)
  have hE := fun x => (Classical.choose_spec (h x)).1
  have hi := fun x => (Classical.choose_spec (h x)).2
  obtain ⟨e,he⟩ := @family M (TangentData.TangentSpace S)
    (fun x => TangentData.TangentSpace P (x,x)) D.V.E
    (fun x => inferInstance) (fun x => inferInstance)
    (fun x => inferInstance) (fun x => inferInstance)
    (fun x => inferInstance) (fun x => inferInstance)
    N.differential E hi D.e
  exact ⟨e,fun x => ⟨E x,hE x,hi x,he x⟩⟩


open TangentBundleData
private theorem composeMaps {n m k : ℕ} {a b c : ModelKind}
    {U V W : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    {A : Manifold n a U} {B : Manifold m b V} {C : Manifold k c W}
    {f : U → V} {g : V → W} (hf : IsSmooth A B f) (hg : IsSmooth B C g) :
    IsSmooth A C (fun x => g (f x)) :=
  (DCoordinates.chain A B C f g hf hg).1

private theorem diffSmooth {n : ℕ} {a : ModelKind} {U : Type} [TopologicalSpace U]
    (A : Manifold n a U) (B : TangentBundleStructure S)
    (p : U → M) (v w : ∀ x, TangentData.TangentSpace S (p x)) :
    letI := B.topology
    IsSmooth A B.manifold (fun x => ⟨p x,v x⟩) →
    IsSmooth A B.manifold (fun x => ⟨p x,w x⟩) →
    IsSmooth A B.manifold (fun x => ⟨p x,v x - w x⟩) := by
  letI := B.topology
  intro hv hw
  have hc : SmoothScalar A (fun _ => -1) := by
    intro x
    refine ⟨continuousAt_const,?_⟩
    intro c _ _
    exact ⟨Set.univ,isOpen_univ,trivial,fun _ _ => -1,contDiffOn_const,
      Filter.Eventually.of_forall fun _ => rfl⟩
  have ht := (SmoothManifolds.TangentBundle.operations_smooth S B A p w w _).2 hw hc
  have hh := (SmoothManifolds.TangentBundle.operations_smooth S B A p v (fun x => (-1 : ℝ) • w x)
    (fun _ => 0)).1 hv ht
  have eq : (fun x => v x - w x) = (fun x => v x + (-1 : ℝ) • w x) := by
    funext x
    exact (sub_eq_add_neg _ _).trans (congrArg (v x + ·) (neg_one_smul ℝ (w x)).symm)
  change IsSmooth A B.manifold (fun x => ⟨p x,(fun y => v y - w y) x⟩)
  rw [eq]
  exact hh

local notation "TS" => TangentData.TangentSpace
variable (N : NormalBundle S P (diag M))
set_option maxHeartbeats 600000 in
theorem smoothDifference (h : Diagonal.Product S S P)
    (E : ∀ x : M, TS P (x,x) ≃ₗ[ℝ] TS S x × TS S x)
    (hE : ∀ x, OrientationProductData.IsProductDifferential S S P (x,x) (E x)) :
    letI := N.ambientRealization.space.topology
    letI := N.sourceRealization.space.topology
    letI := N.pullback.space.topology
    IsSmooth N.pullback.space.bundle.totalManifold N.sourceRealization.space.bundle.totalManifold
      (fun z => ⟨z.proj,(E z.proj z.snd).2 - (E z.proj z.snd).1⟩) := by
  letI := N.ambientRealization.space.topology
  letI := N.sourceRealization.space.topology
  letI := N.pullback.space.topology
  letI := N.ambientTangent.topology
  letI := N.sourceTangent.topology
  obtain ⟨hf,hg⟩ := DDiagonal.projections h
  have base := composeMaps N.pullback.canonical_smooth N.ambientRealization.smooth_to_original
  have proj (f : M × M → M) (hf' : IsSmooth P S f) :=
    composeMaps base (SmoothManifolds.TangentBundle.map_smooth P S N.ambientTangent
      N.sourceTangent f hf' (differential P S f hf') (differential_spec P S f hf'))
  have H := diffSmooth S N.pullback.space.bundle.totalManifold N.sourceTangent
    (fun z => z.proj)
    (fun z => differential P S Prod.snd hg (z.proj,z.proj) z.snd)
    (fun z => differential P S Prod.fst hf (z.proj,z.proj) z.snd)
    (proj Prod.snd hg) (proj Prod.fst hf)
  have hw := composeMaps H N.sourceRealization.smooth_from_original
  have fst (x : M) : differential P S Prod.fst hf (x,x) =
      (LinearMap.fst ℝ _ _).comp (E x).toLinearMap :=
    (differential_exists P S Prod.fst hf (x,x)).unique (differential_spec _ _ _ _ _) (hE x).1
  have snd (x : M) : differential P S Prod.snd hg (x,x) =
      (LinearMap.snd ℝ _ _).comp (E x).toLinearMap :=
    (differential_exists P S Prod.snd hg (x,x)).unique (differential_spec _ _ _ _ _) (hE x).2
  simp only [fst,snd] at hw
  exact hw

open BundleData QuotientData
private theorem descent {r k : ℕ} {U V : M → Type}
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean d) U)]
    [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean r) V)]
    {ι κ : Type} (B : BundleData.SmoothVectorBundle S d ι U) (A : BundleData.SmoothVectorBundle S r κ V)
    (K : ∀ x, Submodule ℝ (V x)) (Q : SmoothQuotient.{0,0,0,0,0} A K k) :
    letI := Q.topology
    ∀ (D : Comparison.Presentation Q.bundle) (e : ∀ x, U x ≃ₗ[ℝ] D.V.E x),
    IsSmooth A.totalManifold B.totalManifold
      (fun z => ⟨z.proj,(e z.proj).symm (D.e z.proj (quotientProjection K z.proj z.snd))⟩) →
    Comparison.Identifies B D.V e := by
  letI := Q.topology
  intro D e h
  let L := fun x => (D.e x).trans (e x).symm
  have hl := Q.descent_smooth B (fun x => (L x).toLinearMap) h
  have hi := MetricSplittings.inverse_smooth Q.bundle B L hl
  let F : Bundle.TotalSpace (ModelData.Euclidean d) U ≃ₜ
      Bundle.TotalSpace (ModelData.Euclidean (r-k)) (QuotientFiber K) := {
    toFun := fun z => ⟨z.proj,(L z.proj).symm z.snd⟩
    invFun := fun z => ⟨z.proj,L z.proj z.snd⟩
    left_inv := by rintro ⟨x,v⟩; simp
    right_inv := by rintro ⟨x,v⟩; simp
    continuous_toFun := continuous_iff_continuousAt.mpr fun z => (hi z).1
    continuous_invFun := continuous_iff_continuousAt.mpr fun z => (hl z).1 }
  obtain ⟨G,hG⟩ := D.total
  refine ⟨F.trans G,fun x v => ?_⟩
  change G ⟨x,(D.e x).symm (e x v)⟩ = _
  rw [hG,LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 550000 in
theorem normalIdentification (D : Comparison.Presentation (normalBundle N))
    (h : Diagonal.Product S S P)
    (e : ∀ x, TS S x ≃ₗ[ℝ] D.V.E x)
    (he : ∀ x, ∃ E, OrientationProductData.IsProductDifferential S S P (x,x) E ∧
        (∀ u, E (N.differential x u) = (u,u)) ∧
        ∀ v : TS P (diag M x), D.e x (quot N x v) = e x ((E v).2 - (E v).1)) :
    letI := N.sourceRealization.space.topology
    Comparison.Identifies N.sourceRealization.space.bundle D.V e := by
  letI := N.ambientRealization.space.topology
  letI := N.sourceRealization.space.topology
  letI := N.pullback.space.topology
  let E := fun x => Classical.choose (he x)
  have hE := fun x => (Classical.choose_spec (he x)).1
  have hv := fun x => (Classical.choose_spec (he x)).2.2
  have hd := smoothDifference S P N h E hE
  refine descent S N.sourceRealization.space.bundle N.pullback.space.bundle
    (fun x => LinearMap.range (N.differential x)) N.quotient D e ?_
  have hh : (fun z : Bundle.TotalSpace (ModelData.Euclidean (d+d)) (fun y => TS P (diag M y)) =>
        (⟨z.proj,(e z.proj).symm (D.e z.proj (quot N z.proj z.snd))⟩ :
          Bundle.TotalSpace (ModelData.Euclidean d) (TS S))) =
      (fun z => ⟨z.proj,(E z.proj z.snd).2 - (E z.proj z.snd).1⟩) := by
    funext z
    rw [hv,LinearEquiv.symm_apply_apply]
  exact hh.symm ▸ hd

set_option maxHeartbeats 550000 in
/-- The product can be fixed before choosing a tubular neighborhood or
a normal presentation. In particular the normal bundle returned by the
self-intersection theorem can be used here. -/
theorem diagonalGeometry :
    ∃ P : Manifold (d+d) .euclidean (M × M), Diagonal.Product S S P ∧
    IsSmoothEmbedding S P (diag M) ∧ IsClosed (Set.range (diag M)) ∧
    Nonempty (NormalBundle S P (diag M)) ∧
    ∀ N : NormalBundle S P (diag M),
      Nonempty (Comparison.Presentation (normalBundle N)) ∧
      ∀ D : Comparison.Presentation (normalBundle N), D.V.rank = d ∧
      ∃ e : ∀ x, TS S x ≃ₗ[ℝ] D.V.E x,
        (letI := N.sourceRealization.space.topology
         Comparison.Identifies N.sourceRealization.space.bundle D.V e) ∧
        ∀ x, ∃ E, OrientationProductData.IsProductDifferential S S P (x,x) E ∧
          (∀ u, E (N.differential x u) = (u,u)) ∧
          ∀ v : TS P (diag M x), D.e x (quot N x v) = e x ((E v).2 - (E v).1) := by
  obtain ⟨Q,h,hi,hc,hE⟩ := productData S
  refine ⟨Q,h,hi,hc,BundleOperations.exists_normal S Q (diag M) hi,?_⟩
  intro A
  constructor
  · obtain ⟨D,_⟩ := Comparison.present (normalBundle A)
      (ModelData.Euclidean (d+d-d)) (LinearEquiv.refl ℝ _)
    exact ⟨D⟩
  intro D
  obtain ⟨e,he⟩ := normalFibers S Q A D (hE A)
  refine ⟨?_,e,normalIdentification S Q A D h e he,he⟩
  unfold VBundle.rank
  rw [D.model.finrank_eq]
  simp [ModelData.Euclidean]
end JointTopology.BDiagonal

namespace JointTopology.BDiagonal
open SmoothManifolds ModelData AtlasData TangentData ProductData
  BundleOperationsData FiniteRegularityData TangentBundleData AbstractTubularData
local notation "TS" => TangentData.TangentSpace
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open BDiagonalSpec
attribute [local instance] normalTopology
open CategoryTheory P202Specs.RelativeSingularChains
open BOrientationSpec BundleOrientationSpec LinearSignSpec OrientationData
open private sign_cancel from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
set_option maxHeartbeats 700000
set_option backward.defeqAttrib.useBackward true

section SignedFrames
variable {X : Type} [TopologicalSpace X] (V : VBundle ℝ X)

private theorem transportChart {U : X → Type} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean V.rank) U)]
    (e : ∀ x, U x ≃ₗ[ℝ] V.E x)
    (A : Bundle.TotalSpace (ModelData.Euclidean V.rank) U ≃ₜ V.Total)
    (hA : ∀ x v, A ⟨x,v⟩ = ⟨x,e x v⟩)
    (b : Bundle.Trivialization (ModelData.Euclidean V.rank)
      (Bundle.TotalSpace.proj : Bundle.TotalSpace (ModelData.Euclidean V.rank) U → X))
    [b.IsLinear ℝ] :
    ∃ j : Chart V, j.val.baseSet = b.baseSet ∧
      ∀ x v, (j.val ⟨x,e x v⟩).2 =
        model V ((OrientationSpec.frame V.rank).symm (b ⟨x,v⟩).2) := by
  let F : V.Total ≃ₜ Bundle.TotalSpace (ModelData.Euclidean V.rank) U := {
    toFun := fun z => ⟨z.proj,(e z.proj).symm z.snd⟩
    invFun := A
    left_inv := by rintro ⟨x,v⟩; simp [hA]
    right_inv := by rintro ⟨x,v⟩; rw [hA]; simp
    continuous_toFun := A.symm.continuous.congr (by
      rintro ⟨x,v⟩
      apply A.injective
      rw [Homeomorph.apply_symm_apply,hA,LinearEquiv.apply_symm_apply])
    continuous_invFun := A.continuous }
  let L := (OrientationSpec.frame V.rank).symm.trans (model V)
  let j : Bundle.Trivialization V.F
      (Bundle.TotalSpace.proj : V.Total → X) :=
    (b.compHomeomorph F).transFiberHomeomorph L.toHomeomorph
  have hj : j.IsLinear ℝ := by
    refine ⟨fun x hx => ?_⟩
    let f := (((e x).symm.trans (b.linearEquivAt ℝ x hx)).trans L.toLinearEquiv)
    exact ⟨fun u v => f.map_add u v,fun r v => f.map_smul r v⟩
  refine ⟨⟨j,hj⟩,rfl,fun x v => ?_⟩
  change L (b ⟨x,(e x).symm (e x v)⟩).2 = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private theorem signed_agree {x : X} (b c : Frame V x) (s t : ℤˣ)
    (h : s.val * t.val * LinearSignSpec.sign (b.trans c.symm) = 1) :
    s.val • DLinearSign.framed ℤ b = t.val • DLinearSign.framed ℤ c := by
  let I := ContinuousLinearEquiv.refl ℝ (V.E x)
  have ht := DLinearSign.action ℤ V.rank _ _ b c I s t _ _
    (DLinearSign.oriented ℤ b s) (DLinearSign.oriented ℤ c t)
  have hi : induced I = 𝟙 _ := by apply PairMap.ext; rfl
  rw [hi,CategoryTheory.Functor.map_id] at ht
  change _ = (s.val * t.val * LinearSignSpec.sign (b.trans c.symm)) • _ at ht
  rw [h,one_smul] at ht
  exact ht

end SignedFrames

section TangentSigns
variable {M : Type} [TopologicalSpace M] (V : VBundle ℝ M)
  (T : Manifold V.rank .euclidean M) (B : TangentBundleStructure T)
  (R : TangentRealization B) (e : ∀ x, TS T x ≃ₗ[ℝ] V.E x)
  (s : SignedCharts T)
local notation "Idx" => BundleOperationsData.TangentIndex T

private theorem tangentCharts
    (he : letI := R.space.topology
          Comparison.Identifies R.space.bundle V e) :
    ∀ c : Idx, ∃ j : Chart V, j.val.baseSet = c.val.source ∧
      ∀ x (hx : x ∈ c.val.source) (hj : x ∈ j.val.baseSet) v,
        frame V j x hj v =
          e x ((B.fiberCoordinates.equiv c.val c.property x hx).symm (OrientationSpec.frame V.rank v)) := by
  letI := R.space.topology
  obtain ⟨A,hA⟩ := he
  intro c
  let b := R.space.bundle.trivialization c
  letI : b.IsLinear ℝ := R.space.bundle.linear c
  obtain ⟨j,hj,hu⟩ := transportChart V e A hA b
  refine ⟨j,hj.trans ((R.space.bundle.trivialization_baseSet c).trans (R.baseSet c)),?_⟩
  intro x hx hjx v
  letI := j.property
  apply (j.val.continuousLinearEquivAt ℝ x hjx).injective
  change (j.val.continuousLinearEquivAt ℝ x hjx)
    ((j.val.continuousLinearEquivAt ℝ x hjx).symm (model V v)) = (j.val ⟨x,_⟩).2
  rw [ContinuousLinearEquiv.apply_symm_apply,hu]
  unfold b
  rw [R.coordinates c x hx,LinearEquiv.apply_symm_apply,ContinuousLinearEquiv.symm_apply_apply]

private theorem consistentFrames (x : M) (c d : Idx)
    (hc : x ∈ c.val.source) (hd : x ∈ d.val.source)
    (b f : Frame V x)
    (hb : ∀ v, b v = e x ((B.fiberCoordinates.equiv c.val c.property x hc).symm (OrientationSpec.frame V.rank v)))
    (hf : ∀ v, f v = e x ((B.fiberCoordinates.equiv d.val d.property x hd).symm (OrientationSpec.frame V.rank v))) :
    (OrientationSpec.unitSign (s.sign c.val c.property ⟨x,hc⟩)).val • DLinearSign.framed ℤ b =
    (OrientationSpec.unitSign (s.sign d.val d.property ⟨x,hd⟩)).val • DLinearSign.framed ℤ f := by
  let A := ((B.fiberCoordinates.equiv c.val c.property x hc).symm.trans
    (B.fiberCoordinates.equiv d.val d.property x hd)).toContinuousLinearEquiv
  let H := OrientationSpec.frame V.rank
  have h : b.trans f.symm = (H.trans A).trans H.symm := by
    apply ContinuousLinearEquiv.ext
    funext v
    change f.symm (b v) = H.symm (A (H v))
    apply f.injective
    rw [ContinuousLinearEquiv.apply_symm_apply,hb,hf]
    change _ = e x ((B.fiberCoordinates.equiv d.val d.property x hd).symm (H (H.symm (A (H v)))))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (e x) (LinearEquiv.symm_apply_apply
      (B.fiberCoordinates.equiv d.val d.property x hd) _).symm
  apply signed_agree
  rw [h]
  exact sign_cancel _ _ A (s.compatible B.fiberCoordinates c.val d.val c.property d.property ⟨x,hc,hd⟩)

private theorem glueFrames
    (he : letI := R.space.topology
          Comparison.Identifies R.space.bundle V e) :
    ∃ g : ∀ x, H V x, LocalChoice V g ∧
      ∀ c : Idx, ∀ (x : c.val.source), ∃ b : Frame V x.val,
        (∀ v, b v = e x.val ((B.fiberCoordinates.equiv c.val c.property x.val x.property).symm
          (OrientationSpec.frame V.rank v))) ∧
        Oriented ℤ b (OrientationSpec.unitSign (s.sign c.val c.property x)) (g x.val) := by
  choose j hj hjv using tangentCharts V T B R e he
  let F := fun (c : Idx) x (hx : x ∈ c.val.source) => frame V (j c) x (by rwa [hj])
  let a := fun (c : Idx) x (hx : x ∈ c.val.source) =>
    (OrientationSpec.unitSign (s.sign c.val c.property ⟨x,hx⟩)).val • DLinearSign.framed ℤ (F c x hx)
  have cover : ∀ x : M, ∃ c : Idx, x ∈ c.val.source := by
    intro x
    obtain ⟨c,hc,hx⟩ := T.smoothStructure.property.1.1 x
    exact ⟨⟨c,hc⟩,hx⟩
  choose i hi using cover
  let g := fun x => a (i x) x (hi x)
  have eq (c : Idx) (x : M) (hx : x ∈ c.val.source) : g x = a c x hx :=
    consistentFrames V T B e s x (i x) c (hi x) hx _ _
      (hjv (i x) x (hi x) (by rw [hj]; exact hi x)) (hjv c x hx (by rwa [hj]))
  refine ⟨g,?_,?_⟩
  · intro x
    let c := i x
    let u : c.val.source := ⟨x,hi x⟩
    obtain ⟨W,hW,hu,hw⟩ := (s.locallyConstant c.val c.property).exists_open u
    have ho := c.val.open_source.isOpenMap_subtype_val W hW
    refine ⟨j c,Subtype.val '' W,ho,⟨u,hu,rfl⟩,?_,OrientationSpec.unitSign (s.sign c.val c.property u),?_⟩
    · rw [hj]
      rintro _ ⟨z,_,rfl⟩
      exact z.property
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨DLinearSign.framed ℤ (F c z.val z.property),?_,?_⟩
      · simpa only [Units.val_one,one_smul] using DLinearSign.oriented ℤ (F c z.val z.property) 1
      · rw [eq c _ z.property]
        unfold a
        rw [show s.sign c.val c.property ⟨z.val,z.property⟩ = _ from hw z hz]
  · intro c x
    refine ⟨F c x.val x.property,hjv c _ x.property _,?_⟩
    rw [eq c _ x.property]
    exact DLinearSign.oriented ℤ _ _

end TangentSigns

private theorem signedGenerators {M : Type} [TopologicalSpace M] {d : ℕ}
    (T : Manifold d .euclidean M) (B : TangentBundleStructure T)
    (R : TangentRealization B) (V : VBundle ℝ M) (hr : V.rank = d)
    (e : ∀ x, TS T x ≃ₗ[ℝ] V.E x) (s : SignedCharts T)
    (he : letI := R.space.topology
          Comparison.Identifies R.space.bundle V e) :
    ∃ g : ∀ x, H V x, LocalChoice V g ∧
      ∀ (c : P202Specs.LocalOrientation.Chart d M) (hc : c ∈ T.smoothStructure.val) (x : c.source),
        ∃ b : DiskSpec.E d ≃L[ℝ] V.E x.val,
          (∀ v, b v = e x.val ((B.fiberCoordinates.equiv c hc x.val x.property).symm
            (OrientationSpec.frame d v))) ∧
          ∃ a, Oriented ℤ b (OrientationSpec.unitSign (s.sign c hc x)) a ∧ HEq a (g x.val) := by
  subst d
  obtain ⟨g,hg,h⟩ := glueFrames V T B R e s he
  refine ⟨g,hg,?_⟩
  intro c hc x
  obtain ⟨b,hb,ho⟩ := h ⟨c,hc⟩ x
  exact ⟨b,hb,_,ho,HEq.rfl⟩

/-- Choose the ambient product before taking the normal bundle, so that the
orientation works with the very presentation used for self-intersection. -/
theorem orientedGeometry {d : ℕ} {M : Type} [TopologicalSpace M]
    (S : Manifold d .euclidean M) (o : DetData.SmoothOrientation S) :
    ∃ P : Manifold (d+d) .euclidean (M × M), Diagonal.Product S S P ∧
    IsSmoothEmbedding S P (diag M) ∧ IsClosed (Set.range (diag M)) ∧
    ∀ (N : NormalBundle S P (diag M)) (D : Comparison.Presentation (normalBundle N)),
    ∃ (O : BOrientationSpec.Orientation D.V) (g : ∀ x, H D.V x)
      (t : constLine ℤ M ≅ O.system) (s : SignedCharts S)
      (q : P202Specs.LocalOrientation.Orientation ℚ (P202Specs.LocalOrientation.forgetSmooth S)),
      D.V.rank = d ∧ RepresentsSignedCharts o.val s ∧ OrientationSpec.Matches ℚ s q.val ∧
      identified N D g s ∧ LocalChoice D.V g ∧
      (∀ x, t.hom.app ⟨x⟩ (1 : ℤ) = O.fiber x (g x)) := by
  obtain ⟨P,hp,hi,hc,_,hn⟩ := diagonalGeometry S
  obtain ⟨s,hs,q,hq⟩ := JointTopology.Orientation.conversion ℚ d M S o
  refine ⟨P,hp,hi,hc,?_⟩
  intro N D
  obtain ⟨hr,e,he,hd⟩ := (hn N).2 D
  obtain ⟨g,hg,hb⟩ := signedGenerators S N.sourceTangent N.sourceRealization D.V hr e s he
  obtain ⟨O⟩ := BOrientation.assembly D.V
  obtain ⟨t,ht⟩ := (BundleOrientation.orientation D.V O g hg).2
  exact ⟨O,g,t,s,q,hr,hs,hq,⟨e,he,hd,hb⟩,hg,ht⟩

end JointTopology.BDiagonal

namespace JointTopology.BDiagonal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open BDiagonalSpec BOrientationSpec BundleOrientationSpec CategoryTheory
open scoped TensorProduct
open ThomSpec LocalSystems EmbeddingSpec CupCapSpec NormalOrderSpec
  P202Specs.RelativeSingularChains P202Specs.AlexanderWhitney
open Top03Specs.LocalSingular (vertex simplexArrow precompose)
section Eval
variable {X : Type} [TopologicalSpace X] (V : VBundle ℝ X)
  (O : BOrientationSpec.Orientation V) (g : ∀ x, H V x)
  (t : constLine ℤ X ≅ O.system)
  (ht : ∀ x, t.hom.app ⟨x⟩ (1 : ℤ) = O.fiber x (g x))
  (R : Type) [CommRing R]
  (σ : tensor (X := TopCat.of X) (line V O R) (line V O R) ≅ constLine R X)

include ht in
private lemma transportGenerator {x y : FundamentalGroupoid X} (p : x ⟶ y) :
    (line V O R).map p (image V O R x.as (g x.as)) = image V O R y.as (g y.as) := by
  have hp := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (t.hom.naturality p)) (1 : ℤ)
  have h : O.system.map p (O.fiber x.as (g x.as)) = O.fiber y.as (g y.as) := by
    rw [← ht,← ht]
    exact hp.symm
  exact congrArg (EulerSpec.scalarMap R _) h

private def evaluateLine (x : FundamentalGroupoid X) :
    (line V O R).obj x →ₗ[R] R :=
  (σ.hom.app x).hom.comp (TensorProduct.mk R _ _ (image V O R x.as (g x.as)))

include ht in
private def evaluation : line V O R ⟶ constLine R X where
  app x := ModuleCat.ofHom (evaluateLine V O g R σ x)
  naturality := by
    intro x y p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    have h := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (σ.hom.naturality p))
      (image V O R x.as (g x.as) ⊗ₜ[R] v)
    change σ.hom.app y ((line V O R).map p (image V O R x.as (g x.as)) ⊗ₜ[R]
      (line V O R).map p v) = _ at h
    rw [transportGenerator V O g t ht R] at h
    exact h

include ht in
private lemma evaluateScalar
    (hσ : ∀ x, σ.hom.app ⟨x⟩ (image V O R x (g x) ⊗ₜ[R] image V O R x (g x)) = (1:R))
    (x : FundamentalGroupoid X) (v : O.system.obj x) :
    evaluateLine V O g R σ x (EulerSpec.scalarMap R _ v) =
      (EulerSpec.convert R t x v : R) := by
  let f := (evaluateLine V O g R σ x).toAddMonoidHom.comp
    (EulerSpec.scalarMap R (O.system.obj x))
  have h1 : f (t.hom.app x (1:ℤ)) = 1 := by
    rw [show t.hom.app x (1:ℤ) = _ from ht x.as]
    exact hσ x.as
  let n : ℤ := t.inv.app x v
  have hn : n • t.hom.app x (1:ℤ) = v := by
    rw [← map_zsmul]
    change t.hom.app x (n • (1:ℤ)) = _
    rw [zsmul_eq_mul,mul_one]
    exact Iso.inv_hom_id_apply (t.app x) v
  change f v = (Int.castRingHom R) n
  exact (congrArg f hn.symm).trans (by rw [map_zsmul,h1,zsmul_eq_mul,mul_one]; rfl)

private lemma changeCongr {n : ℕ} {R : Type} [CommRing R] {P : Pair.{0}}
    {A B : System.{0,0} R P.space} (η : A ⟶ B) (b c : cycles R P A n)
    (u v : cycles R P B n)
    (h : (Submodule.Quotient.mk b : localH R P A n) = Submodule.Quotient.mk c)
    (hu : ∀ s, u.val.val s = η.app ⟨vertex s 0⟩ (b.val.val s))
    (hv : ∀ s, v.val.val s = η.app ⟨vertex s 0⟩ (c.val.val s)) :
    (Submodule.Quotient.mk u : localH R P B n) = Submodule.Quotient.mk v := by
  let f : P ⟶ P := 𝟙 _
  let a : pullback f.map A ⟶ B := (Compare.unitIso A).inv ≫ η
  have he : u.val - v.val = relativePull f a n (b.val - c.val) := by
    rw [map_sub]
    exact congrArg₂ (· - ·) (Subtype.ext (funext hu)) (Subtype.ext (funext hv))
  have hb := (Submodule.Quotient.eq _).mp h
  change b.val - c.val ∈ boundaries R P A n at hb
  apply (Submodule.Quotient.eq _).mpr
  change u.val - v.val ∈ boundaries R P B n
  rw [he]
  cases n with
  | zero =>
    change b.val - c.val = 0 at hb
    rw [hb,map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨w,hw⟩ := hb
    exact ⟨relativePull f a k w, ((((Compare.pairs P B k).2 f).2 a).1 w).trans
      (congrArg (relativePull f a (k+1)) hw)⟩

attribute [-instance] AddCommGroup.toIntModule in
include ht in
private lemma evalEuler (im : EulerSpec.imagesType.{0,0}) (hp : 0 < V.rank)
    (hσ : ∀ x, σ.hom.app ⟨x⟩ (image V O R x (g x) ⊗ₜ[R] image V O R x (g x)) = (1:R))
    (b : Z (X := TopCat.of X) (line V O R) V.rank) (p : coc R X V.rank)
    (hb : Submodule.Quotient.mk b = EulerSpec.euler V O R hp)
    (hp' : ∀ s, p.val.val s = evaluateLine V O g R σ ⟨vertex s 0⟩ (b.val.val s)) :
    (Submodule.Quotient.mk p : EulerSpec.ordinary R X V.rank) = EulerSpec.orientedEuler V O R hp t := by
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective _ (EulerSpec.integralEuler V O hp)
  obtain ⟨a,ha,hav⟩ := (im V O R hp).1 z hz
  obtain ⟨c,hc,hcv⟩ := (im V O R hp).2 t z hz
  rw [← hc]
  refine changeCongr (P := EulerSpec.base X) (evaluation V O g t ht R σ) b a p c
    (hb.trans ha.symm) hp' ?_
  intro s
  rw [hcv,hav]
  exact (evaluateScalar V O g t ht R σ hσ _ _).symm

end Eval

section Self
open SmoothManifolds BundleOperationsData AbstractTubularData
attribute [local instance] normalTopology
variable {m n : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]
  {T : Manifold m .euclidean P} {S : Manifold n .euclidean M}
  (i : C(P,M)) (N : NormalBundle T S i) (D : Comparison.Presentation (normalBundle N))
  (O : BOrientationSpec.Orientation D.V) (g : ∀ x, H D.V x)
  (t : constLine ℤ P ≅ O.system)
  (ht : ∀ x, t.hom.app ⟨x⟩ (1 : ℤ) = O.fiber x (g x))
  (R : Type) [CommRing R]
local notation "L" => constLine R M
local notation "A" => input i L N D O
local notation "B" => line D.V O R
include ht in
private lemma unitFace (a : Z A 0) (ha : unitValues i N R D O g a)
    {k : ℕ} (s : P202Specs.SingularChains.Simplex (TopCat.of P) k) :
    readFace a.val.val (intervalInclusion 0 0 k (by omega)) s =
      (1:R) ⊗ₜ[R] image D.V O R (vertex s 0) (g _) := by
  let f := intervalInclusion 0 0 k (by omega)
  apply (along A f s).injective
  rw [readFace,LinearEquiv.apply_symm_apply,ha]
  exact congrArg (fun v : (B).obj ⟨vertex (precompose f.op s) 0⟩ =>
      (1:R) ⊗ₜ[R] v)
    (transportGenerator D.V O g t ht R (simplexArrow f.op s)).symm

include ht in
private lemma classEuler (im : EulerSpec.imagesType.{0,0})
    (whole : ∀ (v : Cochain (X := TopCat.of P) B D.V.rank) s (h : 0+D.V.rank ≤ D.V.rank),
      readFace v (intervalInclusion 0 _ _ h) s = v s)
    (hp : 0 < D.V.rank)
    (a : Z A 0) (ha : unitValues i N R D O g a)
    (σ : tensor (X := TopCat.of P) B B ≅ constLine R P)
    (hσ : ∀ x, σ.hom.app ⟨x⟩ (image D.V O R x (g x) ⊗ₜ[R] image D.V O R x (g x)) = (1:R))
    {k : ℕ} (hk : D.V.rank=k) (p : Z (res i L) k)
    (b : Z (X := TopCat.of P) B D.V.rank)
    (hb : Submodule.Quotient.mk b = EulerSpec.euler D.V O R hp)
    (h : ∀ s, p.val.val s = SelfIntersectionSpec.contraction i L B σ ⟨vertex s 0⟩
      (readFace a.val.val (intervalInclusion 0 0 k (by omega)) s ⊗ₜ[R]
       readFace b.val.val (intervalInclusion 0 D.V.rank k (by omega)) s)) :
    HEq (Submodule.Quotient.mk p : EulerSpec.ordinary R P k)
      (EulerSpec.orientedEuler D.V O R hp t) := by
  subst k
  apply heq_of_eq
  refine evalEuler D.V O g t ht R σ im hp hσ b p hb ?_
  intro s
  rw [h,whole, unitFace i N D O g t ht R a ha]
  change (evaluateLine D.V O g R σ ⟨vertex s 0⟩ (b.val.val s)) • (1:R) = _
  exact mul_one _

end Self
section Restrict
variable {P M : Type} [TopologicalSpace P] [TopologicalSpace M] (i : C(P,M)) (R : Type) [CommRing R]
local notation "L" => constLine R M
private lemma pullEuler {d k : ℕ} (eq : k = d) (z : coc R M d) (y : coc R M k)
    (u : coc R P k) (hu : u.val.val = restrictAlong (TopCat.ofHom i) (A := constLine R M) y.val.val)
    (hy : HEq (Submodule.Quotient.mk y : EulerSpec.ordinary R M k)
      (Submodule.Quotient.mk z : EulerSpec.ordinary R M d)) :
    ∃ b : coc R P d, b.val.val = restrictAlong (TopCat.ofHom i) (A := constLine R M) z.val.val ∧
      HEq (Submodule.Quotient.mk b : EulerSpec.ordinary R P d)
        (Submodule.Quotient.mk u : EulerSpec.ordinary R P k) := by
  subst k
  let f : EulerSpec.base P ⟶ EulerSpec.base M :=
    ⟨TopCat.ofHom i,fun _ h => h.elim⟩
  let η : pullback f.map L ⟶ constLine R P := 𝟙 _
  let F := fun n => relativePull f η n
  have comm := fun n => (((Compare.pairs (EulerSpec.base P) (constLine R P) n).2 f).2 η).1
  have hF : F d z.val ∈ cycles R (EulerSpec.base P) (constLine R P) d := by
    apply LinearMap.mem_ker.mpr
    unfold F
    rw [comm,LinearMap.mem_ker.mp z.property,map_zero]
  refine ⟨⟨_,hF⟩,rfl,heq_of_eq ((Submodule.Quotient.eq _).mpr ?_)⟩
  have hh := (Submodule.Quotient.eq _).mp (eq_of_heq hy).symm
  change z.val - y.val ∈ boundaries R (EulerSpec.base M) L d at hh
  change F d z.val - u.val ∈ boundaries R (EulerSpec.base P) (constLine R P) d
  rw [show u.val = F d y.val from Subtype.ext hu,← map_sub]
  cases d with
  | zero =>
    change z.val - y.val = 0 at hh
    rw [hh,map_zero]
    exact Submodule.zero_mem _
  | succ d =>
    obtain ⟨w,hw⟩ := hh
    exact ⟨F d w, (comm d w).trans (congrArg (F (d+1)) hw)⟩
end Restrict

end JointTopology.BDiagonal

namespace JointTopology.BDiagonal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open BDiagonalSpec BOrientationSpec BundleOrientationSpec CategoryTheory
open ThomSpec LocalSystems EmbeddingSpec CupCapSpec NormalOrderSpec
  P202Specs.RelativeSingularChains P202Specs.AlexanderWhitney
attribute [local instance] SmoothManifolds.AbstractTubularData.normalTopology
section Stage
open SmoothManifolds BundleOperationsData AbstractTubularData
attribute [local instance] normalTopology
variable {d : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold d .euclidean M}
  {P : Manifold (d+d) .euclidean (M × M)} (N : NormalBundle S P (diag M))
  (D : Comparison.Presentation (normalBundle N)) (O : BOrientationSpec.Orientation D.V)
  (g : ∀ x, H D.V x) (t : constLine ℤ M ≅ O.system)
  (hp : 0 < D.V.rank) (R : Type) [CommRing R]
local notation "Δ" => diag M
local notation "amb" => constLine R (M × M)
local notation "src" => input Δ amb N D O

def UnitPush : Prop :=
  ∃ (G : ∀ q, Coh src q →ₗ[R] EulerSpec.ordinary R (M × M) (q+D.V.rank)) (u : Z src 0),
    SelfIntersectionSpec.normalConstruction Δ amb N D O G ∧ unitValues Δ N R D O g u ∧
    ∀ z : coc R (M × M) d,
      HEq (G 0 (Submodule.Quotient.mk u)) (Submodule.Quotient.mk z : EulerSpec.ordinary R (M × M) d) →
      pushEuler N D O g t hp R z

theorem supportedUnit (hr : D.V.rank = d) (h : UnitPush N D O g t hp R) :
    ∃ z : coc R (M × M) d, pushEuler N D O g t hp R z ∧
      ∀ s, inside (supportPair Δ) s → (z.val.val s : R) = 0 := by
  obtain ⟨G,u,⟨_,_,_,_,_,_,_,hG⟩,_,hz⟩ := h
  obtain ⟨Φ,E,_,_,hE⟩ := hG 0
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (E (Φ (Submodule.Quotient.mk u)))
  obtain ⟨b,hb,he⟩ := hE _ a ha.symm
  have hs : ∀ s, inside (supportPair Δ) s → (b.val.val s : R) = 0 := by
    rw [hb]
    exact a.val.property
  have lift {k : ℕ} (hk : k = d) (b : coc R (M × M) k)
      (hs : ∀ s, inside (supportPair Δ) s → (b.val.val s : R) = 0) :
      ∃ z : coc R (M × M) d,
        HEq (Submodule.Quotient.mk b : EulerSpec.ordinary R (M × M) k)
          (Submodule.Quotient.mk z : EulerSpec.ordinary R (M × M) d) ∧
        ∀ s, inside (supportPair Δ) s → (z.val.val s : R) = 0 := by
    subst k
    exact ⟨b,HEq.rfl,hs⟩
  obtain ⟨z,hz',hs'⟩ := lift ((Nat.zero_add _).trans hr) b hs
  exact ⟨z,hz z ((heq_of_eq he).trans hz'),hs'⟩
end Stage

set_option maxHeartbeats 2500000 in
theorem orientedSelf
    {d : ℕ} {M : Type} [TopologicalSpace M] (S : Manifold d .euclidean M)
    (o : DetData.SmoothOrientation S) (hd : 0 < d) :
    ∃ (P : Manifold (d+d) .euclidean (M × M)), Diagonal.Product S S P ∧
    IsSmoothEmbedding S P (diag M) ∧ IsClosed (Set.range (diag M)) ∧
    ∃ (N : SmoothManifolds.BundleOperationsData.NormalBundle S P (diag M))
      (D : Comparison.Presentation (SmoothManifolds.AbstractTubularData.normalBundle N))
      (O : BOrientationSpec.Orientation D.V) (g : ∀ x, H D.V x)
      (t : constLine ℤ M ≅ O.system) (hp : 0 < D.V.rank) (s : SmoothManifolds.OrientationData.SignedCharts S)
      (q : P202Specs.LocalOrientation.Orientation ℚ (P202Specs.LocalOrientation.forgetSmooth S)),
      D.V.rank = d ∧ SmoothManifolds.OrientationData.RepresentsSignedCharts o.val s ∧
      OrientationSpec.Matches ℚ s q.val ∧ identified N D g s ∧ LocalChoice D.V g ∧
      (∀ x, t.hom.app ⟨x⟩ (1 : ℤ) = O.fiber x (g x)) ∧
      ∀ (R : Type) [CommRing R], UnitPush N D O g t hp R := by
  obtain ⟨P,hP,hi,hc,hO⟩ := orientedGeometry S o
  obtain ⟨N,_,⟨D⟩,hN⟩ := SelfIntersection.selfIntersection.{0,0,0} S P (diag M) hi hc
  obtain ⟨O,g,t,s,q,hr,hs,hq,hi',hg,ht⟩ := hO N D
  have hp : 0 < D.V.rank := hr.symm ▸ hd
  refine ⟨P,hP,hi,hc,N,D,O,g,t,hp,s,q,hr,hs,hq,hi',hg,ht,?_⟩
  intro R _
  let L := constLine R (M × M)
  obtain ⟨⟨G,hG⟩,h⟩ := (hN R L D).2.2 hp O
  obtain ⟨a,ha⟩ := (NormalOrder.units (diag M) N D O g).1 hg R
  refine ⟨G,a,hG,ha,?_⟩
  intro z hz
  refine ⟨⟨G,hG,a,ha,hz⟩,?_⟩
  obtain ⟨σ,hσ⟩ := (BundleOrientation.scalar D.V O R).2
  obtain ⟨y,r,p,b,hy,hr',hb,hp',he⟩ := h G hG 0 a σ hσ
  obtain ⟨v,hv,hv'⟩ := pullEuler (diag M) R ((Nat.zero_add _).trans hr) z y r hr'
    ((heq_of_eq hy.symm).trans hz)
  have gen := (BundleOrientation.orientation D.V O g hg).1
  have ec := classEuler (diag M) N D O g t ht R Euler.images (fun v s h => SelfIntersection.wholeFace v s h) hp
    a ha σ (fun x => hσ x (g x) (gen x)) (Nat.zero_add _).symm p b hb hp'
  exact ⟨v,hv,hv'.trans ((heq_of_eq he).trans ec)⟩



set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open BDiagonalSpec BOrientationSpec BundleOrientationSpec CategoryTheory
open ThomSpec LocalSystems EmbeddingSpec CupCapSpec NormalOrderSpec
  P202Specs.RelativeSingularChains P202Specs.AlexanderWhitney
section Slice
variable {M : Type} [TopologicalSpace M] {d : ℕ} {R : Type} [CommRing R]

theorem verticalRestriction (b : coc R (M × M) d)
    (hs : ∀ σ, inside (supportPair (diag M)) σ → (b.val.val σ : R) = 0) (x : M) :
    ∃ p : cycles R (P202Specs.LocalOrientation.localPair M x) (constLine R M) d,
      ∀ σ, p.val.val σ = b.val.val (Top03Specs.LocalSingular.postcompose
        (TopCat.ofHom (⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩ : C(M,M × M))) σ) := by
  let f : P202Specs.LocalOrientation.localPair M x ⟶ supportPair (diag M) :=
    ⟨TopCat.ofHom (⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩ : C(M,M × M)), by
      intro y hy
      change y ≠ x at hy
      change (x,y) ∉ Set.range (diag M)
      rintro ⟨z,hz⟩
      change (z,z) = (x,y) at hz
      exact hy ((congrArg Prod.snd hz).symm.trans (congrArg Prod.fst hz))⟩
  let η : pullback f.map (constLine R (M × M)) ⟶ constLine R M := 𝟙 _
  let a : RelativeCochain (supportPair (diag M)) (constLine R (M × M)) d := ⟨b.val.val, hs⟩
  have hh := congrArg Subtype.val (LinearMap.mem_ker.mp b.property)
  have ha : relativeCoboundary _ _ d a = 0 :=
    Subtype.ext hh
  refine ⟨⟨relativePull f η d a,LinearMap.mem_ker.mpr ?_⟩,fun _ => rfl⟩
  rw [(((Compare.pairs _ (constLine R M) d).2 f).2 η).1, ha, map_zero]

end Slice

section Positive
open SmoothManifolds BundleOperationsData AbstractTubularData
attribute [local instance] normalTopology
variable {d : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold d .euclidean M}
  {P : Manifold (d+d) .euclidean (M × M)} (N : NormalBundle S P (diag M))
  (D : Comparison.Presentation (normalBundle N)) (O : BOrientationSpec.Orientation D.V)
  (g : ∀ x, H D.V x) (t : constLine ℤ M ≅ O.system)
  (hp : 0 < D.V.rank) (R : Type) [CommRing R]
local notation "Δ" => diag M
local notation "amb" => constLine R (M × M)
local notation "src" => input Δ amb N D O
open P202Specs.CohomologyPairs ThomClassSpec
private lemma tubeCompatible (A : TubularNeighborhood N)
    (ha : P202Specs.ThomClass.NormalCompatible N A) : TubeContracts.NormalCompatible N A := by
  classical
  refine ⟨fun z => if h : z ∈ A.domain then (A.homeomorph ⟨z,h⟩).val else diag M z.proj, ?_, ha⟩
  intro z
  simp only [dite_eq_left z.property]

private lemma forgetGrade {k l : ℕ} (h : k = l)
    (c : localH R (supportPair Δ) amb k) (b : EulerSpec.ordinary R (M × M) k)
    (hf : ∀ a : cycles R (supportPair Δ) amb k, c = Submodule.Quotient.mk a →
      ∃ z : coc R (M × M) k, z.val.val = a.val.val ∧ b = Submodule.Quotient.mk z)
    (a : cycles R (supportPair Δ) amb l)
    (ha : HEq c (Submodule.Quotient.mk a : localH R (supportPair Δ) amb l)) :
    ∃ z : coc R (M × M) l, z.val.val = a.val.val ∧
      HEq b (Submodule.Quotient.mk z : EulerSpec.ordinary R (M × M) l) := by
  subst l
  obtain ⟨z,hz,hb⟩ := hf a (eq_of_heq ha)
  exact ⟨z,hz,heq_of_eq hb⟩

set_option maxHeartbeats 4800000 in
theorem positiveUnit [CompactSpace M]
    (hi : IsSmoothEmbedding S P Δ) (hr : D.V.rank = d)
    (hg : LocalChoice D.V g) (h : UnitPush N D O g t hp R) :
    ∃ (e : Lift D.V) (o : P202Specs.ThomClass.Orientation R N D.V.rank),
      (∀ x, LiftCompatible D.V x (e x)) ∧
      (∀ x, ∃ j : ThomSpec.fiberPair D.V x ⟶ P202Specs.ThomClass.fiberPair N x,
        (∀ z, (j.map z).val = ⟨x,(D.e x).symm z.down⟩) ∧
        NormalOrderSpec.dual Δ N R D x j (e x (g x)) (o.generator x)) ∧
      ∀ c, embedded R N o c →
        ∃ y : cycles R (supportPair Δ) amb D.V.rank,
          represents R (supportPair Δ) D.V.rank y.val.val c ∧
          ∀ y' : cycles R (supportPair Δ) amb D.V.rank,
            (Submodule.Quotient.mk y : localH R (supportPair Δ) amb D.V.rank) =
              Submodule.Quotient.mk y' →
            ∃ z : coc R (M × M) d, HEq z.val.val y'.val.val ∧ pushEuler N D O g t hp R z := by
  obtain ⟨G,u,⟨e,he,a,b,hn,hb,_,hG⟩,hu,hz⟩ := h
  obtain ⟨Φ,E,hΦ,hm,hE⟩ := hG 0
  obtain ⟨w,hw,hw'⟩ := hΦ u
  obtain ⟨o,ho,hc⟩ := NormalOrder.positive Δ hi N D hp O R g (BundleOrientation.orientation D.V O g hg).1
    u hu e he a b hn hb E (fun A hA => hm A (tubeCompatible N A hA)) w hw
  refine ⟨e,o,he,ho,?_⟩
  intro c hc'
  obtain ⟨y,hy,hy'⟩ := (hc c).mp hc'
  refine ⟨y,hy',?_⟩
  intro y' hyy
  rw [← hw',hyy] at hy
  obtain ⟨z,heq,hclass⟩ := forgetGrade (M := M) R (Nat.zero_add _) _ _ (hE (Submodule.Quotient.mk u)) y' hy
  have regrade {k : ℕ} (hk : k = d) (z : coc R (M × M) k) :
      ∃ v : coc R (M × M) d, HEq v.val.val z.val.val ∧
        HEq (Submodule.Quotient.mk z : EulerSpec.ordinary R (M × M) k)
          (Submodule.Quotient.mk v : EulerSpec.ordinary R (M × M) d) := by
    subst k
    exact ⟨z,HEq.rfl,HEq.rfl⟩
  obtain ⟨v,hv,hv'⟩ := regrade hr z
  exact ⟨v,hv.trans (heq_of_eq heq),hz v (hclass.trans hv')⟩

end Positive

section Duality
open NormalOrder NormalOrder.Scalar P202Specs.CohomologyPairs
open SmoothManifolds BundleOperationsData AbstractTubularData
attribute [local instance] normalTopology
variable {d : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold d .euclidean M}
  {P : Manifold (d+d) .euclidean (M × M)} (N : NormalBundle S P (diag M))
  (D : Comparison.Presentation (normalBundle N))
local notation "Δ" => diag M

private lemma readDual (R : Type) [CommRing R] (p : M)
    (j : ThomSpec.fiberPair D.V p ⟶ P202Specs.ThomClass.fiberPair N p)
    (z : orientationFiber D.V p)
    (c : relativeCohomology R R (P202Specs.ThomClass.fiberPair N p) D.V.rank)
    (h : NormalOrderSpec.dual Δ N R D p j z c) :
    evaluateAt _ R D.V.rank z
      ((relativeCohomologyFunctor R R D.V.rank).map j.op c) = 1 := by
  obtain ⟨f,hf,b,hb,he⟩ := h
  obtain ⟨a,ha,hv⟩ := represented.mp hf
  unfold evaluateAt
  rw [← ha,change_cls]
  have eq : sendZ _ ℤ (AddMonoidHom.id R) D.V.rank a = b := by
    apply Subtype.ext
    apply (decode ℤ R _ D.V.rank).injective
    apply Subtype.ext
    funext s
    exact (sent _ ℤ (AddMonoidHom.id R) _ a.val s).trans
      ((hv s).trans ((dec_single ℤ R _ _ b.val s).trans (hb s)).symm)
  rw [eq]
  exact he

private lemma castEval (A : Pair.{0}) (n : ℕ) (z : relativeHomology ℤ ℤ A n)
    (c : relativeCohomology ℤ ℤ A n) (h : evaluateAt A ℤ n z c = 1) :
    evaluateAt A ℚ n z (Scalar.change A ℚ (Int.castRingHom ℚ).toAddMonoidHom n c) = 1 := by
  let f := (Int.castRingHom ℚ).toAddMonoidHom
  unfold evaluateAt at *
  rw [change_comp]
  have he := change_comp A ℤ (AddMonoidHom.id ℤ) n (T := ℤ) f c
  rw [show (AddMonoidHom.id ℚ).comp (Int.castRingHom ℚ).toAddMonoidHom =
    f.comp (AddMonoidHom.id ℤ) by rfl, ← he, eval_change,h]
  exact (Int.castRingHom ℚ).map_one

private lemma sameGenerator (p : M) (z : orientationFiber D.V p)
    (o : P202Specs.ThomClass.Orientation ℤ N D.V.rank)
    (q : P202Specs.ThomClass.Orientation ℚ N D.V.rank)
    (ho : ∃ j : ThomSpec.fiberPair D.V p ⟶ P202Specs.ThomClass.fiberPair N p,
        (∀ w, (j.map w).val = ⟨p,(D.e p).symm w.down⟩) ∧
        NormalOrderSpec.dual Δ N ℤ D p j z (o.generator p))
    (hq : ∃ j : ThomSpec.fiberPair D.V p ⟶ P202Specs.ThomClass.fiberPair N p,
        (∀ w, (j.map w).val = ⟨p,(D.e p).symm w.down⟩) ∧
        NormalOrderSpec.dual Δ N ℚ D p j z (q.generator p)) :
    changes ℚ _ D.V.rank (o.generator p) (q.generator p) := by
  obtain ⟨j,hj,h⟩ := ho
  obtain ⟨k,hk,h'⟩ := hq
  have eq : k = j := PairMap.ext _ _ (TopCat.hom_ext
    (ContinuousMap.ext fun w => Subtype.ext ((hk w).trans (hj w).symm)))
  subst k
  have he := castEval _ _ z _ (readDual N D ℤ p j z _ h)
  rw [change_pull] at he
  apply (changes_iff _ ℚ _ _ _).mpr
  obtain ⟨r,hr⟩ := (q.generates p).2 (Scalar.change _ ℚ (Int.castRingHom ℚ).toAddMonoidHom
    D.V.rank (o.generator p))
  change r • q.generator p = _ at hr
  rw [← hr, map_smul,eval_mul,readDual N D ℚ p j z _ h',mul_one] at he
  rw [← hr,he,one_smul]
end Duality
section Decode
open NormalOrder NormalOrder.Scalar P202Specs.CohomologyPairs
variable {A : Pair.{0}} {n : ℕ} {R : Type} [CommRing R]

private lemma classOfRepresentative (hn : 0 < n)
    {a b : cycles R A (constLine R A.space) n}
    {c : relativeCohomology R R A n}
    (ha : represents R A n a.val.val c) (hb : represents R A n b.val.val c) :
    (Submodule.Quotient.mk a : localH R A (constLine R A.space) n) = Submodule.Quotient.mk b := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨v,hv,hva⟩ := represented.mp ha
  obtain ⟨w,hw,hwb⟩ := represented.mp hb
  have eq := (cohomologyQuotientEquiv R (Scalar.C R R A) (↑(k+1 : ℕ))).symm.injective
    (hv.trans hw.symm)
  obtain ⟨u,hu⟩ := (Submodule.Quotient.eq _).mp eq
  have h : (Scalar.C R R A).d ((ComplexShape.up ℤ).prev (↑(k+1 : ℕ))) (k+1 : ℕ) u =
      v.val - w.val := congrArg Subtype.val hu
  clear hu
  change (Scalar.C R R A).X ((ComplexShape.up ℤ).prev (↑(k+1 : ℕ))) at u
  revert u
  rw [(ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (k : ℤ)
    ((k+1 : ℕ) : ℤ) from (Nat.cast_succ k).symm)]
  intro u hu
  apply (Submodule.Quotient.eq _).mpr
  change a.val - b.val ∈ ThomSpec.boundaries R A (constLine R A.space) (k+1)
  refine ⟨decode R R A k u, Subtype.ext ?_⟩
  funext s
  have hs := dec_d R R A k u s
  rw [hu,map_sub] at hs
  change (decode R R A _ v.val).val s - (decode R R A _ w.val).val s = _ at hs
  rw [hva, hwb] at hs
  exact (Compare.coboundary_eval (constLine R A.space) k _ s).trans hs.symm

private lemma rationalRepresentative {a : cycles ℤ A (constLine ℤ A.space) n}
    {c : relativeCohomology ℤ ℤ A n} {q : relativeCohomology ℚ ℚ A n}
    (ha : represents ℤ A n a.val.val c) (h : changes ℚ A n c q) :
    ∃ b : cycles ℚ A (constLine ℚ A.space) n, represents ℚ A n b.val.val q ∧
      ∀ s, (b.val.val s : ℚ) = (Int.castRingHom ℚ) (a.val.val s) := by
  obtain ⟨v,rfl,hv⟩ := represented.mp ha
  let f := (Int.castRingHom ℚ).toAddMonoidHom
  let w := sendZ A ℚ f n v
  have hw : cls A n w = q := (change_cls A ℚ f n v).symm.trans ((changes_iff _ ℚ _ _ _).mp h)
  have hd := LinearMap.mem_ker.mp w.property
  change (Scalar.C ℚ ℚ A).d n ((ComplexShape.up ℤ).next n) w.val = 0 at hd
  rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel (n : ℤ) ((n+1 : ℕ) : ℤ)
    from (Nat.cast_succ n).symm)] at hd
  refine ⟨⟨decode ℚ ℚ A n w.val, LinearMap.mem_ker.mpr ?_⟩,represented.mpr ⟨w,hw,fun _ => rfl⟩,?_⟩
  · apply Subtype.ext
    funext s
    have hs := dec_d ℚ ℚ A n w.val s
    rw [hd,map_zero] at hs
    exact (Compare.coboundary_eval (constLine ℚ A.space) n _ s).trans hs.symm
  · intro s
    exact (sent A ℚ f n v.val s).trans (congrArg f (hv s))
end Decode
section Coefficients
open SmoothManifolds BundleOperationsData AbstractTubularData
attribute [local instance] normalTopology
variable {d : ℕ} {M : Type} [TopologicalSpace M] {S : Manifold d .euclidean M}
  {P : Manifold (d+d) .euclidean (M × M)} (N : NormalBundle S P (diag M))
  (D : Comparison.Presentation (normalBundle N)) (O : BOrientationSpec.Orientation D.V)
  (g : ∀ x, H D.V x) (t : constLine ℤ M ≅ O.system)
  (hp : 0 < D.V.rank) (R : Type) [CommRing R]
local notation "Δ" => diag M
open P202Specs.CohomologyPairs ThomClassSpec
private lemma regradeCast {k : ℕ} (hk : k = d)
    (a : cycles ℤ (supportPair Δ) (constLine ℤ (M × M)) k)
    (b : cycles ℚ (supportPair Δ) (constLine ℚ (M × M)) k)
    (hc : ∀ s, (b.val.val s : ℚ) = (Int.castRingHom ℚ) (a.val.val s))
    (z : coc ℤ (M × M) d) (w : coc ℚ (M × M) d)
    (hz : HEq z.val.val a.val.val) (hw : HEq w.val.val b.val.val) :
    (∀ σ, (w.val.val σ : ℚ) = (Int.castRingHom ℚ) (z.val.val σ)) ∧
    (∀ σ, inside (supportPair Δ) σ → (z.val.val σ : ℤ) = 0) := by
  subst k
  rw [eq_of_heq hz,eq_of_heq hw]
  exact ⟨hc,a.val.property⟩

set_option maxHeartbeats 2500000 in
theorem coefficientUnit [CompactSpace M] (hi : IsSmoothEmbedding S P Δ)
    (hr : D.V.rank = d) (hg : LocalChoice D.V g)
    (h : ∀ (R : Type) [CommRing R], UnitPush N D O g t hp R) :
    ∃ (a : coc ℤ (M × M) d) (b : coc ℚ (M × M) d),
      pushEuler N D O g t hp ℤ a ∧ pushEuler N D O g t hp ℚ b ∧
      (∀ σ, (b.val.val σ : ℚ) = (Int.castRingHom ℚ) (a.val.val σ)) ∧
      (∀ σ, inside (supportPair Δ) σ → (a.val.val σ : ℤ) = 0) ∧
      ∃ (e : Lift D.V) (q : P202Specs.ThomClass.Orientation ℚ N D.V.rank)
        (c : relativeCohomology ℚ ℚ (supportPair Δ) D.V.rank)
        (y : cycles ℚ (supportPair Δ) (constLine ℚ (M × M)) D.V.rank),
        (∀ x, LiftCompatible D.V x (e x)) ∧
        (∀ x, ∃ j : ThomSpec.fiberPair D.V x ⟶ P202Specs.ThomClass.fiberPair N x,
          (∀ z, (j.map z).val = ⟨x,(D.e x).symm z.down⟩) ∧
          NormalOrderSpec.dual Δ N ℚ D x j (e x (g x)) (q.generator x)) ∧
        embedded ℚ N q c ∧ represents ℚ (supportPair Δ) D.V.rank y.val.val c ∧
        HEq b.val.val y.val.val := by
  obtain ⟨e,o,he,ho,hZ⟩ := positiveUnit N D O g t hp ℤ hi hr hg (h ℤ)
  obtain ⟨f,q,hf,hq,hQ⟩ := positiveUnit N D O g t hp ℚ hi hr hg (h ℚ)
  have ef : f = e := funext fun x => JointTopology.ThomClass.lift_unique D.V x (hf x) (he x)
  subst f
  have hd : ∀ _ : M, D.V.rank = d+d-d := fun _ => by omega
  obtain ⟨c,hc,_⟩ := (ThomLocal.normalized ℤ hi N hd o).2
  obtain ⟨v,hv,ht⟩ := NormalOrder.rational hi N hd o c hc
  have vq : v = q := by
    have hg' : v.generator = q.generator := by
      funext p
      have hp' := sameGenerator N D p (e p (g p)) o q (ho p) (hq p)
      rw [NormalOrder.Scalar.changes_iff] at hp'
      exact ((NormalOrder.Scalar.changes_iff _ ℚ _ _ _).mp (hv p)).symm.trans hp'
    cases v
    cases q
    congr
  subst v
  obtain ⟨r,hr',_⟩ := (ThomLocal.normalized ℚ hi N hd q).2
  obtain ⟨a,ha,ha'⟩ := hZ c hc
  obtain ⟨b,hb,hcast⟩ := rationalRepresentative (a := a) ha ((ht r).mp hr')
  obtain ⟨u,hu,hu'⟩ := hQ r hr'
  obtain ⟨z,hz,hpush⟩ := ha' a rfl
  obtain ⟨w,hw,hpush'⟩ := hu' b (classOfRepresentative (a := u) (b := b) hp hu hb)
  obtain ⟨hzw,hs⟩ := regradeCast hr a b hcast z w hz hw
  exact ⟨z,w,hpush,hpush',hzw,hs,e,q,r,b,he,hq,hr',hb,hw⟩
end Coefficients

set_option maxHeartbeats 3000000 in
/-- The supported diagonal class, with the tangent orientation transported by
the difference of the two projections, and its normalized rational pairing. -/
theorem diagonal : BDiagonalSpec.diagonalType := by
  intro d M _ _ _ S o hd even
  obtain ⟨P,hP,hi,hc,N,D,O,g,t,hp,s,q,hr,hs,hq,hid,hg,ht,unit⟩ := orientedSelf S o hd
  obtain ⟨a,b,ha,hb,hcast,hsa,e,T,C,y,he,hT,hC,hy,hby⟩ :=
    coefficientUnit N D O g t hp hi hr hg unit
  refine ⟨P,hP,hi,hc,N,D,O,g,t,hp,s,q,hr,hs,hq,hid,hg,ht,a,b,ha,hb,hcast,hsa,?_⟩
  have hsb : ∀ σ, inside (supportPair (diag M)) σ → (b.val.val σ : ℚ) = 0 := by
    intro σ hσ
    rw [hcast, hsa σ hσ, map_zero]
  have point := BDiagonalVertical.vertical S o hd even s q hs hq P hP hi hc N D g hr
    hid hg e T he hT C y hC hy b hby
  have family (x : M) :
      ∃ p : cycles ℚ (P202Specs.LocalOrientation.localPair M x) (constLine ℚ M) d,
        (∀ σ, p.val.val σ = b.val.val (Top03Specs.LocalSingular.postcompose
          (TopCat.ofHom (⟨fun y => (x,y),continuous_const.prodMk continuous_id⟩ : C(M,M × M))) σ)) ∧
        ∀ c, DiskSpec.Represents ℚ (P202Specs.LocalOrientation.localPair M x) c (q.val x) →
          ev (R := ℚ) p.val.val c = 1 := by
    obtain ⟨p,hp'⟩ := verticalRestriction b hsb x
    exact ⟨p,hp',point x p hp'⟩
  intro x
  obtain ⟨p,hp',heval⟩ := family x
  refine ⟨p,hp',heval,?_⟩
  intro z u hz hu
  have hnorm := BDiagonalCross.evaluation S o hd even s q hs hq b hsb family x p
    ⟨hp',heval⟩ z u hz hu
  exact projection S o hd even P hP hi hc N D O g t hp s q hr hs hq hid hg ht
    b hb x p heval z u hz hu hnorm
end JointTopology.BDiagonal
