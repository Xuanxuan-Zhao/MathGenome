import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrtho
import Mathlib.Data.Fin.Tuple.Sort
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrassChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BWeight

noncomputable section
namespace JointTopology.Bundles.Grass.Charts
open Frames FrameEquivalence Specs.Geo0702.Core.Principal Topology TopologicalSpace
variable {K : Type} [RCLike K] {r : ℕ} {s : WithTop ℕ}

lemma span_surjective : Function.Surjective (spanMap : Stiefel K r s → _) := by
  rintro ⟨w, a, rfl⟩
  exact ⟨a, rfl⟩

lemma oriented_surjective : Function.Surjective (orientedSpan : Stiefel ℝ r s → _) :=
  Quotient.mk_surjective

theorem quotient : quotientType := by
  intro K _ r _
  refine ⟨fun N => ⟨⟨rfl⟩, span_surjective⟩, ⟨⟨?_⟩, span_surjective⟩⟩
  simp only [unionPlanes, unionFrames, finitePlanes, coinduced_iSup, coinduced_compose]
  rfl

theorem orientedQuotient : orientedQuotientType := by
  intro r _
  refine ⟨fun N => ⟨⟨rfl⟩, oriented_surjective⟩, ⟨⟨?_⟩, oriented_surjective⟩⟩
  simp only [unionOriented, unionFrames, finiteOriented, coinduced_iSup, coinduced_compose]
  rfl

lemma columns_injective : Function.Injective (columns : Stiefel K r s → _) := by
  rintro ⟨a,ha,oa⟩ ⟨b,hb,ob⟩ h
  have e : a = b := by
    apply (Pi.basisFun K (Fin r)).ext
    intro j
    simpa [Pi.basisFun_apply, columns] using congrFun h j
  subst b
  rfl

lemma union_columns : Continuous (columns : Stiefel K r ⊤ → _) := by
  rw [continuous_iff_coinduced_le, unionFrames, coinduced_iSup]
  apply iSup_le
  intro N
  rw [coinduced_compose, ← continuous_iff_coinduced_le]
  exact continuous_induced_dom (f := (columns : Stiefel K r ↑N → _))

theorem framesT2 : framesT2Type := by
  intro K _ r _
  exact ⟨fun N => T2Space.of_injective_continuous columns_injective continuous_induced_dom,
    T2Space.of_injective_continuous columns_injective union_columns⟩

private lemma identify {A T : Type} [TopologicalSpace A] [TopologicalSpace T]
    (R : Setoid A) (f : A → T) (hf : IsQuotientMap f)
    (h : ∀ x y, R.r x y ↔ f x = f y) :
    ∃ e : Quotient R ≃ₜ T, ∀ x, e (Quotient.mk R x) = f x := by
  have hr : R = Setoid.ker f := Setoid.ext h
  subst R
  refine ⟨IsQuotientMap.homeomorph (f := (⟨f,hf.continuous⟩ : C(A,T))) hf, ?_⟩
  intro x
  rfl

private lemma relation {G X T : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace (Stiefel K r s)]
    (B : PrincipalBundle G X (Stiefel K r s))
    (ρ : G →* GeneralLinear K r) (act : ∀ a g v, (B.action.act a g).eval v = a.eval (ρ g v))
    (f : Stiefel K r s × Std K r → T)
    (eq : ∀ a v b w, f (a,v) = f (b,w) ↔ B.proj a = B.proj b ∧ a.eval v = b.eval w) :
    ∀ x y, (associatedSetoid B (standardPerm ρ)).r x y ↔ f x = f y := by
  rintro ⟨a,v⟩ ⟨b,w⟩
  rw [eq]
  change (∃ g, b = B.action.act a g ∧ w = ρ g⁻¹ v) ↔ _
  constructor
  · rintro ⟨g,rfl,rfl⟩
    refine ⟨(B.proj_act _ _).symm, ?_⟩
    rw [act, map_inv]
    exact congrArg a.eval (LinearEquiv.apply_symm_apply _ _).symm
  · rintro ⟨e,h⟩
    obtain ⟨g,hg,_⟩ := JointTopology.Bundles.API.uniqueAction B _ _ e
    refine ⟨g,hg.symm,?_⟩
    rw [← hg, act] at h
    rw [map_inv]
    exact (LinearEquiv.eq_symm_apply _).mpr (a.inj h.symm)

theorem associated : associatedType := by
  intro K _ r s _ _ B hp ha
  have sur : Function.Surjective (evaluate (𝕜 := K) (r := r) (s := s)) := by
    rintro ⟨x,v⟩
    obtain ⟨a,rfl⟩ := span_surjective x
    obtain ⟨w,rfl⟩ := (fiberEquiv a).surjective v
    exact ⟨(a,w),rfl⟩
  have h := relation B (isometryGroup K r).subtype (by intros; rw [ha]; rfl)
    evaluate (by
      intro a v b w
      rw [hp]
      constructor
      · intro e
        exact ⟨congrArg Tautological.base e, congrArg (fun z => z.vector.val) e⟩
      · generalize hx : evaluate (a,v) = x
        generalize hy : evaluate (b,w) = y
        intro h
        have e : x.base = y.base := by rw [← hx, ← hy]; exact h.1
        have d : x.vector.val = y.vector.val := by rw [← hx, ← hy]; exact h.2
        cases x; cases y; cases e; cases Subtype.ext d; rfl)
  obtain ⟨e,he⟩ := identify _ _ ⟨⟨rfl⟩,sur⟩ h
  exact ⟨e,fun a v => he (a,v)⟩

theorem associatedOriented : associatedOrientedType := by
  intro r s _ _ B hp ha
  have sur : Function.Surjective (evaluateOriented (r := r) (s := s)) := by
    rintro ⟨x,v⟩
    obtain ⟨a,rfl⟩ := oriented_surjective x
    obtain ⟨w,rfl⟩ := (fiberEquiv a).surjective v
    exact ⟨(a,w),rfl⟩
  have h := relation B ((isometryGroup ℝ r).subtype.comp (rotationGroup r).subtype) (by intros; rw [ha]; rfl)
    evaluateOriented (by
      intro a v b w
      rw [hp]
      constructor
      · intro e
        exact ⟨congrArg OrientedTautological.base e, congrArg (fun z => z.vector.val) e⟩
      · generalize hx : evaluateOriented (a,v) = x
        generalize hy : evaluateOriented (b,w) = y
        intro h
        have e : x.base = y.base := by rw [← hx, ← hy]; exact h.1
        have d : x.vector.val = y.vector.val := by rw [← hx, ← hy]; exact h.2
        cases x; cases y; cases e; cases Subtype.ext d; rfl)
  obtain ⟨e,he⟩ := identify _ _ ⟨⟨rfl⟩,sur⟩ h
  exact ⟨e,fun a v => he (a,v)⟩

lemma pairing_single (x : Std K r) (j : Fin r) :
    pairing (Pi.single j 1) x = x j := by
  simp [pairing, Pi.single_apply, apply_ite star]

lemma row_eval (a : Stiefel K r s) (i : ℕ) (v : Std K r) :
    a.eval v i = ∑ j, columns a j i * v j := by
  have h := (Pi.basisFun K (Fin r)).sum_repr v
  conv => lhs; rw [← h]
  simp [map_sum, Finset.sum_apply, columns, mul_comm]

def row (a : Stiefel K r s) (i : ℕ) : Std K r := fun j => star (columns a j i)

lemma pair_row (a : Stiefel K r s) (i : ℕ) (v : Std K r) :
    pairing (row a i) v = a.eval v i := by
  simp [pairing, row, row_eval]

lemma same_span (a b : Stiefel K r s) (h : spanMap a = spanMap b) :
    ∃ g : isometryGroup K r, Grass.right a g = b := by
  have he := congrArg Plane.space h
  let g := (fiberEquiv b).trans ((LinearEquiv.ofEq _ _ he.symm).trans (fiberEquiv a).symm)
  have hg (x) : a.eval (g x) = b.eval x :=
    congrArg Subtype.val ((fiberEquiv a).apply_symm_apply
      ((LinearEquiv.ofEq _ _ he.symm) (fiberEquiv b x)))
  obtain ⟨N,_,hz,hp⟩ := a.orth
  obtain ⟨M,_,ht,hq⟩ := b.orth
  have iso (x y) : pairing (g x) (g y) = pairing x y := by
    rw [← hp, ← hq, hg, hg]
    unfold pairing
    rw [Fin.sum_univ_eq_sum_range (fun i => star (b.eval x i) * b.eval y i),
        Fin.sum_univ_eq_sum_range (fun i => star (b.eval x i) * b.eval y i)]
    rcases le_total N M with hnm|hmn
    · apply Finset.sum_subset (Finset.range_mono hnm)
      intro i _ hi
      rw [← hg y, hz _ _ (le_of_not_gt (by simpa using hi)), mul_zero]
    · symm
      apply Finset.sum_subset (Finset.range_mono hmn)
      intro i _ hi
      rw [ht y _ (le_of_not_gt (by simpa using hi)), mul_zero]
  refine ⟨⟨g,iso⟩,?_⟩
  apply columns_injective
  exact funext fun j => hg _

lemma row_right (a : Stiefel K r s) (g : isometryGroup K r) (i : ℕ) :
    g.val (row (Grass.right a g) i) = row a i := by
  have h (x) : pairing (g.val (row (Grass.right a g) i)) x = pairing (row a i) x := by
    obtain ⟨v,rfl⟩ := g.val.surjective x
    rw [g.property, pair_row, pair_row]
    rfl
  ext j
  apply star_injective
  simpa [pairing, Pi.single_apply] using h (Pi.single j 1)

def projection (w : Plane K r s) (i : ℕ) : ℕ → K :=
  w.represented.choose.eval (row w.represented.choose i)

lemma projection_span (a : Stiefel K r s) (i : ℕ) :
    projection (spanMap a) i = a.eval (row a i) := by
  let b := (spanMap a).represented.choose
  have h : spanMap b = spanMap a := by
    unfold spanMap
    exact congrArg (fun x : Plane K r s => x) (by
      simp only [Plane.mk.injEq]
      exact (spanMap a).represented.choose_spec)
  obtain ⟨g,hg⟩ := same_span a b h.symm
  change b.eval (row b i) = _
  rw [← hg]
  exact congrArg a.eval (row_right a g i)

lemma projection_le (a b : Stiefel K r s) (h : projection (spanMap a) = projection (spanMap b)) :
    LinearMap.range a.eval ≤ LinearMap.range b.eval := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨N,_,_,hp⟩ := a.orth
  have hx : ∑ i : Fin N, a.eval x i.val • row a i.val = x := by
    ext j
    rw [← pairing_single x j, ← hp, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← hx, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, ← projection_span, h, projection_span]
  exact Submodule.smul_mem _ _ ⟨_,rfl⟩

lemma projection_injective : Function.Injective (projection (K := K) (r := r) (s := s)) := by
  intro x y
  obtain ⟨a,rfl⟩ := span_surjective x
  obtain ⟨b,rfl⟩ := span_surjective y
  intro h
  simp only [spanMap, Plane.mk.injEq]
  exact le_antisymm (projection_le a b h) (projection_le b a h.symm)

lemma plane_sep [TopologicalSpace (Stiefel K r s)] [TopologicalSpace (Plane K r s)]
    (q : IsQuotientMap (spanMap : Stiefel K r s → _))
    (hc : Continuous (columns : Stiefel K r s → _)) : T2Space (Plane K r s) := by
  apply T2Space.of_injective_continuous projection_injective
  rw [q.continuous_iff]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Function.comp_apply, projection_span, row_eval, row]
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_apply j).comp ((continuous_apply k).comp hc)).mul
      ((continuous_apply i).comp ((continuous_apply k).comp hc)).star

theorem planesT2 : planesT2Type := by
  intro K _ r hr
  exact ⟨fun N => plane_sep ((quotient K r hr).1 N) continuous_induced_dom,
    plane_sep (quotient K r hr).2 union_columns⟩

open Matrix
open scoped Matrix
variable {N : ℕ}

private def pick (z : (Fin r ↪o Fin N) × Equiv.Perm (Fin r)) := z.1 ∘ z.2

private lemma pick_inj : Function.Injective (pick (r := r) (N := N)) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  change i ∘ p = j ∘ q at h
  have e : i = j := by
    apply DFunLike.coe_injective
    rw [← i.strictMono.range_inj_of_wellFoundedLT j.strictMono]
    simpa [Set.range_comp] using congrArg Set.range h
  subst j
  exact Prod.ext rfl (Equiv.ext fun k => i.injective (congrFun h k))

private lemma pick_mem (p : Fin r → Fin N) (hp : Function.Injective p) :
    p ∈ Set.range pick := by
  have h := (Tuple.monotone_sort p).strictMono_of_injective (hp.comp (Tuple.sort p).injective)
  refine ⟨(OrderEmbedding.ofStrictMono _ h, (Tuple.sort p).symm), ?_⟩
  funext x
  exact congrArg p ((Tuple.sort p).apply_symm_apply x)

theorem cauchyBinet (A : Matrix (Fin r) (Fin N) K) (B : Matrix (Fin N) (Fin r) K) :
    (A * B).det = ∑ i : Fin r ↪o Fin N, (A.submatrix id i).det * (B.submatrix i id).det := by
  classical
  let term (p : Fin r → Fin N) := (A.submatrix id p).det * ∏ j, B (p j) j
  calc
    _ = ∑ p, term p := by
      simp only [term, det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
        Fintype.piFinset_univ, Finset.sum_mul, submatrix_apply, id_eq, Finset.prod_mul_distrib,
        mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ z : (Fin r ↪o Fin N) × Equiv.Perm (Fin r), term (pick z) := by
      symm
      refine Fintype.sum_of_injective pick pick_inj _ _ ?_ (fun _ => rfl)
      intro p hp
      have h : ¬Function.Injective p := fun e => hp (pick_mem p e)
      unfold Function.Injective at h
      push Not at h
      obtain ⟨j,k,hjk,hne⟩ := h
      exact mul_eq_zero_of_left (det_zero_of_column_eq hne (by simp [hjk])) _
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [det_apply' (B.submatrix i id), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      change ((A.submatrix id i).submatrix id p).det * _ = _
      rw [det_permute']
      simp only [pick, submatrix_apply, id_eq, Function.comp_apply]
      ring

lemma gram (A : Matrix (Fin N) (Fin r) K)
    (h : ∀ i j, pairing (fun k => A k i) (fun k => A k j) =
      pairing (Pi.single i (1 : K)) (Pi.single j 1)) :
    Aᴴ * A = 1 := by
  ext i j
  change pairing (fun k => A k i) (fun k => A k j) = _
  rw [h, pairing_single, Pi.single_apply, Matrix.one_apply]

def matrixOf (g : isometryGroup K r) := LinearMap.toMatrix' g.val.toLinearMap

lemma unit_det (g : isometryGroup K r) : ‖(matrixOf g).det‖ ^ 2 = 1 := by
  have h := gram (matrixOf g) (fun i j => g.property (Pi.single i 1) (Pi.single j 1))
  apply_fun Matrix.det at h
  rw [det_mul, det_one, det_conjTranspose] at h
  apply RCLike.ofReal_injective (K := K)
  rw [RCLike.ofReal_pow, RCLike.ofReal_one, ← RCLike.conj_mul]
  exact h

lemma block_right (a : Stiefel K r s) (i : Index r) (g : isometryGroup K r) :
    block i (Grass.right a g) = block i a * matrixOf g := by
  ext j k
  exact row_eval a (i j) (g.val (Pi.single k 1))

lemma weight_span (i : Index r) (a : Stiefel K r s) :
    weight i (spanMap a) = ‖(block i a).det‖ ^ 2 := by
  let b := (spanMap a).represented.choose
  have h : spanMap a = spanMap b := by
    simp only [spanMap, Plane.mk.injEq]
    exact (spanMap a).represented.choose_spec.symm
  obtain ⟨g,hg⟩ := same_span a b h
  change ‖(block i b).det‖ ^ 2 = _
  rw [← hg, block_right, det_mul, norm_mul, mul_pow, unit_det, mul_one]

def widen (i : Fin r ↪o Fin N) : Index r := i.trans (Fin.valOrderEmb N)

lemma widen_inj : Function.Injective (widen (r := r) (N := N)) := by
  intro i j h
  exact DFunLike.ext _ _ fun k => Fin.ext (DFunLike.congr_fun h k)

lemma weight_sum (w : Plane K r s) :
    (Function.support fun i => weight i w).Finite ∧ ∑ᶠ i, weight i w = 1 := by
  classical
  obtain ⟨a,rfl⟩ := span_surjective w
  obtain ⟨N,_,hz,hp⟩ := a.orth
  let A : Matrix (Fin N) (Fin r) K := Matrix.of fun i j => columns a j i.val
  have h := gram A (fun i j => hp (Pi.single i 1) (Pi.single j 1))
  have hs : Function.support (fun i => weight i (spanMap a)) ⊆
      ↑(Finset.univ.image (widen (r := r) (N := N))) := by
    intro i hi
    have b (j) : i j < N := by
      by_contra! e
      apply hi
      change weight i (spanMap a) = 0
      rw [weight_span, det_eq_zero_of_row_eq_zero j (fun k => hz _ _ e), norm_zero]
      norm_num
    let f : Fin r → Fin N := fun j => ⟨i j,b j⟩
    have hf : StrictMono f := fun _ _ h => i.strictMono h
    exact Finset.mem_image.mpr ⟨OrderEmbedding.ofStrictMono f hf, Finset.mem_univ _, rfl⟩
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image widen_inj.injOn]
  apply RCLike.ofReal_injective (K := K)
  rw [RCLike.ofReal_sum, RCLike.ofReal_one, ← Matrix.det_one (n := Fin r) (R := K),
    ← h, cauchyBinet]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight_span, RCLike.ofReal_pow, ← RCLike.conj_mul]
  exact congrArg (· * (block (widen i) a).det) (det_conjTranspose (block (widen i) a)).symm

lemma cont_block [TopologicalSpace (Stiefel K r s)]
    (hc : Continuous (columns : Stiefel K r s → _)) (i : Index r) :
    Continuous (block i : Stiefel K r s → _) :=
  continuous_matrix fun j k => (continuous_apply (i j)).comp ((continuous_apply k).comp hc)


lemma number (hr : 1 ≤ r) : Nonempty (Index r ≃ ℕ) := by
  let : Countable (Index r) := Function.Injective.countable
    (f := fun i : Index r => (i : Fin r → ℕ)) DFunLike.coe_injective
  let f (n : ℕ) : Index r := OrderEmbedding.ofStrictMono (fun j : Fin r => n + j.val)
    (fun _ _ h => Nat.add_lt_add_left h _)
  let : Infinite (Index r) := Infinite.of_injective f (by
    intro x y h
    exact Nat.add_right_cancel (DFunLike.congr_fun h (⟨0,hr⟩ : Fin r)))
  exact nonempty_equiv_of_countable

lemma numbered_cover {X : Type} [TopologicalSpace X] (hr : 1 ≤ r)
    (p : X → Plane K r s) (hc : ∀ i, Continuous fun x => weight i (p x)) :
    NumerableCover (fun i => p ⁻¹' domain i) := by
  obtain ⟨e⟩ := number hr
  let t (n : ℕ) (x : X) := weight (e.symm n) (p x)
  obtain ⟨ρ,_,_,hρ⟩ := weightPartition t (fun n => hc _) (fun _ _ => sq_nonneg _)
    (fun x => (weight_sum (p x)).1.preimage e.symm.injective.injOn)
    (fun x => (finsum_comp_equiv e.symm (f := fun i => weight i (p x))).trans (weight_sum _).2)
  have sum (x : X) : ∑ᶠ i, ρ (e i) x = 1 :=
    (finsum_comp_equiv e (f := fun n => ρ n x)).trans (ρ.sum_eq_one (Set.mem_univ _))
  let σ : PartitionOfUnity (Index r) X Set.univ :=
    ⟨fun i => ρ (e i), ρ.locallyFinite.comp_injective e.injective,
      fun i x => ρ.nonneg _ _, fun x _ => sum x, fun x => (sum x).le⟩
  have hs : σ.IsSubordinate (fun i => p ⁻¹' domain i) := by
    intro i
    simpa [σ,t,domain,Set.preimage] using! hρ (e i)
  refine ⟨fun i => isOpen_lt continuous_const (hc i), ?_, σ,hs⟩
  intro x
  obtain ⟨i,hi⟩ := σ.exists_pos (Set.mem_univ x)
  exact ⟨i, hs i (subset_closure hi.ne')⟩

lemma minor_data [TopologicalSpace (Stiefel K r s)] [TopologicalSpace (Plane K r s)]
    (hr : 1 ≤ r) (q : IsQuotientMap (spanMap : Stiefel K r s → _))
    (hc : Continuous (columns : Stiefel K r s → _)) : MinorData K r s := by
  have h (i : Index r) : Continuous (weight i : Plane K r s → ℝ) := by
    rw [q.continuous_iff]
    exact ((cont_block hc i).matrix_det.norm.pow 2).congr fun a => (weight_span i a).symm
  exact ⟨weight_span,h,weight_sum,numbered_cover hr id h⟩

theorem minors : minorsType := by
  intro K _ r hr
  exact ⟨fun N => minor_data hr ((quotient K r hr).1 N) continuous_induced_dom,
    minor_data hr (quotient K r hr).2 union_columns⟩

lemma rotation_iff (g : isometryGroup ℝ r) :
    g ∈ rotationGroup r ↔ (matrixOf g).det = 1 := by
  change LinearEquiv.det g.val = 1 ↔ _
  rw [← Units.val_inj, LinearEquiv.coe_det, Units.val_one, matrixOf, LinearMap.det_toMatrix']

def signed (i : Index r) : Oriented r s → ℝ :=
  Quotient.lift (fun a => (block i a).det) (by
    rintro a _ ⟨g,rfl⟩
    rw [block_right, det_mul, (rotation_iff _).mp g.property, mul_one])

lemma nonzero_block (i : Index r) (a : Stiefel K r s) :
    spanMap a ∈ domain i ↔ (block i a).det ≠ 0 := by
  change 0 < weight i (spanMap a) ↔ _
  rw [weight_span, sq_pos_iff, norm_ne_zero_iff]

lemma oriented_sep [TopologicalSpace (Stiefel ℝ r s)] [TopologicalSpace (Plane ℝ r s)]
    [TopologicalSpace (Oriented r s)] [T2Space (Plane ℝ r s)]
    (q : IsQuotientMap (orientedSpan : Stiefel ℝ r s → _))
    (p : IsQuotientMap (spanMap : Stiefel ℝ r s → _))
    (hc : Continuous (columns : Stiefel ℝ r s → _)) (m : MinorData ℝ r s) :
    T2Space (Oriented r s) := by
  let f (x : Oriented r s) := (forget x, fun i => signed i x)
  apply T2Space.of_injective_continuous (f := f)
  · intro x y
    obtain ⟨a,rfl⟩ := oriented_surjective x
    obtain ⟨b,rfl⟩ := oriented_surjective y
    intro e
    obtain ⟨g,rfl⟩ := same_span a b (congrArg Prod.fst e)
    obtain ⟨i,hi⟩ := m.2.2.2.2.1 (spanMap a)
    have d : (block i a).det = (block i (Grass.right a g)).det :=
      congrFun (congrArg Prod.snd e) i
    rw [block_right,det_mul] at d
    have hg : g ∈ rotationGroup r := (rotation_iff _).mpr
      (mul_left_cancel₀ ((nonzero_block _ _).mp hi) (d.symm.trans (mul_one _).symm))
    exact Quotient.sound (s := rotationRel r s) ⟨⟨g,hg⟩,rfl⟩
  · rw [q.continuous_iff]
    exact p.continuous.prodMk (continuous_pi fun i => (cont_block hc i).matrix_det)

theorem orientedT2 : orientedT2Type := by
  intro r hr
  constructor
  · intro N
    let := (planesT2 ℝ r hr).1 N
    exact oriented_sep ((orientedQuotient r hr).1 N) ((quotient ℝ r hr).1 N)
      continuous_induced_dom ((minors ℝ r hr).1 N)
  · let := (planesT2 ℝ r hr).2
    exact oriented_sep (orientedQuotient r hr).2 (quotient ℝ r hr).2
      union_columns (minors ℝ r hr).2

abbrev Euc (K : Type) [RCLike K] (r : ℕ) := EuclideanSpace K (Fin r)

def eu : Std K r ≃L[K] Euc K r :=
  (PiLp.continuousLinearEquiv 2 K (fun _ : Fin r => K)).symm

lemma eu_pair (x y : Std K r) : inner K (eu x) (eu y) = pairing x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm (y i) (star (x i))

def motion (g : isometryGroup K r) : Euc K r ≃ₗᵢ[K] Euc K r :=
  LinearEquiv.isometryOfInner
    ((eu.symm.toLinearEquiv.trans g.val).trans eu.toLinearEquiv) (by
      intro x y
      obtain ⟨x,rfl⟩ := eu.surjective x
      obtain ⟨y,rfl⟩ := eu.surjective y
      change inner K (eu (g.val (eu.symm (eu x)))) (eu (g.val (eu.symm (eu y)))) = _
      rw [eu.symm_apply_apply, eu.symm_apply_apply, eu_pair, eu_pair, g.property])

open InnerProductSpace
set_option maxHeartbeats 500000

lemma transport (g : Euc K r ≃ₗᵢ[K] Euc K r) (v w : Fin r → Euc K r)
    (e : ∀ j, g (v j) = w j) (j : Fin r) :
    g (gramSchmidtNormed K v j) = gramSchmidtNormed K w j := by
  have h (i) : g (gramSchmidt K v i) = gramSchmidt K w i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [eq_sub_of_add_eq (gramSchmidt_def'' K v i).symm, map_sub, map_sum, e,
        eq_sub_of_add_eq (gramSchmidt_def'' K w i).symm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_smul, ← ih k (Finset.mem_Iio.mp hk), ← e, g.norm_map, g.inner_map_map]
  rw [gramSchmidtNormed, gramSchmidtNormed, map_smul, ← h, g.norm_map]

def axes (i : Index r) (a : Stiefel K r s) (j : Fin r) := eu (row a (i j))

lemma axes_li {i : Index r} {a : Stiefel K r s} (h : spanMap a ∈ domain i) :
    LinearIndependent K (axes i a) := by
  have hd : (block i a)ᴴ.det ≠ 0 := by
    rw [det_conjTranspose]
    exact star_ne_zero.mpr ((nonzero_block i a).mp h)
  exact (linearIndependent_cols_of_det_ne_zero hd).map' eu.toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr eu.injective)

def basisChange (v : Fin r → Euc K r) : isometryGroup K r :=
  let o := gramSchmidtOrthonormalBasis (𝕜 := K) (by simp [Euc]) v
  ⟨(eu.toLinearEquiv.trans o.repr.symm.toLinearEquiv).trans eu.symm.toLinearEquiv, by
    intro x y
    change pairing (eu.symm (o.repr.symm (eu x))) (eu.symm (o.repr.symm (eu y))) = _
    rw [← eu_pair, eu.apply_symm_apply, eu.apply_symm_apply, o.repr.symm.inner_map_map, eu_pair]⟩

lemma basisChange_col {v : Fin r → Euc K r} (h : LinearIndependent K v) (j : Fin r) :
    eu ((basisChange v).val (Pi.single j 1)) = gramSchmidtNormed K v j := by
  let o := gramSchmidtOrthonormalBasis (𝕜 := K) (by simp [Euc]) v
  change eu (eu.symm (o.repr.symm (EuclideanSpace.single j 1))) = _
  rw [eu.apply_symm_apply, o.repr_symm_single]
  apply gramSchmidtOrthonormalBasis_apply
  exact norm_ne_zero_iff.mp (by rw [gramSchmidtNormed_unit_length j h]; exact one_ne_zero)

lemma change_cont {X : Type} [TopologicalSpace X] (v : X → Fin r → Euc K r)
    (hv : ∀ i, Continuous fun x => v x i) (hl : ∀ x, LinearIndependent K (v x)) :
    Continuous fun x => basisChange (v x) := by
  have hn (x i) : (‖gramSchmidt K (v x) i‖ : K) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (hl x)))
  have h (i) : Continuous fun x => gramSchmidt K (v x) i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      simp_rw [show ∀ x, gramSchmidt K (v x) i = _ from
        fun x => eq_sub_of_add_eq (gramSchmidt_def'' K (v x) i).symm]
      apply (hv i).sub
      apply continuous_finsetSum
      intro j hj
      have d := ih j (Finset.mem_Iio.mp hj)
      exact ((d.inner (𝕜 := K) (hv i)).div ((RCLike.continuous_ofReal.comp d.norm).pow 2)
        (fun x => pow_ne_zero _ (hn x j))).smul d
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  change Continuous fun x => (basisChange (v x)).val
  rw [continuous_induced_rng]
  apply continuous_matrix
  intro i j
  have c : Continuous fun x => gramSchmidtNormed K (v x) j :=
    ((RCLike.continuous_ofReal.comp (h j).norm).inv₀ (fun x => hn x j)).smul (h j)
  exact ((continuous_apply i).comp (eu.symm.continuous.comp c)).congr fun x =>
    congrFun (eu.symm_apply_eq.mpr (basisChange_col (hl x) j).symm) i

lemma axis_coeff (i : Index r) (a : Stiefel K r s) (j k : Fin r)
    (h : spanMap a ∈ domain i) :
    block i (Grass.right a (basisChange (axes i a))) j k =
      inner K (axes i a j) (gramSchmidtNormed K (axes i a) k) := by
  rw [← basisChange_col (axes_li h), axes, eu_pair, pair_row]
  rfl

lemma gs_diag (v : Fin r → Euc K r) (hv : LinearIndependent K v) (j : Fin r) :
    ∃ t : ℝ, 0 < t ∧ inner K (v j) (gramSchmidtNormed K v j) = (t : K) := by
  have hn := norm_pos_iff.mpr (gramSchmidt_ne_zero j hv)
  refine ⟨‖gramSchmidt K v j‖, hn, ?_⟩
  rw [gramSchmidtNormed,inner_smul_right]
  have d : inner K (v j) (gramSchmidt K v j) = (‖gramSchmidt K v j‖ : K)^2 := by
    rw [gramSchmidt_def'' K v j, inner_add_left, sum_inner]
    rw [Finset.sum_eq_zero, add_zero, inner_self_eq_norm_sq_to_K]
    intro k hk
    rw [inner_smul_left, gramSchmidt_orthogonal K v (Finset.mem_Iio.mp hk).ne, mul_zero]
  rw [d, sq, inv_mul_cancel_left₀ (RCLike.ofReal_ne_zero.mpr hn.ne')]

lemma normalized_change (i : Index r) (a : Stiefel K r s) (h : spanMap a ∈ domain i) :
    normalized false i (Grass.right a (basisChange (axes i a))) := by
  let v := axes i a
  constructor
  · intro j k hj
    rw [axis_coeff i a j k h, inner_eq_zero_symm, gramSchmidtNormed, inner_smul_left,
      gramSchmidt_inv_triangular K _ hj, mul_zero]
  intro j _
  simp_rw [axis_coeff i a j j h]
  exact gs_diag v (axes_li h) j

lemma span_right (a : Stiefel K r s) (g : isometryGroup K r) :
    spanMap (Grass.right a g) = spanMap a := by
  simp only [spanMap,Grass.right,LinearMap.range_comp,
    LinearEquiv.range,Submodule.map_top]

lemma change_right (i : Index r) (a : Stiefel K r s) (h : spanMap a ∈ domain i)
    (g : isometryGroup K r) :
    g * basisChange (axes i (Grass.right a g)) = basisChange (axes i a) := by
  have h' : spanMap (Grass.right a g) ∈ domain i := by rwa [span_right]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun K (Fin r)).ext
  intro j
  rw [Pi.basisFun_apply]
  apply eu.injective
  have e (x) : motion g (eu x) = eu (g.val x) := rfl
  change eu (g.val ((basisChange _).val _)) = eu ((basisChange _).val _)
  rw [← e, basisChange_col (axes_li h'), basisChange_col (axes_li h)]
  exact transport _ _ _ (fun k => congrArg eu (row_right a g (i k))) _

section Abstract
variable {G X P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace P] {π : P → X}

lemma makeChart (A : RightAction G P) (q : IsQuotientMap π)
    (act : Continuous (fun z : P × G => A.act z.1 z.2))
    (inv : ∀ p g, π (A.act p g) = π p)
    (orbit : ∀ p p', π p = π p' → ∃ g, A.act p g = p')
    (U : Set X) (o : IsOpen U) (u : P → G)
    (hu : Continuous (fun p : π ⁻¹' U => u p.val))
    (mul : ∀ p, π p ∈ U → ∀ g, g * u (A.act p g) = u p)
    (good : P → Prop) (hg : ∀ p, π p ∈ U → good (A.act p (u p))) :
    ∃ c : PrincipalChart π A, c.baseSet = U ∧ ∀ x, good (c.section x) := by
  let f := U.restrictPreimage π
  have hf : IsQuotientMap f := q.restrictPreimage_isOpen o
  choose a ha using hf.surjective
  have proj (x : U) : π (a x).val = x.val := congrArg Subtype.val (ha x)
  let b (x : U) := A.act (a x).val (u (a x).val)
  have hb (p : π ⁻¹' U) : b (f p) = A.act p.val (u p.val) := by
    obtain ⟨g,hg'⟩ := orbit p.val (a (f p)).val (proj (f p)).symm
    unfold b
    rw [← hg', A.act_mul, mul _ p.property]
  have cb : Continuous b := hf.continuous_iff.mpr
    ((act.comp (continuous_subtype_val.prodMk hu)).congr (fun p => (hb p).symm))
  have bp (x) : π (b x) = x.val := (inv _ _).trans (proj x)
  have ub (x) : u (b x) = 1 := mul_left_cancel
    ((mul _ (a x).property (u (a x).val)).trans (mul_one _).symm)
  let e : (π ⁻¹' U) ≃ₜ U × G :=
    { toFun := fun p => (f p,(u p.val)⁻¹)
      invFun := fun z => ⟨A.act (b z.1) z.2, by rw [Set.mem_preimage, inv,bp]; exact z.1.property⟩
      left_inv := by
        intro p
        apply Subtype.ext
        change A.act (b (f p)) _ = _
        rw [hb, A.act_mul, mul_inv_cancel, A.act_one]
      right_inv := by
        rintro ⟨x,g⟩
        apply Prod.ext
        · exact Subtype.ext ((inv _ _).trans (bp x))
        · change (u (A.act (b x) g))⁻¹ = g
          have h := mul (b x) (by rw [bp]; exact x.property) g
          rw [ub] at h
          exact inv_eq_of_mul_eq_one_left h
      continuous_toFun := hf.continuous.prodMk hu.inv
      continuous_invFun := IsEmbedding.subtypeVal.continuous_iff.mpr (act.comp ((cb.comp continuous_fst).prodMk continuous_snd)) }
  refine ⟨⟨U,o,e,fun p => rfl,?_⟩,rfl,?_⟩
  · intro p g _
    change (u (A.act p.val g))⁻¹ = (u p.val)⁻¹ * g
    rw [← mul _ p.property g, _root_.mul_inv_rev, inv_mul_cancel_right]
  · intro x
    change good (A.act (b x) 1)
    rw [A.act_one]
    exact hg _ (a x).property

end Abstract

lemma matrix_embedding : IsEmbedding (matrixOf (K := K) (r := r)) := by
  have e : IsEmbedding (fun g : GeneralLinear K r => LinearMap.toMatrix' g.toLinearMap) :=
    IsEmbedding.induced (LinearMap.toMatrix'.injective.comp LinearEquiv.toLinearMap_injective)
  exact e.comp IsEmbedding.subtypeVal

lemma group_lc : LocallyCompactSpace (isometryGroup K r) := by
  let : ProperSpace K := FiniteDimensional.proper ℝ K
  let : LocallyCompactSpace (Matrix (Fin r) (Fin r) K) := inferInstanceAs (LocallyCompactSpace (Fin r → Fin r → K))
  apply IsClosedEmbedding.locallyCompactSpace (f := matrixOf)
  refine ⟨matrix_embedding,?_⟩
  let S := fun v w : Std K r => {M : Matrix (Fin r) (Fin r) K |
    pairing (M *ᵥ v) (M *ᵥ w) = pairing v w}
  have e : Set.range (matrixOf (K := K) (r := r)) = ⋂ v, ⋂ w, S v w := by
    ext M
    simp only [Set.mem_iInter,S,Set.mem_ofPred_eq,← Matrix.toLin'_apply]
    constructor
    · rintro ⟨g,rfl⟩
      rw [matrixOf,Matrix.toLin'_toMatrix']
      exact g.property
    · intro h
      have hi : Function.Injective M.toLin' := by
        intro x y he
        ext j
        rw [← pairing_single x j, ← pairing_single y j, ← h, ← h _ y, he]
      refine ⟨⟨LinearEquiv.ofInjectiveEndo M.toLin' hi,h⟩,?_⟩
      exact LinearMap.toMatrix'_toLin' _
  rw [e]
  apply isClosed_iInter
  intro v
  apply isClosed_iInter
  intro w
  apply isClosed_eq _ continuous_const
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp (continuous_id.matrix_mulVec (continuous_const (y := v)))).star.mul
    ((continuous_apply j).comp (continuous_id.matrix_mulVec (continuous_const (y := w))))

abbrev ActCont (K : Type) [RCLike K] (r : ℕ) (s : WithTop ℕ)
    [TopologicalSpace (Stiefel K r s)] :=
  Continuous (fun z : Stiefel K r s × isometryGroup K r => Grass.right z.1 z.2)

lemma finite_act : ActCont K r ↑N := by
  unfold ActCont
  rw [continuous_induced_rng]
  refine continuous_pi fun j => continuous_pi fun i => ?_
  let X := Stiefel K r ↑N × isometryGroup K r
  change Continuous fun z : X => z.1.eval (z.2.val (Pi.single j 1)) i
  simp_rw [row_eval]
  refine continuous_finsetSum _ fun k _ => ?_
  have c : Continuous (columns : Stiefel K r ↑N → _) := continuous_induced_dom
  exact ((continuous_apply i).comp ((continuous_apply k).comp (c.comp continuous_fst))).mul
    ((continuous_apply k).comp (gl_eval continuous_snd.subtype_val continuous_const))

lemma stage_act (N : ℕ) : Continuous (fun z : Stiefel K r ↑N × isometryGroup K r =>
    Grass.right (extend le_top z.1) z.2) := by
  have h : Continuous (extend (s := ↑N) (t := ⊤) (𝕜 := K) (r := r) le_top) :=
    continuous_iSup_rng (i := N) continuous_coinduced_rng
  exact h.comp finite_act

lemma union_act : ActCont K r ⊤ := by
  let := group_lc (K := K) (r := r)
  have h (a : Stiefel K r ⊤) : Continuous (Grass.right a) := by
    obtain ⟨n,b,rfl⟩ := exhaustStiefel a
    exact (stage_act n).comp ((continuous_const (y := b)).prodMk continuous_id)
  let f (a : Stiefel K r ⊤) : C(isometryGroup K r, Stiefel K r ⊤) := ⟨_,h a⟩
  have c : Continuous f := by
    apply continuous_iSup_dom.mpr
    intro n
    apply continuous_coinduced_dom.mpr
    exact ContinuousMap.continuous_of_continuous_uncurry _ (stage_act n)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨f,c⟩

lemma change_on {X : Type} [TopologicalSpace X] {f : X → Stiefel K r s}
    (i : Index r) (hc : Continuous (columns ∘ f)) (h : ∀ x, spanMap (f x) ∈ domain i) :
    Continuous fun x => basisChange (axes i (f x)) := by
  refine change_cont _ (fun j => eu.continuous.comp (continuous_pi fun k => ?_))
    (fun x => axes_li (h x))
  exact ((continuous_apply (i j)).comp ((continuous_apply k).comp hc)).star

lemma assemble {G X P I : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace P] (π : P → X) (A : RightAction G P) (group : IsTopologicalGroup G)
    (q : IsQuotientMap π) (act : Continuous (fun z : P × G => A.act z.1 z.2))
    (inv : ∀ p g, π (A.act p g) = π p) (U : I → Set X) (num : NumerableCover U)
    (good : I → P → Prop)
    (charts : ∀ i, ∃ c : PrincipalChart π A, c.baseSet = U i ∧ ∀ x, good i (c.section x)) :
    ∃ B : PrincipalBundle G X P, B.proj = π ∧ B.action.act = A.act ∧ NumerablePrincipal B ∧
      ∀ i, ∃ c ∈ B.charts, c.baseSet = U i ∧ ∀ x, good i (c.section x) := by
  choose c hc hg using charts
  let B : PrincipalBundle G X P :=
    ⟨group,π,q.continuous,A,act,inv,Set.range c,by
      intro x
      obtain ⟨i,hi⟩ := num.2.1 x
      exact ⟨c i,Set.mem_range_self _, by rwa [hc]⟩⟩
  exact ⟨B,rfl,rfl,⟨I,U,num,fun i => ⟨c i,hc i⟩⟩,
    fun i => ⟨c i,Set.mem_range_self _,hc i,hg i⟩⟩

lemma standard_stage [TopologicalSpace (Stiefel K r s)] [TopologicalSpace (Plane K r s)]
    (q : IsQuotientMap (spanMap : Stiefel K r s → _))
    (hc : Continuous (columns : Stiefel K r s → _)) (ac : ActCont K r s) (m : MinorData K r s) :
    Standard K r s := by
  let A : RightAction (isometryGroup K r) (Stiefel K r s) :=
    ⟨Grass.right,fun _ => rfl,fun _ _ _ => rfl⟩
  let := model_group (orthoModel K r)
  have num := m.2.2.2
  refine assemble spanMap A inferInstance q ac span_right domain num (normalized false) ?_
  intro i
  exact makeChart A q ac span_right same_span _ (num.1 i) (fun a => basisChange (axes i a))
    (change_on (f := Subtype.val) i (hc.comp continuous_subtype_val) (fun p => p.property))
    (change_right i) _ (normalized_change i)

theorem principal : principalType := by
  intro K _ r hr
  exact ⟨fun n => standard_stage ((quotient K r hr).1 n) continuous_induced_dom finite_act
    ((minors K r hr).1 n), standard_stage (quotient K r hr).2 union_columns union_act
      (minors K r hr).2⟩

def D (g : isometryGroup ℝ r) : ℝ := (matrixOf g).det

lemma D_mul (g h : isometryGroup ℝ r) : D (g*h) = D g * D h := by
  unfold D matrixOf
  rw [LinearMap.det_toMatrix', LinearMap.det_toMatrix', LinearMap.det_toMatrix',
    ← LinearEquiv.coe_det, ← LinearEquiv.coe_det, ← LinearEquiv.coe_det]
  change (LinearEquiv.det (g.val * h.val)).val = _
  rw [map_mul, Units.val_mul]

lemma D_sq (g : isometryGroup ℝ r) : D g ^ 2 = 1 := by
  simpa [Real.norm_eq_abs, sq_abs,D] using unit_det g

lemma D_cont : Continuous (D (r := r)) := matrix_embedding.continuous.matrix_det

def sheet (t : ℝ) : Bool := decide (t < 0)

lemma sheet_cont {X : Type} [TopologicalSpace X] {f : X → ℝ}
    (hc : Continuous f) (hn : ∀ x, f x ≠ 0) : Continuous (fun x => sheet (f x)) := by
  rw [continuous_bool_rng true]
  have e : (fun x => sheet (f x)) ⁻¹' {true} = {x | f x < 0} := by ext; simp [sheet]
  rw [e]
  refine ⟨?_,isOpen_lt hc continuous_const⟩
  have t : {x | f x < 0} = {x | f x ≤ 0} := by
    ext x
    exact (lt_iff_le_and_ne.trans (and_iff_left (hn x)))
  rw [t]
  exact isClosed_le hc continuous_const

def last (hr : 1 ≤ r) : Fin r := ⟨r-1,by omega⟩
def signB (b : Bool) : ℝ := if b then -1 else 1

def diagSign (hr : 1 ≤ r) (b : Bool) (i : Fin r) : ℝ :=
  if i = last hr then signB b else 1

lemma diag_sq (hr : 1 ≤ r) (b : Bool) (i : Fin r) :
    diagSign hr b i * diagSign hr b i = 1 := by
  unfold diagSign
  split
  · cases b <;> norm_num [signB]
  · simp

def reflectLast (hr : 1 ≤ r) (b : Bool) : isometryGroup ℝ r :=
  let F : Std ℝ r → Std ℝ r := fun v j => diagSign hr b j * v j
  have h : Function.Involutive F := by
    intro v
    ext j
    simp [F,← mul_assoc,diag_sq]
  ⟨{ toFun := F
     invFun := F
     left_inv := h
     right_inv := h
     map_add' := by intros; ext; simp [F,mul_add]
     map_smul' := by intros; ext; simp [F,mul_left_comm] }, by
       intro v w
       change pairing (F v) (F w) = _
       apply Finset.sum_congr rfl
       intro j _
       simp only [F,star_trivial]
       rw [mul_mul_mul_comm,diag_sq,one_mul]⟩

lemma mat_reflect (hr : 1 ≤ r) (b : Bool) :
    matrixOf (reflectLast hr b) = Matrix.diagonal (diagSign hr b) := by
  ext j k
  change diagSign hr b j * (Pi.single k (1 : ℝ) : Std ℝ r) j = _
  simp [Pi.single_apply,Matrix.diagonal_apply]

lemma D_reflect (hr : 1 ≤ r) (b : Bool) : D (reflectLast hr b) = signB b := by
  rw [D,mat_reflect,det_diagonal]
  simp [diagSign]

lemma sign_D (g : isometryGroup ℝ r) : signB (sheet (D g)) = D g := by
  rcases sq_eq_one_iff.mp (D_sq g) with h|h <;> norm_num [h,signB,sheet]

def adjust (hr : 1 ≤ r) (g : isometryGroup ℝ r) : rotationGroup r :=
  ⟨g * reflectLast hr (sheet (D g)), (rotation_iff _).mpr (by
    change D _ = 1
    rw [D_mul,D_reflect,sign_D,← sq,D_sq])⟩

lemma adjust_cont (hr : 1 ≤ r) : Continuous (adjust hr) := by
  let := model_group (orthoModel ℝ r)
  have h := sheet_cont (D_cont (r := r)) (fun x => by
    intro e; have := D_sq x; rw [e] at this; norm_num at this)
  exact IsEmbedding.subtypeVal.continuous_iff.mpr
    (continuous_id.mul ((continuous_of_discreteTopology (f := reflectLast hr)).comp h))

lemma adjust_mul (hr : 1 ≤ r) (g : rotationGroup r) (h k : isometryGroup ℝ r)
    (e : g.val * h = k) : g * adjust hr h = adjust hr k := by
  subst k
  have hg : D g.val = 1 := (rotation_iff _).mp g.property
  apply Subtype.ext
  change g.val * (h * reflectLast hr (sheet (D h))) =
    g.val * h * reflectLast hr (sheet (D (g.val * h)))
  rw [D_mul,hg,one_mul,mul_assoc]

lemma adjust_normal (hr : 1 ≤ r) (i : Index r) (a : Stiefel ℝ r s)
    (g : isometryGroup ℝ r) (h : normalized false i (Grass.right a g)) :
    normalized true i (Grass.right a (adjust hr g).val) := by
  change normalized true i (Grass.right (Grass.right a g) (reflectLast hr (sheet (D g))))
  constructor
  · intro j k hj
    rw [block_right, mat_reflect, Matrix.mul_diagonal, h.1 j k hj, zero_mul]
  · intro j hj
    have ne : j ≠ last hr := by
      simp only [Bool.true_eq_false, false_or] at hj
      intro e
      rw [e,last] at hj
      simp only at hj
      omega
    rw [block_right, mat_reflect, Matrix.mul_diagonal, diagSign, ite_eq_right ne, mul_one]
    exact h.2 _ (.inl rfl)

lemma same_orientation (a : Stiefel ℝ r s) (g h : isometryGroup ℝ r) (e : D g = D h) :
    orientedSpan (Grass.right a g) = orientedSpan (Grass.right a h) := by
  have eq : D (g * (g⁻¹ * h)) = D g := by rw [mul_inv_cancel_left,e]
  rw [D_mul] at eq
  have hne : D g ≠ 0 := by intro z; have := D_sq g; rw [z] at this; norm_num at this
  have mem : g⁻¹ * h ∈ rotationGroup r :=
    (rotation_iff _).mpr (mul_left_cancel₀ hne (eq.trans (mul_one _).symm))
  refine Quotient.sound (s := rotationRel r s) ⟨⟨g⁻¹ * h,mem⟩,?_⟩
  change Grass.right a (g * (g⁻¹ * h)) = _
  rw [mul_inv_cancel_left]

lemma span_section [TopologicalSpace (Stiefel K r s)] [TopologicalSpace (Plane K r s)]
    (std : Standard K r s) (i : Index r) :
    ∃ a : C(↥(domain i : Set (Plane K r s)), Stiefel K r s), ∀ x, spanMap (a x) = x.val := by
  obtain ⟨B,hp,_,_,ch⟩ := std
  obtain ⟨c,_,hc,_⟩ := ch i
  let f (x : ↥(domain i : Set (Plane K r s))) : c.baseSet := ⟨x.val, by rw [hc]; exact x.property⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  refine ⟨⟨fun x => c.section (f x), ?_⟩, fun x => ?_⟩
  · exact (c.trivialization.symm.continuous.comp (cf.prodMk continuous_const)).subtype_val
  · exact (congrFun hp _).symm.trans (c.section_proj _)

lemma double_chart [TopologicalSpace (Stiefel ℝ r s)] [TopologicalSpace (Plane ℝ r s)]
    [TopologicalSpace (Oriented r s)] (hr : 1 ≤ r) (i : Index r)
    (std : Standard ℝ r s) (ac : ActCont ℝ r s)
    (q : IsQuotientMap (orientedSpan : Stiefel ℝ r s → _))
    (cf : Continuous (forget : Oriented r s → _))
    (hc : Continuous (columns : Stiefel ℝ r s → _)) :
    ∃ e : ((forget : Oriented r s → Plane ℝ r s) ⁻¹' domain i) ≃ₜ
      (↥(domain i : Set (Plane ℝ r s)) × Bool), ∀ x, (e x).1.val = forget x.val := by
  let U := (domain i : Set (Plane ℝ r s))
  let V := (forget : Oriented r s → Plane ℝ r s) ⁻¹' U
  let f : V → U := U.restrictPreimage forget
  have hf : Continuous f := (cf.comp continuous_subtype_val).subtype_mk _
  obtain ⟨a,ha⟩ := span_section std i
  let d (x : U) := (block i (a x)).det
  have nd (x : U) : d x ≠ 0 := (nonzero_block i _).mp (by rw [ha]; exact x.property)
  have cd : Continuous d := (cont_block hc i).matrix_det.comp a.continuous
  have cs : Continuous (signed i : Oriented r s → ℝ) :=
    q.continuous_iff.mpr (cont_block hc i).matrix_det
  have ns (x : V) : signed i x.val ≠ 0 := by
    obtain ⟨x,hx⟩ := x
    obtain ⟨b,rfl⟩ := oriented_surjective x
    exact (nonzero_block _ b).mp hx
  let t (x : V) := sheet (signed i x.val / d (f x))
  have ct : Continuous t := sheet_cont
    ((cs.comp continuous_subtype_val).div (cd.comp hf) (fun x => nd _))
    (fun x => div_ne_zero (ns x) (nd _))
  let b (z : U × Bool) := Grass.right (a z.1) (reflectLast hr z.2)
  have hb (z) : spanMap (b z) = z.1.val := (span_right _ _).trans (ha _)
  let inv (z : U × Bool) : V := ⟨orientedSpan (b z),by
    change spanMap (b z) ∈ U
    rw [hb]; exact z.1.property⟩
  have hi (z) : f (inv z) = z.1 := Subtype.ext (hb z)
  refine ⟨{ toFun := fun x => (f x,t x)
            invFun := inv
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := hf.prodMk ct
            continuous_invFun := ?_ },fun _ => rfl⟩
  · intro x
    apply Subtype.ext
    obtain ⟨p,hp⟩ := oriented_surjective x.val
    have h : spanMap (a (f x)) = spanMap p := (ha _).trans (congrArg forget hp.symm)
    obtain ⟨g,rfl⟩ := same_span _ _ h
    change orientedSpan (Grass.right (a (f x)) (reflectLast hr (t x))) = x.val
    refine Eq.trans (same_orientation _ _ g ?_) hp
    rw [D_reflect]
    unfold t
    rw [← hp]
    change signB (sheet ((block i (Grass.right (a (f x)) g)).det / d (f x))) = _
    rw [block_right,det_mul]
    change signB (sheet (d (f x) * D g / d (f x))) = _
    rw [mul_div_cancel_left₀ _ (nd _),sign_D]
  · intro z
    refine Prod.ext (hi z) ?_
    change t (inv z) = z.2
    unfold t
    rw [hi]
    change sheet ((block i (Grass.right (a z.1) (reflectLast hr z.2))).det / d z.1) = _
    rw [block_right,det_mul]
    change sheet (d z.1 * D (reflectLast hr z.2) / d z.1) = _
    rw [mul_div_cancel_left₀ _ (nd _), D_reflect]
    cases z.2 <;> norm_num [sheet,signB]
  · have cb : Continuous b := ac.comp ((a.continuous.comp continuous_fst).prodMk
      ((continuous_of_discreteTopology (f := reflectLast hr)).comp continuous_snd))
    exact IsEmbedding.subtypeVal.continuous_iff.mpr (q.continuous.comp cb)

lemma special_stage [TopologicalSpace (Stiefel ℝ r s)] [TopologicalSpace (Plane ℝ r s)]
    [TopologicalSpace (Oriented r s)] (hr : 1 ≤ r)
    (q : IsQuotientMap (orientedSpan : Stiefel ℝ r s → _))
    (p : IsQuotientMap (spanMap : Stiefel ℝ r s → _))
    (hc : Continuous (columns : Stiefel ℝ r s → _)) (ac : ActCont ℝ r s)
    (m : MinorData ℝ r s) (std : Standard ℝ r s) : Special r s := by
  have cf : Continuous (forget : Oriented r s → _) := q.continuous_iff.mpr p.continuous
  have num := numbered_cover hr forget (fun i => (m.2.1 i).comp cf)
  refine ⟨cf,num,fun i => double_chart hr i std ac q cf hc,?_⟩
  let A : RightAction (rotationGroup r) (Stiefel ℝ r s) :=
    ⟨fun a g => Grass.right a g.val,fun _ => rfl,fun _ _ _ => rfl⟩
  let := model_group (orthoModel ℝ r)
  have ca : Continuous (fun z : Stiefel ℝ r s × rotationGroup r => A.act z.1 z.2) :=
    ac.comp (continuous_fst.prodMk continuous_snd.subtype_val)
  have inv (a g) : orientedSpan (A.act a g) = orientedSpan a :=
    (Quotient.sound (s := rotationRel r s) ⟨g,rfl⟩).symm
  refine assemble orientedSpan A inferInstance q ca inv _ num (normalized true) ?_
  intro i
  refine makeChart A q ca inv (fun _ _ e => Quotient.exact e) _ (num.1 i)
    (fun a => adjust hr (basisChange (axes i a))) ?_ ?_ _ ?_
  · exact (adjust_cont hr).comp
      (change_on (f := Subtype.val) i (hc.comp continuous_subtype_val) (fun p => p.property))
  · intro a ha g
    exact adjust_mul hr g _ _ (change_right i a ha g.val)
  · intro a ha
    exact adjust_normal hr i a _ (normalized_change i a ha)

theorem rotations : rotationsType := by
  intro r hr
  exact ⟨fun n => special_stage hr ((orientedQuotient r hr).1 n) ((quotient ℝ r hr).1 n)
    continuous_induced_dom finite_act ((minors ℝ r hr).1 n) ((principal ℝ r hr).1 n),
    special_stage hr (orientedQuotient r hr).2 (quotient ℝ r hr).2 union_columns union_act
      (minors ℝ r hr).2 (principal ℝ r hr).2⟩

end JointTopology.Bundles.Grass.Charts
