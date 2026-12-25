import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FreeModule
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.BigOperators

open scoped TensorProduct
open LinearMap TensorProduct

namespace JointGeometry.GradedModule

noncomputable section

variable {A M : Type*} [Ring A] [Bialgebra F A] [AddCommGroup M] [Module F M]
  [Module A M] [IsScalarTower F A M] [Coalgebra F M]
  {Agrade : ℕ → Submodule F A} {Mgrade : ℕ → Submodule F M}
  [GradedRing Agrade] [DirectSum.Decomposition Mgrade]
  {u : M} (h : ConnectedAction Agrade Mgrade u)

local notation "Q" => Indecomposables (M := M) Agrade
local notation "π" => quotientMap (M := M) Agrade
local notation "δ" => Coalgebra.comul (R := F)
local notation "ε" => Coalgebra.counit (R := F)

private def component {V : Type*} [AddCommGroup V] [Module F V]
    (G : ℕ → Submodule F V) [DirectSum.Decomposition G] (n : ℕ) : V →ₗ[F] V :=
  (G n).subtype ∘ₗ DirectSum.component F ℕ (fun i => G i) n ∘ₗ
    (DirectSum.decomposeLinearEquiv G).toLinearMap

private theorem component_mem {V : Type*} [AddCommGroup V] [Module F V]
    (G : ℕ → Submodule F V) [DirectSum.Decomposition G] (n : ℕ) (x : V) :
    component G n x ∈ G n :=
  (DirectSum.decompose G x n).property

private theorem component_eq {V : Type*} [AddCommGroup V] [Module F V]
    {G : ℕ → Submodule F V} [DirectSum.Decomposition G] {i j : ℕ} {x : V}
    (hx : x ∈ G j) : component G i x = if j = i then x else 0 := by
  classical
  change (DirectSum.decompose G x i : V) = _
  split_ifs with hij
  · subst j
    exact DirectSum.decompose_of_mem_same G hx
  · rw [DirectSum.decompose_of_mem_ne G hx hij]

private theorem sum_components {V : Type*} [AddCommGroup V] [Module F V]
    (G : ℕ → Submodule F V) [DirectSum.Decomposition G] (x : V) :
    ∃ s : Finset ℕ, ∑ j ∈ s, component G j x = x := by
  classical
  exact ⟨(DirectSum.decompose G x).support, DirectSum.sum_support_decompose G x⟩

private def actionLift (σ : Q →ₗ[F] M) : A ⊗[F] Q →ₗ[A] M :=
  AlgebraTensorModule.lift
    { toFun := fun a => (Algebra.lsmul F F M a).comp σ
      map_add' := fun a b => LinearMap.ext fun q => add_smul a b (σ q)
      map_smul' := fun a b => LinearMap.ext fun q => mul_smul a b (σ q) }

omit [Coalgebra F M] [GradedRing Agrade] in
@[simp] private theorem actionLift_tmul (σ : Q →ₗ[F] M) (a : A) (q : Q) :
    actionLift σ (a ⊗ₜ[F] q) = a • σ q := rfl

omit [IsScalarTower F A M] [Coalgebra F M] [GradedRing Agrade] in
private theorem quotient_smul_pos {i : ℕ} (hi : 0 < i) {a : A} (ha : a ∈ Agrade i) (m : M) :
    π (a • m) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i, hi, a, m, ha, rfl⟩)

include h in
omit [DirectSum.Decomposition Mgrade] in
private theorem quotient_smul (a : A) (m : M) : π (a • m) = ε a • π m := by
  classical
  obtain ⟨s, hs⟩ := sum_components Agrade a
  -- Check the action one homogeneous component at a time.
  have homogeneous (i : ℕ) (b : A) (hb : b ∈ Agrade i) : π (b • m) = ε b • π m := by
    cases i with
    | zero =>
        obtain ⟨c, rfl⟩ := h.algebra_zero b hb
        have hc : ε (algebraMap F A c) = c := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one]
        rw [hc, algebraMap_smul, map_smul]
    | succ i => rw [quotient_smul_pos (Nat.succ_pos _) hb, h.algebra_counit _ (Nat.succ_pos _) _ hb,
        zero_smul]
  conv_lhs => rw [← hs, Finset.sum_smul, map_sum]
  conv_rhs => rw [← hs, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => homogeneous i _ (component_mem Agrade i a)

include h in
omit [GradedRing Agrade] in
private theorem actionLift_surjective (σ : Q →ₗ[F] M) (hs : ∀ q, π (σ q) = q)
    (hg : ∀ n, ∀ q ∈ (Mgrade n).map π, σ q ∈ Mgrade n) :
    Function.Surjective (actionLift σ) := by
  classical
  let P := LinearMap.range (actionLift σ)
  have lift_mem (q : Q) : σ q ∈ P := ⟨1 ⊗ₜ[F] q, by simp⟩
  have homogeneous (n : ℕ) : ∀ m ∈ Mgrade n, m ∈ P := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m hm
      have diff_mem : m - σ (π m) ∈ positiveAction Agrade := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change π (m - σ (π m)) = 0
        rw [map_sub, hs, sub_self]
      have diff_degree : m - σ (π m) ∈ Mgrade n :=
        (Mgrade n).sub_mem hm (hg n _ ⟨m, hm, rfl⟩)
      have projected (x : M) (hx : x ∈ positiveAction Agrade) : component Mgrade n x ∈ P := by
        change x ∈ Submodule.span F _ at hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, hi, a, y, ha, rfl⟩ := hx
          obtain ⟨s, hy⟩ := sum_components Mgrade y
          rw [← hy, Finset.smul_sum, map_sum]
          apply P.sum_mem
          intro j _
          let z := component Mgrade j y
          have hz : z ∈ Mgrade j := component_mem Mgrade j y
          rw [component_eq (h.graded_smul i j a ha z hz)]
          split_ifs with hij
          · exact P.smul_mem a (ih j (by omega) z hz)
          · exact P.zero_mem
        | zero => simpa only [map_zero] using P.zero_mem
        | add x y _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
        | smul c x _ hx =>
          rw [map_smul, ← algebraMap_smul A]
          exact P.smul_mem (algebraMap F A c) hx
      have hd := projected _ diff_mem
      simp only [component_eq diff_degree, eq_self, ite_true] at hd
      simpa only [sub_add_cancel] using P.add_mem hd (lift_mem (π m))
  intro m
  obtain ⟨s, hm⟩ := sum_components Mgrade m
  have : m ∈ P := hm ▸ P.sum_mem (fun j (_ : j ∈ s) =>
    homogeneous j _ (component_mem Mgrade j m))
  exact this

omit [Coalgebra F M] in
@[simp] private theorem actionTensor_tmul (a : A) (m : M) :
    actionTensor (a ⊗ₜ[F] m) = a • m := rfl

include h in
omit [DirectSum.Decomposition Mgrade] in
private theorem projected_action (g : Q →ₗ[F] Q) (a : A) (m : M) :
    TensorProduct.map LinearMap.id (g ∘ₗ π) (δ (a • m)) =
      TensorProduct.map (Algebra.lsmul F F M a) (g ∘ₗ π) (δ m) := by
  classical
  let ra := Coalgebra.Repr.arbitrary F a
  let rm := Coalgebra.Repr.arbitrary F m
  have right_counit : ∑ i ∈ ra.index, ε (ra.right i) • ra.left i = a := by
    have hc := congrArg (TensorProduct.rid F A) (Coalgebra.sum_tmul_counit_eq ra)
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using hc
  calc
    _ = ∑ i ∈ ra.index, ∑ j ∈ rm.index,
          (ra.left i • rm.left j) ⊗ₜ[F] g (π (ra.right i • rm.right j)) := by
        rw [h.compatible, ← ra.eq, ← rm.eq]
        simp only [sum_tmul, tmul_sum, map_sum, TensorProduct.tensorTensorTensorComm_tmul,
          TensorProduct.map_tmul, actionTensor_tmul, id_apply, comp_apply]
        exact Finset.sum_comm
    _ = ∑ j ∈ rm.index, ∑ i ∈ ra.index,
          ((ε (ra.right i) • ra.left i) • rm.left j) ⊗ₜ[F] g (π (rm.right j)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [quotient_smul h, map_smul, tmul_smul, ← smul_tmul', ← smul_assoc]
        rfl
    _ = _ := by
        simp only [← sum_tmul, ← Finset.sum_smul, right_counit]
        rw [← rm.eq, map_sum]
        simp only [TensorProduct.map_tmul, Algebra.lsmul_apply, comp_apply]

private def quotientComponent (σ : Q →ₗ[F] M) (n : ℕ) : Q →ₗ[F] Q :=
  π ∘ₗ component Mgrade n ∘ₗ σ

omit [IsScalarTower F A M] [Coalgebra F M] [GradedRing Agrade] in
private theorem quotientComponent_eq (σ : Q →ₗ[F] M) (hs : ∀ q, π (σ q) = q)
    {k n : ℕ} {q : Q} (hq : σ q ∈ Mgrade k) :
    quotientComponent (Mgrade := Mgrade) σ n q = if k = n then q else 0 := by
  change π (component Mgrade n (σ q)) = _
  rw [component_eq hq]
  split_ifs <;> simp [hs]

include h in
omit [GradedRing Agrade] in
private theorem projected_comul (σ : Q →ₗ[F] M) (hs : ∀ q, π (σ q) = q)
    (hg : ∀ n, ∀ q ∈ (Mgrade n).map π, σ q ∈ Mgrade n)
    {k n : ℕ} (hkn : k ≤ n) {m : M} (hm : m ∈ Mgrade k) :
    TensorProduct.map LinearMap.id (quotientComponent (Mgrade := Mgrade) σ n ∘ₗ π) (δ m) =
      u ⊗ₜ[F] quotientComponent (Mgrade := Mgrade) σ n (π m) := by
  let g := quotientComponent (Mgrade := Mgrade) σ n ∘ₗ π
  let contract : M ⊗[F] M →ₗ[F] M := TensorProduct.lift (LinearMap.lsmul F M ∘ₗ ε)
  let left : M ⊗[F] M →ₗ[F] M ⊗[F] Q := TensorProduct.map LinearMap.id g
  let right : M ⊗[F] M →ₗ[F] M ⊗[F] Q := TensorProduct.mk F M Q u ∘ₗ g ∘ₗ contract
  have hl (t : M ⊗[F] M) (ht : t ∈ tensorDegree Mgrade k) : left t = right t := by
    change t ∈ Submodule.span F _ at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i, j, x, y, hij, hx, hy, rfl⟩ := ht
      change x ⊗ₜ[F] g y = u ⊗ₜ[F] g (ε x • y)
      rw [map_smul]
      by_cases hj : j = n
      · have hi : i = 0 := by omega
        obtain ⟨c, rfl⟩ := h.module_zero x (hi ▸ hx)
        rw [map_smul, h.unit_counit, smul_eq_mul, mul_one]
        exact TensorProduct.smul_tmul c u (g y)
      · have hy0 : g y = 0 := by
          change quotientComponent (Mgrade := Mgrade) σ n (π y) = 0
          simp only [quotientComponent_eq σ hs (hg j _ ⟨y, hy, rfl⟩), hj, ite_false]
        rw [hy0, smul_zero, tmul_zero, tmul_zero]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul c x _ hx => simp only [map_smul, hx]
  have hc : contract (δ m) = m :=
    DFunLike.congr_fun (Coalgebra.lift_lsmul_comp_counit_comp_comul (R := F) (A := M)) m
  have hh := hl (δ m) (h.module_comul k m hm)
  change left (δ m) = u ⊗ₜ[F] g (contract (δ m)) at hh
  rwa [hc] at hh

/-- Tensors generated by second factors of degree strictly less than the bound. -/
private def secondFiltration (σ : Q →ₗ[F] M) (n : ℕ) : Submodule F (A ⊗[F] Q) :=
  Submodule.span F {t | ∃ k < n, ∃ (a : A) (q : Q), σ q ∈ Mgrade k ∧ t = a ⊗ₜ[F] q}

omit [IsScalarTower F A M] [Coalgebra F M] [GradedRing Agrade] [DirectSum.Decomposition Mgrade] in
private theorem secondFiltration_mono (σ : Q →ₗ[F] M) :
    Monotone (secondFiltration (Mgrade := Mgrade) σ) := by
  intro n m hnm
  apply Submodule.span_mono
  rintro t ⟨k, hk, a, q, hq, rfl⟩
  exact ⟨k, lt_of_lt_of_le hk hnm, a, q, hq, rfl⟩

omit [IsScalarTower F A M] [Coalgebra F M] [GradedRing Agrade] in
private theorem secondFiltration_exhaustive (σ : Q →ₗ[F] M) (hs : ∀ q, π (σ q) = q)
    (hg : ∀ n, ∀ q ∈ (Mgrade n).map π, σ q ∈ Mgrade n)
    (t : A ⊗[F] Q) : ∃ n, t ∈ secondFiltration (Mgrade := Mgrade) σ n := by
  classical
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨max n m, Submodule.add_mem _
      (secondFiltration_mono σ (le_max_left n m) hn)
      (secondFiltration_mono σ (le_max_right n m) hm)⟩
  | tmul a q =>
    obtain ⟨s, hsum⟩ := sum_components Mgrade (σ q)
    have hq : (∑ j ∈ s, π (component Mgrade j (σ q))) = q := by
      rw [← map_sum, hsum, hs]
    refine ⟨s.sup (fun k => k) + 1, ?_⟩
    rw [← hq, tmul_sum]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.subset_span
      ⟨j, Nat.lt_succ_of_le (Finset.le_sup (f := fun k : ℕ => k) hj), a, _,
        hg j _ ⟨_, component_mem Mgrade j (σ q), rfl⟩, rfl⟩

include h in
private theorem actionLift_injective (σ : Q →ₗ[F] M) (hs : ∀ q, π (σ q) = q)
    (hg : ∀ n, ∀ q ∈ (Mgrade n).map π, σ q ∈ Mgrade n)
    (hu : Function.Injective (fun a : A => a • u)) :
    Function.Injective (actionLift σ) := by
  classical
  let orbit : A →ₗ[F] M := (Algebra.lsmul F F M).toLinearMap.flip u
  have horbit : Function.Injective (TensorProduct.map orbit (LinearMap.id : Q →ₗ[F] Q)) := by
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective orbit
      ((LinearMap.ker_eq_bot (f := orbit)).mpr hu)
    apply Function.LeftInverse.injective (g := TensorProduct.map r LinearMap.id)
    intro x
    rw [TensorProduct.map_map, hr, id_comp, TensorProduct.map_id, id_apply]
  have bounded (n : ℕ) (x : A ⊗[F] Q) (hx : x ∈ secondFiltration (Mgrade := Mgrade) σ n)
      (hz : actionLift σ x = 0) : x = 0 := by
    induction n generalizing x with
    | zero =>
      have hzero : secondFiltration (Mgrade := Mgrade) σ 0 ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro t ⟨k, hk, a, q, hq, rfl⟩
        omega
      exact (Submodule.mem_bot F).mp (hzero hx)
    | succ n ih =>
      let g := quotientComponent (Mgrade := Mgrade) σ n
      let slice : A ⊗[F] Q →ₗ[F] A ⊗[F] Q := TensorProduct.map LinearMap.id g
      let folded : A ⊗[F] Q →ₗ[F] M ⊗[F] Q :=
        TensorProduct.map LinearMap.id (g ∘ₗ π) ∘ₗ δ ∘ₗ (actionLift σ).restrictScalars F
      let diagonal : A ⊗[F] Q →ₗ[F] M ⊗[F] Q :=
        TensorProduct.map orbit LinearMap.id ∘ₗ slice
      -- At the top second degree the diagonal is the orbit tensor the identity.
      have hdiag : secondFiltration (Mgrade := Mgrade) σ (n + 1) ≤
          LinearMap.ker (folded - diagonal) := by
        apply Submodule.span_le.mpr
        rintro t ⟨k, hk, a, q, hq, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
        change TensorProduct.map LinearMap.id (g ∘ₗ π) (δ (a • σ q)) =
          diagonal (a ⊗ₜ[F] q)
        rw [projected_action h]
        have hcomp :
            TensorProduct.map (Algebra.lsmul F F M a) (g ∘ₗ π) (δ (σ q)) =
              TensorProduct.map (Algebra.lsmul F F M a) (LinearMap.id : Q →ₗ[F] Q)
                (TensorProduct.map LinearMap.id (g ∘ₗ π) (δ (σ q))) := by
          simpa only [comp_id, id_comp] using
            (TensorProduct.map_map (Algebra.lsmul F F M a) (LinearMap.id : Q →ₗ[F] Q)
              LinearMap.id (g ∘ₗ π) (δ (σ q))).symm
        rw [hcomp, projected_comul h σ hs hg (show k ≤ n by omega) hq, hs,
          TensorProduct.map_tmul]
        rfl
      have hslice : slice x = 0 := by
        have eq := LinearMap.mem_ker.mp (hdiag hx)
        rw [LinearMap.sub_apply, sub_eq_zero] at eq
        have hz' : folded x = 0 := by
          change TensorProduct.map LinearMap.id (g ∘ₗ π) (δ (actionLift σ x)) = 0
          rw [hz, map_zero, map_zero]
        apply horbit
        rw [map_zero, ← show folded x = TensorProduct.map orbit LinearMap.id (slice x) from eq,
          hz']
      -- Removing the degree-n projection lowers the bound by one.
      have hdrop : secondFiltration (Mgrade := Mgrade) σ (n + 1) ≤
          (secondFiltration (Mgrade := Mgrade) σ n).comap (LinearMap.id - slice) := by
        apply Submodule.span_le.mpr
        rintro t ⟨k, hk, a, q, hq, rfl⟩
        change a ⊗ₜ[F] q - a ⊗ₜ[F] g q ∈ secondFiltration (Mgrade := Mgrade) σ n
        change a ⊗ₜ[F] q - a ⊗ₜ[F] (quotientComponent (Mgrade := Mgrade) σ n q) ∈ _
        rw [quotientComponent_eq σ hs hq]
        split_ifs with hkn
        · rw [sub_self]
          exact Submodule.zero_mem _
        · rw [tmul_zero, sub_zero]
          exact Submodule.subset_span ⟨k, by omega, a, q, hq, rfl⟩
      have hbelow := hdrop hx
      change x - slice x ∈ secondFiltration (Mgrade := Mgrade) σ n at hbelow
      rw [hslice, sub_zero] at hbelow
      exact ih x hbelow hz
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  obtain ⟨n, hn⟩ := secondFiltration_exhaustive σ hs hg x
  exact bounded n x hn (LinearMap.mem_ker.mp hx)

/-- The graded coalgebra argument gives the free-module isomorphism for
any homogeneous section of the indecomposable quotient. -/
theorem freeModule : FreeModuleStatement := by
  intro A M _ _ _ _ _ _ _ Agrade Mgrade _ _ u h hu σ hs hg
  let e := LinearEquiv.ofBijective (actionLift σ)
    ⟨actionLift_injective h σ hs hg hu, actionLift_surjective h σ hs hg⟩
  exact ⟨e, fun a q => actionLift_tmul σ a q⟩

end

end JointGeometry.GradedModule
