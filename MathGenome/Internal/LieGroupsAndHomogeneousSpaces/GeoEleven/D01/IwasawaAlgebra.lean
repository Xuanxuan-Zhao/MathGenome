import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.RestrictedRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IwasawaAlgebra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.CompactlyGenerated.Basic

/-! The positive restricted-root subspace and the linear Iwasawa decomposition. -/

namespace GeoEleven.D01.IwasawaAlgebra

open CartanData CartanAlgebra RestrictedRootDefs RestrictedRoots
open Specs.GeoEleven.D01.IwasawaAlgebra
open Specs.GeoEleven.D01.CartanData (normedAddCommGroup innerProductSpace)

universe u

abbrev positiveSubspace : PositiveSubspaceType.{u} := positiveSubspaceValue

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]
variable {a : Submodule ℝ L}

private theorem weight_le_positive {H₀ : a} {χ : a →ₗ[ℝ] ℝ} (hχ : 0 < χ H₀) :
    rootSpace L a χ ≤ positiveSubspace L a H₀ :=
  le_iSup (fun ψ : {ψ : a →ₗ[ℝ] ℝ // 0 < ψ H₀} => rootSpace L a ψ) ⟨χ, hχ⟩

private theorem disjoint_weight_sums [FiniteDimensional ℝ L] (d : Data L) (ha : isMaximalAbelian L d a)
    {s t : Set (a →ₗ[ℝ] ℝ)} (hst : Disjoint s t) :
    Disjoint (⨆ χ : s, rootSpace L a χ) (⨆ χ : t, rootSpace L a χ) := by
  classical
  rw [iSup_subtype, iSup_subtype]
  exact (rootSpace_directSum L d a ha).submodule_iSupIndep.disjoint_biSup_biSup hst

private theorem a_le_zero [FiniteDimensional ℝ L] (d : Data L) (ha : isMaximalAbelian L d a) :
    a ≤ rootSpace L a 0 :=
  calc
    a = rootSpace L a 0 ⊓ p L d := (zero_rootSpace L d a ha).1.symm
    _ ≤ rootSpace L a 0 := inf_le_left

theorem positive_independent : PositiveIndependent.{u} := by
  classical
  intro L _ _ _ d a ha H₀ _
  exact (rootSpace_directSum L d a ha).submodule_iSupIndep.comp Subtype.val_injective

theorem linear_decomposition : LinearDecomposition.{u} := by
  classical
  intro L _ _ _ d a ha H₀ hreg
  let n := positiveSubspace L a H₀
  let pos : Set (a →ₗ[ℝ] ℝ) := {χ | 0 < χ H₀}
  let nonneg : Set (a →ₗ[ℝ] ℝ) := {χ | 0 ≤ χ H₀}
  let neg : Set (a →ₗ[ℝ] ℝ) := {χ | χ H₀ < 0}
  let U := ⨆ χ : nonneg, rootSpace L a χ
  let V := ⨆ χ : neg, rootSpace L a χ
  have haU : a ≤ U := (a_le_zero d ha).trans
    (le_iSup (fun χ : nonneg => rootSpace L a χ) ⟨0, by simp [nonneg]⟩)
  have hnU : n ≤ U := iSup_le fun χ : pos =>
    le_iSup (fun ψ : nonneg => rootSpace L a ψ) ⟨χ, le_of_lt (show 0 < χ.val H₀ from χ.2)⟩
  have hUV : Disjoint U V := disjoint_weight_sums d ha
    (Set.disjoint_left.mpr fun χ (hp : 0 ≤ χ H₀) (hm : χ H₀ < 0) => hm.not_ge hp)
  have htheta {χ : a →ₗ[ℝ] ℝ} {x : L} (hx : x ∈ rootSpace L a χ) :
      d.theta x ∈ rootSpace L a (-χ) := by
    change d.theta x ∈ Specs.GeoEleven.D01.RestrictedRootDefs.rootSpaceValue L a (-χ)
    rw [← theta_rootSpace L d a ha χ]
    exact ⟨x, hx, rfl⟩
  have hθn : n ≤ V.comap d.theta.toLinearEquiv.toLinearMap := by
    apply iSup_le
    intro χ
    exact fun x hx => (le_iSup (fun ψ : neg => rootSpace L a ψ)
      ⟨-χ, by simpa [neg] using neg_neg_of_pos χ.2⟩) (htheta hx)
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · exact (disjoint_weight_sums d ha (s := {0}) (t := pos)
      (Set.disjoint_left.mpr fun χ hχ (hp : 0 < χ H₀) => by
        have : χ = 0 := hχ
        simp [this] at hp)).mono_left
          ((a_le_zero d ha).trans (le_iSup (fun χ : ({0} : Set (a →ₗ[ℝ] ℝ)) =>
            rootSpace L a χ) ⟨0, rfl⟩))
  · apply Submodule.disjoint_def.mpr
    intro z hz hzan
    change z ∈ a ⊔ n at hzan
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hzan
    have hfix := (mem_k_iff d).mp hz
    rw [map_add, (mem_p_iff d).mp (ha.1 hx)] at hfix
    have hyU : d.theta y ∈ U := by
      rw [show d.theta y = x + y + x by rw [← hfix]; abel]
      exact U.add_mem (U.add_mem (haU hx) (hnU hy)) (haU hx)
    have hy0 : y = 0 := d.theta.injective
      ((Submodule.disjoint_def.mp hUV _ hyU (hθn hy)).trans (map_zero d.theta).symm)
    subst y
    rw [add_zero] at hz ⊢
    exact Submodule.disjoint_def.mp (eigenspaces_complementary d).disjoint _ hz (ha.1 hx)
  · rw [codisjoint_iff, eq_top_iff, ← (rootSpace_directSum L d a ha).submodule_iSup_eq_top]
    apply iSup_le
    intro χ
    change rootSpace L a χ ≤ k L d ⊔ (a ⊔ n)
    by_cases hχ : χ = 0
    · subst χ
      change Specs.GeoEleven.D01.RestrictedRootDefs.rootSpaceValue L a 0 ≤ _
      rw [← (zero_rootSpace L d a ha).2.2]
      exact sup_le (le_sup_left.trans le_sup_right) (inf_le_left.trans le_sup_left)
    · by_cases hb : rootSpace L a χ = ⊥
      · rw [hb]
        exact bot_le
      have hval := hreg χ ⟨hχ, hb⟩
      rcases lt_or_gt_of_ne hval with hneg | hpos
      · intro x hx
        have hsum : x + d.theta x ∈ k L d := (mem_k_iff d).mpr (by
          rw [map_add, d.involutive, add_comm])
        have hθx : d.theta x ∈ n := weight_le_positive
          (by simpa using neg_pos.mpr hneg) (htheta hx)
        exact Submodule.mem_sup.mpr ⟨x + d.theta x, hsum, -d.theta x,
          (le_sup_right : n ≤ a ⊔ n) (n.neg_mem hθx), by abel⟩
      · exact (weight_le_positive hpos).trans (le_sup_right.trans le_sup_right)

private theorem map_positive_le (H₀ : a) (f : L →ₗ[ℝ] L) (q : Submodule ℝ L)
    (h : ∀ χ : a →ₗ[ℝ] ℝ, 0 < χ H₀ → rootSpace L a χ ≤ q.comap f) :
    positiveSubspace L a H₀ ≤ q.comap f :=
  iSup_le fun χ => h χ χ.2

theorem normalizes_positive : NormalizesPositive.{u} := by
  intro L _ _ _ d a ha H₀ _ x hx y hy
  exact map_positive_le H₀ (LieAlgebra.ad ℝ L x) (positiveSubspace L a H₀)
    (fun χ hχ z hz => by
      change ⁅x, z⁆ ∈ positiveSubspace L a H₀
      rw [mem_rootSpace.mp hz ⟨x, hx⟩]
      exact (positiveSubspace L a H₀).smul_mem _ (weight_le_positive hχ hz)) hy

private theorem positive_lie_mem [FiniteDimensional ℝ L] (d : Data L) (ha : isMaximalAbelian L d a)
    {H₀ : a} {x y : L} (hx : x ∈ positiveSubspace L a H₀)
    (hy : y ∈ positiveSubspace L a H₀) : ⁅x, y⁆ ∈ positiveSubspace L a H₀ := by
  let n := positiveSubspace L a H₀
  have h : n ≤ n.comap (-LieAlgebra.ad ℝ L y) := by
    apply map_positive_le
    intro χ hχ z hz
    change (-⁅y, z⁆) ∈ n
    rw [lie_skew]
    exact map_positive_le H₀ (LieAlgebra.ad ℝ L z) n
      (fun ψ hψ w hw => weight_le_positive (by
        rw [LinearMap.add_apply]
        exact add_pos hχ hψ) (bracket_rootSpace L d a ha χ ψ z w hz hw)) hy
  simpa only [lie_skew x y] using (show -⁅y, x⁆ ∈ n from h hx)

theorem ordered_joint_basis : OrderedJointBasis.{u} := by
  classical
  intro L _ _ _ d a ha H₀ _
  let := normedAddCommGroup d
  let := innerProductSpace d
  let W := rootSpace L a
  have hi : DirectSum.IsInternal W := rootSpace_directSum L d a ha
  let S : Set (a →ₗ[ℝ] ℝ) := {χ | W χ ≠ ⊥}
  let _ : Fintype S := (Submodule.finite_ne_bot_of_iSupIndep hi.submodule_iSupIndep).fintype
  let V (χ : S) := W χ
  have hV : DirectSum.IsInternal V := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact hi.submodule_iSupIndep.comp Subtype.val_injective
    · rw [eq_top_iff, ← hi.submodule_iSup_eq_top]
      apply iSup_le
      intro χ
      by_cases hχ : W χ = ⊥
      · rw [hχ]
        exact bot_le
      · exact le_iSup V ⟨χ, hχ⟩
  have horth : OrthogonalFamily ℝ (fun χ => V χ) (fun χ => (V χ).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro χ ψ hne x hx y hy
    exact rootSpace_orthogonal L d a ha (Ne.symm (Subtype.val_injective.ne hne)) y hy x hx
  let m := Module.finrank ℝ L
  let b₀ := hV.subordinateOrthonormalBasis (n := m) rfl horth
  let χ₀ (i : Fin m) : a →ₗ[ℝ] ℝ :=
    (hV.subordinateOrthonormalBasisIndex (n := m) rfl i horth).val
  let f : Fin m → ℝ := fun i => -(χ₀ i H₀)
  let σ := Tuple.sort f
  let b := b₀.reindex σ.symm
  let χ := χ₀ ∘ σ
  have hb (i : Fin m) : b i ∈ W (χ i) := by
    simpa [b, χ, b₀, χ₀, V] using hV.subordinateOrthonormalBasis_subordinate rfl (σ i) horth
  have hs : Antitone (fun i => χ i H₀) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort f hij)
  refine ⟨b.toBasis, χ, ?_, hb, hs, ?_⟩
  · intro i j
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · intro x hx i j hij
    let q := LinearMap.ker ((b.toBasis.coord i).comp (-LieAlgebra.ad ℝ L (b j)))
    have hle : positiveSubspace L a H₀ ≤ q := by
      apply iSup_le
      intro ψ z hz
      have hψ : 0 < ψ.val H₀ := ψ.2
      change b.toBasis.repr (-⁅b j, z⁆) i = 0
      rw [lie_skew]
      have hzj := bracket_rootSpace L d a ha ψ (χ j) z (b j) hz (hb j)
      have hne : χ i ≠ ψ + χ j := by
        intro heq
        have hvalue := hs hij
        change χ i H₀ ≤ χ j H₀ at hvalue
        rw [heq, LinearMap.add_apply] at hvalue
        linarith
      rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      exact rootSpace_orthogonal L d a ha hne (b i) (hb i) _ hzj
    have hz : b.toBasis.repr (-⁅b j, x⁆) i = 0 := hle hx
    change b.toBasis.repr ⁅x, b j⁆ i = 0
    simpa only [lie_skew x (b j)] using hz

theorem nilpotent_positive : NilpotentPositive.{u} := by
  classical
  intro L _ _ _ d a ha H₀ hreg
  let n : LieSubalgebra ℝ L :=
    { toSubmodule := positiveSubspace L a H₀
      lie_mem' := positive_lie_mem d ha }
  refine ⟨n, rfl, ?_⟩
  obtain ⟨b, χ, _, _, _, htri⟩ := ordered_joint_basis L d a ha H₀ hreg
  let m := Module.finrank ℝ L
  let C := LieModule.lowerCentralSeries ℝ n n
  -- Each successive bracket loses at least one possible coordinate at the end of the basis.
  have hvanish (r : ℕ) (i : Fin m) (hi : m ≤ r + i.val) :
      ∀ z ∈ C r, b.repr (z : L) i = 0 := by
    induction r generalizing i with
    | zero =>
        omega
    | succ r ih =>
        let f : n →ₗ[ℝ] ℝ := (b.coord i).comp n.toSubmodule.subtype
        have hle : (C (r + 1)).toSubmodule ≤ LinearMap.ker f := by
          change (LieModule.lowerCentralSeries ℝ n n (r + 1)).toSubmodule ≤ _
          rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
          apply Submodule.span_le.mpr
          rintro _ ⟨x, -, y, hy, rfl⟩
          change b.repr ⁅(x : L), (y : L)⁆ i = 0
          let g : L →ₗ[ℝ] ℝ := (b.coord i).comp (LieAlgebra.ad ℝ L (x : L))
          change g (y : L) = 0
          conv_lhs => rw [← b.sum_repr (y : L)]
          rw [map_sum]
          apply Finset.sum_eq_zero
          intro j _
          rw [map_smul]
          by_cases hji : j ≤ i
          · have hg : g (b j) = 0 := htri x x.2 i j hji
            rw [hg, smul_zero]
          · rw [ih j (by
                have : i.val < j.val := lt_of_not_ge hji
                omega) y hy, zero_smul]
        exact fun z hz => hle hz
  refine (LieModule.isNilpotent_iff ℝ n n).2 ⟨m, le_antisymm ?_ bot_le⟩
  intro z hz
  rw [LieSubmodule.mem_bot]
  apply Subtype.ext
  change (z : L) = 0
  apply b.repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  exact hvanish m i (by omega) z hz

end GeoEleven.D01.IwasawaAlgebra
