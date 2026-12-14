import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RefinementPrepare
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.State
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalModels
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalProduct
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalPullback
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import Batteries.Tactic.OpenPrivate

open scoped Topology Matrix Manifold ContDiff

namespace LocalUniformity.RefinementPrepare

open StateSpec FiberSpec VerticalProductSpec MiddleGluingSpec RefinementPrepareSpec

universe u v
noncomputable section
section GradedImage

open MiddleGluingSpec

variable {N R : NilpotentLieGroup.{u,v}} {k : ℕ}
    {F : FilteredLieGroup N k} {F' : FilteredLieGroup R k}

/-- The graded image uses the image of each source coefficient space. -/
noncomputable def gradedImage (B : GradedSubgroup F) (L : N.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    (hL : ∀ i z, z ∈ F.lieLayer i → L z ∈ F'.lieLayer i) : GradedSubgroup F' where
  space i := (B.space i).map L.toLinearMap
  layer_le i := by
    rintro _ ⟨x, hx, rfl⟩
    exact hL i x (B.layer_le i hx)
  decreasing := fun _ _ hij => Submodule.map_mono (B.decreasing hij)
  bracket_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨⁅x, y⁆, B.bracket_mem hx hy, L.map_lie x y⟩

/-- A polynomial in the graded image has an adapted lift whose coefficients
belong to the original middle spaces. -/
theorem gradedImage_contains_iff
    (B : GradedSubgroup F) (L : N.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    (hL : ∀ i z, z ∈ F.lieLayer i → L z ∈ F'.lieLayer i)
    (π : N.G →* R.G) (hexp : ∀ z, π (N.exp z) = R.exp (L z)) (g : ℝ → R.G) :
    (gradedImage B L hL).Contains g ↔
      ∃ g₀ : ℝ → N.G, B.Contains g₀ ∧ ∀ t, π (g₀ t) = g t := by
  constructor
  · rintro ⟨X, hX, hEval⟩
    have h (i : Fin (k + 1)) : ∃ z ∈ B.space i, L z = X i := hX i
    choose Z hZ hLZ using h
    refine ⟨fun t => N.exp (∑ i : Fin (k + 1), t ^ i.val • Z i),
      ⟨Z, hZ, fun _ => rfl⟩, ?_⟩
    intro t
    rw [hexp, hEval]
    congr 1
    change L.toLinearMap (∑ i : Fin (k + 1), t ^ i.val • Z i) = _
    simp [map_sum, hLZ]
  · rintro ⟨g₀, ⟨Z, hZ, hEval⟩, hg⟩
    refine ⟨fun i => L (Z i), fun i => ⟨Z i, hZ i, rfl⟩, ?_⟩
    intro t
    rw [← hg, hEval, hexp]
    congr 1
    change L.toLinearMap (∑ i : Fin (k + 1), t ^ i.val • Z i) = _
    simp [map_sum]

end GradedImage

open private entryHeight_sum_mul basis_equivFun_symm_single
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

/-- Pull a bounded basis of the image subspace back through the intrinsic
coordinates of the state. The bound uses a rational left inverse. -/
theorem pullbackSubspaceBasis {N H : NilpotentLieGroup.{u,v}} {d e n M : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (D : Module.Basis (Fin e) ℝ H.Algebra)
    (J : H.Algebra →ₗ[ℝ] N.Algebra) (hJ : Function.Injective J)
    (W : Submodule ℝ H.Algebra) (V : Submodule ℝ N.Algebra)
    (hW : W.map J = V) (a : Module.Basis (Fin n) ℝ V) (hM : 1 ≤ M)
    (hD : ∀ i j, RationalEntryHeightAtMost (B.repr (J (D i)) j) M)
    (ha : ∀ i j, RationalEntryHeightAtMost (B.repr (a i : N.Algebra) j) M) :
    let U := max M (RationalOpsSpec.inverseBound e M)
    ∃ b : Module.Basis (Fin n) ℝ W,
      ∀ i j, RationalEntryHeightAtMost (D.repr (b i : H.Algebra) j)
        (RationalOpsSpec.sumBound d (U * U) : ℕ) := by
  let L := B.equivFun.toLinearMap.comp (J.comp D.equivFun.symm.toLinearMap)
  have hL : Function.Injective L :=
    B.equivFun.injective.comp (hJ.comp D.equivFun.symm.injective)
  have hEntry (i j) : RationalEntryHeightAtMost (L (Pi.single j 1) i) M := by
    change RationalEntryHeightAtMost (B.repr (J (D.equivFun.symm (Pi.single j 1))) i) M
    rw [basis_equivFun_symm_single]
    exact hD j i
  obtain ⟨L', hInv, hL'⟩ := GridsInducedCoordinates.bounded_coordinate_leftInverse L hL hM hEntry
  subst V
  let E := Submodule.equivMapOfInjective J hJ W
  let b := a.map E.symm
  refine ⟨b, ?_⟩
  intro i j
  have hLift : J (b i : H.Algebra) = (a i : N.Algebra) := by
    exact Submodule.map_equivMapOfInjective_symm_apply J hJ W (a i)
  have hCoords : D.equivFun (b i : H.Algebra) = L' (B.equivFun (a i : N.Algebra)) := by
    have hEq := hInv (D.equivFun (b i : H.Algebra))
    have hComp : L (D.equivFun (b i : H.Algebra)) = B.equivFun (a i : N.Algebra) := by
      change B.equivFun (J (D.equivFun.symm (D.equivFun (b i : H.Algebra)))) = _
      rw [LinearEquiv.symm_apply_apply, hLift]
    rwa [hComp, eq_comm] at hEq
  have hSum : D.repr (b i : H.Algebra) j =
      ∑ l, B.repr (a i : N.Algebra) l * L' (Pi.single l 1) j := by
    change D.equivFun (b i : H.Algebra) j = _
    rw [hCoords]
    have hVector : (∑ l, B.repr (a i : N.Algebra) l • Pi.single l (1 : ℝ)) =
        B.equivFun (a i : N.Algebra) := by
      ext l
      simp [Pi.single_apply]
    conv_lhs => rw [← hVector]
    simp [map_sum]
  let U := max M (RationalOpsSpec.inverseBound e M)
  have hMU : (M : ℝ) ≤ U := by exact_mod_cast (le_max_left M _)
  have hIU : (RationalOpsSpec.inverseBound e M : ℝ) ≤ U := by
    exact_mod_cast (le_max_right M (RationalOpsSpec.inverseBound e M))
  rw [hSum]
  apply entryHeight_sum_mul (hM.trans (le_max_left M _))
  · intro l
    obtain ⟨q, hq, hb⟩ := ha i l
    exact ⟨q, hq, hb.trans hMU⟩
  · intro l
    obtain ⟨q, hq, hb⟩ := hL' j l
    exact ⟨q, hq, hb.trans hIU⟩

/-- The linear image of an exponential preimage is the exponential preimage
of the corresponding subgroup image. -/
theorem map_exponentialPreimage {H H' : NilpotentLieGroup.{u,v}}
    {K' : Subgroup H'.G} (f : H'.G →* H.G) (J : H'.Algebra →ₗ[ℝ] H.Algebra)
    (hexp : ∀ z, H.exp (J z) = f (H'.exp z)) (W' : Submodule ℝ H'.Algebra)
    (hW' : (W' : Set H'.Algebra) = H'.exp ⁻¹' (K' : Set H'.G))
    (hinj : Function.Injective H.exp) (hsurj' : Function.Surjective H'.exp) :
    (W'.map J : Set H.Algebra) = H.exp ⁻¹' (K'.map f : Set H.G) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hx
    have hz' : z ∈ (W' : Set H'.Algebra) := hz
    rw [hW'] at hz'
    exact ⟨H'.exp z, hz', (hexp z).symm⟩
  · intro x hx
    obtain ⟨g, hg, hfg⟩ := hx
    obtain ⟨z, rfl⟩ := hsurj' g
    have hJ : J z = x := hinj ((hexp z).trans hfg)
    exact Submodule.mem_map.mpr ⟨z, by
      change z ∈ (W' : Set H'.Algebra)
      rw [hW']
      exact hg, hJ⟩

/-- Convert the ambient height bound on the old kernel into a height bound
in the intrinsic coordinates supplied by the vertical factorization. -/
theorem boundedOldKernelBasis {G : NilpotentLieGroup.{u,v}} {k d Q₀ : ℕ}
    {X : FilteredNilmanifold G k} {T : TranslatedGrids}
    {B : AdaptedIntegralBasis X d} {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
    (A : Family T B F a Q₀)
    {e M : ℕ} (D : Module.Basis (Fin e) ℝ A.model.H.Algebra)
    (J : A.model.H.Algebra →ₗ[ℝ] G.Algebra) (hJ : Function.Injective J)
    (hexp : ∀ z, G.exp (J z) = A.model.incl (A.model.H.exp z))
    (W : Submodule ℝ A.model.H.Algebra)
    (hW : (W : Set A.model.H.Algebra) = A.model.H.exp ⁻¹'
      (A.K : Set A.model.H.G))
    (hinj : Function.Injective G.exp) (hsurj : Function.Surjective A.model.H.exp)
    (hM : 1 ≤ M) (hOld : Q₀ ≤ M)
    (hD : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (D i)) j) M) :
    let U := max M (RationalOpsSpec.inverseBound e M)
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ W),
      ∀ i j, RationalEntryHeightAtMost (D.repr (b i : A.model.H.Algebra) j)
        (RationalOpsSpec.sumBound d (U * U) : ℕ) := by
  obtain ⟨_, V, n, a, hV, ha⟩ := A.heightK
  have hMap : W.map J = V := SetLike.coe_injective
    ((map_exponentialPreimage A.model.incl J hexp W hW hinj hsurj).trans hV.symm)
  have ha' (i j) : RationalEntryHeightAtMost (B.basis.repr (a i : G.Algebra) j) M := by
    obtain ⟨q, hq, hb⟩ := ha i j
    exact ⟨q, hq, hb.trans (by exact_mod_cast hOld)⟩
  obtain ⟨b, hb⟩ := pullbackSubspaceBasis B.basis D J hJ W V hMap a hM hD ha'
  exact ⟨n, b, hb⟩

open private coordinatesOfLinearMap coordinatesOfLinearMap_norm repr_map_eq_sum
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ShiftedTest

/-- One bounded rational matrix controls both the operator norm and the common
denominator for its action on polynomial coefficients. -/
theorem rationalLinearBounds {N R : NilpotentLieGroup.{u,v}} {d e M : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (D : Module.Basis (Fin e) ℝ R.Algebra)
    (L : N.Algebra →ₗ[ℝ] R.Algebra) (hM : 1 ≤ M)
    (hEntry : ∀ i j, RationalEntryHeightAtMost (D.repr (L (B i)) j) M) :
    (∀ z, ‖fun i => D.repr (L z) i‖ ≤ ((d : ℝ) * M) * ‖fun i => B.repr z i‖) ∧
    ∃ c : ℕ, 0 < c ∧ c ≤ M ^ (d * e) ∧
      ∀ (q : ℕ) z, (∀ j, ∃ n : ℤ, (q : ℝ) * B.repr z j = n) →
        ∀ j, ∃ n : ℤ, ((c * q : ℕ) : ℝ) * D.repr (L z) j = n := by
  constructor
  · intro z
    have h := (coordinatesOfLinearMap B D L).le_opNorm (B.equivFun z)
    change ‖fun i => D.repr (L (B.equivFun.symm (B.equivFun z))) i‖ ≤ _ at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (coordinatesOfLinearMap_norm B D L hEntry) (norm_nonneg _))
  · choose a ha haM using hEntry
    let A (p : Fin d × Fin e) : ℚ := a p.1 p.2
    have hA (p : Fin d × Fin e) : (A p).den ≤ M := by
      have hb : rationalHeight (A p) ≤ M := by exact_mod_cast haM p.1 p.2
      exact (le_max_right _ _).trans hb
    obtain ⟨c, hcM, hc, hClear⟩ := RationalOps.commonDenominator A M hM hA
    choose Z hZ using hClear
    let L' := D.equivFun.toLinearMap.comp (L.comp B.equivFun.symm.toLinearMap)
    have hMatrix (x : Fin d → ℝ) (j : Fin e) :
        (c : ℝ) * L' x j = ∑ i, (Z (i, j) : ℝ) * x i := by
      change (c : ℝ) * D.repr (L (B.equivFun.symm x)) j = _
      rw [repr_map_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hz : (A (i, j) : ℝ) = (Z (i, j) : ℝ) / (c : ℝ) := by exact_mod_cast hZ (i, j)
      have hEntry' : D.repr (L (B i)) j = (Z (i, j) : ℝ) / (c : ℝ) :=
        (ha i j).symm.trans hz
      change (c : ℝ) * ((B.equivFun (B.equivFun.symm x)) i * D.repr (L (B i)) j) = _
      rw [LinearEquiv.apply_symm_apply, hEntry']
      field_simp
    refine ⟨c, hc, by simpa using hcM, ?_⟩
    intro q z hz
    have hGrid := GridsInducedCoordinates.map_outerGrid (m := q) L' (fun j i => Z (i, j))
      hMatrix (a := B.equivFun z) hz
    change ∀ j, ∃ n : ℤ,
      ((c * q : ℕ) : ℝ) * D.repr (L (B.equivFun.symm (B.equivFun z))) j = n at hGrid
    simpa only [LinearEquiv.symm_apply_apply] using hGrid

section ProjectPolynomials

variable {N R : NilpotentLieGroup.{u,v}} {k d e : ℕ}
    {X : FilteredNilmanifold N k} {Y : FilteredNilmanifold R k}
    (π : N.G →* R.G) (L : N.Algebra →ₗ[ℝ] R.Algebra)
    (hexp : ∀ z, π (N.exp z) = R.exp (L z))
    (hLayer : ∀ i z, z ∈ X.lieLayer i → L z ∈ Y.lieLayer i)

include hexp hLayer in
/-- Map an adapted polynomial into the quotient using the actual image layers. -/
theorem projectAdaptedPolynomial {g : ℝ → N.G} (hg : X.IsAdapted g) :
    Y.IsAdapted (fun t => π (g t)) := by
  obtain ⟨p, rfl⟩ := hg
  refine ⟨⟨fun i => L (p.coefficient i), fun i => hLayer i _ (p.mem_layer i)⟩, ?_⟩
  funext t
  simp [FilteredLieGroup.AdaptedPolynomial.eval, hexp, map_sum]

include hexp in
private theorem log_project (g : N.G) : R.log (π g) = L (N.log g) := by
  conv_lhs => rw [← (Bch.diffeomorphism N).2.1 g]
  rw [hexp, (Bch.diffeomorphism R).1]

include hexp hLayer

/-- A bounded coordinate projection carries the normalized smooth coefficient
bound to the image. -/
theorem projectSmoothPolynomial (B : AdaptedIntegralBasis X d)
    (D : AdaptedIntegralBasis Y e) {g : ℝ → N.G} {J : ShortInterval} {M Q₀ : ℝ}
    (hNorm : ∀ z, ‖fun i => D.basis.repr (L z) i‖ ≤ M * ‖fun i => B.basis.repr z i‖)
    (hM : 0 ≤ M) (hg : B.smoothOn g J Q₀) :
    D.smoothOn (fun t => π (g t)) J (M * Q₀) := by
  obtain ⟨hg, hJ, X₀, hX₀, hLog⟩ := hg
  refine ⟨projectAdaptedPolynomial π L hexp hLayer hg, hJ, fun i => L (X₀ i),
    fun i => (hNorm (X₀ i)).trans (mul_le_mul_of_nonneg_left (hX₀ i) hM), ?_⟩
  intro t
  rw [log_project π L hexp, hLog]
  simp [map_sum]

/-- A denominator clearing matrix carries rational coefficients to rational
coefficients without imposing any bound on the numerators. -/
theorem projectRationalPolynomial (B : AdaptedIntegralBasis X d)
    (D : AdaptedIntegralBasis Y e) {g : ℝ → N.G} {Q₀ : ℝ} {c : ℕ} (hc : 0 < c)
    (hClear : ∀ (q : ℕ) z, (∀ j, ∃ n : ℤ, (q : ℝ) * B.basis.repr z j = n) →
      ∀ j, ∃ n : ℤ, ((c * q : ℕ) : ℝ) * D.basis.repr (L z) j = n)
    (hg : B.denominatorAtMost g Q₀) :
    D.denominatorAtMost (fun t => π (g t)) ((c : ℝ) * Q₀) := by
  obtain ⟨hg, q, hq, hqQ, X₀, hX₀, hLog⟩ := hg
  refine ⟨projectAdaptedPolynomial π L hexp hLayer hg, c * q, Nat.mul_pos hc hq, ?_,
    fun i => L (X₀ i), fun i => hClear q (X₀ i) (hX₀ i), ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hqQ (Nat.cast_nonneg c)
  · intro t
    rw [log_project π L hexp, hLog]
    simp [map_sum]

end ProjectPolynomials
local instance productCharts (G H : NilpotentLieGroup.{u,v}) :
    ChartedSpace (G.Model × H.Model) (G.G × H.G) :=
  prodChartedSpace G.Model G.G H.Model H.G

local instance productLieGroup (G H : NilpotentLieGroup.{u,v}) :
    LieGroup (𝓘(ℝ, G.Model × H.Model)) (minSmoothness ℝ 3) (G.G × H.G) := by
  let := (productGroup G H).lieGroup
  exact LieGroup.of_le (n := ∞) (by simp)

section ProductProjection

set_option backward.isDefEq.respectTransparency false

variable {H H' G : NilpotentLieGroup.{u,v}} {k l m d e : ℕ}
    {X : FilteredNilmanifold H k} {X' : FilteredNilmanifold H' k}
    {Y : FilteredNilmanifold G l}

/-- Taking a quotient in the first component commutes with the product
exponential and takes each product filtration layer into its image layer. -/
theorem productProjection (hk : k ≤ m) (hl : l ≤ m)
    (π : H.G →* H'.G) (L : H.Algebra →ₗ⁅ℝ⁆ H'.Algebra)
    (hExp : ∀ z, π (H.exp z) = H'.exp (L z))
    (hLayer : ∀ i z, z ∈ X.lieLayer i → L z ∈ X'.lieLayer i) :
    ∃ P : (productGroup H G).Algebra →ₗ⁅ℝ⁆ (productGroup H' G).Algebra,
      (∀ z, P z = (L z.1, z.2)) ∧
      (∀ z, π ((productGroup H G).exp z).1 = ((productGroup H' G).exp (P z)).1) ∧
      (∀ z, ((productGroup H G).exp z).2 = ((productGroup H' G).exp (P z)).2) ∧
      (∀ i z, z ∈ (productSpace X Y hk hl).lieLayer i →
        P z ∈ (productSpace X' Y hk hl).lieLayer i) := by
  let P : (productGroup H G).Algebra →ₗ⁅ℝ⁆ (productGroup H' G).Algebra :=
    { toFun := fun z => (L z.1, z.2)
      map_add' := fun x y => Prod.ext (L.map_add x.1 y.1) rfl
      map_smul' := fun c x => Prod.ext (L.map_smul c x.1) rfl
      map_lie' := by
        intro x y
        rw [VerticalProduct.bracket, VerticalProduct.bracket]
        exact Prod.ext (L.map_lie x.1 y.1) rfl }
  have hp (z : (productGroup H G).Algebra) :
      (π ((productGroup H G).exp z).1, ((productGroup H G).exp z).2) =
        (productGroup H' G).exp (P z) := by
    rw [VerticalProduct.exponential, VerticalProduct.exponential]
    exact Prod.ext (hExp z.1) rfl
  refine ⟨P, fun _ => rfl, fun z => congrArg Prod.fst (hp z),
    fun z => congrArg Prod.snd (hp z), ?_⟩
  intro i z hz
  change (productGroup H G).exp z ∈ (X.layer i).prod (Y.layer i) at hz
  change (productGroup H' G).exp (P z) ∈ (X'.layer i).prod (Y.layer i)
  rw [VerticalProduct.exponential] at hz ⊢
  exact ⟨hLayer i z.1 hz.1, hz.2⟩

/-- The common vertical subgroup gives precisely its induced degree
subspaces in the logarithmic polynomial group. -/
theorem inducedMiddle (hk : k ≤ m) (hl : l ≤ m)
    (B : Module.Basis (Fin d) ℝ H.Algebra) (D : Module.Basis (Fin e) ℝ G.Algebra)
    (U : Subgroup (H.G × G.G)) (M : ℝ)
    (hU : ∀ i : ℕ, let Uᵢ := U ⊓ (X.layer i).prod (Y.layer i)
      IsRationalSubgroup (X.lattice.prod Y.lattice) Uᵢ ∧
        VerticalSpec.ProductSubgroupHeight B D Uᵢ M) :
    ∃ W : GradedSubgroup (productSpace X Y hk hl).toFilteredLieGroup,
      ∀ i : ℕ, (W.space i : Set (productGroup H G).Algebra) =
        (productGroup H G).exp ⁻¹'
          ((U ⊓ (X.layer i).prod (Y.layer i) : Subgroup (H.G × G.G)) : Set (H.G × G.G)) := by
  classical
  let N := productGroup H G
  let Z := productSpace X Y hk hl
  have hSpace (i : ℕ) : ∃ W : Submodule ℝ N.Algebra,
      (W : Set N.Algebra) = N.exp ⁻¹'
        ((U ⊓ (X.layer i).prod (Y.layer i) : Subgroup (H.G × G.G)) : Set (H.G × G.G)) := by
    obtain ⟨W, n, b, hW, _, _⟩ := (hU i).2
    exact ⟨W, hW.trans (congrArg (fun f : N.Algebra → N.G => f ⁻¹' _)
      (funext (VerticalProduct.exponential H G)).symm)⟩
  choose W hW using hSpace
  have hW₀ : (W 0 : Set N.Algebra) = N.exp ⁻¹' (U : Set N.G) := by
    simpa [X.layer_zero, Y.layer_zero, Subgroup.top_prod_top] using hW 0
  have hClosed : IsClosed (U : Set N.G) := by
    convert (W 0).closed_of_finiteDimensional.preimage
      (Bch.diffeomorphism N).2.2.2.continuous using 1
    ext g
    change g ∈ U ↔ N.log g ∈ (W 0 : Set N.Algebra)
    rw [hW₀]
    change g ∈ U ↔ N.exp (N.log g) ∈ U
    rw [(Bch.diffeomorphism N).2.1 g]
  have hConnected : IsConnected (U : Set N.G) := by
    simpa [X.layer_zero, Y.layer_zero, Subgroup.top_prod_top] using (hU 0).1.1
  obtain ⟨S, hS, _⟩ := Bch.subgroup N U hClosed hConnected
  obtain ⟨L, hL⟩ := Bch.logarithmFiltration N m Z.toFilteredLieGroup
  refine ⟨⟨W, ?_, ?_, ?_⟩, hW⟩
  · intro i z hz
    rw [hW] at hz
    exact hz.2
  · intro i j hij z hz
    change z ∈ (W j : Set N.Algebra) at hz
    change z ∈ (W i : Set N.Algebra)
    rw [hW] at hz ⊢
    exact ⟨hz.1, X.decreasing hij hz.2.1, Y.decreasing hij hz.2.2⟩
  · intro i j x y hx hy
    change x ∈ (W i : Set N.Algebra) at hx
    change y ∈ (W j : Set N.Algebra) at hy
    change ⁅x,y⁆ ∈ (W (i + j) : Set N.Algebra)
    rw [hW] at hx hy ⊢
    have hxS : x ∈ S := by
      change x ∈ (S : Set N.Algebra)
      rw [hS]
      exact hx.1
    have hyS : y ∈ S := by
      change y ∈ (S : Set N.Algebra)
      rw [hS]
      exact hy.1
    have hxyS : ⁅x,y⁆ ∈ (S : Set N.Algebra) := S.lie_mem hxS hyS
    rw [hS] at hxyS
    have hxL : x ∈ L.layer i := by
      change x ∈ (L.layer i : Set N.Algebra)
      rw [(hL i).1]
      exact hx.2
    have hyL : y ∈ L.layer j := by
      change y ∈ (L.layer j : Set N.Algebra)
      rw [(hL j).1]
      exact hy.2
    have hxyL : ⁅x,y⁆ ∈ (L.layer (i + j) : Set N.Algebra) := L.bracket_mem i j hxL hyL
    rw [(hL (i + j)).1] at hxyL
    exact ⟨hxyS, hxyL⟩

/-- Express both rational factors of the vertical layer bases in the
integral product coordinates used by gluing. -/
theorem inducedMiddleBases {H G : NilpotentLieGroup.{u,v}} {k l m d e : ℕ}
    {X : FilteredNilmanifold H k} {Y : FilteredNilmanifold G l}
    (hk : k ≤ m) (hl : l ≤ m)
    (B : Module.Basis (Fin d) ℝ H.Algebra) (D : Module.Basis (Fin e) ℝ G.Algebra)
    (V : Module.Basis (Fin (d+e)) ℝ (productGroup H G).Algebra)
    (σ : Fin (d+e) ≃ (Fin d ⊕ Fin e))
    (hV : ∀ z i, V.repr z (σ.symm i) =
      Sum.elim (fun j => B.repr z.1 j) (fun j => D.repr z.2 j) i)
    (U : Subgroup (H.G × G.G)) {Q : ℝ}
    (W : MiddleGluingSpec.GradedSubgroup (productSpace X Y hk hl).toFilteredLieGroup)
    (hW : ∀ i : ℕ, (W.space i : Set (productGroup H G).Algebra) =
        (productGroup H G).exp ⁻¹'
          ((U ⊓ (X.layer i).prod (Y.layer i) : Subgroup (H.G × G.G)) : Set (H.G × G.G)))
    (hHeight : ∀ i, VerticalSpec.ProductSubgroupHeight B D
      (U ⊓ (X.layer i).prod (Y.layer i)) Q) :
    ∀ i, ∃ (n : ℕ) (a : Module.Basis (Fin n) ℝ (W.space i)),
      ∀ j p, RationalEntryHeightAtMost (V.repr (a j : (productGroup H G).Algebra) p) Q := by
  intro i
  obtain ⟨S, n, a, hS, hB, hD⟩ := hHeight i
  let S' : Submodule ℝ (productGroup H G).Algebra := S
  have hSW : S' = W.space i := by
    apply SetLike.coe_injective
    rw [hW]
    exact hS.trans (congrArg (fun f : (productGroup H G).Algebra → H.G × G.G =>
      f ⁻¹' ((U ⊓ (X.layer i).prod (Y.layer i) : Subgroup (H.G × G.G)) : Set (H.G × G.G)))
        (funext (VerticalProduct.exponential H G)).symm)
  let a' := a.map (LinearEquiv.ofEq S' (W.space i) hSW)
  refine ⟨n, a', fun j p => ?_⟩
  have he : (a' j : (productGroup H G).Algebra) = (a j : H.Algebra × G.Algebra) := rfl
  rw [show p = σ.symm (σ p) from (σ.symm_apply_apply p).symm, hV, he]
  rcases σ p with p | p
  · exact hB j p
  · exact hD j p

/-- The adapted vertical factors take values in the graded Lie spaces
defined by the same subgroup and the same product filtration. -/
theorem verticalMiddleContains {H G : NilpotentLieGroup.{u,v}} {k l m d e : ℕ}
    {X : FilteredNilmanifold H k} {Y : FilteredNilmanifold G l}
    (hk : k ≤ m) (hl : l ≤ m)
    (B : Module.Basis (Fin d) ℝ H.Algebra) (D : Module.Basis (Fin e) ℝ G.Algebra)
    (U : Subgroup (H.G × G.G)) {Q : ℝ}
    (W : GradedSubgroup (productSpace X Y hk hl).toFilteredLieGroup)
    (hW : ∀ i : ℕ, (W.space i : Set (productGroup H G).Algebra) =
        (productGroup H G).exp ⁻¹'
          ((U ⊓ (X.layer i).prod (Y.layer i) : Subgroup (H.G × G.G)) : Set (H.G × G.G)))
    (hU : VerticalSpec.ProductSubgroupHeight B D U Q)
    {f : ℝ → H.G} {g : ℝ → G.G}
    (hf : X.IsAdapted f) (hg : Y.IsAdapted g) (hmem : ∀ t, (f t,g t) ∈ U) :
    W.Contains (fun t => (f t,g t)) := by
  obtain ⟨p, hp, hCoeffs⟩ :=
    VerticalPullback.adapted_induced_product hk hl B D U hU hf hg hmem
  refine ⟨p.coefficient, fun i => ?_, fun t => (hp t).symm⟩
  change p.coefficient i ∈ (W.space i : Set (productGroup H G).Algebra)
  rw [hW]
  exact hCoeffs i

/-- Rational entry bounds for the block map with the given first projection
and identity on the second factor. -/
theorem productProjectionEntries {H R G : NilpotentLieGroup.{u,v}} {d e f M : ℕ}
    (b : Module.Basis (Fin d) ℝ H.Algebra) (c : Module.Basis (Fin e) ℝ R.Algebra)
    (z : Module.Basis (Fin f) ℝ G.Algebra)
    (b' : Module.Basis (Fin (d + f)) ℝ (productGroup H G).Algebra)
    (c' : Module.Basis (Fin (e + f)) ℝ (productGroup R G).Algebra)
    (σ : Fin (d + f) ≃ (Fin d ⊕ Fin f)) (ρ : Fin (e + f) ≃ (Fin e ⊕ Fin f))
    (hb : ∀ x i, b'.repr x (σ.symm i) =
      Sum.elim (fun j => b.repr x.1 j) (fun j => z.repr x.2 j) i)
    (hc : ∀ x i, c'.repr x (ρ.symm i) =
      Sum.elim (fun j => c.repr x.1 j) (fun j => z.repr x.2 j) i)
    (P : (productGroup H G).Algebra →ₗ[ℝ] (productGroup R G).Algebra)
    (L : H.Algebra →ₗ[ℝ] R.Algebra)
    (hP : ∀ x, P x = (L x.1, x.2)) (hM : 1 ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (c.repr (L (b i)) j) M) :
    ∀ i j, RationalEntryHeightAtMost (c'.repr (P (b' i)) j) M := by
  have hLeft (i : Fin d) : b' (σ.symm (.inl i)) = (b i, 0) := by
    apply b'.ext_elem
    intro j
    rw [show j = σ.symm (σ j) from (σ.symm_apply_apply j).symm, hb (b i, 0)]
    rcases σ j with j' | j' <;> simp [Module.Basis.repr_self, Finsupp.single_apply]
  have hRight (i : Fin f) : b' (σ.symm (.inr i)) = (0,z i) := by
    apply b'.ext_elem
    intro j
    rw [show j = σ.symm (σ j) from (σ.symm_apply_apply j).symm, hb (0, z i)]
    rcases σ j with j' | j' <;> simp [Module.Basis.repr_self, Finsupp.single_apply]
  have hzero : RationalEntryHeightAtMost (0 : ℝ) M := ⟨0, by norm_num, by
    simpa [rationalHeight] using hM⟩
  have hone : RationalEntryHeightAtMost (1 : ℝ) M := ⟨1, by norm_num, by
    simpa [rationalHeight] using hM⟩
  intro i j
  rw [show i = σ.symm (σ i) from (σ.symm_apply_apply i).symm,
    show j = ρ.symm (ρ j) from (ρ.symm_apply_apply j).symm, hc]
  rcases σ i with a | a <;> rcases ρ j with b₀ | b₀
  · simpa [hLeft, hP] using hL a b₀
  · simpa [hLeft, hP] using hzero
  · simpa [hRight, hP] using hzero
  · by_cases hab : a = b₀
    · simpa [hRight, hP, Module.Basis.repr_self, Finsupp.single_apply, hab] using hone
    · simpa [hRight, hP, Module.Basis.repr_self, Finsupp.single_apply, hab] using hzero


end ProductProjection


theorem gradedHeightOfBases {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {F : FilteredLieGroup N k} (W : MiddleGluingSpec.GradedSubgroup F)
    (b : Module.Basis (Fin d) ℝ N.Algebra) {Q : ℝ} (hQ : 1 ≤ Q)
    (h : ∀ i : Fin (k + 1), ∃ (n : ℕ) (a : Module.Basis (Fin n) ℝ (W.space i)),
      ∀ j l, RationalEntryHeightAtMost (b.repr (a j : N.Algebra) l) Q) :
    W.HeightAtMost b Q := by
  classical
  intro i
  obtain ⟨n, a, ha⟩ := h i
  have hn : n ≤ d := by
    have hf := Submodule.finrank_le (W.space i)
    rwa [Module.finrank_eq_card_basis a, Module.finrank_eq_card_basis b,
      Fintype.card_fin, Fintype.card_fin] at hf
  let v (j : Fin d) : N.Algebra := if hj : j.val < n then a ⟨j.val, hj⟩ else 0
  refine ⟨v, ?_, ?_⟩
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.val < n
      · change v j ∈ W.space i
        simpa only [v, dite_eq_left hj] using (a ⟨j.val, hj⟩).property
      · simp [v, hj]
    · have hs : Submodule.span ℝ (Set.range fun j => (a j : N.Algebra)) = W.space i := by
        change Submodule.span ℝ (Set.range ((W.space i).subtype ∘ a)) = _
        rw [Set.range_comp, ← Submodule.map_span, a.span_eq, Submodule.map_subtype_top]
      rw [← hs]
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j.val, j.isLt.trans_le hn⟩, dite_eq_left j.isLt⟩
  · intro j l
    by_cases hj : j.val < n
    · simpa only [v, dite_eq_left hj] using ha ⟨j.val, hj⟩ l
    · have hz : RationalEntryHeightAtMost (0 : ℝ) Q :=
        ⟨0, by norm_num, by simpa [rationalHeight] using hQ⟩
      simpa [v, hj] using hz


/-- The degreewise image has a common height bound in the target basis. -/
theorem projectedGradedHeight {N R : NilpotentLieGroup.{u,v}} {k d e M : ℕ}
    {X : FilteredLieGroup N k} {Y : FilteredLieGroup R k}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (c : Module.Basis (Fin e) ℝ R.Algebra)
    (W : MiddleGluingSpec.GradedSubgroup X)
    (L : N.Algebra →ₗ⁅ℝ⁆ R.Algebra) (hL : ∀ i z, z ∈ X.lieLayer i → L z ∈ Y.lieLayer i)
    (hM : 1 ≤ M)
    (hCoord : ∀ i j, RationalEntryHeightAtMost (c.repr (L (b i)) j) M)
    (hW : ∀ i : Fin (k + 1), ∃ (n : ℕ) (a : Module.Basis (Fin n) ℝ (W.space i)),
      ∀ p j, RationalEntryHeightAtMost (b.repr (a p : N.Algebra) j) M) :
    (gradedImage W L hL).HeightAtMost c (RationalOpsSpec.sumBound d (M * M) : ℕ) := by
  have hQ : (1 : ℕ) ≤ RationalOpsSpec.sumBound d (M * M) := by
    unfold RationalOpsSpec.sumBound
    exact Nat.one_le_iff_ne_zero.mpr (by
      have : 0 < M := hM
      positivity)
  apply gradedHeightOfBases _ c (by exact_mod_cast hQ)
  intro i
  obtain ⟨n, a, ha⟩ := hW i
  obtain ⟨j, b', _, hb'⟩ := VerticalModels.basisOf_image_height b c L.toLinearMap
    (W.space i) a hM hM hCoord ha
  exact ⟨j, b', hb'⟩


set_option backward.isDefEq.respectTransparency false

open VerticalProductSpec
section ProductPolynomials
open private adapted_product from MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalProduct

variable {H G : NilpotentLieGroup.{u,v}} {k l m d e : ℕ}
    {X : FilteredNilmanifold H k} {Y : FilteredNilmanifold G l}
    (hk : k ≤ m) (hl : l ≤ m)
    (B : AdaptedIntegralBasis X d) (D : AdaptedIntegralBasis Y e)
    (V : AdaptedIntegralBasis (productSpace X Y hk hl) (d+e))
    (σ : Fin (d+e) ≃ (Fin d ⊕ Fin e))
    (hV : ∀ z i, V.basis.repr z (σ.symm i) =
      Sum.elim (fun j => B.basis.repr z.1 j) (fun j => D.basis.repr z.2 j) i)

private def padArray {A : Type*} [Zero A] {k m : ℕ}
    (a : Fin (k + 1) → A) (i : Fin (m + 1)) : A :=
  if hi : i.val < k + 1 then a ⟨i.val, hi⟩ else 0

private theorem sum_padArray {A : Type*} [AddCommGroup A] [Module ℝ A]
    {k m : ℕ} (hkm : k ≤ m) (a : Fin (k + 1) → A) (t : ℝ) :
    (∑ i : Fin (m + 1), t ^ i.val • padArray a i) =
      ∑ i : Fin (k + 1), t ^ i.val • a i := by
  let c (i : ℕ) := t ^ i • (if hi : i < k + 1 then a ⟨i, hi⟩ else 0)
  have hc (i : Fin (k + 1)) : c i = t ^ i.val • a i := by
    simp only [c, dite_eq_left i.isLt, Fin.eta]
  change (∑ i : Fin (m + 1), c i) = _
  simp_rw [← hc]
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkm))
  intro i _ hi
  simp only [c, dite_eq_right (fun h => hi (Finset.mem_range.mpr h)), smul_zero]

private theorem product_log (h : H.G) (g : G.G) :
    (productGroup H G).log (h,g) = (H.log h, G.log g) := by
  apply (Bch.diffeomorphism (productGroup H G)).1.injective
  rw [(Bch.diffeomorphism (productGroup H G)).2.1]
  rw [VerticalProduct.exponential]
  exact Prod.ext ((Bch.diffeomorphism H).2.1 h).symm ((Bch.diffeomorphism G).2.1 g).symm

include hV in
/-- The product integral coordinates retain the smooth bounds in either
factor on the same normalized interval. -/
theorem smoothProduct {f : ℝ → H.G} {g : ℝ → G.G} {J : ShortInterval} {Q : ℝ}
    (hQ : 0 ≤ Q) (hf : B.smoothOn f J Q) (hg : D.smoothOn g J Q) :
    V.smoothOn (fun t => (f t,g t)) J Q := by
  obtain ⟨⟨p, rfl⟩, hJ, a, ha, hfa⟩ := hf
  obtain ⟨⟨q, rfl⟩, _, b, hb, hgb⟩ := hg
  refine ⟨adapted_product hk hl p q, hJ, fun i => (padArray a i,padArray b i), ?_, ?_⟩
  · intro i
    apply (pi_norm_le_iff_of_nonneg hQ).2
    intro j
    rw [show j = σ.symm (σ j) from (σ.symm_apply_apply j).symm, hV]
    rcases σ j with j | j
    · by_cases hi : i.val < k+1
      · simpa [padArray, hi] using (pi_norm_le_iff_of_nonneg hQ).1 (ha ⟨i.val,hi⟩) j
      · simpa [padArray, hi] using hQ
    · by_cases hi : i.val < l+1
      · simpa [padArray, hi] using (pi_norm_le_iff_of_nonneg hQ).1 (hb ⟨i.val,hi⟩) j
      · simpa [padArray, hi] using hQ
  · intro t
    rw [product_log, hfa, hgb]
    apply Prod.ext
    · change _ = (LinearMap.fst ℝ H.Algebra G.Algebra) (∑ i : Fin (m + 1), _)
      rw [map_sum]
      exact (sum_padArray hk a _).symm
    · change _ = (LinearMap.snd ℝ H.Algebra G.Algebra) (∑ i : Fin (m + 1), _)
      rw [map_sum]
      exact (sum_padArray hl b _).symm

include hV in
/-- Multiplying the two denominators gives a common denominator in the
product coordinates, including for the constant coefficient. -/
theorem rationalProduct {f : ℝ → H.G} {g : ℝ → G.G} {Q R : ℝ}
    (hf : B.denominatorAtMost f Q) (hg : D.denominatorAtMost g R) :
    V.denominatorAtMost (fun t => (f t,g t)) (Q * R) := by
  obtain ⟨⟨p,rfl⟩, a, ha, haQ, x, hx, hpx⟩ := hf
  obtain ⟨⟨q,rfl⟩, b, hb, hbR, y, hy, hqy⟩ := hg
  refine ⟨adapted_product hk hl p q, a*b, Nat.mul_pos ha hb, ?_,
    fun i => (padArray x i,padArray y i), ?_, ?_⟩
  · push_cast
    exact mul_le_mul haQ hbR (Nat.cast_nonneg _) ((Nat.cast_nonneg a).trans haQ)
  · intro i j
    rw [show j = σ.symm (σ j) from (σ.symm_apply_apply j).symm, hV]
    rcases σ j with j | j
    · by_cases hi : i.val < k+1
      · obtain ⟨z, hz⟩ := hx ⟨i.val, hi⟩ j
        refine ⟨b * z, ?_⟩
        simp only [Sum.elim_inl, padArray, dite_eq_left hi, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [mul_comm (a : ℝ), mul_assoc, hz]
      · exact ⟨0, by simp [padArray, hi]⟩
    · by_cases hi : i.val < l+1
      · obtain ⟨z, hz⟩ := hy ⟨i.val, hi⟩ j
        refine ⟨a * z, ?_⟩
        simp only [Sum.elim_inr, padArray, dite_eq_left hi, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
        rw [mul_assoc, hz]
      · exact ⟨0, by simp [padArray, hi]⟩
  · intro t
    rw [product_log, hpx, hqy]
    apply Prod.ext
    · change _ = (LinearMap.fst ℝ H.Algebra G.Algebra) (∑ i : Fin (m + 1), _)
      rw [map_sum]
      exact (sum_padArray hk x _).symm
    · change _ = (LinearMap.snd ℝ H.Algebra G.Algebra) (∑ i : Fin (m + 1), _)
      rw [map_sum]
      exact (sum_padArray hl y _).symm

end ProductPolynomials


open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word


/-- Use the old kernel and the intersection lattice on Z to build the actual
first quotient. Keep the image filtration and its degreewise section. -/
theorem realizeOldQuotient (k : ℕ) :
    ∃ C : ℕ, ∀ {G : NilpotentLieGroup.{u,v}} {d Q₀ : ℕ}
      {X : FilteredNilmanifold G k} {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
      {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
      (A : Family T B F a Q₀) (Z : FilteredNilmanifold A.model.H k)
      (e M : ℕ) (D : AdaptedIntegralBasis Z e)
      (J : A.model.H.Algebra →ₗ[ℝ] G.Algebra),
      Function.Injective J →
      (∀ z, G.exp (J z) = A.model.incl (A.model.H.exp z)) →
      1 ≤ M → Q₀ ≤ M → ChartSpec.RationalBasis D.basis M →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (D.basis i)) j) M) →
      letI := A.normal
      let U := max M (RationalOpsSpec.inverseBound e M)
      let M' := max M (RationalOpsSpec.sumBound d (U * U))
      let B₀ := GridsSpec.budget e M' C
      ∃ (R : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold R k)
        (f : R.G ≃* (A.model.H.G ⧸ A.K))
        (P : A.model.H.Algebra →ₗ⁅ℝ⁆ R.Algebra)
        (S : R.Algebra →ₗ[ℝ] A.model.H.Algebra)
        (r : ℕ) (b : Module.Basis (Fin r) ℝ R.Algebra),
        r ≤ e ∧ Continuous f ∧ Continuous f.symm ∧ R.lowerCentral (k + 1) = ⊥ ∧
        Function.RightInverse S P ∧
        (∀ z, f (R.exp (P z)) = QuotientGroup.mk' A.K (A.model.H.exp z)) ∧
        (∀ i z, z ∈ Z.lieLayer i → P z ∈ Y.lieLayer i) ∧
        (∀ i z, z ∈ Y.lieLayer i → S z ∈ Z.lieLayer i) ∧
        Y.lattice.map f.toMonoidHom = Z.lattice.map (QuotientGroup.mk' A.K) ∧
        (∀ i, (Y.layer i).map f.toMonoidHom = (Z.layer i).map (QuotientGroup.mk' A.K)) ∧
        (∀ i j, RationalEntryHeightAtMost (b.repr (P (D.basis i)) j) B₀) ∧
        (∀ i j, RationalEntryHeightAtMost (D.basis.repr (S (b i)) j) B₀) ∧
        GridsSpec.ControlledLattice Y b B₀ := by
  obtain ⟨C, hQuot⟩ := GridsQuotient.quotientGrids.{u,v} k k
  refine ⟨C, ?_⟩
  intro G d Q₀ X T B F a A Z e M D J hJ hExp hM hOld hBasis hD
  let := A.normal
  let U := max M (RationalOpsSpec.inverseBound e M)
  let M' := max M (RationalOpsSpec.sumBound d (U * U))
  have hMM' : M ≤ M' := le_max_left _ _
  obtain ⟨W, hW, hWExp⟩ := State.normalSubgroupLieIdeal A.model.Y A.K A.rationalK
  obtain ⟨n, kerBasis, ha⟩ := boundedOldKernelBasis A D.basis J hJ hExp W.toSubmodule hW
    (Bch.diffeomorphism G).1.injective (Bch.diffeomorphism A.model.H).2.1.surjective
    hM hOld hD
  have hBasis' : ChartSpec.RationalBasis D.basis M' := by
    intro i j z
    obtain ⟨x, hx, hHeight⟩ := hBasis i j z
    exact ⟨x, hx, hHeight.trans (by exact_mod_cast hMM')⟩
  have ha' (i j) : RationalEntryHeightAtMost (D.basis.repr (kerBasis i : A.model.H.Algebra) j) M' := by
    obtain ⟨q, hq, hb⟩ := ha i j
    exact ⟨q, hq, hb.trans (by exact_mod_cast (le_max_right M (RationalOpsSpec.sumBound d (U * U))))⟩
  obtain ⟨L, _⟩ := Bch.logarithmFiltration A.model.H k Z.toFilteredLieGroup
  obtain ⟨K, hK, hKExp, _, _, R, Y, f, P, S, r, b, hr, hf, hf', hs, _, hSP, hExpQ, _,
    hSection, hLattice, hLayers, hP, hS, hFlag, hb, hGrids, integral, hACh, hA, _, _, _⟩ :=
    hQuot A.model.H e M' Z D W n kerBasis (lowerCentral_trivial L) (hM.trans hMM') hBasis' ha'
  have hk : K = A.K := SetLike.coe_injective (hKExp.trans hWExp)
  subst K
  refine ⟨R, Y, f, P, S, r, b, hr, hf, hf', hs, hSP, hExpQ, ?_,
    hSection, hLattice, hLayers, hP, hS, hFlag, hb, hGrids, integral, hACh, hA⟩
  intro i z hz
  change R.exp (P z) ∈ Y.layer i
  have hq : f (R.exp (P z)) ∈ (Z.layer i).map (QuotientGroup.mk' A.K) := by
    rw [hExpQ]
    exact ⟨A.model.H.exp z, hz, rfl⟩
  rw [← hLayers i] at hq
  obtain ⟨y, hy, hyEq⟩ := hq
  exact f.injective hyEq ▸ hy


open private budget_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient
open private adapted_product from MathGenome.Internal.LocalUniformity.LocalUniformity2026.VerticalProduct
open GridsSpec (budget)
open RationalOpsSpec (sumBound inverseBound)

private theorem height_mono {x : ℝ} {m R : ℕ} (h : RationalEntryHeightAtMost x m)
    (hm : m ≤ R) : RationalEntryHeightAtMost x R := by
  obtain ⟨a, ha, hh⟩ := h
  exact ⟨a, ha, hh.trans (by exact_mod_cast hm)⟩

private theorem sumBound_le {e m R : ℕ} (hm : m ≤ R) :
    sumBound e (m * m) ≤ sumBound e (R * R) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul hm hm) _)

private theorem budget_pow {n M t j : ℕ} (hM : 1 ≤ M)
    (hj : j ≤ n * n + 3) : budget n M t ^ j ≤ budget n M (t + 1) := by
  change (((n + 2) * M) ^ ((n + 2) ^ (3 * t))) ^ j ≤
    ((n + 2) * M) ^ ((n + 2) ^ (3 * (t + 1)))
  rw [← pow_mul, show 3 * (t + 1) = 3 * t + 3 by omega, pow_add]
  apply Nat.pow_le_pow_right (by positivity)
  apply Nat.mul_le_mul_left
  apply hj.trans
  nlinarith [Nat.zero_le (n ^ 3)]

private theorem factorByLabel {T : TranslatedGrids} (S : Finset ↑T.labels) :
    ∃ label : ℕ → Option ↑T.labels, ∀ p ∈ S, label p.val = some p := by
  classical
  let label (p : ℕ) : Option ↑T.labels :=
    if h : p ∈ T.labels then some ⟨p, h⟩ else none
  exact ⟨label, fun p _ => by simp [label, p.property]⟩

private theorem smooth_mono {N : NilpotentLieGroup.{u,v}} {m n : ℕ}
    {Y : FilteredNilmanifold N m} {b : AdaptedIntegralBasis Y n}
    {g : ℝ → N.G} {I : ShortInterval} {Q R : ℝ} (h : Q ≤ R) :
    b.smoothOn g I Q → b.smoothOn g I R := by
  rintro ⟨ha, hI, c, hc, he⟩
  exact ⟨ha, hI, c, fun i => (hc i).trans h, he⟩

private theorem denominator_mono {N : NilpotentLieGroup.{u,v}} {m n : ℕ}
    {Y : FilteredNilmanifold N m} {b : AdaptedIntegralBasis Y n}
    {g : ℝ → N.G} {Q R : ℝ} (h : Q ≤ R) :
    b.denominatorAtMost g Q → b.denominatorAtMost g R := by
  rintro ⟨ha, q, hq, hqQ, c, hc, he⟩
  exact ⟨ha, q, hq, hqQ.trans h, c, hc, he⟩

set_option maxHeartbeats 900000 in
/-- Project the vertical factorizations to the old quotient, with the
degreewise image of the middle subgroup and a uniform bound on the data. -/
theorem prepare : prepareStatement.{u,v} := by
  intro k l
  obtain ⟨C, hQuot⟩ := realizeOldQuotient.{u,v} k
  refine ⟨C + 5, ?_⟩
  intro G G' d f Q₀ M X X' T B F a A L B' g' W hM hOld hTest hCard
  classical
  let := A.normal
  let n := d + f
  let H (t : ℕ) := budget n M t
  let U := max M (inverseBound W.dim M)
  let M' := max M (sumBound d (U * U))
  let Q := budget W.dim M' C
  let Q₁ := H (C + 3)
  let Q₂ := H (C + 4)
  let R := H (C + 5)
  have hHM (t : ℕ) : M ≤ H t := GridsInducedCoordinates.inputHeight_le_budget hM
  have hH (t : ℕ) : 1 ≤ H t := hM.trans (hHM t)
  have hdn : d ≤ n := Nat.le_add_right _ _
  have hen : W.dim ≤ n := W.dim_le.trans hdn
  have hU : U ≤ H 1 := by
    apply max_le (hHM 1)
    apply le_trans ?_ (RationalOps.iteratedGrowth n M 0 W.dim hM hen).1.2.2.2.2.1
    exact_mod_cast (show inverseBound W.dim M ≤ inverseBound W.dim (H 0) from by
      unfold inverseBound RationalOpsSpec.detBound
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (hHM 0) _)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (hHM 0) _) _)))
  have hM' : M' ≤ H 2 :=
    max_le (hHM 2) ((sumBound_le hU).trans (RationalOps.iteratedGrowth n M 1 d hM hdn).1.2.2.1)
  have hQ : Q ≤ Q₁ := by
    exact (budget_mono hen hM' (le_refl C) (hH 2)).trans
      (by
        have h := GridsInducedCoordinates.iteratedBudget_comp (d := n) (C := 2) (D := C) hM
        rw [show 2 + C + 1 = C + 3 by omega] at h
        exact h)
  have hQ₁Q₂ : Q₁ ≤ Q₂ := budget_mono (le_refl n) (le_refl M) (by omega) hM
  have hQ₂R : Q₂ ≤ R := budget_mono (le_refl n) (le_refl M) (by omega) hM
  have hMR : M ≤ R := hHM _
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast hM.trans hMR
  obtain ⟨N, Y, ψ, J, sec, r, b, hr, hψ, hψs, _, hsec, hJ, hLayer, hSecLayer,
    hLattice, hLayers, hJb, _, _, _, _, D, hChange, hD⟩ :=
    hQuot A W.Z W.dim M W.basis W.inclusion W.inclusion_injective W.inclusion_exp hM hOld
      W.structure_height W.inclusion_height
  let π : A.model.H.G →* N.G := ψ.symm.toMonoidHom.comp (QuotientGroup.mk' A.K)
  have hπ (x : A.model.H.G) : ψ (π x) = QuotientGroup.mk' A.K x :=
    ψ.apply_symm_apply _
  have hπExp (z : A.model.H.Algebra) : π (A.model.H.exp z) = N.exp (J z) :=
    ψ.injective ((hπ _).trans (hJ z).symm)
  have hQ₂sum₁ : sumBound r (Q₁ * Q₁) ≤ Q₂ :=
    (RationalOps.iteratedGrowth n M (C + 3) r hM (hr.trans hen)).1.2.2.1
  have hIntegral (i j) :
      RationalEntryHeightAtMost (D.basis.repr (J (W.basis.basis i)) j) Q₂ := by
    have hi := VerticalModels.linearMap_coordinate_height b D.basis
      (LinearMap.id : N.Algebra →ₗ[ℝ] N.Algebra) (hH (C + 3)) (hH (C + 3))
      (fun q s => height_mono (hChange.2 q s) hQ)
      (fun q => height_mono (hJb i q) hQ) j
    exact height_mono hi hQ₂sum₁
  let hk : k ≤ max k l := le_max_left _ _
  let hl : l ≤ max k l := le_max_right _ _
  let E : FiniteModelsSpec.Model k W.dim := ⟨A.model.H, W.Z, W.basis⟩
  let E' : FiniteModelsSpec.Model k r := ⟨N, Y, D⟩
  let F' : FiniteModelsSpec.Model l f := ⟨G', X', B'⟩
  obtain ⟨bs, σ, hbs, hσ, _⟩ := VerticalProduct.basis E F' hk hl M
    (by exact_mod_cast hM) W.structure_height hTest
  obtain ⟨bt, τ, hbt, hτ, _⟩ := VerticalProduct.basis E' F' hk hl Q₁
    (by exact_mod_cast hH (C + 3))
    (fun i j q => height_mono (hD i j q) hQ)
    (fun i j q => height_mono (hTest i j q) (hHM (C + 3)))
  let pr : (productGroup A.model.H G').G →* (productGroup N G').G :=
    (π.comp (MonoidHom.fst _ _)).prod (MonoidHom.snd _ _)
  obtain ⟨P, hP, hPexp₁, hPexp₂, hPLayer⟩ :=
    productProjection (G := G') (X := W.Z) (X' := Y) (Y := X') hk hl π J hπExp hLayer
  have hPexp (z : (productGroup A.model.H G').Algebra) :
      pr ((productGroup A.model.H G').exp z) = (productGroup N G').exp (P z) :=
    Prod.ext (hPexp₁ z) (hPexp₂ z)
  have hPHeight := productProjectionEntries W.basis.basis D.basis B'.basis bs.basis bt.basis
    σ τ hσ hτ P J hP (hH (C + 4)) hIntegral
  obtain ⟨V, hV⟩ := inducedMiddle hk hl W.basis.basis B'.basis W.subgroup M W.subgroup_layers
  have hVHeight := inducedMiddleBases hk hl W.basis.basis B'.basis bs.basis σ hσ W.subgroup V hV
    (fun i => (W.subgroup_layers i).2)
  let V' := gradedImage V P hPLayer
  have hsn : W.dim + f ≤ n := Nat.add_le_add_right W.dim_le _
  have htn : r + f ≤ n := (Nat.add_le_add_right hr _).trans hsn
  have hVS : GradedBasisBound V bs.basis R := by
    intro i
    obtain ⟨j, w, hw⟩ := hVHeight i
    exact ⟨j, w, fun s q => height_mono (hw s q) hMR⟩
  have hVT : GradedBasisBound V' bt.basis R := by
    intro i
    obtain ⟨j, w, hw⟩ := hVHeight i
    obtain ⟨j', w', _, hw'⟩ := VerticalModels.basisOf_image_height bs.basis bt.basis
      P.toLinearMap (V.space i) w (hH (C + 4)) (hH (C + 4)) hPHeight
      (fun s q => height_mono (hw s q) (hHM (C + 4)))
    exact ⟨j', w', fun s q => height_mono (hw' s q)
      (RationalOps.iteratedGrowth n M (C + 4) (W.dim + f) hM hsn).1.2.2.1⟩
  have hU₀ : VerticalSpec.ProductSubgroupHeight W.basis.basis B'.basis W.subgroup M := by
    simpa [W.Z.layer_zero, X'.layer_zero, Subgroup.top_prod_top] using (W.subgroup_layers 0).2
  have hβ : IsQuotientPolynomial W.Z.toFilteredLieGroup A.K A.β := by
    rw [W.filtration_eq]
    exact A.adaptedβ
  obtain ⟨β, hβeval⟩ := (State.quotientPolynomial W.Z.toFilteredLieGroup Y.toFilteredLieGroup
      A.K ψ J.toLinearMap sec hJ hLayer hSecLayer hsec A.β).1 hβ
  have hCore : (productSpace Y X' hk hl).IsAdapted
      (fun t => (ψ.symm (A.β t), FilteredLieGroup.AdaptedPolynomial.eval g' t)) := by
    obtain ⟨p, hp⟩ := adapted_product hk hl β g'
    refine ⟨p, hp.trans (funext fun t => ?_)⟩
    rw [hβeval]
  obtain ⟨label, hLabel⟩ := factorByLabel W.labels
  let residues (p : ℕ) := (label p).elim 0 T.r
  let E₁ (p : ℕ) : ℝ → (productGroup N G').G :=
    (label p).elim 1 (fun s => pr ∘ (W.factors s).left)
  let E₂ (p : ℕ) : ℝ → (productGroup N G').G :=
    (label p).elim 1 (fun s => pr ∘ (W.factors s).middle)
  let E₃ (p : ℕ) : ℝ → (productGroup N G').G :=
    (label p).elim 1 (fun s => pr ∘ (W.factors s).right)
  have hBudget : Q₂ ^ (n * n + 3) ≤ R := budget_pow hM (le_refl _)
  have hQ₂dim : n ≤ Q₂ := by
    exact (show n ≤ (n + 2) * M from by
      exact (Nat.le_add_right n 2).trans (Nat.le_mul_of_pos_right _ hM)).trans
        (by simpa [H, Q₂, budget, RationalOpsSpec.iteratedBudget] using
          (Nat.pow_le_pow_right (by positivity : 0 < (n + 2) * M)
            (show 1 ≤ (n + 2) ^ (3 * (C + 4)) from Nat.one_le_pow _ _ (by omega))))
  have hSmoothR : (W.dim + f) * Q₂ * M ≤ R := by
    calc
      _ ≤ Q₂ * Q₂ * Q₂ := Nat.mul_le_mul (Nat.mul_le_mul (hsn.trans hQ₂dim) (le_refl _))
        (hHM _)
      _ = Q₂ ^ 3 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right (hH (C + 4)) (by omega)).trans hBudget
  have hDenR : Q₂ ^ ((W.dim + f) * (r + f)) * (M * M) ≤ R := by
    calc
      _ ≤ Q₂ ^ (n * n) * (Q₂ * Q₂) := Nat.mul_le_mul
        (Nat.pow_le_pow_right (hH (C + 4)) (Nat.mul_le_mul hsn htn))
        (Nat.mul_le_mul (hHM _) (hHM _))
      _ = Q₂ ^ (n * n + 2) := by rw [pow_add, pow_two]
      _ ≤ _ := (Nat.pow_le_pow_right (hH (C + 4)) (by omega)).trans hBudget
  have hMSquared : M * M ≤ R := by
    exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (hH (C + 4)) : 0 < Q₂ ^ ((W.dim + f) * (r + f)))).trans hDenR
  have hMreal : (0 : ℝ) ≤ M := by positivity
  obtain ⟨hNorm, c, hc, hcB, hClear⟩ :=
    rationalLinearBounds bs.basis bt.basis P.toLinearMap (hH (C + 4)) hPHeight
  have hSource (p) (hp : p ∈ W.labels) :
      bs.smoothOn (W.factors p).left (gridInterval (T.V / T.P)) M ∧
      V.Contains (W.factors p).middle ∧
      bs.denominatorAtMost (W.factors p).right (M * (M : ℝ)) := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := W.factors_spec p hp
    exact ⟨smoothProduct hk hl W.basis B' bs σ hσ hMreal h₁ h₂,
      verticalMiddleContains hk hl W.basis.basis B'.basis W.subgroup V hV hU₀ h₅ h₆ h₇,
      rationalProduct hk hl W.basis B' bs σ hσ h₃ h₄⟩
  let w : Prepared W R :=
    { quotientGroup := N
      quotientSpace := Y
      quotientDim := r
      quotientDim_le := hr
      quotientBasis := D
      quotientEquiv := ψ
      equiv_continuous := hψ
      equiv_symm_continuous := hψs
      quotientLattice := hLattice
      quotientLayers := hLayers
      quotientMap := π
      quotientMap_eq := hπ
      quotientLieMap := J
      quotientExp := hπExp
      sourceBasis := bs
      targetBasis := bt
      sourceIndices := σ
      targetIndices := τ
      sourceCoords := hσ
      targetCoords := hτ
      projection := pr
      projection_eq := fun _ => rfl
      lieProjection := P
      lieProjection_eq := hP
      projection_exp := hPexp
      projection_height := fun i j => height_mono (hPHeight i j) hQ₂R
      firstInclusion_height := by
        intro i j
        have hLeft (a : Fin W.dim) : bs.basis (σ.symm (.inl a)) = (W.basis.basis a, 0) := by
          apply bs.basis.ext_elem
          intro q
          rw [show q = σ.symm (σ q) from (σ.symm_apply_apply q).symm, hσ (W.basis.basis a, 0)]
          rcases σ q with q | q <;> simp [E, F', Module.Basis.repr_self, Finsupp.single_apply]
        have hRight (a : Fin f) : bs.basis (σ.symm (.inr a)) = (0, B'.basis a) := by
          apply bs.basis.ext_elem
          intro q
          rw [show q = σ.symm (σ q) from (σ.symm_apply_apply q).symm, hσ (0, B'.basis a)]
          rcases σ q with q | q <;> simp [E, F', Module.Basis.repr_self, Finsupp.single_apply]
        rw [show i = σ.symm (σ i) from (σ.symm_apply_apply i).symm]
        rcases σ i with i | i
        · rw [hLeft]
          exact height_mono (W.inclusion_height i j) hMR
        · rw [hRight]
          simpa using (show RationalEntryHeightAtMost (0 : ℝ) R from
            ⟨0, by norm_num, by simpa [rationalHeight] using hR⟩)
      sourceMiddle := V
      targetMiddle := V'
      sourceMiddle_eq := hV
      targetMiddle_eq := fun _ => rfl
      sourceMiddle_basis := hVS
      targetMiddle_basis := hVT
      sourceStructure := fun i j q => height_mono (hbs i j q) hMR
      targetStructure := fun i j q => height_mono (hbt i j q) (hQ₁Q₂.trans hQ₂R)
      targetMiddle_height := gradedHeightOfBases V' bt.basis hR (fun i => hVT i)
      residues := residues
      left := E₁
      middle := E₂
      right := E₃
      restrict_factors := by
        intro p hp
        obtain ⟨he, hu, hρ⟩ := hSource p hp
        refine ⟨?_, ?_, ?_, ?_, smooth_mono (by exact_mod_cast hMR) he, hu,
          denominator_mono (by exact_mod_cast hMSquared) hρ⟩ <;>
          simp [residues, E₁, E₂, E₃, hLabel p hp]
      adapted_core := hCore
      gluing_inputs := by
        intro p hp
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨he, hu, hρ⟩ := hSource s hs
        have hFac := (W.factors_spec s hs).2.2.2.2.2.2.2
        have he' := projectSmoothPolynomial pr P.toLinearMap hPexp hPLayer bs bt hNorm
          (by positivity) he
        have hρ' := projectRationalPolynomial pr P.toLinearMap hPexp hPLayer bs bt hc hClear hρ
        have hcb : c * (M * M) ≤ R :=
          (Nat.mul_le_mul_right (M * M) hcB).trans hDenR
        have hu' : V'.Contains (pr ∘ (W.factors s).middle) :=
          (gradedImage_contains_iff V P hPLayer pr hPexp _).2
            ⟨(W.factors s).middle, hu, fun _ => rfl⟩
        simp only [residues, E₁, E₂, E₃, hLabel s hs, Option.elim_some]
        refine ⟨T.prime s, (T.band s).1, (T.band s).2, (T.residue s).1, (T.residue s).2,
          smooth_mono (by exact_mod_cast hSmoothR) he', hu',
          denominator_mono (by exact_mod_cast hcb) hρ', funext fun m => ?_⟩
        have hFirst : ψ.symm (A.β (gridSubstitution T s m)) = π (FilteredLieGroup.AdaptedPolynomial.eval (A.h s) m) := by
          apply ψ.injective
          rw [ψ.apply_symm_apply, hπ, A.projects]
        have hprod := congrArg pr (hFac m)
        rw [map_mul, map_mul] at hprod
        change (ψ.symm (A.β (gridSubstitution T s m)), FilteredLieGroup.AdaptedPolynomial.eval g' (gridSubstitution T s m)) = _
        rw [hFirst]
        exact hprod }
  refine ⟨w, htn, ?_⟩
  rw [Finset.card_image_of_injective _ Subtype.val_injective]
  exact (div_le_div_of_nonneg_left T.positiveP.le (by exact_mod_cast hM)
    (by exact_mod_cast hMR)).trans hCard

end
end LocalUniformity.RefinementPrepare
