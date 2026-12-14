import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

namespace LocalUniformity.GridsQuotient

open GridsQuotientSpec GridsInducedCoordinatesSpec
open scoped Manifold ContDiff Matrix

universe u v

theorem budgetBounds : budgetBoundsStatement :=
  ⟨GridsInducedCoordinates.budgetBounds.1, GridsInducedCoordinates.budgetBounds.2.1⟩

private theorem respectsFiltration {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} (B : AdaptedIntegralBasis X d) :
    ChartSpec.RespectsFiltration B.basis X.toFilteredLieGroup := by
  intro i
  obtain ⟨j, _, hj⟩ := B.adapted_tail i
  exact ⟨{l | j ≤ (l : ℕ)}, hj⟩

private theorem budget_mono {d e M R C D : ℕ}
    (hd : d ≤ e) (hM : M ≤ R) (hC : C ≤ D) (hR : 1 ≤ R) :
    budget d M C ≤ budget e R D := by
  change ((d + 2) * M) ^ ((d + 2) ^ (3 * C)) ≤ ((e + 2) * R) ^ ((e + 2) ^ (3 * D))
  have hbase : (d + 2) * M ≤ (e + 2) * R :=
    Nat.mul_le_mul (by omega) hM
  refine (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by positivity) ?_)
  exact (Nat.pow_le_pow_left (by omega : d + 2 ≤ e + 2) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

private theorem height_mono {x : ℝ} {M H : ℕ}
    (h : RationalEntryHeightAtMost x M) (hMH : M ≤ H) : RationalEntryHeightAtMost x H := by
  obtain ⟨a, ha, hh⟩ := h
  exact ⟨a, ha, hh.trans (by exact_mod_cast hMH)⟩

/-- Exponentiating the images of the Lie layers realizes the group images.
Using the Lie filtration also supplies closedness of the projected layers. -/
private theorem projectedFiltration {N P : NilpotentLieGroup.{u,v}} {k : ℕ}
    (X : FilteredNilmanifold N k) (g : N.G →* P.G)
    (L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra) (hL : Function.Surjective L)
    (hexp : ∀ z, g (N.exp z) = P.exp (L z)) :
    ∃ F : FilteredLieGroup P k, (∀ i, F.layer i = (X.layer i).map g) ∧
      ∀ i, F.lieLayer i = L '' X.lieLayer i := by
  obtain ⟨A, hA⟩ := Bch.logarithmFiltration N k X.toFilteredLieGroup
  have map_top : (⊤ : LieSubalgebra ℝ N.Algebra).map L = ⊤ := by
    ext x
    obtain ⟨y, rfl⟩ := hL x
    simp only [LieSubalgebra.mem_top, iff_true]
    exact ⟨y, LieSubalgebra.mem_top _, rfl⟩
  let D : BchSpec.LieFiltration P k :=
    { layer := fun i => (A.layer i).map L
      layer_zero := by rw [A.layer_zero, map_top]
      layer_one := by rw [A.layer_one, map_top]
      decreasing := by
        intro i j hij x hx
        obtain ⟨z, hz, rfl⟩ := hx
        exact ⟨z, A.decreasing hij hz, rfl⟩
      trivial := by
        intro i hi
        rw [A.trivial i hi]
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [show z = 0 from hz, map_zero]
          exact LieSubalgebra.zero_mem _
        · intro hx
          have ex : x = 0 := hx
          exact ⟨0, by simp, by simp [ex]⟩
      bracket_mem := by
        rintro i j x y ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨⁅z, w⁆, A.bracket_mem i j hz hw, LieHom.map_lie L _ _⟩ }
  obtain ⟨F, hF⟩ := Bch.exponentiateFiltration P k D
  refine ⟨F, ?_, ?_⟩
  · intro i
    apply SetLike.coe_injective
    change (F.layer i : Set P.G) = g '' (X.layer i : Set N.G)
    change (F.layer i : Set P.G) = g '' (X.toFilteredLieGroup.layer i : Set N.G)
    rw [(hF i).1, ← (hA i).2]
    change P.exp '' (L '' (A.layer i : Set N.Algebra)) = g '' (N.exp '' (A.layer i : Set N.Algebra))
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr (fun z _ => (hexp z).symm)
  · intro i
    change F.lieLayer i = L '' X.toFilteredLieGroup.lieLayer i
    rw [(hF i).2, ← (hA i).1]
    rfl

private theorem map_lattice_of_equiv {G P : Type v} [Group G] [Group P]
    [TopologicalSpace G] [TopologicalSpace P]
    (f : G ≃* P) (hf : Continuous f.symm) (hc : Continuous f)
    (Γ : Subgroup G) (hΓ : IsLattice Γ) : IsLattice (Γ.map f.toMonoidHom) := by
  refine ⟨?_, GridsInducedCoordinates.compact_quotient_of_surjective f.toMonoidHom hc f.surjective Γ _
    hΓ.2 (Subgroup.le_comap_map _ _)⟩
  have hd : IsDiscrete (Γ : Set G) := isDiscrete_iff_discreteTopology.mpr hΓ.1
  apply isDiscrete_iff_discreteTopology.mp
  apply (hd.preimage hf.continuousOn f.symm.injective).mono
  rintro _ ⟨x, hx, rfl⟩
  simpa using hx

/-- Right multiplication by an ordered integral tuple is triangular with
unit diagonal. Round the tuple recursively and compare two representatives
at the first coordinate where the integral tuple can be nonzero. -/
private theorem orderedBox {P : NilpotentLieGroup.{u,v}} {k r : ℕ}
    {Y : FilteredNilmanifold P k} (A : AdaptedIntegralBasis Y r) :
    let E := orderedExponential (fun j => A.basis j)
    let box := E '' {t : Fin r → ℝ | ∀ j, t j ∈ Set.Ico (0 : ℝ) 1}
    ∀ x : Y.Quotient, ∃! g : P.G, g ∈ box ∧ QuotientGroup.mk g = x := by
  classical
  let E := orderedExponential (fun j => A.basis j)
  let box := E '' {t : Fin r → ℝ | ∀ j, t j ∈ Set.Ico (0 : ℝ) 1}
  have hc (t : Fin r → ℝ) : A.orderedChart (E t) = t :=
    A.orderedChart.apply_symm_apply t
  have he (g : P.G) : E (A.orderedChart g) = g :=
    A.orderedChart.left_inv g
  have hzmem (z : Fin r → ℤ) : E (fun j => (z j : ℝ)) ∈ Y.lattice := by
    rw [← SetLike.mem_coe, ← A.integral]
    exact ⟨z, rfl⟩
  have hzero : E 0 = 1 := by
    have h0 : P.exp 0 = 1 := (ExpDerivative.exponential P).1.1
    simp [E, orderedExponential, h0]
  obtain ⟨_, _, hmul, _⟩ := Basis.triangularChartLaws A
  let O (t : Fin r → ℝ) (z : Fin r → ℤ) := A.orderedChart (E t * E (fun j => (z j : ℝ)))
  have hd (t : Fin r → ℝ) (z w : Fin r → ℤ) (j : Fin r)
      (h : ∀ i < j, z i = w i) : O t z j = O t w j + (z j : ℝ) - (w j : ℝ) := by
    let input (z : Fin r → ℤ) (q : Bool × Fin r) :=
      if q.1 then (z q.2 : ℝ) else t q.2
    obtain ⟨p, hp, hpval⟩ := hmul j
    have hz := hpval (input z)
    have hw := hpval (input w)
    change O t z j = t j + (z j : ℝ) + p.eval (input z) at hz
    change O t w j = t j + (w j : ℝ) + p.eval (input w) at hw
    have hval : p.eval (input z) = p.eval (input w) := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
      apply Finset.sum_congr rfl
      intro a ha
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      have hlt := (hp a ha).2 q (Finsupp.mem_support_iff.mp hq)
      cases hb : q.1 <;> simp [input, hb, h _ hlt]
    rw [hz, hw, hval]
    ring
  have hround (t : Fin r → ℝ) :
      ∀ n ≤ r, ∃ z : Fin r → ℤ, ∀ i, i.val < n → O t z i ∈ Set.Ico (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨z, hz⟩ := ih (by omega)
      let j : Fin r := ⟨n, by omega⟩
      let w := Function.update z j (z j - ⌊O t z j⌋)
      refine ⟨w, fun i hi => ?_⟩
      have hagree : ∀ l < j, w l = z l := fun l hl =>
        Function.update_of_ne (ne_of_lt hl) _ _
      by_cases hij : i < j
      · simpa [hd t w z i (fun l hl => hagree l (hl.trans hij)), hagree i hij] using
          hz i (show i.val < n from hij)
      · have hei : i = j := Fin.ext (by
          change ¬i.val < n at hij
          change i.val = n
          omega)
        subst i
        have hh := hd t w z j hagree
        simp only [w, Function.update_self, Int.cast_sub] at hh
        have hfract : O t w j = Int.fract (O t z j) := by rw [hh, Int.fract]; ring
        rw [hfract]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  change ∀ x : Y.Quotient, ∃! g : P.G, g ∈ box ∧ QuotientGroup.mk g = x
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let t := A.orderedChart g
  obtain ⟨z, hz⟩ := hround t r le_rfl
  have hbox : E t * E (fun j => (z j : ℝ)) ∈ box :=
    ⟨O t z, fun i => hz i i.isLt, he _⟩
  have hcos : (QuotientGroup.mk (E t * E (fun j => (z j : ℝ))) : Y.Quotient) =
      QuotientGroup.mk g := by
    apply QuotientGroup.eq.mpr
    change (E (A.orderedChart g) * E (fun j => (z j : ℝ)))⁻¹ * g ∈ Y.lattice
    rw [he g, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact Y.lattice.inv_mem (hzmem z)
  refine ⟨_, ⟨hbox, hcos⟩, ?_⟩
  rintro y ⟨⟨a, ha, rfl⟩, hya⟩
  obtain ⟨b, hb, hbe⟩ := hbox
  have hrel := QuotientGroup.eq.mp (hya.trans hcos.symm)
  rw [← hbe] at hrel
  have hrepr : (E a)⁻¹ * E b ∈ Set.range
      (fun z : Fin r → ℤ => E (fun j => (z j : ℝ))) := by
    rw [A.integral]
    exact hrel
  obtain ⟨w, hw⟩ := hrepr
  change E (fun j => (w j : ℝ)) = (E a)⁻¹ * E b at hw
  have hproduct : E a * E (fun j => (w j : ℝ)) = E b := by
    rw [hw, ← mul_assoc, mul_inv_cancel, one_mul]
  have hcoord : O a w = b := by dsimp [O]; rw [hproduct, hc]
  have hcoord0 : O a 0 = a := by
    simp only [O, Pi.zero_apply, Int.cast_zero]
    change A.orderedChart (E a * E 0) = a
    rw [hzero, mul_one, hc]
  have hw0 (n : ℕ) : ∀ j : Fin r, j.val < n → w j = 0 := by
    induction n with
    | zero => exact fun j hj => (Nat.not_lt_zero _ hj).elim
    | succ n ih =>
      intro j hj
      by_cases hj' : j.val < n
      · exact ih j hj'
      have heq := hd a w 0 j (fun i hi => ih i (by
        have : i.val < j.val := hi
        omega))
      rw [hcoord, hcoord0] at heq
      have hba : (w j : ℝ) = b j - a j := by simp at heq; linarith
      have hl : (-1 : ℝ) < (w j : ℝ) := by
        rw [hba]; linarith [(hb j).1, (ha j).2]
      have hu : (w j : ℝ) < 1 := by
        rw [hba]; linarith [(hb j).2, (ha j).1]
      have hl' : (-1 : ℤ) < w j := by exact_mod_cast hl
      have hu' : w j < 1 := by exact_mod_cast hu
      omega
  have hab : a = b := hcoord0.symm.trans ((congrArg (O a) (funext fun j => hw0 r j j.isLt)).symm.trans hcoord)
  rw [hab, hbe]

private theorem idealMatrix {N : NilpotentLieGroup.{u,v}} {d e M : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (I : LieIdeal ℝ N.Algebra)
    (a : Module.Basis (Fin e) ℝ I)
    (ha : ∀ i j, RationalEntryHeightAtMost (b.repr (a i : N.Algebra) j) M) :
    ∃ A : Matrix (Fin d) (Fin e) ℚ, RationalOpsSpec.MatrixBounded M A ∧
      ∀ x, b.equivFun.symm x ∈ I ↔
        x ∈ LinearMap.range (A.map (Rat.castHom ℝ)).mulVecLin := by
  classical
  choose q hq hheight using ha
  let A : Matrix (Fin d) (Fin e) ℚ := fun j i => q i j
  refine ⟨A, fun j i => ?_, ?_⟩
  · exact_mod_cast hheight i j
  have hmul (y : Fin e → ℝ) :
      (A.map (Rat.castHom ℝ)).mulVecLin y =
        b.equivFun ((a.equivFun.symm y : I) : N.Algebra) := by
    ext j
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum, a.equivFun_symm_apply]
    simp [mul_comm]
    apply Finset.sum_congr rfl
    intro i _
    change y i * (q i j : ℝ) = y i * b.repr (a i : N.Algebra) j
    rw [hq]
  intro x
  constructor
  · intro hx
    let z : I := ⟨b.equivFun.symm x, hx⟩
    exact ⟨a.equivFun z, by rw [hmul, a.equivFun.symm_apply_apply]; exact b.equivFun.apply_symm_apply x⟩
  · rintro ⟨y, rfl⟩
    rw [hmul, b.equivFun.symm_apply_apply]
    exact (a.equivFun.symm y).property

private theorem projectLogarithmicGrids {N P : NilpotentLieGroup.{u,v}}
    {d r M inner outer : ℕ} (b : Module.Basis (Fin d) ℝ N.Algebra)
    (c : Module.Basis (Fin r) ℝ P.Algebra) (Γ : Subgroup N.G) (g : N.G →* P.G)
    (L : N.Algebra →ₗ[ℝ] P.Algebra) (J : P.Algebra →ₗ[ℝ] N.Algebra)
    (hJL : Function.RightInverse J L) (hg : ∀ z, g (N.exp z) = P.exp (L z))
    (hM : 1 ≤ M) (hr : r ≤ d) (hi : inner ≤ M) (ho : outer ≤ M)
    (hL : ∀ i j, RationalEntryHeightAtMost (c.repr (L (b i)) j) M)
    (hJ : ∀ i j, RationalEntryHeightAtMost (b.repr (J (c i)) j) M)
    (hgrids : GridsSpec.HasLogarithmicGrids b Γ outer inner) :
    ∃ q t : ℕ, q ≤ budget d M 1 ∧ t ≤ budget d M 1 ∧
      GridsSpec.HasLogarithmicGrids c (Γ.map g) t q := by
  classical
  let Q := c.equivFun.toLinearMap.comp (L.comp b.equivFun.symm.toLinearMap)
  let S := b.equivFun.toLinearMap.comp (J.comp c.equivFun.symm.toLinearMap)
  have hQ (x : Fin d → ℝ) : Q x = c.equivFun (L (b.equivFun.symm x)) := rfl
  have hS (x : Fin r → ℝ) : S x = b.equivFun (J (c.equivFun.symm x)) := rfl
  have hSQ : Function.RightInverse S Q := by
    intro x
    rw [hQ, hS, b.equivFun.symm_apply_apply, hJL, c.equivFun.apply_symm_apply]
  have hQheight : ∀ i j, RationalEntryHeightAtMost (Q (Pi.single j 1) i) M := by
    intro i j
    rw [hQ, b.equivFun_symm_apply, Finset.sum_eq_single j]
    · simpa using hL j i
    · intro l _ hlj
      simp [Pi.single_eq_of_ne hlj]
    · simp
  have hSheight : ∀ i j, RationalEntryHeightAtMost (S (Pi.single j 1) i) M := by
    intro i j
    rw [hS, c.equivFun_symm_apply, Finset.sum_eq_single j]
    · simpa using hJ j i
    · intro l _ hlj
      simp [Pi.single_eq_of_ne hlj]
    · simp
  have hExp (x : Fin d → ℝ) : g (expCoords b x) = expCoords c (Q x) := by
    change g (N.exp (b.equivFun.symm x)) = P.exp (c.equivFun.symm (Q x))
    rw [hg, hQ, c.equivFun.symm_apply_apply]
  exact GridsInducedCoordinates.logarithmicGrids_map b c Γ g Q S
    hSQ hM hr hi ho hQheight hSheight hExp hgrids

theorem quotientGrids.{a,b} : quotientGridsStatement.{a,b} := by
  intro s k
  let Cr : ℕ := 22
  obtain ⟨Ca, hamb⟩ := GridsInducedCoordinates.ambientGridsFromChart.{a,b} s k
  obtain ⟨Cb, hreduce⟩ := GridsInducedCoordinates.adaptedBasisFromGridsFromChart.{a,b} s k
  obtain ⟨_, Cc, hchart⟩ := Chart.coordinateChanges.{a,b} s k
  let C := Cr + Ca
  refine ⟨((C + 1 + 1) + Cb + 1) + Cc + 1, ?_⟩
  intro N d M X B I e a₀ hs hM hB ha
  dsimp only
  let T := budget d M C
  let W := budget d T 1
  let V := budget d W Cb
  let H := budget d M ((((C + 1 + 1) + Cb + 1) + Cc) + 1)
  have hMT : M ≤ T := GridsInducedCoordinates.inputHeight_le_budget hM
  have hTW : T ≤ W := GridsInducedCoordinates.inputHeight_le_budget (hM.trans hMT)
  have hWV : W ≤ V := GridsInducedCoordinates.inputHeight_le_budget (hM.trans (hMT.trans hTW))
  have hV1 : 1 ≤ V := hM.trans (hMT.trans (hTW.trans hWV))
  have hW : W ≤ budget d M (C + 1 + 1) := GridsInducedCoordinates.iteratedBudget_comp hM
  have hV : V ≤ budget d M ((C + 1 + 1) + Cb + 1) :=
    (budget_mono le_rfl hW le_rfl (le_trans (hM.trans (hMT.trans hTW)) hW)).trans (GridsInducedCoordinates.iteratedBudget_comp hM)
  have hboxbound : budget d V Cc ≤ H :=
    (budget_mono le_rfl hV le_rfl (hV1.trans hV)).trans (GridsInducedCoordinates.iteratedBudget_comp hM)
  have hVH : V ≤ H := (GridsInducedCoordinates.inputHeight_le_budget (d := d) (C := Cc) hV1).trans hboxbound
  have hTH : T ≤ H := hTW.trans (hWV.trans hVH)
  have hCr : budget d M Cr ≤ T := budget_mono le_rfl le_rfl (by dsimp [C]; omega) hM
  have hCa : budget d M Ca ≤ T := budget_mono le_rfl le_rfl (by dsimp [C]; omega) hM
  obtain ⟨U, hU, hn, _, _⟩ := Bch.ideal N I
  let : U.Normal := hn
  obtain ⟨P, f, l, hf, hfs, hPs, hExp⟩ := GridsInducedCoordinates.realizeExponentialQuotient hs I U hU
  let π := QuotientGroup.mk' U
  let Q : N.Algebra →ₗ⁅ℝ⁆ (N.Algebra ⧸ I) :=
    { I.toSubmodule.mkQ with map_lie' := fun {_ _} => rfl }
  let L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra := l.toLieHom.comp Q
  let g : N.G →* P.G := f.symm.toMonoidHom.comp π
  have hker : L.toLinearMap.ker = I.toSubmodule := by
    ext z
    change L z = 0 ↔ z ∈ I.toSubmodule
    change l (I.toSubmodule.mkQ z) = 0 ↔ z ∈ I.toSubmodule
    have hzero : l (0 : N.Algebra ⧸ I) = 0 := l.toLinearEquiv.map_zero
    rw [← hzero]
    exact (Iff.intro (fun h => l.injective h) (fun h => congrArg l h)).trans
      (Submodule.Quotient.mk_eq_zero I.toSubmodule)
  have hsurj : Function.Surjective L := l.surjective.comp I.toSubmodule.mkQ_surjective
  have hExp' : ∀ z, f (P.exp (L z)) = π (N.exp z) := hExp
  have hgExp : ∀ z, g (N.exp z) = P.exp (L z) := fun z =>
    f.symm_apply_eq.mpr (hExp' z).symm
  have hLog (x : N.G) : P.log (f.symm (π x)) = L (N.log x) := by
    change P.log (g x) = _
    conv_lhs => rw [← (Bch.diffeomorphism N).2.1 x, hgExp, (Bch.diffeomorphism P).1]
  obtain ⟨A₀, hA₀, hA₀range⟩ := idealMatrix B.basis I a₀ ha
  have he : e ≤ d := by
    have hi := a₀.linearIndependent.map' I.toSubmodule.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    simpa [Module.finrank_eq_card_basis B.basis] using hi.fintype_card_le_finrank
  have hflagX : IsAdaptedFlag X.toFilteredLieGroup B.basis :=
    GridsInducedCoordinates.adaptedIntegralBasis_isAdaptedFlag B
  have hLker (x : Fin d → ℝ) : L (B.basis.equivFun.symm x) = 0 ↔
      x ∈ LinearMap.range (A₀.map (Rat.castHom ℝ)).mulVecLin := by
    rw [← hA₀range]
    change B.basis.equivFun.symm x ∈ L.toLinearMap.ker ↔
      B.basis.equivFun.symm x ∈ I.toSubmodule
    rw [hker]
  obtain ⟨r, _, b, J, hr, hJ, _, _, hL, hJH, hb, hbCent, hTail⟩ :=
    GridsInducedCoordinates.controlledQuotientBasis B.basis L A₀ hsurj hM he hflagX hB hA₀ hLker
  obtain ⟨F, hF, hFL⟩ := projectedFiltration X g L hsurj hgExp
  have hLayer (i : ℕ) : ∃ j l, l ≤ r ∧
      X.lieLayer i = (basisTail (fun m => B.basis m) j : Set N.Algebra) ∧
      F.lieLayer i = (basisTail (fun m => b m) l : Set P.Algebra) ∧
      ∀ z ∈ F.lieLayer i, J z ∈ X.lieLayer i := by
    obtain ⟨j, _, hj⟩ := B.adapted_tail i
    obtain ⟨l, hl, hmap, hlift⟩ := hTail j
    have he : F.lieLayer i = (basisTail (fun m => b m) l : Set P.Algebra) := by
      rw [hFL, hj, ← hmap]
      rfl
    refine ⟨j, l, hl, hj, he, ?_⟩
    rw [he, hj]
    exact hlift
  have hflag : IsAdaptedFlag F b :=
    ⟨hbCent, fun i => by obtain ⟨_, l, hl, _, he, _⟩ := hLayer i; exact ⟨l, hl, he⟩⟩
  obtain ⟨inner, outer, hi, ho, hgrids, _⟩ := hamb N d M X B hs hM hB
  obtain ⟨q, t, hqW, htW, hgrid⟩ :=
    projectLogarithmicGrids B.basis b X.lattice g L.toLinearMap J
      hJ hgExp (hM.trans hMT) hr (hi.trans hCa) (ho.trans hCa)
      (fun i j => height_mono (hL i j) hCr) (fun i j => height_mono (hJH i j) hCr) hgrids
  obtain ⟨Y, A, hY, hYF, hAtail, hChange, hARat⟩ :=
    hreduce P r W F (X.lattice.map g) b hPs (hM.trans (hMT.trans hTW))
      (fun i j l => height_mono (hb i j l) (hCr.trans hTW)) hflag q t hqW htW hgrid
  have hYlie (i : ℕ) : Y.lieLayer i = F.lieLayer i := by
    change P.exp ⁻¹' (Y.layer i : Set P.G) = P.exp ⁻¹' (F.layer i : Set P.G)
    rw [hYF]
  have hgπ : f.toMonoidHom.comp g = π := by ext x; exact f.apply_symm_apply (π x)
  have hYmap : Y.lattice.map f.toMonoidHom = X.lattice.map π := by
    rw [hY, Subgroup.map_map, hgπ]
  have hYlayer (i : ℕ) : (Y.layer i).map f.toMonoidHom = (X.layer i).map π := by
    rw [hYF, hF, Subgroup.map_map, hgπ]
  have hlat : IsLattice (X.lattice.map π) := hYmap ▸ map_lattice_of_equiv f hfs hf Y.lattice Y.isLattice
  have hflagY : IsAdaptedFlag Y.toFilteredLieGroup b := by
    refine ⟨hflag.1, fun i => ?_⟩
    rw [show Y.toFilteredLieGroup.lieLayer i = F.lieLayer i from hYlie i]
    exact hflag.2 i
  have hVA : budget r W Cb ≤ V := budget_mono hr le_rfl le_rfl (hM.trans (hMT.trans hTW))
  have hARatV : ChartSpec.RationalBasis A.basis V :=
    fun i j l => height_mono (hARat i j l) hVA
  refine ⟨U, hn, hU, hlat, ?_, P, Y, f, L, J, r, b, hr, hf, hfs, hPs, hker, hJ,
    hExp', hLog, ?_, hYmap, hYlayer, ?_, ?_, hflagY, ?_, ?_, A, ?_, ?_, hAtail, orderedBox A, ?_⟩
  · intro i
    refine ⟨?_, GridsInducedCoordinates.compact_projectedLayer π QuotientGroup.continuous_mk X.lattice (X.layer i) (X.rational i)⟩
    exact isDiscrete_iff_discreteTopology.mp
      ((isDiscrete_iff_discreteTopology.mpr hlat.1).preimage
        continuous_subtype_val.continuousOn Subtype.val_injective)
  · intro i z hz
    rw [hYlie] at hz
    obtain ⟨_, _, _, _, _, h⟩ := hLayer i
    exact h z hz
  · exact fun i j => height_mono (hL i j) (hCr.trans hTH)
  · exact fun i j => height_mono (hJH i j) (hCr.trans hTH)
  · exact fun i j l => height_mono (hb i j l) (hCr.trans hTH)
  · exact ⟨q, t, hqW.trans (hWV.trans hVH), htW.trans (hWV.trans hVH), hY ▸ hgrid⟩
  · exact ⟨fun i j => height_mono (hChange.1 i j) (hVA.trans hVH),
      fun i j => height_mono (hChange.2 i j) (hVA.trans hVH)⟩
  · exact fun i j l => height_mono (hARatV i j l) hVH
  · obtain ⟨_, _, _, hlog, _, _, _⟩ :=
      hchart P r V Y.toFilteredLieGroup A.basis hPs hV1 hARatV (respectsFiltration A)
    obtain ⟨_, _, _, _, _, hsize⟩ := hlog
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]
      exact (hx i).2.le
    have hbnd := (budget_mono hr le_rfl (le_refl Cc) hV1).trans hboxbound
    exact (hsize x (hx1.trans (by exact_mod_cast hV1))).1.trans (by exact_mod_cast hbnd)

end LocalUniformity.GridsQuotient
