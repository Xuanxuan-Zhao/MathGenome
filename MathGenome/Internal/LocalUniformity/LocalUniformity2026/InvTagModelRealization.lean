import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagModelRealization
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvTagModelAlgebra
namespace LocalUniformity.InvTagModelRealization

noncomputable section

open InvSizeSpec InvGridSpec GridsSpec RationalOpsSpec

universe u v a b a' b' w

open private Q_mul_le Q_mono height_mono power_mono ceil_Q from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid
open private input_le_budget from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvGrid

private theorem le_budget (d M C : ℕ) (hM : 1 ≤ M) : M ≤ budget d M C := by
  exact (input_le_budget d M).trans (by
    change ((d + 2) * M) ^ ((d + 2) ^ (3 * 0)) ≤
      ((d + 2) * M) ^ ((d + 2) ^ (3 * C))
    exact Nat.pow_le_pow_right (by positivity) (Nat.one_le_pow _ _ (by omega)))

open private entryHeight_mono entryHeight_sum_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

private theorem image_coordinate_height {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {d e M : ℕ}
    (a : Module.Basis (Fin d) ℝ V) (b : Module.Basis (Fin e) ℝ W)
    (f : V →ₗ[ℝ] W) (hM : 1 ≤ M)
    (hf : ∀ j k, RationalEntryHeightAtMost (b.repr (f (a j)) k) M)
    (x : V) (hx : ∀ j, RationalEntryHeightAtMost (a.repr x j) M) (k : Fin e) :
    RationalEntryHeightAtMost (b.repr (f x) k) (sumBound d (M * M) : ℕ) := by
  change RationalEntryHeightAtMost ((b.coord k) (f x)) _
  rw [← a.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact entryHeight_sum_mul hM _ _ hx (fun j => hf j k)

/-- The exponential-coordinate map of a Lie homomorphism on nilpotent
groups is a group homomorphism. -/
private def expLieHom {P : NilpotentLieGroup.{u,v}} {N : NilpotentLieGroup.{a,b}}
    {t : ℕ} (hP : P.lowerCentral (t+1) = ⊥) (hN : N.lowerCentral (t+1) = ⊥)
    (f : P.Algebra →ₗ⁅ℝ⁆ N.Algebra) : P.G →* N.G where
  toFun x := N.exp (f (P.log x))
  map_one' := by
    have h := (Bch.diffeomorphism P).1 (0 : P.Algebra)
    rw [(ExpDerivative.exponential P).1.1] at h
    rw [h,map_zero,(ExpDerivative.exponential N).1.1]
  map_mul' x y := by
    have hp : LieModule.lowerCentralSeries ℝ P.Algebra P.Algebra t = ⊥ := by
      simpa [NilpotentLieGroup.lowerCentral] using hP
    have hn : LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra t = ⊥ := by
      simpa [NilpotentLieGroup.lowerCentral] using hN
    rw [Bch.coordinateLaw P t hP, BchPolynomial.naturality t t hp hn f,
      BchPolynomial.exponential N t hN]

/-- A common logarithmic grid can be chosen for two target lattices even
when the two targets live in different universes. -/
private theorem adaptedGrid_twoTargets (t c : ℕ) :
    ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
      ∀ {P : NilpotentLieGroup.{u,v}} (F : FilteredLieGroup P t)
        {e : ℕ} (B : Module.Basis (Fin e) ℝ P.Algebra)
        (T₁ : LatticeTarget.{u,v,a,b} (N := P) t)
        (T₂ : LatticeTarget.{u,v,a',b'} (N := P) t),
        P.lowerCentral (t+1) = ⊥ → ControlledCount A c e →
        (∀ i j k, RationalEntryHeightAtMost (B.repr ⁅B i,B j⁆ k) (Q A c)) →
        RationalFiltration B F (Q A c) → TargetBound B t A c T₁ → TargetBound B t A c T₂ →
        ∃ (Y : FilteredNilmanifold P t) (E : AdaptedIntegralBasis Y e)
          (f₁ : P.G →* T₁.group.G) (f₂ : P.G →* T₂.group.G),
          (∀ i, Y.layer i = F.layer i) ∧
          (∀ z, f₁ (P.exp z) = T₁.group.exp (T₁.map z)) ∧
          (∀ z, f₂ (P.exp z) = T₂.group.exp (T₂.map z)) ∧
          Y.lattice ≤ T₁.space.lattice.comap f₁ ∧
          Y.lattice ≤ T₂.space.lattice.comap f₂ ∧
          ControlledCount A C e ∧ E.structureConstantsHeightAtMost (Q A C) ∧
          (∀ i j, RationalEntryHeightAtMost
            (T₁.basis.basis.repr (T₁.map (E.basis i)) j) (Q A C)) ∧
          (∀ i j, RationalEntryHeightAtMost
            (T₂.basis.basis.repr (T₂.map (E.basis i)) j) (Q A C)) := by
  obtain ⟨C₁,hC₁⟩ := InvGrid.divisibility.{u,v,a,b} t t c
  obtain ⟨C₂,hC₂⟩ := InvGrid.divisibility.{u,v,a',b'} t t c
  let c' := max c (max C₁ C₂ + 1)
  obtain ⟨D,hD⟩ := InvGrid.adaptedGrid.{u,v} t t c'
  let c'' := max c D
  obtain ⟨K,hK⟩ := Grids.budget.2.2 1 c (c''+1)
  let C := max c (max D K)
  refine ⟨C,?_⟩
  intro A hA P F e B T₁ T₂ hP he hB hF hT₁ hT₂
  have hOne : ControlledCount A c 1 := by
    unfold ControlledCount power
    norm_cast
    exact one_le_pow₀ (by linarith)
  obtain ⟨q₁,hq₁,hbound₁,hΓ₁⟩ := hC₁ A hA P e 1 B (fun _ => T₁) hP he hOne hB (fun _ => hT₁)
  obtain ⟨q₂,hq₂,hbound₂,hΓ₂⟩ := hC₂ A hA P e 1 B (fun _ => T₂) hP he hOne hB (fun _ => hT₂)
  let q := q₁ * q₂
  have hq : 0 < q := Nat.mul_pos hq₁ hq₂
  have hqQ : (q:ℝ) ≤ Q A c' := by
    have hh : ((q₁:ℝ) * (q₂:ℝ)) ≤ Q A C₁ * Q A C₂ :=
      mul_le_mul hbound₁ hbound₂ (Nat.cast_nonneg _) (Real.exp_pos _).le
    simpa [q,Nat.cast_mul] using hh.trans ((Q_mul_le hA _ _).trans (Q_mono hA (le_max_right _ _)))
  obtain ⟨Γ,hΓ,hmap₁⟩ := hΓ₁ q hq (dvd_mul_right _ _)
  obtain ⟨Γ',hΓ',hmap₂⟩ := hΓ₂ q hq (dvd_mul_left _ _)
  have hcompare : Γ' = Γ := SetLike.coe_injective (hΓ'.trans hΓ.symm)
  have hc' : c ≤ c' := le_max_left _ _
  obtain ⟨Y,E,hY,hYF,hE,hforw,hback⟩ := hD A hA P e B F q Γ hP
    (he.trans (power_mono hA hc')) hq hqQ
    (fun i j k => height_mono (hB i j k) (Q_mono hA hc'))
    (fun i hi => by
      obtain ⟨d,a,ha,hspan,hh⟩ := hF i hi
      exact ⟨d,a,ha,hspan,fun j k => height_mono (hh j k) (Q_mono hA hc')⟩) hΓ
  let f₁ := expLieHom hP hT₁.1 T₁.map
  let f₂ := expLieHom hP hT₂.1 T₂.map
  have hex₁ (z : P.Algebra) : f₁ (P.exp z) = T₁.group.exp (T₁.map z) := by
    change T₁.group.exp (T₁.map (P.log (P.exp z))) = _
    rw [(Bch.diffeomorphism P).1]
  have hex₂ (z : P.Algebra) : f₂ (P.exp z) = T₂.group.exp (T₂.map z) := by
    change T₂.group.exp (T₂.map (P.log (P.exp z))) = _
    rw [(Bch.diffeomorphism P).1]
  refine ⟨Y,E,f₁,f₂,hYF,hex₁,hex₂,?_,?_,he.trans (power_mono hA (le_max_left _ _)),
    fun i j k => height_mono (hE i j k) (Q_mono hA (by dsimp [C]; omega)),?_,?_⟩
  · intro y hy
    rw [hY, ← SetLike.mem_coe, hΓ] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    change f₁ (P.exp (B.equivFun.symm z)) ∈ T₁.space.lattice
    rw [hex₁]
    exact hmap₁ 0 z hz
  · intro y hy
    rw [hY, ← hcompare, ← SetLike.mem_coe, hΓ'] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    change f₂ (P.exp (B.equivFun.symm z)) ∈ T₂.space.lattice
    rw [hex₂]
    exact hmap₂ 0 z hz
  all_goals
    intro i j
    let M := ⌈Q A c''⌉₊
    obtain ⟨hM,hQM,hMQ⟩ := ceil_Q hA c''
    apply height_mono (H := (GridsSpec.budget e M 1 : ℝ))
    · apply entryHeight_mono ((RationalOps.iteratedGrowth e M 0 e hM le_rfl).1.2.2.1)
      let H := GridsSpec.budget e M 0
      have hMH : (M:ℝ) ≤ H := Nat.cast_le.mpr (le_budget _ _ _ hM)
      apply image_coordinate_height B _ _ (hM.trans (le_budget _ _ _ hM))
      · intro r k
        first
        | exact height_mono (hT₁.2.2.2 r k) ((Q_mono hA (le_max_left c D)).trans (hQM.trans hMH))
        | exact height_mono (hT₂.2.2.2 r k) ((Q_mono hA (le_max_left c D)).trans (hQM.trans hMH))
      · intro r
        exact height_mono (hforw i r) ((Q_mono hA (le_max_right c D)).trans (hQM.trans hMH))
    · exact (hK A e M hA hM he hMQ).trans (Q_mono hA (by dsimp [C]; omega))



open InvTagModelAlgebraSpec

private theorem zero_entryHeight {M : ℕ} (hM : 1 ≤ M) :
    RationalEntryHeightAtMost 0 (M : ℝ) :=
  entryHeight_mono hM (show RationalEntryHeightAtMost 0 ((1 : ℕ) : ℝ) from
    ⟨0, by norm_num, by norm_num [rationalHeight]⟩)

private def productBasis {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {d e : ℕ}
    (B : Module.Basis (Fin d) ℝ V) (E : Module.Basis (Fin e) ℝ W) :
    Module.Basis (Fin (d + e)) ℝ (V × W) :=
  (B.prod E).reindex finSumFinEquiv

private theorem productBasis_repr_left {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {d e : ℕ}
    (B : Module.Basis (Fin d) ℝ V) (E : Module.Basis (Fin e) ℝ W)
    (z : V × W) (i : Fin d) :
    (productBasis B E).repr z (finSumFinEquiv (Sum.inl i)) = B.repr z.1 i := by
  simp [productBasis, Module.Basis.prod_repr_inl]

private theorem productBasis_repr_right {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {d e : ℕ}
    (B : Module.Basis (Fin d) ℝ V) (E : Module.Basis (Fin e) ℝ W)
    (z : V × W) (i : Fin e) :
    (productBasis B E).repr z (finSumFinEquiv (Sum.inr i)) = E.repr z.2 i := by
  simp [productBasis, Module.Basis.prod_repr_inr]

private theorem productBasis_bracket {V W : Type*} [LieRing V] [LieAlgebra ℝ V]
    [LieRing W] [LieAlgebra ℝ W] {d e M : ℕ}
    (B : Module.Basis (Fin d) ℝ V) (E : Module.Basis (Fin e) ℝ W)
    (hM : 1 ≤ M)
    (hB : ∀ i j k, RationalEntryHeightAtMost (B.repr ⁅B i,B j⁆ k) M)
    (hE : ∀ i j k, RationalEntryHeightAtMost (E.repr ⁅E i,E j⁆ k) M) :
    ∀ i j k, RationalEntryHeightAtMost
      ((productBasis B E).repr ⁅productBasis B E i, productBasis B E j⁆ k) M := by
  intro i j k
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective k
  cases i <;> cases j <;> cases k <;>
    first | rw [productBasis_repr_left] | rw [productBasis_repr_right]
  all_goals
    simp only [productBasis,
      Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      LieAlgebra.Prod.bracket_apply, Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inl_snd,
      Module.Basis.prod_apply_inr_snd, zero_lie, lie_zero, map_zero, Finsupp.zero_apply] <;>
    first | apply hB | apply hE | exact zero_entryHeight hM

section WeightedFiltration

variable {V : Type w} [LieRing V] [LieAlgebra ℝ V] (S : ℕ → Set V)

private def weightedLayer (i : ℕ) : LieSubalgebra ℝ (generatedLayer S 1) :=
  (generatedLayer S i).comap (generatedLayer S 1).incl

private theorem weightedLayer_one : weightedLayer S 1 = ⊤ := by
  ext x
  exact ⟨fun _ => trivial, fun _ => x.property⟩

private theorem lieFiltration_nilpotent {U : Type*} [LieRing U] [LieAlgebra ℝ U]
    (L : ℕ → LieSubalgebra ℝ U) (h₀ : L 0 = ⊤) (h₁ : L 1 = ⊤)
    (hbr : ∀ i j ⦃x y : U⦄, x ∈ L i → y ∈ L j → ⁅x,y⁆ ∈ L (i+j))
    {t : ℕ} (ht : L (t+1) = ⊥) :
    LieModule.lowerCentralSeries ℝ U U t = ⊥ := by
  let I (i : ℕ) : LieIdeal ℝ U :=
    { (L i).toSubmodule with
      lie_mem := fun {x y} hy => by
        have hx : x ∈ L 0 := by rw [h₀]; trivial
        simpa using hbr 0 i hx hy }
  have hincl (i : ℕ) : LieModule.lowerCentralSeries ℝ U U i ≤ I (i+1) := by
    induction i with
    | zero => simp [I, h₁]
    | succ i ih =>
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
      intro x _ y hy
      have hx : x ∈ L 1 := by rw [h₁]; trivial
      simpa [I, Nat.add_comm 1] using hbr 1 (i+1) hx (ih hy)
  apply bot_unique
  intro x hx
  have h := hincl t hx
  change x ∈ L (t+1) at h
  rw [ht] at h
  simpa using h


private theorem filteredWeightedModel
    (hdec : generatedLayer_antitoneStatement.{w})
    (hzero : generatedLayer_zeroStatement.{w})
    (hmono : generatedBracketSpan_antitoneStatement.{w})
    (hbracket : generatedBracketSpan_bracketStatement.{w})
    {t : ℕ} (htriv : ∀ i, t < i → generatedLayer S i = ⊥)
    (H : NilpotentLieGroup.{u,v}) (e : H.Algebra ≃ₗ⁅ℝ⁆ generatedLayer S 1) :
    ∃ F : FilteredLieGroup H t, H.lowerCentral (t+1) = ⊥ ∧
      ∀ i, (fun x : H.Algebra => ((e x : generatedLayer S 1) : V)) '' F.lieLayer i =
        (generatedLayer S i : Set V) := by
  let L : ℕ → LieSubalgebra ℝ H.Algebra := fun i => (weightedLayer S i).comap e.toLieHom
  have h₁ : L 1 = ⊤ := by
    change (weightedLayer S 1).comap e.toLieHom = ⊤
    rw [weightedLayer_one]
    ext x
    exact iff_of_true trivial trivial
  have h₀ : L 0 = ⊤ := by
    change ((generatedLayer S 0).comap (generatedLayer S 1).incl).comap e.toLieHom = ⊤
    rw [hzero S]
    exact h₁
  have hbot i (hi : t < i) : L i = ⊥ := by
    apply bot_unique
    intro x hx
    change (e x : V) ∈ generatedLayer S i at hx
    rw [htriv i hi] at hx
    change (e x : V) = 0 at hx
    change x = 0
    apply e.injective
    apply Subtype.ext
    simpa using hx
  have hbr i j ⦃x y : H.Algebra⦄ (hx : x ∈ L i) (hy : y ∈ L j) :
      ⁅x,y⁆ ∈ L (i+j) := by
    change (e ⁅x,y⁆ : V) ∈ generatedLayer S (i+j)
    rw [e.map_lie]
    change ⁅(e x : V), (e y : V)⁆ ∈ generatedBracketSpan S 1 (i+j)
    exact hmono S (by decide : 1 ≤ 1 + 1) le_rfl
      (hbracket S (show (e x : V) ∈ generatedBracketSpan S 1 i from hx)
        (show (e y : V) ∈ generatedBracketSpan S 1 j from hy))
  let LF : BchSpec.LieFiltration H t :=
    { layer := L
      layer_zero := h₀
      layer_one := h₁
      decreasing := fun _ _ hij _ hx => hdec S hij hx
      trivial := hbot
      bracket_mem := hbr }
  obtain ⟨F, hF⟩ := Bch.exponentiateFiltration H t LF
  refine ⟨F, ?_, ?_⟩
  · simpa [NilpotentLieGroup.lowerCentral] using
      lieFiltration_nilpotent L h₀ h₁ hbr (hbot (t+1) (by omega))
  intro i
  rw [(hF i).2]
  apply Set.Subset.antisymm

  · rintro _ ⟨x, hx, rfl⟩
    exact hx
  · intro z hz
    change z ∈ generatedLayer S i at hz
    have hz₁ : z ∈ generatedLayer S 1 := by
      cases i with
      | zero => simpa only [hzero S] using hz
      | succ i => exact hdec S (Nat.succ_pos _) hz
    refine ⟨e.symm ⟨z,hz₁⟩, ?_, ?_⟩
    · change ((e (e.symm ⟨z,hz₁⟩) : generatedLayer S 1) : V) ∈ generatedLayer S i
      simpa using hz
    · simp

end WeightedFiltration


open GradedSpec InvMultidegreeDataSpec InvTagsSpec InvExtensionSpec
open InvTagModelSpec InvRankDataSpec.Filtration

open private budget_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient

/-- Rational bases of every exact weight layer in the two input coordinate systems. -/
private theorem pairedLayerBases
    (spanBasis : generatedBracketSpan_rational_basisStatement.{u})
    (spanGenerators : pairedGenerator_rational_spanStatement.{u,v})
    (wordZero : pairedWord_zeroStatement.{u,v})
    (t : ℕ) :
    ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (X : FilteredNilmanifold N t)
      (B : AdaptedIntegralBasis X d) (l c : ℕ) (s : CoefficientLifts B A c)
      (W L P : ∀ i, Submodule ℝ (CoefficientSpace X.toFilteredLieGroup i))
      (D : Filtration N (totalDegreeSet 2 t)) (b : ComponentBases D) (q : ℕ)
      (G : GridModel b q (squareZeroSupport : Set _))
      (hD : UsesOriginalLayers X.toFilteredLieGroup D),
      RankAtMost X.toFilteredLieGroup l →
      ControlledModel B A c → ControlledModel G.basis A c →
      IsControlledBasis b B A c → HasControlledComponentCoordinates G A c →
      (∀ i : Fin (t + 1), 0 < i.val →
        ControlledLiftedSpace s i (W i) ∧ ControlledLiftedSpace s i (L i) ∧
          ControlledLiftedSpace s i (P i)) →
      let S := pairedGenerators G hD s.lift W L P
      let R := productBasis B.basis G.basis.basis
      let M := ⌈Q A c⌉₊
      let H := budget (d + G.dim + ∑ a, b.dim a) M C
      1 ≤ H ∧
      (∀ i j k, RationalEntryHeightAtMost (R.repr ⁅R i,R j⁆ k) H) ∧
      ∀ i : ℕ, ∃ (e : ℕ) (E : Module.Basis (Fin e) ℝ (generatedLayer S i)),
        ∀ j k, RationalEntryHeightAtMost (R.repr (E j : N.Algebra × G.group.Algebra) k) H := by
  classical
  obtain ⟨K,hK⟩ := spanGenerators t
  refine ⟨K + 2*t + 1, ?_⟩
  intro A hA N d X B l c s W L P D b q G hD hr hB hG hb hcoords hspaces
  dsimp only
  let M := ⌈Q A c⌉₊
  let n := d + G.dim + ∑ a, b.dim a
  let J := budget n M K
  let S := pairedGenerators G hD s.lift W L P
  let R := productBasis B.basis G.basis.basis
  obtain ⟨hM, hQM, _⟩ := ceil_Q hA c
  have hJ : 1 ≤ J := hM.trans (le_budget n M K hM)
  have hJH : J ≤ budget n M (K + 2*t + 1) :=
    budget_mono le_rfl le_rfl (by omega) hM
  obtain ⟨_, MB, _, hMB, hBr⟩ := hB
  obtain ⟨_, MG, _, hMG, hGr⟩ := hG
  have hB' : ChartSpec.RationalBasis B.basis M :=
    fun i j k => height_mono (hBr i j k) (hMB.trans hQM)
  have hG' : ChartSpec.RationalBasis G.basis.basis M :=
    fun i j k => height_mono (hGr i j k) (hMG.trans hQM)
  have hR : ∀ i j k, RationalEntryHeightAtMost (R.repr ⁅R i,R j⁆ k) J :=
    fun i j k => entryHeight_mono (le_budget n M K hM)
      (productBasis_bracket B.basis G.basis.basis hM hB' hG' i j k)
  refine ⟨hJ.trans hJH, fun i j k => entryHeight_mono hJH (hR i j k), ?_⟩
  intro i
  let I := budget (d + ∑ a, b.dim a) M K
  let T (i : ℕ) := {z ∈ S i | (∀ j, RationalEntryHeightAtMost (B.basis.repr z.1 j) I) ∧
      ∀ j, RationalEntryHeightAtMost (G.basis.basis.repr z.2 j) I}
  have hI : I ≤ J := budget_mono (by dsimp [n]; omega) le_rfl le_rfl hM
  have hT : ∀ i x, x ∈ T i → ∀ j, RationalEntryHeightAtMost (R.repr x j) J := by
    intro i x hx j
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    cases j with
    | inl j => exact entryHeight_mono hI (by simpa only [R, productBasis_repr_left] using hx.2.1 j)
    | inr j => exact entryHeight_mono hI (by simpa only [R, productBasis_repr_right] using hx.2.2 j)
  have hS : ∀ i, S i ⊆ Submodule.span ℝ (T i) :=
    hK B G hD s W L P hM hQM hB' hb hcoords hspaces
  obtain ⟨e,E,hE⟩ := spanBasis R hJ hR S T (fun _ _ hx => hx.1) hS hT
    (fun w hw ht => wordZero G hD s.lift W L P hr w hw (Or.inl ht)) 1 i
  have hd : d + G.dim ≤ n := by dsimp [n]; omega
  have hH : budget (d + G.dim) J (2*t) ≤ budget n M (K + 2*t + 1) := by
    apply (budget_mono hd le_rfl le_rfl hJ).trans
    exact GridsInducedCoordinates.iteratedBudget_comp hM
  exact ⟨e,E,fun j k => entryHeight_mono hH (hE j k)⟩

open private realizeBchGroup from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates

set_option backward.isDefEq.respectTransparency false in
private theorem realizeBchInCoordinates {U V : Type u} [LieRing U] [LieAlgebra ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {G : Type v} [TopologicalSpace G] {P : NilpotentLieGroup.{0,0}}
    (C : U ≃ₗ[ℝ] V) (e : V ≃ₜ G) (a : U ≃ₗ⁅ℝ⁆ P.Algebra)
    (e₀ : U ≃ P.G) (t : ℕ) (ht : LieModule.lowerCentralSeries ℝ U U t = ⊥)
    (hmul : ∀ x y, e₀ (BchPolynomialSpec.lawValue t x y) = e₀ x * e₀ y)
    (hzero : e₀ 0 = 1) (hinv : ∀ x, e₀ (-x) = (e₀ x)⁻¹)
    (hex : ∀ x, P.exp (a x) = e₀ x) :
    ∃ H : NilpotentLieGroup.{u,v}, Nonempty (H.Algebra ≃ₗ⁅ℝ⁆ U) := by
  let F : G ≃ P.G := (e.toEquiv.symm.trans C.toEquiv.symm).trans e₀
  letI : Group G := F.group
  let f : G ≃* P.G := F.mulEquiv
  letI : Group.IsNilpotent G :=
    Group.nilpotent_of_surjective f.symm.toMonoidHom f.symm.surjective
  have hf (x : U) : f (e (C x)) = e₀ x := by
    change e₀ (C.symm (e.symm (e (C x)))) = _
    rw [e.symm_apply_apply, C.symm_apply_apply]
  have hm (x y : U) : e (C (BchPolynomialSpec.lawValue t x y)) = e (C x) * e (C y) := by
    apply f.injective
    rw [map_mul, hf, hf, hf, hmul]
  have hi (x : V) : e (-x) = (e x)⁻¹ := by
    obtain ⟨x,rfl⟩ := C.surjective x
    apply f.injective
    rw [← map_neg, map_inv, hf, hf, hinv]
  have h1 : e 0 = 1 := by
    rw [← map_zero C]
    apply f.injective
    rw [hf, map_one, hzero]
  have hradial (x : V) (p q : ℝ) :
      e ((p+q) • x) = e (p • x) * e (q • x) := by
    obtain ⟨x,rfl⟩ := C.surjective x
    apply f.injective
    simp only [← map_smul C, map_mul, hf, ← hex, map_smul a]
    exact (ExpDerivative.oneParameter P (a x)).2 p q
  obtain ⟨H,_,L,_,_,_,_⟩ := realizeBchGroup C e t ht hm hi h1 hradial
  exact ⟨H, ⟨L⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Use the same BCH group law on finite coordinate tuples in the prescribed
group universe. The global chart has the original algebra's model universe. -/
private theorem realizeWithGroupUniverse {U : Type u} [LieRing U] [LieAlgebra ℝ U]
    {d : ℕ} (B : Module.Basis (Fin d) ℝ U)
    (t : ℕ) (ht : LieModule.lowerCentralSeries ℝ U U t = ⊥) :
    ∃ H : NilpotentLieGroup.{u,v}, Nonempty (H.Algebra ≃ₗ⁅ℝ⁆ U) := by
  let E := Fin d → ℝ
  let c : U ≃ₗ[ℝ] E := B.equivFun
  let lie (x y : E) : E := c ⁅c.symm x, c.symm y⁆
  let h : InvBCHSpec.RealLieBracket E :=
    { bracket := lie
      add_lie := by intro x y z; simp only [lie, map_add, add_lie]
      lie_add := by intro x y z; simp only [lie, map_add, lie_add]
      lie_self := by intro x; simp [lie]
      leibniz_lie := by
        intro x y z
        simp only [lie, LinearEquiv.symm_apply_apply, ← map_add]
        exact congrArg c (leibniz_lie (c.symm x) (c.symm y) (c.symm z))
      lie_smul := by intro r x y; simp only [lie, map_smul, lie_smul] }
  letI := h
  let l : U ≃ₗ⁅ℝ⁆ E :=
    { c with
      map_lie' := by
        intro x y
        change c ⁅x,y⁆ = lie (c x) (c y)
        simp [lie] }
  have htE : LieModule.lowerCentralSeries ℝ E E t = ⊥ := by
    rw [← LieIdeal.lowerCentralSeries_map_eq t (f := l.toLieHom) l.surjective, ht]
    exact LieIdeal.map_eq_bot_iff.mpr bot_le
  obtain ⟨P,e₀,a,_,_,hmul,hzero,hinv,_,hex,_⟩ := InvBCH.realization t htE
  let V := ULift.{u} E
  let G := ULift.{v} E
  let C : U ≃ₗ[ℝ] V := c.trans ULift.moduleEquiv.symm
  letI : FiniteDimensional ℝ V := Module.Finite.of_basis (B.map C)
  let e : V ≃ₜ G := Homeomorph.ulift.trans Homeomorph.ulift.symm
  let f := l.toLinearEquiv.toEquiv.trans e₀
  have hmul' (x y : U) : f (BchPolynomialSpec.lawValue t x y) = f x * f y := by
    change e₀ (l.toLieHom (BchPolynomialSpec.lawValue t x y)) =
      e₀ (l.toLieHom x) * e₀ (l.toLieHom y)
    rw [BchPolynomial.naturality t t ht htE l.toLieHom, hmul]
  exact realizeBchInCoordinates C e (l.trans a) f t ht hmul'
    (by simpa [f] using hzero)
    (fun x => by simpa [f] using hinv (l x))
    (fun x => hex (l x))

private theorem filtered_nilpotent {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    (F : FilteredLieGroup N t) : N.lowerCentral (t+1) = ⊥ := by
  obtain ⟨L,_⟩ := Bch.logarithmFiltration N t F
  simpa [NilpotentLieGroup.lowerCentral] using
    lieFiltration_nilpotent L.layer L.layer_zero L.layer_one L.bracket_mem
      (L.trivial (t+1) (Nat.lt_succ_self _))

private theorem bracket_entryHeight {V : Type u} [LieRing V] [LieAlgebra ℝ V]
    {d M : ℕ} (B : Module.Basis (Fin d) ℝ V) (hM : 1 ≤ M)
    (hB : ∀ i j k, RationalEntryHeightAtMost (B.repr ⁅B i,B j⁆ k) M)
    (x y : V) (hx : ∀ j, RationalEntryHeightAtMost (B.repr x j) M)
    (hy : ∀ j, RationalEntryHeightAtMost (B.repr y j) M) :
    ∀ k, RationalEntryHeightAtMost (B.repr ⁅x,y⁆ k) (budget d M 2) := by
  let J := budget d M 1
  have hMJ : M ≤ J := le_budget d M 1 hM
  have ha (j k : Fin d) : RationalEntryHeightAtMost (B.repr ⁅x,B j⁆ k) J := by
    have h : ⁅x,B j⁆ = ∑ i : Fin d, B.repr x i • ⁅B i,B j⁆ := by
      conv_lhs => rw [← B.sum_repr x]
      simp only [sum_lie, smul_lie]
    rw [h]
    change RationalEntryHeightAtMost (B.coord k _) _
    simp only [map_sum, map_smul, smul_eq_mul]
    apply entryHeight_mono ((RationalOps.iteratedGrowth d M 0 d hM le_rfl).1.2.2.1)
    apply entryHeight_sum_mul (hM.trans (le_budget d M 0 hM))
    · exact fun j => entryHeight_mono (le_budget d M 0 hM) (hx j)
    · exact fun i => entryHeight_mono (le_budget d M 0 hM) (hB i j k)
  intro k
  have h : ⁅x,y⁆ = ∑ j : Fin d, B.repr y j • ⁅x,B j⁆ := by
    conv_lhs => rw [← B.sum_repr y]
    simp only [lie_sum, lie_smul]
  rw [h]
  change RationalEntryHeightAtMost (B.coord k _) _
  simp only [map_sum, map_smul, smul_eq_mul]
  exact entryHeight_mono ((RationalOps.iteratedGrowth d M 1 d hM le_rfl).1.2.2.1)
    (entryHeight_sum_mul (hM.trans hMJ) _ _ (fun j => entryHeight_mono hMJ (hy j)) (fun j => ha j k))

private theorem controlledCount_add {A : ℝ} {c d e : ℕ} (hA : 2 ≤ A)
    (hd : ControlledCount A c d) (he : ControlledCount A c e) :
    ControlledCount A (c+1) (d+e) := by
  unfold ControlledCount power at *
  rw [Nat.cast_add, pow_succ]
  calc
    _ ≤ A^c + A^c := add_le_add hd he
    _ = A^c * 2 := by ring
    _ ≤ A^c * A := mul_le_mul_of_nonneg_left hA (by positivity)

private theorem layerCoordinates {V : Type u} [LieRing V] [LieAlgebra ℝ V]
    {S : ℕ → Set V} (hdec : generatedLayer_antitoneStatement.{u})
    (hzero : generatedLayer_zeroStatement.{u}) {H : NilpotentLieGroup.{u,v}} {t : ℕ}
    {F : FilteredLieGroup H t} (L : H.Algebra ≃ₗ⁅ℝ⁆ generatedLayer S 1)
    (himg : ∀ i, (fun x : H.Algebra => ((L x : generatedLayer S 1) : V)) '' F.lieLayer i =
      (generatedLayer S i : Set V))
    {d e M : ℕ} (B : Module.Basis (Fin d) ℝ V)
    (E : Module.Basis (Fin e) ℝ (generatedLayer S 1))
    (hM : 1 ≤ M)
    (hE : ∀ j k, RationalEntryHeightAtMost (B.repr (E j : V) k) M)
    (hbasis : ∀ i, ∃ (m : ℕ) (a : Module.Basis (Fin m) ℝ (generatedLayer S i)),
      ∀ j k, RationalEntryHeightAtMost (B.repr (a j : V) k) M)
    (preimage : preimage_coordinate_heightStatement.{u,u}) :
    RationalFiltration (E.map L.symm.toLinearEquiv) F (budget (d+e) M 2) := by
  intro i _
  obtain ⟨m,a,ha⟩ := hbasis i
  have hle : generatedLayer S i ≤ generatedLayer S 1 := by
    cases i with
    | zero => rw [hzero S]
    | succ i => exact hdec S (Nat.succ_pos _)
  let f := L.symm.toLinearEquiv.toLinearMap.comp (LieSubalgebra.inclusion hle).toLinearMap
  let b := E.map L.symm.toLinearEquiv
  have hf (x : generatedLayer S i) : ((L (f x) : generatedLayer S 1) : V) = (x : V) := by
    change (↑(L (L.symm ((LieSubalgebra.inclusion hle) x))) : V) = _
    rw [L.apply_symm_apply]
    rfl
  have hfi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [← hf x, ← hf y, he]
  refine ⟨m, f ∘ a, a.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hfi), ?_, ?_⟩
  · rw [Set.range_comp, ← Submodule.map_span, a.span_eq]
    ext z
    constructor
    · rintro ⟨x,_,rfl⟩
      have hx : ((L (f x) : generatedLayer S 1) : V) ∈ generatedLayer S i := by
        rw [hf]
        exact x.property
      change ((L (f x) : generatedLayer S 1) : V) ∈ (generatedLayer S i : Set V) at hx
      rw [← himg i] at hx
      obtain ⟨y,hy,he⟩ := hx
      have h : y = f x := L.injective (Subtype.ext he)
      exact h ▸ hy
    · intro hz
      have h : ((L z : generatedLayer S 1) : V) ∈ (generatedLayer S i : Set V) := by
        rw [← himg i]
        exact Set.mem_image_of_mem _ hz
      let x : generatedLayer S i := ⟨_,h⟩
      exact ⟨x, trivial, L.injective (Subtype.ext (hf x))⟩
  · intro j k
    change RationalEntryHeightAtMost (b.repr (f (a j)) k) _
    have hh := preimage E B (generatedLayer S 1).toSubmodule.subtype
      Subtype.val_injective hM hE ((LieSubalgebra.inclusion hle) (a j)) (ha j) k
    change RationalEntryHeightAtMost
      (E.repr (L (L.symm (LieSubalgebra.inclusion hle (a j)))) k) _
    rw [L.apply_symm_apply]
    exact hh


private theorem realizeWeightedAlgebra {V : Type u}
    [LieRing V] [LieAlgebra ℝ V] (S : ℕ → Set V)
    (hzero : generatedLayer_zeroStatement.{u})
    (hmono : generatedBracketSpan_antitoneStatement.{u})
    (hbracket : generatedBracketSpan_bracketStatement.{u})
    {t : ℕ} (htriv : ∀ i, t < i → generatedLayer S i = ⊥)
    {d : ℕ} (B : Module.Basis (Fin d) ℝ (generatedLayer S 1)) :
    ∃ H : NilpotentLieGroup.{u,v}, Nonempty (H.Algebra ≃ₗ⁅ℝ⁆ generatedLayer S 1) := by
  let U := generatedLayer S 1
  let L := weightedLayer S
  have h₁ : L 1 = ⊤ := weightedLayer_one S
  have h₀ : L 0 = ⊤ := by
    change (generatedLayer S 0).comap (generatedLayer S 1).incl = ⊤
    rw [hzero S]
    exact h₁
  have hb : L (t+1) = ⊥ := by
    apply bot_unique
    intro x hx
    change (x : V) ∈ generatedLayer S (t+1) at hx
    rw [htriv (t+1) (Nat.lt_succ_self _)] at hx
    change x = 0
    exact Subtype.ext hx
  have hbr i j ⦃x y : U⦄ (hx : x ∈ L i) (hy : y ∈ L j) : ⁅x,y⁆ ∈ L (i+j) :=
    hmono S (by decide : 1 ≤ 1+1) le_rfl
      (hbracket S (show (x : V) ∈ generatedBracketSpan S 1 i from hx)
        (show (y : V) ∈ generatedBracketSpan S 1 j from hy))
  have hnil := lieFiltration_nilpotent L h₀ h₁ hbr hb
  exact realizeWithGroupUniverse B t hnil


open InvTagModelRealizationSpec

set_option maxHeartbeats 1800000 in
theorem realizePairedModel_conditional.{model,grp}
    (hdec : generatedLayer_antitoneStatement.{model})
    (hzero : generatedLayer_zeroStatement.{model})
    (hmono : generatedBracketSpan_antitoneStatement.{model})
    (hbracket : generatedBracketSpan_bracketStatement.{model})
    (spanBasis : generatedBracketSpan_rational_basisStatement.{model})
    (spanGenerators : pairedGenerator_rational_spanStatement.{model,grp})
    (wordZero : pairedWord_zeroStatement.{model,grp})
    (layerTrivial : pairedLayer_trivialStatement.{model,grp})
    (preimage : preimage_coordinate_heightStatement.{model,model}) :
    realizePairedModelStatement.{model,grp} := by
  classical
  intro t c
  obtain ⟨K,hK⟩ := pairedLayerBases spanBasis spanGenerators wordZero t
  obtain ⟨C₀,hC₀⟩ := Grids.budget.2.2 K (c+2) (c+1)
  obtain ⟨C₁,hC₁⟩ := Grids.budget.2.2 2 (c+2) C₀
  obtain ⟨C₂,hC₂⟩ := Grids.budget.2.2 2 (c+3) C₁
  let c' := max (c+2) (max C₁ C₂)
  obtain ⟨C₃,hC₃⟩ := adaptedGrid_twoTargets.{model,grp,model,grp,0,0} t c'
  refine ⟨C₃+1, ?_⟩
  intro A hA N d X B l s ht hl hr hB W L P hspaces D b q G hD hb hq hqA hG hcoords
  dsimp only
  let S := pairedGenerators G hD s.lift W L P
  let R := productBasis B.basis G.basis.basis
  let n := d + G.dim + ∑ a, b.dim a
  let M := ⌈Q A c⌉₊
  let J := budget n M K
  let J' := budget n J 2
  obtain ⟨hJ,hR,hbasis⟩ :=
    hK A hA N d X B l c s W L P D b q G hD hr hB hG hb hcoords hspaces
  obtain ⟨e,E,hE⟩ := hbasis 1
  have htriv : ∀ i, t < i → generatedLayer S i = ⊥ :=
    fun i hi => layerTrivial G hD s.lift W L P hr hi
  obtain ⟨H,⟨I⟩⟩ := realizeWeightedAlgebra S hzero hmono hbracket htriv E
  obtain ⟨F,hF,himg⟩ := filteredWeightedModel S hdec hzero hmono hbracket htriv H I
  let ι : H.Algebra →ₗ⁅ℝ⁆ (N.Algebra × G.group.Algebra) :=
    (generatedLayer S 1).incl.comp I.toLieHom
  have hι : Function.Injective ι := Subtype.val_injective.comp I.injective
  let B₀ := E.map I.symm.toLinearEquiv
  have hBE (j : Fin e) : ι (B₀ j) = (E j : N.Algebra × G.group.Algebra) := by
    change (I (I.symm (E j)) : N.Algebra × G.group.Algebra) = _
    rw [I.apply_symm_apply]
  have hRdim : Module.finrank ℝ (N.Algebra × G.group.Algebra) = d + G.dim := by
    simpa using Module.finrank_eq_card_basis R
  have hed : e ≤ d + G.dim := by
    rw [← hRdim, ← show Module.finrank ℝ _ = e from by
      simpa using Module.finrank_eq_card_basis B₀]
    letI : FiniteDimensional ℝ (N.Algebra × G.group.Algebra) := Module.Finite.of_basis R
    exact LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) hι
  have hnd : d + G.dim ≤ n := by dsimp [n]; omega
  have hn : ControlledCount A (c+2) n := by
    apply controlledCount_add hA (controlledCount_add hA hB.1 hG.1)
    exact hb.1.trans (power_mono hA (Nat.le_succ _))
  obtain ⟨hM,_,hMQ⟩ := ceil_Q hA c
  have hJQ : (J : ℝ) ≤ Q A C₀ := hC₀ A n M hA hM hn hMQ
  have hJJ' : J ≤ J' := le_budget n J 2 hJ
  have hJ' : 1 ≤ J' := hJ.trans hJJ'
  have hJ'Q : (J' : ℝ) ≤ Q A C₁ := hC₁ A n J hA hJ hn hJQ
  have hdim : ControlledCount A c' e := by
    exact (Nat.cast_le.mpr (hed.trans hnd)).trans (hn.trans
      (power_mono hA (le_max_left _ _)))
  have hn₂ : ControlledCount A (c+3) (n+n) := controlledCount_add hA hn hn
  have hH : (budget (n+n) J' 2 : ℝ) ≤ Q A C₂ := hC₂ A (n+n) J' hA hJ' hn₂ hJ'Q
  have hbound (m : ℕ) (hm : m ≤ n+n) :
      (budget m J' 2 : ℝ) ≤ Q A c' :=
    (Nat.cast_le.mpr (budget_mono hm le_rfl le_rfl hJ')).trans
      (hH.trans (Q_mono hA (by dsimp [c']; omega)))
  have hbr (i j k : Fin e) :
      RationalEntryHeightAtMost (B₀.repr ⁅B₀ i,B₀ j⁆ k) (Q A c') := by
    have hv : ∀ r, RationalEntryHeightAtMost (R.repr (ι ⁅B₀ i,B₀ j⁆) r) J' := by
      intro r
      rw [ι.map_lie, hBE, hBE]
      exact entryHeight_mono (budget_mono hnd le_rfl le_rfl hJ)
        (bracket_entryHeight R hJ hR _ _ (hE i) (hE j) r)
    have hιE : ∀ j k, RationalEntryHeightAtMost (R.repr (ι (B₀ j)) k) J' := by
      intro j k
      rw [hBE]
      exact entryHeight_mono hJJ' (hE j k)
    exact height_mono (preimage B₀ R ι.toLinearMap hι hJ' hιE _ hv k)
      (hbound (d + G.dim + e) (by omega))
  have hrat : RationalFiltration B₀ F (Q A c') := by
    have h := layerCoordinates hdec hzero I himg R E hJ' (fun j k => entryHeight_mono hJJ' (hE j k))
      (fun i => by
        obtain ⟨m,a,ha⟩ := hbasis i
        exact ⟨m,a,fun j k => entryHeight_mono hJJ' (ha j k)⟩) preimage
    intro i hi
    obtain ⟨m,a,ha,hspan,hh⟩ := h i hi
    exact ⟨m,a,ha,hspan,fun j k => height_mono (hh j k)
      (hbound (d + G.dim + e) (by omega))⟩
  let T₁ : LatticeTarget.{model,grp,model,grp} (N := H) t :=
    ⟨N,d,X,B,LieHom.fst ℝ _ _ |>.comp ι⟩
  let T₂ : LatticeTarget.{model,grp,0,0} (N := H) t :=
    ⟨G.group,G.dim,G.space,G.basis,LieHom.snd ℝ _ _ |>.comp ι⟩
  have hc : c ≤ c' := by dsimp [c']; omega
  have hJc : (J : ℝ) ≤ Q A c' :=
    (Nat.cast_le.mpr hJJ').trans (hJ'Q.trans (Q_mono hA (by dsimp [c']; omega)))
  have hT₁ : TargetBound B₀ t A c' T₁ := by
    obtain ⟨hd,m,_,hm,hheight⟩ := hB
    refine ⟨filtered_nilpotent X.toFilteredLieGroup,hd.trans (power_mono hA hc),
      fun i j k => height_mono (hheight i j k) (hm.trans (Q_mono hA hc)), ?_⟩
    intro i j
    change RationalEntryHeightAtMost (B.basis.repr (ι (B₀ i)).1 j) _
    rw [hBE, ← productBasis_repr_left]
    exact height_mono (hE i _) hJc
  have hT₂ : TargetBound B₀ t A c' T₂ := by
    obtain ⟨hd,m,_,hm,hheight⟩ := hG
    refine ⟨filtered_nilpotent G.space.toFilteredLieGroup,hd.trans (power_mono hA hc),
      fun i j k => height_mono (hheight i j k) (hm.trans (Q_mono hA hc)), ?_⟩
    intro i j
    change RationalEntryHeightAtMost (G.basis.basis.repr (ι (B₀ i)).2 j) _
    rw [hBE, ← productBasis_repr_right]
    exact height_mono (hE i _) hJc
  obtain ⟨Y,B',p,r,hY,hp,hr',hΛ₁,hΛ₂,hd',hB',hp',hr''⟩ :=
    hC₃ A hA F B₀ T₁ T₂ hF hdim hbr hrat hT₁ hT₂
  have hc₃ : C₃ ≤ C₃ + 1 := Nat.le_succ _
  refine ⟨H,Y,e,B',ι,p,r,hι,?_,hp,hr',hΛ₁,hΛ₂,?_,
    fun i j => height_mono (hp' i j) (Q_mono hA hc₃),
    fun i j => height_mono (hr'' i j) (Q_mono hA hc₃)⟩
  · intro i _
    change ι '' H.exp ⁻¹' (Y.layer i : Set H.G) = _
    rw [hY i]
    exact himg i
  · obtain ⟨hM',hQM',hM'Q⟩ := ceil_Q hA C₃
    exact ⟨hd'.trans (power_mono hA hc₃), ⌈Q A C₃⌉₊, hM', hM'Q,
      fun i j k => height_mono (hB' i j k) hQM'⟩

end

end LocalUniformity.InvTagModelRealization

universe v8_closure_19809db5dd6e2aca_u0 v8_closure_19809db5dd6e2aca_u1
theorem _root_.«LocalUniformity».«InvTagModelRealization».«realizePairedModel» : _root_.«LocalUniformity».«InvTagModelRealizationSpec».«realizePairedModelStatement».{v8_closure_19809db5dd6e2aca_u0, v8_closure_19809db5dd6e2aca_u1} :=
  @_root_.«LocalUniformity».«InvTagModelRealization».«realizePairedModel_conditional».{v8_closure_19809db5dd6e2aca_u0, v8_closure_19809db5dd6e2aca_u1} (@_root_.«LocalUniformity».«InvTagModelAlgebra».«generatedLayer_antitone».{v8_closure_19809db5dd6e2aca_u0}) (@_root_.«LocalUniformity».«InvTagModelAlgebra».«generatedLayer_zero».{v8_closure_19809db5dd6e2aca_u0}) (@_root_.«LocalUniformity».«InvTagModelAlgebra».«generatedBracketSpan_antitone».{v8_closure_19809db5dd6e2aca_u0}) (@_root_.«LocalUniformity».«InvTagModelAlgebra».«generatedBracketSpan_bracket».{v8_closure_19809db5dd6e2aca_u0}) (@_root_.«LocalUniformity».«InvTagModelAlgebra».«generatedBracketSpan_rational_basis».{v8_closure_19809db5dd6e2aca_u0}) (@_root_.«LocalUniformity».«InvTagModelAlgebra».«pairedGenerator_rational_span».{v8_closure_19809db5dd6e2aca_u0, v8_closure_19809db5dd6e2aca_u1}) (@_root_.«LocalUniformity».«InvTagModelAlgebra».«pairedWord_zero».{v8_closure_19809db5dd6e2aca_u0, v8_closure_19809db5dd6e2aca_u1}) (@_root_.«LocalUniformity».«InvTagModelAlgebra».«pairedLayer_trivial».{v8_closure_19809db5dd6e2aca_u0, v8_closure_19809db5dd6e2aca_u1}) (@_root_.«LocalUniformity».«InvTagModelAlgebra».«preimage_coordinate_height».{v8_closure_19809db5dd6e2aca_u0, v8_closure_19809db5dd6e2aca_u0})
