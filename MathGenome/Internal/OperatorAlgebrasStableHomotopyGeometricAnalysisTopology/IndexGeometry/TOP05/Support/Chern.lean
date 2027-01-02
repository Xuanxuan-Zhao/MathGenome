import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_1
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Chern
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C3_4
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointTopology Characteristic ProjectiveFormula P202Specs.CupProduct
namespace IndexGeometry.TOP05.Chern
open ChernSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2500000
set_option linter.style.haveILetI false
open private detectingCW metricCW from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_14
open private changeRep from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C3_4

theorem integral : ChernSpec.integral := by
  refine ⟨P202.CupProduct.cohomologyRing ℤ, P202.CupProduct.cohomologyRing ℚ,
    Characteristic.complex, complexLine, splitComplex, whitneyComplex, comparisonConjugate,
    comparisonComplex, complexificationExists, pontryaginNatural, pontryaginZero, pontryaginTop, ?_⟩
  intro μ B _ V W h e i
  exact ProjectiveIso.classes_eq e h μ (by decide : 0 < 2) complex_scalarSign
    (Characteristic.complex μ V) (Characteristic.complex μ W) i

theorem common : ChernSpec.common := by
  intro R _ B _ V W
  obtain ⟨Y,t,s,p,hp⟩ := detectingCW R B
  obtain ⟨a⟩ := metricCW (V.pullback p)
  obtain ⟨b⟩ := metricCW (W.pullback p)
  exact commonLines V W (FlagSplitting.complex R).2 p hp a b

variable {X : Type} [TopologicalSpace X]

private lemma tensorRank {K : Type} [RCLike K] (V W : VBundle K X) : (V.tensor W).rank = V.rank * W.rank := by
  change Module.finrank K (V.dual.F →L[K] W.F) = _
  rw [← (LinearMap.toContinuousLinearMap : (V.dual.F →ₗ[K] W.F) ≃ₗ[K] _).finrank_eq,
    Module.finrank_linearMap]
  change Module.finrank K (V.F →L[K] K) * W.rank = _
  rw [← (LinearMap.toContinuousLinearMap : (V.F →ₗ[K] K) ≃ₗ[K] _).finrank_eq,
    Module.finrank_linearMap, Module.finrank_self, mul_one]
  rfl

private lemma root_tensor (μ : ZRing) (V W : VBundle ℂ X) (h : V.rank = 1) (k : W.rank = 1) :
    root μ (V.tensor W) = root μ V + root μ W := by
  obtain ⟨E,l,_⟩ := complexLine
  obtain ⟨t,ht⟩ := (l V h).2.2.2.2 W k
  unfold root
  rw [(l _ t).2.1 μ,(l V h).2.1 μ,(l W k).2.1 μ,ht,map_add]

private def proj {K : Type} [RCLike K] {V : VBundle K X} {L : Fin V.rank → VBundle K X}
    (a : LineSplitting V L) (x : X) (i : Fin V.rank) : V.E x →L[K] (L i).E x :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj i).comp (a.coord x).toLinearMap)

section Coordinates
variable {K : Type} [RCLike K] {V W : VBundle K X}
  {L : Fin V.rank → VBundle K X} {M : Fin W.rank → VBundle K X}
  (a : LineSplitting V L) (b : LineSplitting W M)
private def pre (x : X) (i : Fin V.rank) :
    (L i).dual.E x →L[K] V.dual.E x :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f => f.comp (proj a x i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }


private def entry (x : X) (i : Fin V.rank) (j : Fin W.rank) :
    (V.tensor W).E x →ₗ[K] ((L i).tensor (M j)).E x where
  toFun T := (proj b x j).comp (T.comp (pre a x i))
  map_add' T U := by apply ContinuousLinearMap.ext; intro f; exact map_add (proj b x j) _ _
  map_smul' c T := by apply ContinuousLinearMap.ext; intro f; exact map_smul (proj b x j) _ _

private lemma dualExpand (x : X) (f : V.E x →L[K] K) :
    ∃ g : ∀ i, (L i).dual.E x, f = ∑ i, (pre a x i) (g i) := by
  let u (i : Fin V.rank) : (L i).E x →ₗ[K] V.E x :=
    (a.coord x).symm.toLinearMap.comp (LinearMap.single K (fun j => (L j).E x) i)
  refine ⟨fun i => f.comp (u i).toContinuousLinearMap, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [sum_apply]
  change f v = ∑ i, f ((a.coord x).symm (Pi.single i (a.coord x v i)))
  rw [← map_sum, ← map_sum, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]

private lemma entryCont (i : Fin V.rank) (j : Fin W.rank) :
    Continuous fun p : (V.tensor W).Total =>
      (⟨p.1,entry a b p.1 i j p.2⟩ : ((L i).tensor (M j)).Total) := by
  apply Bundles.LineClass.continuousHom (L i).dual (M j) _ (FiberBundle.continuous_proj _ _)
  intro z v hv
  let d (p : (V.tensor W).Total) : V.dual.E p.1 := (pre a p.1 i) (v p)
  have hd : ContinuousAt (fun p => (⟨p.1,d p⟩ : V.dual.Total)) z := by
    have c : Continuous (fun q : (L i).dual.Total =>
        (⟨q.1,(pre a q.1 i) q.2⟩ : V.dual.Total)) := by
      apply Bundles.LineClass.continuousHom V (VBundle.scalar K X) _ (FiberBundle.continuous_proj _ _)
      intro y w hw
      exact ContinuousAt.clm_bundle_apply (𝕜 := K) (F₁ := (L i).F) (E₁ := (L i).E)
        (F₂ := (VBundle.scalar K X).F) (E₂ := (VBundle.scalar K X).E)
        (b := fun q : (L i).dual.Total => q.1) (ϕ := fun q => q.2)
        (v := fun q => a.coord q.1 (w q) i) continuousAt_id
        ((a.continuous i).continuousAt.comp hw)
    exact c.continuousAt.comp hv
  exact (b.continuous j).continuousAt.comp (ContinuousAt.clm_bundle_apply
    (𝕜 := K) (F₁ := V.dual.F) (F₂ := W.F) (E₁ := V.dual.E) (E₂ := W.E)
    (b := fun p : (V.tensor W).Total => p.1) (ϕ := fun p => p.2)
    (v := d) continuousAt_id hd)
end Coordinates

theorem tensor : ChernSpec.tensor := by
  intro μ B _ V W L M a b
  letI := (μ.ring (TopCat.of B)).gradedRing
  let e := (finCongr (tensorRank V W)).trans finProdFinEquiv.symm
  let N := fun k => (L (e k).1).tensor (M (e k).2)
  have r (k) : (N k).rank = 1 :=
    Bundles.LineEuler.tensorRank _ _ (a.rank _) (b.rank _)
  let T := V.tensor W
  let c (x : B) : T.E x →ₗ[ℂ] (∀ k, (N k).E x) :=
    LinearMap.pi fun k => entry a b x (e k).1 (e k).2
  have inj (x) : Function.Injective (c x) := by
    intro u v h
    apply ContinuousLinearMap.ext
    intro f
    obtain ⟨g,hg⟩ := dualExpand a x f
    rw [hg,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => (b.coord x).injective ?_
    funext j
    obtain ⟨k,hk⟩ := e.surjective (i,j)
    have he : entry a b x (e k).1 (e k).2 u = entry a b x (e k).1 (e k).2 v :=
      congrFun h k
    rw [hk] at he
    exact congrArg (fun t : (L i).dual.E x →L[ℂ] (M j).E x => t (g i)) he
  have dim (x) : Module.finrank ℂ (T.E x) = Module.finrank ℂ (∀ k, (N k).E x) := by
    rw [VectorBundle.finrank_eq ℂ T.F T.E,Module.finrank_pi_fintype]
    have h (k) : Module.finrank ℂ ((N k).E x) = 1 :=
      (VectorBundle.finrank_eq ℂ (N k).F (N k).E x).trans (r k)
    simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    rfl
  let s : LineSplitting T N :=
    ⟨r,fun x => LinearEquiv.ofInjectiveOfFinrankEq (c x) (inj x) (dim x),
      fun k => entryCont a b (e k).1 (e k).2⟩
  refine ⟨e,⟨s⟩,?_⟩
  have eq := total_split μ (d := 2) (fun z => (z 0 : ℂ) + Complex.I * z 1) T N
    (splitComplex μ T N s)
  refine eq.trans ?_
  congr 1
  apply List.map_congr_left
  intro k _
  exact congrArg (1 + ·) (root_tensor μ _ _ (a.rank _) (b.rank _))

private def part (Y : TopCat.{0}) (n : ℕ) : HStar ℚ Y →+ HStar ℚ Y where
  toFun x := DirectSum.of _ n (x n)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

theorem rational : ChernSpec.rational := by
  intro μ ν B _
  let Y := TopCat.of B
  letI := (μ.ring Y).gradedRing
  letI := (ν.ring Y).gradedRing
  letI := (ν.ring Y).algebra
  obtain ⟨ρ,hρ⟩ := OrientedTorus.coefficientHom μ ν Y (fun n a => changeRep n a)
    (fun v => ProjectiveFormula.rep_exists v)
    (fun h k => ProjectiveFormula.rep_unique h k)
    (fun a b => ProjectiveRing.reduced_mul (μ.ring Y) (ν.ring Y) a b)
  have changeClass (n) (a : H ℤ Y n) : ∃ b : H ℚ Y n,
      ρ (DirectSum.of _ n a) = DirectSum.of _ n b ∧
      ∀ f, Rep a f → Rep b (fun s => (f s : ℚ)) := by
    obtain ⟨b,hb⟩ := changeRep (K := ℚ) n a
    obtain ⟨f,hf⟩ := ProjectiveFormula.rep_exists a
    exact ⟨b,hρ ⟨f,hf,hb f hf⟩,hb⟩
  have splitQ (V : VBundle ℂ B) (L) (s : LineSplitting V L) :
      ρ (allC μ V) = ((List.finRange V.rank).map fun j => 1 + ρ (root μ (L j))).prod := by
    unfold allC
    rw [total_split μ _ V L (splitComplex μ V L s),map_list_prod,List.map_map]
    simp only [Function.comp_def,map_add,map_one,root,chern]
  refine ⟨ρ,changeClass,?_,splitQ,?_,?_⟩
  · intro V W
    exact (congrArg ρ (whitneyComplex μ V W)).trans (map_mul ρ _ _)
  · intro V W A D S k
    have ht := (pontryaginProduct μ A D S k).1
    have hz := congrArg (fun a => ρ (DirectSum.of (H ℤ Y) (4*k) a)) ht
    rw [map_zsmul,map_zsmul,map_zero,map_zero] at hz
    have vanish : ρ (DirectSum.of (H ℤ Y) (4*k) (defect μ A D S k)) = 0 := by
      have h := congrArg (fun x : HStar ℚ Y => (2 : ℚ)⁻¹ • x) hz
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat, inv_smul_smul₀ (by norm_num : (2 : ℚ) ≠ 0), smul_zero] at h
      exact h
    unfold defect at vanish
    rw [map_sub,map_sub,sub_eq_zero,map_sum,map_sum] at vanish
    refine vanish.trans (Finset.sum_congr rfl ?_)
    intro i _
    rw [of_transport, ← (μ.ring Y).product_eq, ← DirectSum.of_mul_of, map_mul]
  · intro V A L s k
    have graded (n : ℕ) (u : HStar ℤ Y) : ρ (homogeneous Y n u) = part Y n (ρ u) := by
      induction u using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add,map_add,hx,hy,map_add ρ,map_add]
      | of i a =>
        obtain ⟨b,hb,_⟩ := changeClass i a
        rw [homogeneous_of,hb]
        change _ = DirectSum.of _ n ((DirectSum.of _ i b) n)
        split
        · subst i; rw [DirectSum.of_eq_same,hb]
        · rw [DirectSum.of_eq_of_ne _ _ _ (by assumption),map_zero,map_zero]
    rw [← splitQ A.W L s]
    unfold pClass
    rw [of_pontryagin,map_zsmul,graded]
    rfl


/-- Pull the original tensor product to any space splitting the two factors. -/
theorem tensorPull {Y : Type} [TopologicalSpace Y] (μ : ZRing)
    (V W : VBundle ℂ X) (p : C(Y,X))
    (L : Fin V.rank → VBundle ℂ Y) (M : Fin W.rank → VBundle ℂ Y)
    (a : LineSplitting (V.pullback p) L) (b : LineSplitting (W.pullback p) M) :
    letI := (μ.ring (TopCat.of Y)).gradedRing
    ∃ e : Fin (V.tensor W).rank ≃ Fin V.rank × Fin W.rank,
      μ.pullback (TopCat.ofHom p) (allC μ (V.tensor W)) =
        ((List.finRange (V.tensor W).rank).map fun k =>
          1 + (root μ (L (e k).1) + root μ (M (e k).2))).prod := by
  letI := (μ.ring (TopCat.of Y)).gradedRing
  obtain ⟨e,⟨s⟩,_⟩ := tensor μ (V.pullback p) (W.pullback p) L M a b
  obtain ⟨i,_⟩ := (Bundles.Operations.vector V W p).2.2.2.2.2
  let U := (V.tensor W).pullback p
  let N := fun k => (L (e k).1).tensor (M (e k).2)
  let t : LineSplitting U N := ⟨s.rank,fun y => (i.equiv y).trans (s.coord y),
    fun k => (s.continuous k).comp i.continuous⟩
  refine ⟨e,?_⟩
  unfold allC
  rw [total_pull μ _ _ p (Characteristic.complex μ _) (Characteristic.complex μ _)]
  refine (total_split μ _ U N (splitComplex μ U N t)).trans ?_
  congr 1
  apply List.map_congr_left
  intro k _
  exact congrArg (1 + ·) (root_tensor μ _ _ (a.rank _) (b.rank _))
section Gluing
open CategoryTheory Opposite P202Specs.SingularChains P202Specs.CohomologyPairs P202.CupProduct
open scoped Simplicial
variable (r : C(X,ℕ)) (R : Type) [CommRing R] (n : ℕ)
local notation "B" => TopCat.of X
local notation "D" i => TopCat.of (Level r i)
local notation "ι" i => TopCat.ofHom (inclusion r i)

private def joinSimplex : (Σ i : ℕ, Simplex (D i) n) → Simplex B n :=
  fun p => (TopCat.toSSet.map (ι p.1)).app (op ⦋n⦌) p.2

private lemma join_bijective : Function.Bijective (joinSimplex r n) := by
  constructor
  · rintro ⟨i,s⟩ ⟨j,t⟩ e
    have h := congrArg (simplexEquiv B n) e
    simp only [joinSimplex] at h
    have eq (z) : (simplexEquiv (D i) n s z).val = (simplexEquiv (D j) n t z).val :=
      DFunLike.congr_fun h z
    let z : Convexity.StdSimplex ℝ (Fin (n+1)) := Classical.arbitrary _
    have ij : i = j := (simplexEquiv (D i) n s z).property.symm.trans
      ((congrArg r (eq z)).trans (simplexEquiv (D j) n t z).property)
    subst j
    exact congrArg (Sigma.mk i) ((simplexEquiv (D i) n).injective
      (ContinuousMap.ext fun x => Subtype.ext (eq x)))
  · intro s
    let f := simplexEquiv B n s
    let z : Convexity.StdSimplex ℝ (Fin (n+1)) := Classical.arbitrary _
    have h := (IsLocallyConstant.iff_continuous _).mpr (r.continuous.comp f.continuous)
    let g : C(Convexity.StdSimplex ℝ (Fin (n+1)),Level r (r (f z))) :=
      ⟨fun x => ⟨f x,h.apply_eq_of_preconnectedSpace x z⟩,f.continuous.subtype_mk _⟩
    refine ⟨⟨_,(simplexEquiv _ n).symm g⟩,(simplexEquiv B n).injective ?_⟩
    simp only [joinSimplex]
    rfl

private lemma cochainPieces : Function.Bijective (fun a : Cochain R B n =>
    fun i => pullback R (ι i) n a) := by
  let E := Equiv.ofBijective _ (join_bijective r n)
  constructor
  · intro a b h
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R B n)).ext
    intro s
    obtain ⟨⟨i,t⟩,rfl⟩ := E.surjective s
    have e := DFunLike.congr_fun (congrFun h i) (Finsupp.single t 1)
    change a (((chainMap R R (ι i)).f n).hom _) = b (((chainMap R R (ι i)).f n).hom _) at e
    rw [P202.SingularChains.chainMap_single] at e
    exact e
  · intro a
    let g (s : Simplex B n) := a (E.symm s).1 (Finsupp.single (E.symm s).2 1)
    refine ⟨Finsupp.llift R R R _ g,?_⟩
    funext i
    apply (Finsupp.basisSingleOne : Module.Basis _ R (Chains R (D i) n)).ext
    intro t
    rw [Finsupp.coe_basisSingleOne]
    change Finsupp.llift R R R _ g (((chainMap R R (ι i)).f n).hom _) = _
    rw [P202.SingularChains.chainMap_single,Finsupp.llift_apply]
    simp only [Finsupp.lift_apply,Finsupp.sum_single_index,zero_smul,one_smul]
    change g (E ⟨i,t⟩) = _
    exact congrArg (fun p : Σ i : ℕ, Simplex (D i) n => a p.1 (Finsupp.single p.2 1)) (E.symm_apply_apply ⟨i,t⟩)

private lemma restrictDelta (i) (a : Cochain R B n) :
    pullback R (ι i) (n+1) (delta R B n a) =
      delta R (D i) n (pullback R (ι i) n a) := by
  apply LinearMap.ext
  intro v
  exact congrArg a (DFunLike.congr_fun (DiagonalModels.chainBoundary_natural R (ι i) n) v)

private lemma detect (u : H R B n) (h : ∀ i, hPullback R (ι i) n u = 0) : u = 0 := by
  obtain ⟨_,a,rfl,_⟩ := ProjectiveFormula.rep_exists u
  simp only [hPullback_homologyπ] at h
  cases n with
  | zero =>
    apply (homologyπ_eq_zero_iff_zero R B a).mpr
    apply cocycleValue_injective R B 0
    apply (cochainPieces r R 0).1
    funext i
    have hi := (homologyπ_eq_zero_iff_zero R (D i) _).mp (h i)
    dsimp only
    rw [← cocycleValue_pullback,hi,cocycleValue_zero,cocycleValue_zero,map_zero]
  | succ n =>
    apply (homologyπ_eq_zero_iff_positive R B n a).mpr
    choose c hc using fun i => (homologyπ_eq_zero_iff_positive R (D i) n _).mp (h i)
    obtain ⟨b,hb⟩ := (cochainPieces r R n).2 c
    refine ⟨b,(cochainPieces r R (n+1)).1 ?_⟩
    funext i
    dsimp only
    rw [restrictDelta,show pullback R (ι i) n b = c i from congrFun hb i,hc,cocycleValue_pullback]

private lemma glue (v : ∀ i, H R (D i) n) : ∃ u : H R B n, ∀ i, hPullback R (ι i) n u = v i := by
  choose a ha using fun i => (ModuleCat.epi_iff_surjective
    ((ordinaryCochains R R (D i)).homologyπ (n : ℤ))).mp inferInstance (v i)
  obtain ⟨b,hb⟩ := (cochainPieces r R n).2 (fun i => cocycleValue R (D i) n (a i))
  have closed : delta R B n b = 0 := by
    apply (cochainPieces r R (n+1)).1
    funext i
    dsimp only
    rw [restrictDelta,show pullback R (ι i) n b = _ from congrFun hb i,cocycleValue_delta,map_zero]
  refine ⟨(ordinaryCochains R R B).homologyπ _ (cycleOfCochain R B n b closed),?_⟩
  intro i
  rw [hPullback_homologyπ,← ha i]
  apply congrArg _
  apply cocycleValue_injective R (D i) n
  rw [cocycleValue_pullback,cocycleValue_cycleOfCochain]
  exact congrFun hb i

theorem strata : ChernSpec.strata := by
  intro Y _ f K _ j
  constructor
  · intro u v h
    apply sub_eq_zero.mp
    apply detect f K j
    intro i
    rw [map_sub,sub_eq_zero]
    exact congrFun h i
  · intro v
    obtain ⟨u,h⟩ := glue f K j v
    exact ⟨u,funext h⟩
end Gluing

open CategoryTheory

private lemma pull_comp {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y,X)) (g : C(Z,Y)) {n} (a : H ℤ (TopCat.of X) n) :
    hPullback ℤ (TopCat.ofHom g) n (hPullback ℤ (TopCat.ofHom f) n a) =
      hPullback ℤ (TopCat.ofHom (f.comp g)) n a := by
  change _ = hPullback ℤ (TopCat.ofHom g ≫ TopCat.ofHom f) n a
  simp only [hPullback,op_comp,Functor.map_comp]
  rfl

theorem varying : ChernSpec.varying := by
  intro μ B _ V j
  obtain ⟨a,ha⟩ := (strata V.rank ℤ (2*j)).2 (fun i => chern μ (V.part i) j)
  have h : Reads μ V j a := fun i => congrFun ha i
  refine ⟨a,⟨h,?_⟩,fun b hb => (strata V.rank ℤ (2*j)).1
    (funext fun i => (hb.1 i).trans (h i).symm)⟩
  intro Y _ f i
  let g : C(Level (V.pullback f).rank i,Level V.rank i) :=
    ⟨fun x => ⟨f x.val,x.property⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have nat := (Characteristic.complex μ (V.part i)).2.2.2.2.2 g j
  change _ = chern μ ((V.part i).pullback g) j
  change chern μ ((V.part i).pullback g) j = hPullback ℤ (TopCat.ofHom g) _ (chern μ (V.part i) j) at nat
  rw [nat,← h i,pull_comp,pull_comp]
  rfl

open PlaneBundle PlaneBundle.Assembly Bundle Filter Topology
section Pieces
variable {I K : Type} [TopologicalSpace I] [DiscreteTopology I] [RCLike K]
  (f : C(X,I)) (D : ∀ i, VBundle K (Level f i)) (i : I)

private lemma index_piece (x : Level f i) :
    (core f D (D i).rank).indexAt ((pieceMap f D i) x) = ⟨i,⟨x,rfl⟩⟩ := by
  rcases x with ⟨x,h⟩
  subst i
  rfl

private def frame (x : Level f i) : (D i).E x ≃ₗ[K] ((assemble f D).part (D i).rank).E ((pieceMap f D i) x) :=
  ((VectorBundle.continuousLinearEquivAt K (D i).F (D i).E x).trans
    (coordinates (D i) _ rfl)).toLinearEquiv

private lemma frame_chart (a x : Level f i) (hx : x ∈ (chart (D i) a).baseSet) (v : (D i).E x) :
    (chart ((assemble f D).part (D i).rank) ((pieceMap f D i) a) ⟨(pieceMap f D i) x,frame f D i x v⟩).2 =
      coordinates (D i) _ rfl (chart (D i) a ⟨x,v⟩).2 := by
  let Z := core f D (D i).rank
  change Z.coordChange (Z.indexAt ((pieceMap f D i) x)) (Z.indexAt ((pieceMap f D i) a)) ((pieceMap f D i) x) (frame f D i x v) = _
  unfold Z
  rw [index_piece,index_piece]
  change transition f D (D i).rank _ _ ((pieceMap f D i) x) _ = _
  rw [same f D (D i).rank _ _ _ x.property]
  change coordinates (D i) _ rfl (((chart (D i) x).coordChangeL K (chart (D i) a) x)
    ((coordinates (D i) _ rfl).symm (coordinates (D i) _ rfl
      (VectorBundle.continuousLinearEquivAt K (D i).F (D i).E x v)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,
    ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
      ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,hx⟩]
  unfold VectorBundle.continuousLinearEquivAt chart
  rw [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply]
  rfl

private lemma frame_continuous {Y : Type} [TopologicalSpace Y] (t : Y → (D i).Total)
    (ht : Continuous (fun y => (t y).1)) :
    Continuous (fun y => (⟨(pieceMap f D i) (t y).1,frame f D i (t y).1 (t y).2⟩ : ((assemble f D).part (D i).rank).Total)) ↔
      Continuous t := by
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt]
  apply forall_congr'
  intro y
  rw [FiberBundle.continuousAt_totalSpace ((assemble f D).part (D i).rank).F,FiberBundle.continuousAt_totalSpace (D i).F]
  have ev : ∀ᶠ z in 𝓝 y, (t z).1 ∈ (chart (D i) (t y).1).baseSet :=
    ht.continuousAt.eventually ((chart (D i) (t y).1).open_baseSet.eventually_mem
      (FiberBundle.mem_baseSet_trivializationAt _ _ _))
  constructor
  · intro h
    refine ⟨ht.continuousAt, ((coordinates (D i) _ rfl).symm.continuous.continuousAt.comp
      h.2).congr ?_⟩
    filter_upwards [ev] with z hz
    change (coordinates (D i) _ rfl).symm (chart ((assemble f D).part (D i).rank) ((pieceMap f D i) (t y).1)
      ⟨(pieceMap f D i) (t z).1,frame f D i (t z).1 (t z).2⟩).2 = _
    rw [frame_chart f D i _ _ hz,ContinuousLinearEquiv.symm_apply_apply]
  · intro h
    refine ⟨((pieceMap f D i).continuous.comp ht).continuousAt,
      ((coordinates (D i) _ rfl).continuous.continuousAt.comp h.2).congr ?_⟩
    filter_upwards [ev] with z hz
    exact (frame_chart f D i _ _ hz (t z).2).symm

open Bundles.Operations in
theorem assemblyIso : ChernSpec.assemblyIso := by
  intro X K I _ _ _ _ f D i
  refine ⟨⟨frame f D i,?_,?_⟩⟩
  · apply into ((assemble f D).part (D i).rank) (pieceMap f D i)
    · exact FiberBundle.continuous_proj _ _
    exact (frame_continuous f D i id (FiberBundle.continuous_proj _ _)).2 continuous_id
  · let W := (assemble f D).part (D i).rank
    let p := pieceMap f D i
    let t : (W.pullback p).Total → (D i).Total :=
      fun z => ⟨z.1,(frame f D i z.1).symm z.2⟩
    apply (frame_continuous f D i t (base_cont W p)).1
    simp only [t, LinearEquiv.apply_symm_apply]
    exact lift_cont W p
end Pieces

private lemma readPull (μ : ZRing) (V : PlaneBundle ℂ X) (n : ℕ)
    {Y : Type} [TopologicalSpace Y] (g : C(Y,Level V.rank n)) :
    OnPiece μ V ((inclusion V.rank n).comp g) ((V.part n).pullback g) := by
  intro j c h
  rw [← pull_comp,h n]
  exact ((Characteristic.complex μ (V.part n)).2.2.2.2.2 g j).symm

private lemma readAssembly (μ : ZRing) {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (f : C(X,I)) (D : ∀ i, VBundle ℂ (Level f i)) (i : I) :
    OnPiece μ (assemble f D) (pieceInclusion f i) (D i) := by
  intro j c h
  obtain ⟨e⟩ := assemblyIso f D i
  refine (readPull μ (assemble f D) (D i).rank (pieceMap f D i) j c h).trans ?_
  exact (ProjectiveIso.classes_eq e ((assemble f D).dimension (D i).rank).symm μ
    (by decide : 0 < 2) complex_scalarSign (Characteristic.complex μ _)
      (Characteristic.complex μ _) j).symm

theorem jointClasses : ChernSpec.jointClasses := by
  intro μ B _ V W i
  let f := V.rank.prodMk W.rank
  let l : C(Level f i,Level V.rank i.1) :=
    ⟨fun x => ⟨x.val,congrArg Prod.fst x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let r : C(Level f i,Level W.rank i.2) :=
    ⟨fun x => ⟨x.val,congrArg Prod.snd x.property⟩,continuous_subtype_val.subtype_mk _⟩
  exact ⟨readPull μ V i.1 l, readPull μ W i.2 r,
    readAssembly μ f (fun k => (jointLeft V W k).sum (jointRight V W k)) i,
    readAssembly μ f (fun k => (jointLeft V W k).tensor (jointRight V W k)) i⟩
end IndexGeometry.TOP05.Chern
