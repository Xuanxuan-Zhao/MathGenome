import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrientationSheetExactSequences
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.SingularSimplexLifts
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.LocalSingularComplexes
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.OrientationSignSystem
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite
open scoped Simplicial DirectSum TensorProduct
open Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Top03.OrientationSheetExactSequences

universe u
open Top03Specs.OrientationSheetExactSequences
open P202Specs.ChainLES (DegreewiseShortExact)

/-- The integral dual of a degreewise split sequence is degreewise exact. -/
theorem dualShortExact (S : ShortComplex Chains.{u})
    (h : ∀ q : ℤ, Nonempty ((S.map (HomologicalComplex.eval _ _ q)).Splitting)) :
    DegreewiseShortExact (S.op.map dualFunctor) := by
  intro q
  obtain ⟨splitting⟩ := h q
  let F := P202Specs.CohomologyPairs.dualFunctor.{0,0,u} ℤ ℤ
  let T := ((S.map (HomologicalComplex.eval _ _ q)).op.map F)
  have hT : T.ShortExact := (splitting.op.map F).shortExact
  exact hT

theorem firstDualShortExact {O E B : Chains.{u}} {F : Cochains.{u}}
    (D : SheetMaps O E B) (h : D.Split) (J : F ≅ dual O) :
    DegreewiseShortExact (dualFirst D J) := by
  have hD := dualShortExact D.first (fun q ↦ (h q).1)
  let e : D.first.op.map dualFunctor ≅ dualFirst D J :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) J.symm
      (by
        change 𝟙 _ ≫ pStar D = pStar D ≫ 𝟙 _
        simp)
      (by
        change 𝟙 _ ≫ (dualMap D.i ≫ J.inv) = dualMap D.i ≫ J.inv
        simp)
  intro q
  exact ShortComplex.shortExact_of_iso
    (((HomologicalComplex.eval _ _ q).mapShortComplex).mapIso e) (hD q)

theorem secondDualShortExact {O E B : Chains.{u}} {F : Cochains.{u}}
    (D : SheetMaps O E B) (h : D.Split) (J : F ≅ dual O) :
    DegreewiseShortExact (dualSecond D J) := by
  have hD := dualShortExact D.second (fun q ↦ (h q).2)
  let e : D.second.op.map dualFunctor ≅ dualSecond D J :=
    ShortComplex.isoMk J.symm (Iso.refl _) (Iso.refl _)
      (by
        change J.inv ≫ (J.hom ≫ dualMap D.s) = dualMap D.s ≫ 𝟙 _
        simp)
      (by
        change 𝟙 _ ≫ tStar D = tStar D ≫ 𝟙 _
        simp)
  intro q
  exact ShortComplex.shortExact_of_iso
    (((HomologicalComplex.eval _ _ q).mapShortComplex).mapIso e) (hD q)


/-- The sum and signed quotient jointly detect equality over the integers.
Once their composites with a degreewise lift are chain maps, the lift also
commutes with the boundary. -/
def chainMapOfJointlyInjective {K E B O : Chains.{u}}
    (p : E ⟶ B) (s : E ⟶ O)
    (joint : ∀ q, Function.Injective (fun v : E.X q ↦ (p.f q v, s.f q v)))
    (f : ∀ q, K.X q ⟶ E.X q) (fp : K ⟶ B) (fs : K ⟶ O)
    (hp : ∀ q, f q ≫ p.f q = fp.f q) (hs : ∀ q, f q ≫ s.f q = fs.f q) :
    K ⟶ E where
  f := f
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply joint j
    apply Prod.ext
    · have e : (f i ≫ E.d i j) ≫ p.f j = (K.d i j ≫ f j) ≫ p.f j := by
        calc
          _ = f i ≫ E.d i j ≫ p.f j := Category.assoc _ _ _
          _ = (f i ≫ p.f i) ≫ B.d i j := by rw [← p.comm, Category.assoc]
          _ = K.d i j ≫ fp.f j := by rw [hp, fp.comm]
          _ = _ := by rw [Category.assoc, hp]
      exact congrArg (fun a : K.X i ⟶ B.X j ↦ a v) e
    · have e : (f i ≫ E.d i j) ≫ s.f j = (K.d i j ≫ f j) ≫ s.f j := by
        calc
          _ = f i ≫ E.d i j ≫ s.f j := Category.assoc _ _ _
          _ = (f i ≫ s.f i) ≫ O.d i j := by rw [← s.comm, Category.assoc]
          _ = K.d i j ≫ fs.f j := by rw [hs, fs.comm]
          _ = _ := by rw [Category.assoc, hs]
      exact congrArg (fun a : K.X i ⟶ O.X j ↦ a v) e

section Projection

open P202Specs.SingularChains (ordinaryFunctor)
open P202Specs.RelativeSingularChains (relativeMap projection projection_map)
open P202Specs.LocalOrientation (Manifold)
open Top03Specs

variable {n n' : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {A : Manifold n M} {A' : Manifold n' N}

/-- A square of covers gives the projection square on ordinary singular chains. -/
theorem projection_natural (D : AbsoluteData A) (D' : AbsoluteData A')
    (f : CoverMap A A') :
    D.maps.p ≫ (ordinaryFunctor ℤ ℤ).map f.base =
      (ordinaryFunctor ℤ ℤ).map f.cover ≫ D'.maps.p := by
  rw [D.projection_eq, D'.projection_eq, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext z
  exact (f.over z).symm

/-- The relative projection field agrees with the ordinary map induced by the
projection of covering pairs. -/
theorem relativeProjection_eq (D : AbsoluteData A) {S : Set M} (R : RelativeData D S) :
    R.maps.p = relativeMap (ordinaryFunctor ℤ ℤ)
      (P := coverPair A S) (Q := basePair S)
        ⟨TopCat.ofHom ⟨OrientationSignSystem.projection A, D.projectionContinuous⟩,
          fun _ h ↦ h⟩ := by
  let F := ordinaryFunctor ℤ ℤ
  let f : coverPair A S ⟶ basePair S :=
    ⟨TopCat.ofHom ⟨OrientationSignSystem.projection A, D.projectionContinuous⟩, fun _ h ↦ h⟩
  apply (cancel_epi (projection F (coverPair A S))).mp
  change projection F (coverPair A S) ≫ R.maps.p =
    projection F (coverPair A S) ≫ relativeMap F f
  rw [projection_map, ← R.quotient.2.1, D.projection_eq]

end Projection

section IntegerBlocks

private abbrev Integers := ModuleCat.of ℤ ℤ
private abbrev TwoSheets := ModuleCat.of ℤ (ℤ × ℤ)

private def blockFirst : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk
    (ModuleCat.ofHom ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).prod (-LinearMap.id)) :
      Integers ⟶ TwoSheets)
    (ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ) : TwoSheets ⟶ Integers)
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change a + -a = 0
      exact add_neg_cancel a)

private def blockSecond : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk
    (ModuleCat.ofHom ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).prod LinearMap.id) :
      Integers ⟶ TwoSheets)
    (ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ) : TwoSheets ⟶ Integers)
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change a - a = 0
      exact sub_self a)

private def blockFirstSplitting : blockFirst.Splitting where
  r := ModuleCat.ofHom (-LinearMap.snd ℤ ℤ ℤ)
  s := ModuleCat.ofHom ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).prod 0)
  f_r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change - -a = a
    exact neg_neg a
  s_g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change a + 0 = a
    exact add_zero a
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change ((-b + (a + b), - -b + 0) : ℤ × ℤ) = (a, b)
    congr 1 <;> omega

private def blockSecondSplitting : blockSecond.Splitting where
  r := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
  s := ModuleCat.ofHom ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).prod 0)
  f_r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl
  s_g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change a - 0 = a
    exact sub_zero a
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change ((b + (a - b), b + 0) : ℤ × ℤ) = (a, b)
    congr 1 <;> omega

private abbrev sumOfBlocks {R : Type} [Ring R] {I : Type u}
    (S : I → ShortComplex (ModuleCat.{0} R)) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk
    (ModuleCat.ofHom (DirectSum.lmap fun i ↦ (S i).f.hom))
    (ModuleCat.ofHom (DirectSum.lmap fun i ↦ (S i).g.hom))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply DFinsupp.ext
      intro i
      change ((S i).f ≫ (S i).g) (x i) = 0
      rw [(S i).zero]
      rfl)

private def sumOfBlockSplittings {R : Type} [Ring R] {I : Type u}
    (S : I → ShortComplex (ModuleCat.{0} R))
    (h : ∀ i, (S i).Splitting) : (sumOfBlocks S).Splitting where
  r := ModuleCat.ofHom (DirectSum.lmap fun i ↦ (h i).r.hom)
  s := ModuleCat.ofHom (DirectSum.lmap fun i ↦ (h i).s.hom)
  f_r := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro i
    change ((S i).f ≫ (h i).r) (x i) = x i
    rw [(h i).f_r]
    rfl
  s_g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro i
    change ((h i).s ≫ (S i).g) (x i) = x i
    rw [(h i).s_g]
    rfl
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro i
    change ((h i).r ≫ (S i).f + (S i).g ≫ (h i).s) (x i) = x i
    rw [(h i).id]
    rfl

/-- Taking any number of the sum or difference blocks preserves their integral
sections and retractions. The index set can be the complementary simplex basis
of a relative term. -/
private def firstBlockSumSplitting (I : Type u) :
    (sumOfBlocks (fun _ : I ↦ blockFirst)).Splitting :=
  sumOfBlockSplittings _ (fun _ ↦ blockFirstSplitting)

private def secondBlockSumSplitting (I : Type u) :
    (sumOfBlocks (fun _ : I ↦ blockSecond)).Splitting :=
  sumOfBlockSplittings _ (fun _ ↦ blockSecondSplitting)

private theorem jointBlockSum (I : Type u) :
    Function.Injective (fun x : (sumOfBlocks (fun _ : I ↦ blockFirst)).X₂ ↦
      ((sumOfBlocks (fun _ : I ↦ blockFirst)).g x,
       (sumOfBlocks (fun _ : I ↦ blockSecond)).g x)) := by
  intro x y h
  apply DFinsupp.ext
  intro i
  have hp := congrArg (fun z ↦ z.1 i) h
  have hs := congrArg (fun z ↦ z.2 i) h
  change (x i).1 + (x i).2 = (y i).1 + (y i).2 at hp
  change (x i).1 - (x i).2 = (y i).1 - (y i).2 at hs
  apply Prod.ext <;> omega

end IntegerBlocks

section SignedLifts

open P202Specs.LocalOrientation (Manifold IntegralFiber IntegralCover)
open P202Specs.SingularChains (Simplex)
open Top03Specs

variable {n q r : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
  {σ : Simplex (TopCat.of M) q} {τ : Simplex (coverSpace A) q}
  {g : IntegralFiber A (LocalSingular.vertex σ 0)}

theorem existsUniqueSignedLift
    (hp : P202Specs.Topology.Covering (OrientationSignSystem.projection A))
    (σ : Simplex (TopCat.of M) q) (g : IntegralFiber A (LocalSingular.vertex σ 0)) :
    ∃! τ, IsSignedLift A σ g τ :=
  Top03.SingularSimplexLifts.existsUniqueLift (E := coverSpace A) (X := TopCat.of M)
    (OrientationSignSystem.projection A)
    hp σ (⟨LocalSingular.vertex σ 0, g⟩ : IntegralCover A) rfl

theorem signedLift_swap (hswap : Top03Specs.OrientationSignSystem.swapsSheets.{u})
    (hτ : IsSignedLift A σ g τ) :
    IsSignedLift A σ (OrientationSignSystem.negGenerator g)
      (Top03.SingularSimplexLifts.postcompose
        ⟨OrientationSignSystem.sheetSwap A, (hswap A).1⟩ τ) := by
  constructor
  · intro x
    change OrientationSignSystem.projection A
      (OrientationSignSystem.sheetSwap A (Top03Specs.LocalSingular.realize τ x)) =
      Top03Specs.LocalSingular.realize σ x
    exact (((hswap A).2.2 (Top03Specs.LocalSingular.realize τ x)).1).trans (hτ.1 x)
  · rw [Top03.SingularSimplexLifts.vertex_postcompose]
    exact congrArg (OrientationSignSystem.sheetSwap A) hτ.2

/-- Restriction to an ordered face uses the endpoint of the lifted affine segment. -/
theorem signedLift_restrict
    (hreal : Top03Specs.OrientationSignSystem.transportUnique.{u})
    (hsys : Top03Specs.OrientationSignSystem.systemTransport.{u})
    (hτ : IsSignedLift A σ g τ) (φ : ⦋r⦌ ⟶ ⦋q⦌)
    (h : ∀ x, LocalSystem.fiber (orientation A) x = OrientationSignSystem.fiber n x) :
    let σ' := Top03.SingularSimplexLifts.restrict φ σ
    let τ' := Top03.SingularSimplexLifts.restrict φ τ
    ∃ g' : IntegralFiber A (LocalSingular.vertex σ' 0), IsSignedLift A σ' g' τ' ∧
      OrientationSignSystem.fiberIso A _ (h _)
        ((orientation A).map (Top03Specs.LocalSingular.simplexArrow φ.op σ)
          ((OrientationSignSystem.fiberIso A _ (h _)).symm g.val)) = g'.val := by
  let σ' := Top03.SingularSimplexLifts.restrict φ σ
  let τ' := Top03.SingularSimplexLifts.restrict φ τ
  let a := Top03Specs.LocalSingular.initial (op ⦋q⦌)
  let b := (SimplexCategory.toTop₀.map φ) (Top03Specs.LocalSingular.initial (op ⦋r⦌))
  let P := LocalSingular.straightPath a b
  let p : Path (LocalSingular.vertex σ 0) (LocalSingular.vertex σ' 0) :=
    P.map (Top03Specs.LocalSingular.realize σ).continuous
  let L := (Top03Specs.LocalSingular.realize τ).comp P.toContinuousMap
  have hL : OrientationSignSystem.Lifts A p g L := by
    refine ⟨fun t ↦ hτ.1 (P t), ?_⟩
    change Top03Specs.LocalSingular.realize τ (P 0) = _
    rw [P.source]
    exact hτ.2
  obtain ⟨g', hg', hmap⟩ := (hreal A ⟦p⟧).1 p rfl g L hL
  refine ⟨g', ⟨?_, ?_⟩, ?_⟩
  · intro x
    exact hτ.1 ((SimplexCategory.toTop₀.map φ) x)
  · have hend : L 1 = Top03.SingularSimplexLifts.vertex τ' 0 := by
      change Top03Specs.LocalSingular.realize τ (P 1) = Top03Specs.LocalSingular.realize τ b
      rw [P.target]
    exact hend.symm.trans hg'
  · obtain ⟨h', hT⟩ := hsys A
    have hh : h' = h := Subsingleton.elim _ _
    subst h'
    have ht := hT ⟦p⟧ ((OrientationSignSystem.fiberIso A _ (h _)).symm g.val)
    change OrientationSignSystem.fiberIso A _ (h _)
      ((orientation A).map (Top03Specs.LocalSingular.simplexArrow φ.op σ)
        ((OrientationSignSystem.fiberIso A _ (h _)).symm g.val)) =
          OrientationSignSystem.classMap A ⟦p⟧
            ((OrientationSignSystem.fiberIso A _ (h _))
              ((OrientationSignSystem.fiberIso A _ (h _)).symm g.val)) at ht
    exact ht.trans ((congrArg (OrientationSignSystem.classMap A ⟦p⟧)
      ((OrientationSignSystem.fiberIso A _ (h _)).apply_symm_apply g.val)).trans hmap)

/-- The two lifts with a fixed initial sign and its negative are all the lifts. -/
theorem signedLift_pair
    (hp : P202Specs.Topology.Covering (OrientationSignSystem.projection A))
    (hswap : Top03Specs.OrientationSignSystem.swapsSheets.{u})
    {τpos τneg : Simplex (coverSpace A) q}
    (hpos : IsSignedLift A σ g τpos)
    (hneg : IsSignedLift A σ (OrientationSignSystem.negGenerator g) τneg) :
    τpos ≠ τneg ∧
      ∀ τ' : Simplex (coverSpace A) q,
        Top03.SingularSimplexLifts.IsLift (OrientationSignSystem.projection A) σ τ' →
          τ' = τpos ∨ τ' = τneg := by
  let z : IntegralCover A := ⟨LocalSingular.vertex σ 0, g⟩
  have hs := (hswap A).2.2 z
  constructor
  · intro he
    apply hs.2.1
    exact hneg.2.symm.trans ((congrArg (fun τ' ↦ Top03.SingularSimplexLifts.vertex τ' 0)
      he).symm.trans hpos.2)
  · intro τ' hτ'
    have hx : OrientationSignSystem.projection A
        (Top03.SingularSimplexLifts.vertex τ' 0) = OrientationSignSystem.projection A z :=
      hτ' (Top03Specs.LocalSingular.initial (op ⦋q⦌))
    rcases hs.2.2 _ hx with h | h
    · obtain ⟨chosen, -, huniq⟩ := existsUniqueSignedLift A hp σ g
      exact Or.inl ((huniq _ ⟨hτ', h⟩).trans (huniq _ hpos).symm)
    · obtain ⟨chosen, -, huniq⟩ :=
        existsUniqueSignedLift A hp σ (OrientationSignSystem.negGenerator g)
      exact Or.inr ((huniq _ ⟨hτ', h⟩).trans (huniq _ hneg).symm)

/-- The chosen lifts are a two-element indexing fiber over each simplex. -/
def simplexSheetsEquiv
    (hp : P202Specs.Topology.Covering (OrientationSignSystem.projection A))
    (hpcont : Continuous (OrientationSignSystem.projection A))
    (hswap : Top03Specs.OrientationSignSystem.swapsSheets.{u})
    (g : ∀ σ : Simplex (TopCat.of M) q, IntegralFiber A (LocalSingular.vertex σ 0))
    (pos neg : Simplex (TopCat.of M) q → Simplex (coverSpace A) q)
    (hpos : ∀ σ, IsSignedLift A σ (g σ) (pos σ))
    (hneg : ∀ σ, IsSignedLift A σ (OrientationSignSystem.negGenerator (g σ)) (neg σ)) :
    (Σ _ : Simplex (TopCat.of M) q, Fin 2) ≃ Simplex (coverSpace A) q := by
  let F := fun (w : Σ _ : Simplex (TopCat.of M) q, Fin 2) ↦
    if w.2 = 0 then pos w.1 else neg w.1
  have hlift (σ : Simplex (TopCat.of M) q) (i : Fin 2) :
      Top03.SingularSimplexLifts.IsLift (OrientationSignSystem.projection A) σ (F ⟨σ, i⟩) := by
    by_cases hi : i = 0
    · simpa [F, hi] using (hpos σ).1
    · simpa [F, hi] using (hneg σ).1
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨σ₁, i₁⟩ ⟨σ₂, i₂⟩ h
    have he : σ₁ = σ₂ := by
      apply (P202Specs.SingularChains.simplexEquiv (TopCat.of M) q).injective
      ext x
      exact ((hlift σ₁ i₁ x).symm.trans
        ((congrArg (fun τ' ↦ OrientationSignSystem.projection A (Top03Specs.LocalSingular.realize τ' x))
          h).trans (hlift σ₂ i₂ x)))
    subst σ₂
    have hd := (signedLift_pair A hp hswap (hpos σ₁) (hneg σ₁)).1
    have heq : i₁ = i₂ := by
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all [F]
    subst i₂
    rfl
  · intro τ'
    let π : C(coverSpace A, TopCat.of M) := ⟨OrientationSignSystem.projection A, hpcont⟩
    let σ := Top03.SingularSimplexLifts.postcompose π τ'
    have hτ' : Top03.SingularSimplexLifts.IsLift (OrientationSignSystem.projection A) σ τ' := by
      intro x
      exact (congrArg (fun m : C(Top03.SingularSimplexLifts.StandardSimplex q, TopCat.of M) ↦ m x)
        ((P202Specs.SingularChains.simplexEquiv (TopCat.of M) q).apply_symm_apply
          (π.comp (Top03Specs.LocalSingular.realize τ')))).symm
    rcases (signedLift_pair A hp hswap (hpos σ) (hneg σ)).2 τ' hτ' with h | h
    · exact ⟨⟨σ, 0⟩, by simpa [F] using h.symm⟩
    · exact ⟨⟨σ, 1⟩, by simpa [F] using h.symm⟩

/-- A choice of sign gives integer coordinates on the corresponding orientation fiber. -/
def coordinatesOfGenerator {V : Type u} [AddCommGroup V] [Module ℤ V]
    (g : P202Specs.LocalOrientation.Generators ℤ V) : ℤ ≃ₗ[ℤ] V :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ V g.val) (by
    have hg := g.property
    unfold P202Specs.LocalOrientation.IsGenerator at hg
    exact hg)

/-- Reindex the finite-support cover chains by the two lifts of each base
simplex, and record their coefficients in the two-element fiber. -/
def coverDegreeBlocks
    (e : (Σ _ : Simplex (TopCat.of M) q, Fin 2) ≃ Simplex (coverSpace A) q) :
    (P202Specs.SingularChains.ordinaryComplex ℤ ℤ (coverSpace A)).X (q : ℤ) ≃ₗ[ℤ]
      (⨁ _ : Simplex (TopCat.of M) q, ℤ × ℤ) :=
  ((P202Specs.SingularChains.ordinaryNonnegativeIso ℤ ℤ (coverSpace A) q).toLinearEquiv.trans
    (Finsupp.domLCongr e.symm)).trans
      ((sigmaFinsuppLequivDFinsupp ℤ).trans (DFinsupp.mapRange.linearEquiv fun _ ↦
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2)).trans (LinearEquiv.finTwoArrow ℤ ℤ)))

/-- Identify the twisted chain term with its one integer coordinate per simplex. -/
def twistedDegreeBlocks
    (h : ∀ x, LocalSystem.fiber (orientation A) x = OrientationSignSystem.fiber n x)
    (g : ∀ σ : Simplex (TopCat.of M) q, IntegralFiber A (LocalSingular.vertex σ 0)) :
    (LocalSingular.chains (orientation A)).X (q : ℤ) ≃ₗ[ℤ]
      (⨁ _ : Simplex (TopCat.of M) q, ℤ) :=
  (LocalSingular.chainDegree (orientation A) q).toLinearEquiv.trans
    (DFinsupp.mapRange.linearEquiv fun σ ↦
      (OrientationSignSystem.fiberIso A _ (h _)).trans (coordinatesOfGenerator (g σ)).symm)

end SignedLifts

section Pairing

open Top03Specs P202Specs.SingularChains

variable {X : TopCat.{u}} (L : LocalSystem.{u,u} X)

/-- Independent functionals on the summands give an unrestricted functional
on their direct sum. -/
private def directSumDual {R : Type*} [CommSemiring R] {I : Type u} [DecidableEq I]
    {V : I → Type u} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] :
    (∀ i, V i →ₗ[R] R) ≃ₗ[R] ((⨁ i, V i) →ₗ[R] R) where
  toFun := DirectSum.toModule R I R
  invFun f i := f.comp (DirectSum.lof R I V i)
  left_inv f := by
    funext i
    ext x
    exact DirectSum.toModule_lof R i x
  right_inv f := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    exact DirectSum.toModule_lof R (φ := fun j ↦ f.comp (DirectSum.lof R I V j)) i x
  map_add' f g := by
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof,
      Pi.add_apply]
  map_smul' a f := by
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, DirectSum.toModule_lof,
      Pi.smul_apply, RingHom.id_apply]

variable (B : ∀ x, LocalSystem.fiber L x ≃ₗ[ℤ] (LocalSystem.fiber L x →ₗ[ℤ] ℤ))

private def termPairing (q : ℕ) :
    LocalSingular.CochainTerm L (op ⦋q⦌) ≃ₗ[ℤ]
      (LocalSingular.ChainTerm L (op ⦋q⦌) →ₗ[ℤ] ℤ) :=
  (LinearEquiv.piCongrRight fun σ ↦ B (LocalSingular.vertex σ 0)).trans directSumDual

private theorem termPairing_apply (q : ℕ) (a : LocalSingular.CochainTerm L (op ⦋q⦌))
    (σ : Simplex X q) (v : LocalSingular.Fiber L σ) :
    termPairing L B q a (LocalSingular.generator L σ v) =
      B (LocalSingular.vertex σ 0) (a σ) v :=
  DirectSum.toModule_lof ℤ _ _

private def natPairingIso (q : ℕ) :
    (LocalSingular.cochains L).X (q : ℤ) ≅ (dual (LocalSingular.chains L)).X (q : ℤ) :=
  ((LocalSingular.cochainDegree L q).toLinearEquiv.trans
    ((termPairing L B q).trans (LinearEquiv.arrowCongr
      (LocalSingular.chainDegree L q).toLinearEquiv.symm (LinearEquiv.refl ℤ ℤ)))).toModuleIso

private theorem zeroDual {K : Chains.{u}} {q : ℤ} (h : IsZero (K.X q)) :
    IsZero ((dual K).X q) :=
  (P202Specs.CohomologyPairs.dualFunctor.{0,0,u} ℤ ℤ).map_isZero
    (IsZero.op h)

variable (hz : LocalSingular.zeroTermsType.{u,u})

private def pairingComponents (q : ℤ) :
    (LocalSingular.cochains L).X q ≅ (dual (LocalSingular.chains L)).X q :=
  match q with
  | .ofNat q => natPairingIso L B q
  | .negSucc q =>
    have hn : Int.negSucc q < 0 := Int.negSucc_lt_zero q
    IsZero.iso ((hz X L).2 _ hn).2 (zeroDual ((hz X L).2 _ hn).1)

private theorem natPairingIso_apply (q : ℕ) (a : (LocalSingular.cochains L).X (q : ℤ))
    (σ : Simplex X q) (v : LocalSingular.Fiber L σ) :
    (show (LocalSingular.chains L).X (q : ℤ) →ₗ[ℤ] ℤ from
      (natPairingIso L B q).hom a) (twistedBasis L σ v) =
        B (LocalSingular.vertex σ 0) ((LocalSingular.cochainDegree L q).hom a σ) v := by
  change termPairing L B q ((LocalSingular.cochainDegree L q).hom a)
    ((LocalSingular.chainDegree L q).hom ((LocalSingular.chainDegree L q).inv
      (LocalSingular.generator L σ v))) = _
  have h := (LocalSingular.chainDegree L q).toLinearEquiv.apply_symm_apply
    (LocalSingular.generator L σ v)
  change (LocalSingular.chainDegree L q).hom ((LocalSingular.chainDegree L q).inv
    (LocalSingular.generator L σ v)) = _ at h
  rw [h]
  exact termPairing_apply L B q _ _ _


private theorem natPairingIso_comm
    (hB : ∀ (x y : FundamentalGroupoid X) (f : x ⟶ y) (a v : L.obj x),
      B y.as (L.map f a) (L.map f v) = B x.as a v)
    (hd : LocalSingular.differentialType.{u,u}) (q : ℕ) :
    (natPairingIso L B q).hom ≫ (dual (LocalSingular.chains L)).d (q : ℤ) ((q + 1 : ℕ) : ℤ) =
      (LocalSingular.cochains L).d (q : ℤ) ((q + 1 : ℕ) : ℤ) ≫
        (natPairingIso L B (q + 1)).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let ea := LocalSingular.cochainDegree L q
  obtain ⟨b, rfl⟩ := ea.toLinearEquiv.symm.surjective a
  let ec := LocalSingular.chainDegree L (q+1)
  let ec' := LocalSingular.chainDegree L q
  apply (LinearMap.cancel_right ec.toLinearEquiv.symm.surjective).mp
  apply DirectSum.linearMap_ext
  intro σ
  apply LinearMap.ext
  intro v
  change (show _ →ₗ[ℤ] ℤ from (dual (LocalSingular.chains L)).d _ _
      ((natPairingIso L B q).hom (ea.inv b))) (twistedBasis L σ v) =
    (show _ →ₗ[ℤ] ℤ from (natPairingIso L B (q+1)).hom
      ((LocalSingular.cochains L).d _ _ (ea.inv b))) (twistedBasis L σ v)
  change (show (LocalSingular.chains L).X (q : ℤ) →ₗ[ℤ] ℤ from
      (natPairingIso L B q).hom (ea.inv b))
      ((LocalSingular.chains L).d ((q + 1 : ℕ) : ℤ) (q : ℤ) (twistedBasis L σ v)) = _
  refine Eq.trans ?_ (natPairingIso_apply L B (q+1)
    ((LocalSingular.cochains L).d (q : ℤ) ((q+1 : ℕ) : ℤ) (ea.inv b)) σ v).symm
  obtain ⟨hchain, hcochain⟩ := hd X L q σ v b
  have hchain' : (LocalSingular.chains L).d ((q+1 : ℕ) : ℤ) (q : ℤ)
      (twistedBasis L σ v) =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
        twistedBasis L (face i σ) (LocalSingular.faceTransport L i σ v) := by
    apply ec'.toLinearEquiv.injective
    change ec'.hom _ = ec'.hom _
    rw [hchain, map_sum]
    congr 1
    funext i
    let z : ℤ := (-1) ^ i.val
    let c := LocalSingular.generator L (face i σ) (LocalSingular.faceTransport L i σ v)
    calc
      _ = z • ec'.hom (ec'.inv c) :=
        congrArg (fun w ↦ z • w) (ec'.toLinearEquiv.apply_symm_apply c).symm
      _ = _ := (map_zsmul ec'.hom.hom.toAddMonoidHom z (ec'.inv c)).symm
  let ψ : (LocalSingular.chains L).X (q : ℤ) →ₗ[ℤ] ℤ :=
    (natPairingIso L B q).hom (ea.inv b)
  change ψ _ = _
  rw [hchain', hcochain, map_sum, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let z : ℤ := (-1) ^ i.val
  let e := LocalSingular.faceTransport L i σ
  let c := twistedBasis L (face i σ) (e v)
  let w := e.symm (b (face i σ))
  have hba : ea.hom (ea.inv b) = b := ea.toLinearEquiv.apply_symm_apply b
  have hψ : ψ c = B (LocalSingular.vertex (face i σ) 0) (b (face i σ)) (e v) := by
    have heval := natPairingIso_apply L B q (ea.inv b) (face i σ) (e v)
    change ψ c = B (LocalSingular.vertex (face i σ) 0) (ea.hom (ea.inv b) (face i σ))
      (e v) at heval
    rwa [hba] at heval
  have h := hB _ _ (Top03Specs.LocalSingular.simplexArrow (SimplexCategory.δ i).op σ) w v
  change B (LocalSingular.vertex (face i σ) 0) (e (e.symm (b (face i σ)))) (e v) =
    B (LocalSingular.vertex σ 0) w v at h
  have hw := e.apply_symm_apply (b (face i σ))
  rw [hw] at h
  calc
    _ = z • ψ c := map_zsmul ψ.toAddMonoidHom z c
    _ = z • B (LocalSingular.vertex σ 0) w v :=
      congrArg (fun m : ℤ ↦ z • m) (hψ.trans h)
    _ = (z • B (LocalSingular.vertex σ 0) w) v := rfl
    _ = _ := congrArg (fun f : LocalSystem.fiber L (LocalSingular.vertex σ 0) →ₗ[ℤ] ℤ ↦ f v)
      (map_zsmul (B (LocalSingular.vertex σ 0)).toLinearMap.toAddMonoidHom z w).symm


private def pairedCochainIso
    (hB : ∀ (x y : FundamentalGroupoid X) (f : x ⟶ y) (a v : L.obj x),
      B y.as (L.map f a) (L.map f v) = B x.as a v)
    (hd : LocalSingular.differentialType.{u,u}) :
    LocalSingular.cochains L ≅ dual (LocalSingular.chains L) :=
  HomologicalComplex.Hom.isoOfComponents (pairingComponents L B hz) (by
    intro i j hij
    change i + 1 = j at hij
    subst j
    cases i with
    | ofNat q =>
      exact natPairingIso_comm L B hB hd q
    | negSucc q =>
      exact ((hz X L).2 _ (Int.negSucc_lt_zero q)).2.eq_of_src _ _)

end Pairing


theorem absoluteDuality_conditional
    (hd : Top03Specs.LocalSingular.differentialType.{u,u})
    (hz : Top03Specs.LocalSingular.zeroTermsType.{u,u})
    (hinv : Top03Specs.OrientationSignSystem.pairingInvariant.{u})
    (hperfect : Top03Specs.OrientationSignSystem.pairingPerfect.{u})
    (htransport : Top03Specs.OrientationSignSystem.systemTransport.{u}) :
    Expected.absoluteDuality.{u} := by
  intro n M _ A D
  let L := orientation A
  let e := fun x ↦ Top03Specs.OrientationSignSystem.fiberIso A x (D.fiberId x)
  let B : ∀ x, Top03Specs.LocalSystem.fiber L x ≃ₗ[ℤ]
      (Top03Specs.LocalSystem.fiber L x →ₗ[ℤ] ℤ) :=
    fun x ↦ (e x).trans ((LinearEquiv.ofBijective
      (Top03Specs.OrientationSignSystem.bilinear n x) (hperfect A x)).trans
      (LinearEquiv.arrowCongr (e x).symm (LinearEquiv.refl ℤ ℤ)))
  obtain ⟨h, hT⟩ := htransport A
  have heq : h = D.fiberId := Subsingleton.elim _ _
  subst h
  have hB : ∀ (x y : FundamentalGroupoid (TopCat.of M)) (f : x ⟶ y) (a v : L.obj x),
      B y.as (L.map f a) (L.map f v) = B x.as a v := by
    intro x y f a v
    have hTa := hT (FundamentalGroupoid.toPath f) a
    have hTv := hT (FundamentalGroupoid.toPath f) v
    change e y.as (L.map f a) = _ at hTa
    change e y.as (L.map f v) = _ at hTv
    change Top03Specs.OrientationSignSystem.bilinear n y.as (e y.as (L.map f a))
      (e y.as (L.map f v)) = _
    rw [hTa, hTv]
    exact hinv A (FundamentalGroupoid.toPath f) (e x.as a) (e x.as v)
  let J := pairedCochainIso L B hz hB hd
  refine ⟨⟨J, ?_, firstDualShortExact D.maps D.split J,
    secondDualShortExact D.maps D.split J⟩⟩
  intro q σ a v
  exact natPairingIso_apply L B q a σ v

theorem absoluteDuality : Expected.absoluteDuality.{u} :=
  absoluteDuality_conditional Top03.LocalSingular.differential Top03.LocalSingular.zero_terms
    Top03.OrientationSignSystem.pairingInvariant Top03.OrientationSignSystem.pairingPerfect
    Top03.OrientationSignSystem.systemTransport

section ChainCoordinates

open Top03Specs
open P202Specs.SingularChains hiding Chains
open P202Specs.LocalOrientation (Manifold IntegralFiber IntegralCover)

private theorem ordinaryTerm_ext {X : TopCat.{u}} {q : ℕ} {V : ModuleCat.{u} ℤ}
    {f g : (ordinaryComplex ℤ ℤ X).X (q : ℤ) ⟶ V}
    (h : ∀ σ : Simplex X q, f (ordinaryBasis σ) = g (ordinaryBasis σ)) : f = g := by
  let e := ordinaryNonnegativeIso ℤ ℤ X q
  apply (cancel_epi e.inv).mp
  apply ModuleCat.hom_ext
  exact (Finsupp.basisSingleOne : Module.Basis (Simplex X q) ℤ _).ext h

private theorem twistedTerm_ext {X : TopCat.{u}} {q : ℕ} {V : ModuleCat.{u} ℤ}
    {L : LocalSystem.{u,u} X} {f g : (LocalSingular.chains L).X (q : ℤ) ⟶ V}
    (h : ∀ (σ : Simplex X q) (v : LocalSingular.Fiber L σ),
      f (twistedBasis L σ v) = g (twistedBasis L σ v)) : f = g := by
  apply (cancel_epi (LocalSingular.chainDegree L q).inv).mp
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro σ
  exact LinearMap.ext (h σ)

private theorem twistedTerm_ext_generator {n : ℕ} {M : Type u} [TopologicalSpace M]
    {A : Manifold n M} {q : ℕ} {V : ModuleCat.{u} ℤ}
    (hf : ∀ x, LocalSystem.fiber (orientation A) x = OrientationSignSystem.fiber n x)
    (g : ∀ σ : Simplex (TopCat.of M) q, IntegralFiber A (LocalSingular.vertex σ 0))
    {f₁ f₂ : (LocalSingular.chains (orientation A)).X (q : ℤ) ⟶ V}
    (h : ∀ σ, f₁ (twistedBasis (orientation A) σ
      ((OrientationSignSystem.fiberIso A _ (hf _)).symm (g σ).val)) =
      f₂ (twistedBasis (orientation A) σ
        ((OrientationSignSystem.fiberIso A _ (hf _)).symm (g σ).val))) : f₁ = f₂ := by
  apply twistedTerm_ext
  intro σ v
  let e := (coordinatesOfGenerator (g σ)).trans (OrientationSignSystem.fiberIso A _ (hf _)).symm
  obtain ⟨a, rfl⟩ := e.surjective v
  have ha : e a = a • (OrientationSignSystem.fiberIso A _ (hf _)).symm (g σ).val := by
    have he : e 1 = (OrientationSignSystem.fiberIso A _ (hf _)).symm (g σ).val := by
      change (OrientationSignSystem.fiberIso A _ (hf _)).symm
        (LinearMap.toSpanSingleton ℤ _ (g σ).val 1) = _
      rw [LinearMap.toSpanSingleton_apply_one]
    simpa [he] using map_zsmul e.toLinearMap.toAddMonoidHom a (1 : ℤ)
  rw [ha]
  change (((f₁.hom.comp (LocalSingular.chainDegree (orientation A) q).inv.hom).comp
      (LocalSingular.generator (orientation A) σ)).toAddMonoidHom) (_ • _) = _
  rw [map_zsmul]
  change _ = (((f₂.hom.comp (LocalSingular.chainDegree (orientation A) q).inv.hom).comp
      (LocalSingular.generator (orientation A) σ)).toAddMonoidHom) (_ • _)
  rw [map_zsmul]
  exact congrArg (fun w : V ↦ a • w) (h σ)

private theorem ordinaryMap_basis {X Y : TopCat.{u}} (f : X ⟶ Y) {q : ℕ}
    (σ : Simplex X q) :
    ((ordinaryFunctor ℤ ℤ).map f).f (q : ℤ) (ordinaryBasis σ) =
      ordinaryBasis (Top03Specs.LocalSingular.postcompose f σ) := by
  have h := HomologicalComplex.extendMap_f (chainMap ℤ ℤ f) (degreeEmbedding 0)
    (i := q) (i' := (q : ℤ)) (Int.zero_add _)
  change ((ordinaryFunctor ℤ ℤ).map f).f (q : ℤ) = _ at h
  rw [h]
  change (ordinaryNonnegativeIso ℤ ℤ Y q).inv
    ((chainMap ℤ ℤ f).f q ((ordinaryNonnegativeIso ℤ ℤ X q).hom _
      )) = _
  rw [Iso.inv_hom_id_apply]
  exact congrArg ((ordinaryNonnegativeIso ℤ ℤ Y q).inv.hom)
    (P202.SingularChains.chainMap_single ℤ ℤ f q σ 1)

private theorem twistedPostcompose_basis {X Y : TopCat.{u}} (f : X ⟶ Y)
    (L : LocalSystem.{u,u} Y) {q : ℕ} (σ : Simplex X q)
    (v : LocalSingular.Fiber (LocalSingular.pullback f L) σ) :
    (LocalSingular.chainsPostcompose f L).f (q : ℤ)
      (twistedBasis (LocalSingular.pullback f L) σ v) =
      twistedBasis L (Top03Specs.LocalSingular.postcompose f σ) v := by
  have h := HomologicalComplex.extendMap_f
    ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} ℤ)).map
      (Top03Specs.LocalSingular.simplicialPostcompose f L)) (degreeEmbedding 0)
    (i := q) (i' := (q : ℤ)) (Int.zero_add _)
  change (LocalSingular.chainsPostcompose f L).f (q : ℤ) = _ at h
  rw [h]
  change (LocalSingular.chainDegree L q).inv
    (Top03Specs.LocalSingular.chainsPostcomposeTerm f L (op ⦋q⦌)
      ((LocalSingular.chainDegree (LocalSingular.pullback f L) q).hom _)) = _
  rw [Iso.inv_hom_id_apply, Top03Specs.LocalSingular.chainsPostcomposeTerm_generator]

private theorem twistedCoeff_basis {X : TopCat.{u}} {L K : LocalSystem.{u,u} X}
    (η : L ⟶ K) {q : ℕ} (σ : Simplex X q) (v : LocalSingular.Fiber L σ) :
    (LocalSingular.chainsCoeff η).f (q : ℤ) (twistedBasis L σ v) =
      twistedBasis K σ (LocalSystem.homApp η _ v) := by
  have h := HomologicalComplex.extendMap_f
    ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} ℤ)).map
      (Top03Specs.LocalSingular.simplicialCoeff η)) (degreeEmbedding 0)
    (i := q) (i' := (q : ℤ)) (Int.zero_add _)
  change (LocalSingular.chainsCoeff η).f (q : ℤ) = _ at h
  rw [h]
  change (LocalSingular.chainDegree K q).inv
    (Top03Specs.LocalSingular.chainsCoeffTerm η (op ⦋q⦌) ((LocalSingular.chainDegree L q).hom _)) = _
  rw [Iso.inv_hom_id_apply, Top03Specs.LocalSingular.chainsCoeffTerm_generator]

private theorem ordinaryBasis_boundary {X : TopCat.{u}} {q : ℕ} (σ : Simplex X (q+1)) :
    (ordinaryComplex ℤ ℤ X).d ((q+1 : ℕ) : ℤ) (q : ℤ) (ordinaryBasis σ) =
      ∑ j : Fin (q+2), (-1 : ℤ) ^ j.val • ordinaryBasis (face j σ) := by
  let e := ordinaryNonnegativeIso ℤ ℤ X q
  have h := P202.SingularChains.ordinary_boundary ℤ ℤ X q
  have he := congrArg (fun f ↦ ModuleCat.Hom.hom f (Finsupp.single σ 1)) h
  change e.hom _ = _ at he
  rw [P202.SingularChains.boundary_single] at he
  have h' := congrArg e.inv.hom he
  rw [Iso.hom_inv_id_apply] at h'
  rw [map_sum] at h'
  convert h' using 1
  apply Finset.sum_congr rfl
  intro j _
  exact (map_zsmul e.inv.hom.toAddMonoidHom _ _).symm

private theorem twistedBasis_boundary {X : TopCat.{u}} (L : LocalSystem.{u,u} X)
    {q : ℕ} (σ : Simplex X (q+1)) (v : LocalSingular.Fiber L σ) :
    (LocalSingular.chains L).d ((q+1 : ℕ) : ℤ) (q : ℤ) (twistedBasis L σ v) =
      ∑ j : Fin (q+2), (-1 : ℤ) ^ j.val •
        twistedBasis L (face j σ) (LocalSingular.faceTransport L j σ v) := by
  let e := LocalSingular.chainDegree L q
  have h := (Top03.LocalSingular.differential X L q σ v 0).1
  have h' := congrArg e.inv.hom h
  change e.inv (e.hom _) = _ at h'
  rw [Iso.hom_inv_id_apply] at h'
  simpa only [map_sum, map_zsmul] using h'

end ChainCoordinates

section SheetCoordinates

open Top03Specs
open P202Specs.SingularChains hiding Chains
open P202Specs.LocalOrientation (Manifold IntegralFiber IntegralCover)

variable {n q : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)

private theorem cover_isCovering : P202Specs.Topology.Covering (OrientationSignSystem.projection A) :=
  (Top03.OrientationSignSystem.doubleCover A).1

private theorem cover_continuous : Continuous (OrientationSignSystem.projection A) :=
  P202.Topology.coveringContinuous _ _ _ (cover_isCovering A)

private abbrev coverProjection : coverSpace A ⟶ TopCat.of M :=
  TopCat.ofHom ⟨OrientationSignSystem.projection A, cover_continuous A⟩

private def chosenGenerator (σ : Simplex (TopCat.of M) q) :
    IntegralFiber A (LocalSingular.vertex σ 0) :=
  (Classical.choice ((Top03.OrientationSignSystem.doubleCover A).2 _)).symm false

private def chosenLift (σ : Simplex (TopCat.of M) q)
    (g : IntegralFiber A (LocalSingular.vertex σ 0)) : Simplex (coverSpace A) q :=
  (existsUniqueSignedLift A (cover_isCovering A) σ g).exists.choose

private theorem chosenLift_spec (σ : Simplex (TopCat.of M) q)
    (g : IntegralFiber A (LocalSingular.vertex σ 0)) :
    IsSignedLift A σ g (chosenLift A σ g) :=
  (existsUniqueSignedLift A (cover_isCovering A) σ g).exists.choose_spec

private abbrev posLift (σ : Simplex (TopCat.of M) q) := chosenLift A σ (chosenGenerator A σ)
private abbrev negLift (σ : Simplex (TopCat.of M) q) :=
  chosenLift A σ (OrientationSignSystem.negGenerator (chosenGenerator A σ))

private def chosenSheets (q : ℕ) :
    (Σ _ : Simplex (TopCat.of M) q, Fin 2) ≃ Simplex (coverSpace A) q :=
  simplexSheetsEquiv A (cover_isCovering A) (cover_continuous A)
    Top03.OrientationSignSystem.swapsSheets (chosenGenerator A) (posLift A) (negLift A)
    (fun σ ↦ chosenLift_spec A σ _) (fun σ ↦ chosenLift_spec A σ _)

private theorem chosenSheets_zero (σ : Simplex (TopCat.of M) q) :
    chosenSheets A q ⟨σ, 0⟩ = posLift A σ := rfl

private theorem chosenSheets_one (σ : Simplex (TopCat.of M) q) :
    chosenSheets A q ⟨σ, 1⟩ = negLift A σ := rfl

private abbrev SheetFiberId :=
  ∀ x, LocalSystem.fiber (orientation A) x = OrientationSignSystem.fiber n x

private abbrev signVector (h : SheetFiberId A) (σ : Simplex (TopCat.of M) q)
    (g : IntegralFiber A (LocalSingular.vertex σ 0)) : LocalSingular.Fiber (orientation A) σ :=
  (OrientationSignSystem.fiberIso A _ (h _)).symm g.val

private theorem signVector_neg (h : SheetFiberId A) (σ : Simplex (TopCat.of M) q)
    (g : IntegralFiber A (LocalSingular.vertex σ 0)) :
    signVector A h σ (OrientationSignSystem.negGenerator g) = -signVector A h σ g :=
  map_neg (OrientationSignSystem.fiberIso A _ (h _)).symm g.val

private def baseCoordinates (X : TopCat.{u}) (q : ℕ) :
    (ordinaryComplex ℤ ℤ X).X (q : ℤ) ≃ₗ[ℤ] (⨁ _ : Simplex X q, ℤ) :=
  (ordinaryNonnegativeIso ℤ ℤ X q).toLinearEquiv.trans (finsuppLEquivDirectSum ℤ ℤ _)

private abbrev oneBlock {I : Type u} (σ : I) (a : ℤ) : ⨁ _ : I, ℤ :=
  DirectSum.lof ℤ I (fun _ ↦ ℤ) σ a

private abbrev twoBlock {I : Type u} (σ : I) (a : ℤ × ℤ) : ⨁ _ : I, ℤ × ℤ :=
  DirectSum.lof ℤ I (fun _ ↦ ℤ × ℤ) σ a

private theorem baseCoordinates_basis {X : TopCat.{u}} (σ : Simplex X q) :
    baseCoordinates X q (ordinaryBasis σ) = oneBlock σ 1 := by
  change (finsuppLEquivDirectSum ℤ ℤ _)
    ((ordinaryNonnegativeIso ℤ ℤ X q).hom ((ordinaryNonnegativeIso ℤ ℤ X q).inv _)) = _
  rw [Iso.inv_hom_id_apply]
  exact finsuppLEquivDirectSum_single ℤ ℤ _ _ _

private abbrev twistedCoordinates (h : SheetFiberId A) (q : ℕ) :=
  twistedDegreeBlocks A h (chosenGenerator A (q := q))

private theorem twistedCoordinates_basis (h : SheetFiberId A) (σ : Simplex (TopCat.of M) q) :
    twistedCoordinates A h q (twistedBasis (orientation A) σ
      (signVector A h σ (chosenGenerator A σ))) = oneBlock σ 1 := by
  change DFinsupp.mapRange.linearEquiv
    (fun σ' : Simplex (TopCat.of M) q ↦
      (OrientationSignSystem.fiberIso A _ (h _)).trans
        (coordinatesOfGenerator (chosenGenerator A σ')).symm)
    ((LocalSingular.chainDegree (orientation A) q).hom
      ((LocalSingular.chainDegree (orientation A) q).inv _)) = _
  rw [Iso.inv_hom_id_apply]
  rw [DFinsupp.mapRange.linearEquiv_apply]
  erw [DFinsupp.mapRange_single]
  change DFinsupp.single σ _ = DFinsupp.single σ _
  congr 1
  apply (coordinatesOfGenerator (chosenGenerator A σ)).injective
  simp only [LinearEquiv.trans_apply]
  erw [LinearEquiv.apply_symm_apply (coordinatesOfGenerator (chosenGenerator A σ))]
  change (OrientationSignSystem.fiberIso A _ (h _))
    ((OrientationSignSystem.fiberIso A _ (h _)).symm _) = LinearMap.toSpanSingleton ℤ _ _ 1
  rw [LinearEquiv.apply_symm_apply, LinearMap.toSpanSingleton_apply_one]

private abbrev coverCoordinates (q : ℕ) :=
  coverDegreeBlocks A (chosenSheets A q)

private theorem coverCoordinates_basis (σ : Simplex (TopCat.of M) q) (i : Fin 2) :
    coverCoordinates A q (ordinaryBasis (chosenSheets A q ⟨σ, i⟩)) =
      twoBlock σ (if i = 0 then (1,0) else (0,1)) := by
  unfold coverCoordinates coverDegreeBlocks
  simp only [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Iso.inv_hom_id_apply,
    ]
  erw [Finsupp.domLCongr_single]
  rw [Equiv.symm_apply_apply]
  have he : sigmaFinsuppLequivDFinsupp ℤ (Finsupp.single (⟨σ, i⟩ :
      Σ _ : Simplex (TopCat.of M) q, Fin 2) (1 : ℤ)) =
      DFinsupp.single σ (Finsupp.single i 1) :=
    sigmaFinsuppEquivDFinsupp_single _ _
  rw [he]
  erw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single]
  change DFinsupp.single σ _ = DFinsupp.single σ _
  congr 1
  change ((Finsupp.single i (1 : ℤ)) 0, (Finsupp.single i (1 : ℤ)) 1) = _
  fin_cases i <;> simp

private theorem coverCoordinates_pos (σ : Simplex (TopCat.of M) q) :
    coverCoordinates A q (ordinaryBasis (posLift A σ)) = twoBlock σ (1,0) :=
  coverCoordinates_basis A σ 0

private theorem coverCoordinates_neg (σ : Simplex (TopCat.of M) q) :
    coverCoordinates A q (ordinaryBasis (negLift A σ)) = twoBlock σ (0,1) :=
  coverCoordinates_basis A σ 1

end SheetCoordinates

/-- Transport a degreewise sequence along its three coordinate systems. -/
private def inCoordinates {X Y Z : ModuleCat.{u} ℤ}
    (S : ShortComplex (ModuleCat.{u} ℤ)) (e₁ : X ≅ S.X₁) (e₂ : Y ≅ S.X₂)
    (e₃ : Z ≅ S.X₃) : ShortComplex (ModuleCat.{u} ℤ) :=
  ShortComplex.mk (e₁.hom ≫ S.f ≫ e₂.inv) (e₂.hom ≫ S.g ≫ e₃.inv) (by simp)

private def coordinateShortIso {X Y Z : ModuleCat.{u} ℤ}
    (S : ShortComplex (ModuleCat.{u} ℤ)) (e₁ : X ≅ S.X₁) (e₂ : Y ≅ S.X₂) (e₃ : Z ≅ S.X₃) :
    S ≅ inCoordinates S e₁ e₂ e₃ :=
  ShortComplex.isoMk e₁.symm e₂.symm e₃.symm (by simp [inCoordinates]) (by simp [inCoordinates])

private def blockFirstIn {I : Type u} {O E B : ModuleCat.{u} ℤ}
    (o : O ≃ₗ[ℤ] (⨁ _ : I, ℤ)) (e : E ≃ₗ[ℤ] (⨁ _ : I, ℤ × ℤ))
    (b : B ≃ₗ[ℤ] (⨁ _ : I, ℤ)) :=
  inCoordinates (sumOfBlocks (fun _ : I ↦ blockFirst)) o.toModuleIso e.toModuleIso b.toModuleIso

private def blockSecondIn {I : Type u} {O E B : ModuleCat.{u} ℤ}
    (o : O ≃ₗ[ℤ] (⨁ _ : I, ℤ)) (e : E ≃ₗ[ℤ] (⨁ _ : I, ℤ × ℤ))
    (b : B ≃ₗ[ℤ] (⨁ _ : I, ℤ)) :=
  inCoordinates (sumOfBlocks (fun _ : I ↦ blockSecond)) b.toModuleIso e.toModuleIso o.toModuleIso

section Absolute

open Top03Specs
open P202Specs.SingularChains hiding Chains
open P202Specs.LocalOrientation (Manifold IntegralFiber IntegralCover)

variable {n q : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
variable (h : SheetFiberId A)

private abbrev absFirst (q : ℕ) :=
  blockFirstIn (twistedCoordinates A h q) (coverCoordinates A q) (baseCoordinates (TopCat.of M) q)

private abbrev absSecond (q : ℕ) :=
  blockSecondIn (twistedCoordinates A h q) (coverCoordinates A q) (baseCoordinates (TopCat.of M) q)

private theorem absFirst_f_chosen (σ : Simplex (TopCat.of M) q) :
    (absFirst A h q).f (twistedBasis (orientation A) σ (signVector A h σ (chosenGenerator A σ))) =
      ordinaryBasis (posLift A σ) - ordinaryBasis (negLift A σ) := by
  apply (coverCoordinates A q).injective
  change coverCoordinates A q ((coverCoordinates A q).symm (DirectSum.lmap _
    (twistedCoordinates A h q (twistedBasis (orientation A) σ
      (signVector A h σ (chosenGenerator A σ)))))) = _
  rw [LinearEquiv.apply_symm_apply, twistedCoordinates_basis, DirectSum.lmap_lof, map_sub,
    coverCoordinates_pos, coverCoordinates_neg]
  change twoBlock σ (1,-1) = twoBlock σ (1,0) - twoBlock σ (0,1)
  rw [← map_sub]
  rfl

private theorem absSecond_f_chosen (σ : Simplex (TopCat.of M) q) :
    (absSecond A h q).f (ordinaryBasis σ) =
      ordinaryBasis (posLift A σ) + ordinaryBasis (negLift A σ) := by
  apply (coverCoordinates A q).injective
  change coverCoordinates A q ((coverCoordinates A q).symm (DirectSum.lmap _
    (baseCoordinates (TopCat.of M) q (ordinaryBasis σ)))) = _
  rw [LinearEquiv.apply_symm_apply, baseCoordinates_basis, DirectSum.lmap_lof, map_add,
    coverCoordinates_pos, coverCoordinates_neg]
  change twoBlock σ (1,1) = twoBlock σ (1,0) + twoBlock σ (0,1)
  rw [← map_add]
  rfl

private theorem absFirst_g_chosen (σ : Simplex (TopCat.of M) q) (i : Fin 2) :
    (absFirst A h q).g (ordinaryBasis (chosenSheets A q ⟨σ,i⟩)) = ordinaryBasis σ := by
  apply (baseCoordinates (TopCat.of M) q).injective
  change baseCoordinates (TopCat.of M) q ((baseCoordinates (TopCat.of M) q).symm
    (DirectSum.lmap _ (coverCoordinates A q (ordinaryBasis (chosenSheets A q ⟨σ,i⟩))))) = _
  rw [LinearEquiv.apply_symm_apply, baseCoordinates_basis, coverCoordinates_basis, DirectSum.lmap_lof]
  fin_cases i <;> rfl

private theorem absSecond_g_chosen (σ : Simplex (TopCat.of M) q) (i : Fin 2) :
    (absSecond A h q).g (ordinaryBasis (chosenSheets A q ⟨σ,i⟩)) =
      (if i = 0 then (1 : ℤ) else -1) •
        twistedBasis (orientation A) σ (signVector A h σ (chosenGenerator A σ)) := by
  apply (twistedCoordinates A h q).injective
  change twistedCoordinates A h q ((twistedCoordinates A h q).symm
    (DirectSum.lmap _ (coverCoordinates A q (ordinaryBasis (chosenSheets A q ⟨σ,i⟩))))) = _
  rw [LinearEquiv.apply_symm_apply, coverCoordinates_basis, DirectSum.lmap_lof,
    ]
  erw [map_zsmul (twistedCoordinates A h q).toLinearMap.toAddMonoidHom, twistedCoordinates_basis]
  fin_cases i
  · change oneBlock σ 1 = (1 : ℤ) • oneBlock σ 1
    rw [one_zsmul]
  · change oneBlock σ (-1) = (-1 : ℤ) • oneBlock σ 1
    rw [neg_one_zsmul]
    exact map_neg (DirectSum.lof ℤ _ (fun _ ↦ ℤ) σ) 1

private theorem signedLift_projects {σ : Simplex (TopCat.of M) q}
    {g : IntegralFiber A (LocalSingular.vertex σ 0)} {τ : Simplex (coverSpace A) q}
    (hτ : IsSignedLift A σ g τ) : Top03Specs.LocalSingular.postcompose (coverProjection A) τ = σ := by
  apply (simplexEquiv (TopCat.of M) q).injective
  rw [P202.SingularChains.simplexEquiv_postcomp]
  ext x
  exact hτ.1 x

private theorem absProjection_degree (q : ℕ) :
    ((ordinaryFunctor ℤ ℤ).map (coverProjection A)).f (q : ℤ) = (absFirst A h q).g := by
  apply ordinaryTerm_ext
  intro τ
  obtain ⟨⟨σ, i⟩, rfl⟩ := (chosenSheets A q).surjective τ
  erw [absFirst_g_chosen, ordinaryMap_basis]
  congr 1
  fin_cases i
  · exact signedLift_projects A (chosenLift_spec A σ (chosenGenerator A σ))
  · exact signedLift_projects A (chosenLift_spec A σ (OrientationSignSystem.negGenerator (chosenGenerator A σ)))

private theorem signedLift_vertex_value {σ : Simplex (TopCat.of M) q}
    {g₁ g₂ : IntegralFiber A (LocalSingular.vertex σ 0)} {τ : Simplex (coverSpace A) q}
    (h₁ : IsSignedLift A σ g₁ τ) (h₂ : IsSignedLift A σ g₂ τ) : g₁ = g₂ := by
  exact (Sigma.mk.inj_iff.mp (h₁.2.symm.trans h₂.2)).2.eq

private theorem signedLift_choices {σ : Simplex (TopCat.of M) q}
    {g : IntegralFiber A (LocalSingular.vertex σ 0)} {τpos τneg : Simplex (coverSpace A) q}
    (hpos : IsSignedLift A σ g τpos)
    (hneg : IsSignedLift A σ (OrientationSignSystem.negGenerator g) τneg) :
    (g = chosenGenerator A σ ∧ τpos = posLift A σ ∧ τneg = negLift A σ) ∨
    (g = OrientationSignSystem.negGenerator (chosenGenerator A σ) ∧
      τpos = negLift A σ ∧ τneg = posLift A σ) := by
  let p := chosenLift_spec A σ (chosenGenerator A σ)
  let m := chosenLift_spec A σ (OrientationSignSystem.negGenerator (chosenGenerator A σ))
  rcases (signedLift_pair A (cover_isCovering A) Top03.OrientationSignSystem.swapsSheets p m).2
      τpos hpos.1 with hp | hp
  · have hg := signedLift_vertex_value A (hp ▸ hpos) p
    refine Or.inl ⟨hg, hp, ?_⟩
    subst g
    obtain ⟨τ, -, hu⟩ := existsUniqueSignedLift A (cover_isCovering A) σ _
    exact (hu _ hneg).trans (hu _ m).symm
  · have hg := signedLift_vertex_value A (hp ▸ hpos) m
    refine Or.inr ⟨hg, hp, ?_⟩
    subst g
    have hnn : OrientationSignSystem.negGenerator
        (OrientationSignSystem.negGenerator (chosenGenerator A σ)) = chosenGenerator A σ :=
      Subtype.ext (neg_neg _)
    rw [hnn] at hneg
    obtain ⟨τ, -, hu⟩ := existsUniqueSignedLift A (cover_isCovering A) σ _
    exact (hu _ hneg).trans (hu _ p).symm

private theorem absSecond_g_lift {σ : Simplex (TopCat.of M) q}
    {g : IntegralFiber A (LocalSingular.vertex σ 0)} {τ : Simplex (coverSpace A) q}
    (hτ : IsSignedLift A σ g τ) :
    (absSecond A h q).g (ordinaryBasis τ) =
      twistedBasis (orientation A) σ (signVector A h σ g) := by
  let p := chosenLift_spec A σ (chosenGenerator A σ)
  let m := chosenLift_spec A σ (OrientationSignSystem.negGenerator (chosenGenerator A σ))
  rcases (signedLift_pair A (cover_isCovering A) Top03.OrientationSignSystem.swapsSheets p m).2
      τ hτ.1 with he | he
  · have hg := signedLift_vertex_value A (he ▸ hτ) p
    subst g τ
    have hh := absSecond_g_chosen A h σ 0
    change _ = (1 : ℤ) • _ at hh
    rw [one_zsmul] at hh
    exact hh
  · have hg := signedLift_vertex_value A (he ▸ hτ) m
    subst g τ
    rw [signVector_neg]
    have hh := absSecond_g_chosen A h σ 1
    change _ = (-1 : ℤ) • _ at hh
    rw [neg_one_zsmul] at hh
    exact hh.trans (by
      change -((LocalSingular.chainDegree (orientation A) q).inv.hom
        (LocalSingular.generator (orientation A) σ _)) =
        (LocalSingular.chainDegree (orientation A) q).inv.hom
          (LocalSingular.generator (orientation A) σ (-_))
      rw [map_neg, map_neg])

private abbrev OChains := LocalSingular.chains (orientation A)
private abbrev EChains := ordinaryComplex ℤ ℤ (coverSpace A)
private abbrev BChains (_A : Manifold n M) := ordinaryComplex ℤ ℤ (TopCat.of M)

private def signedQuotient : EChains A ⟶ OChains A where
  f
    | .ofNat q => (absSecond A h q).g
    | .negSucc _ => 0
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    cases j with
    | negSucc j =>
      exact ((Top03.LocalSingular.zero_terms (TopCat.of M) (orientation A)).2 _
        (Int.negSucc_lt_zero j)).1.eq_of_tgt _ _
    | ofNat q =>
      change (absSecond A h (q+1)).g ≫ (OChains A).d ((q+1 : ℕ) : ℤ) (q : ℤ) =
        (EChains A).d ((q+1 : ℕ) : ℤ) (q : ℤ) ≫ (absSecond A h q).g
      apply ordinaryTerm_ext
      intro τ
      obtain ⟨⟨σ, i⟩, rfl⟩ := (chosenSheets A (q+1)).surjective τ
      suffices ∀ (g : IntegralFiber A (LocalSingular.vertex σ 0)) (τ : Simplex (coverSpace A) (q+1)),
          IsSignedLift A σ g τ →
          (OChains A).d ((q+1 : ℕ) : ℤ) (q : ℤ) ((absSecond A h (q+1)).g (ordinaryBasis τ)) =
            (absSecond A h q).g ((EChains A).d ((q+1 : ℕ) : ℤ) (q : ℤ) (ordinaryBasis τ)) by
        fin_cases i
        · exact this _ _ (chosenLift_spec A σ (chosenGenerator A σ))
        · exact this _ _ (chosenLift_spec A σ (OrientationSignSystem.negGenerator (chosenGenerator A σ)))
      intro g τ hτ
      rw [absSecond_g_lift A h hτ, twistedBasis_boundary, ordinaryBasis_boundary]
      change _ = (absSecond A h q).g.hom (∑ j : Fin (q+2), (-1 : ℤ) ^ j.val • ordinaryBasis (face j τ))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨g', hg', hv⟩ := signedLift_restrict A Top03.OrientationSignSystem.transportUnique
        Top03.OrientationSignSystem.systemTransport hτ (SimplexCategory.δ j) h
      have hh := absSecond_g_lift A h hg'
      change (absSecond A h q).g.hom (ordinaryBasis (face j τ)) =
        twistedBasis (orientation A) (face j σ) (signVector A h (face j σ) g') at hh
      have he : LocalSingular.faceTransport (orientation A) j σ (signVector A h σ g) =
          signVector A h (face j σ) g' := by
        apply (OrientationSignSystem.fiberIso A _ (h _)).injective
        exact hv.trans ((OrientationSignSystem.fiberIso A _ (h _)).apply_symm_apply g'.val).symm
      rw [he]
      exact (congrArg (fun v : (OChains A).X (q : ℤ) ↦ (-1 : ℤ) ^ j.val • v) hh.symm).trans
        (map_zsmul (absSecond A h q).g.hom.toAddMonoidHom _ _).symm

private abbrev projectionChain : EChains A ⟶ BChains A :=
  (ordinaryFunctor ℤ ℤ).map (coverProjection A)

private def signedInjectionTerm (q : ℤ) : (OChains A).X q ⟶ (EChains A).X q :=
  match q with
  | .ofNat q => (absFirst A h q).f
  | .negSucc _ => 0

private def transferTerm (q : ℤ) : (BChains A).X q ⟶ (EChains A).X q :=
  match q with
  | .ofNat q => (absSecond A h q).f
  | .negSucc _ => 0

private theorem projection_signedQuotient_joint (q : ℤ) :
    Function.Injective (fun v : (EChains A).X q ↦
      ((projectionChain A).f q v, (signedQuotient A h).f q v)) := by
  cases q with
  | negSucc q =>
    have h₀ := P202.SingularChains.ordinary_negative_chains ℤ ℤ (coverSpace A) _
      (Int.negSucc_lt_zero q)
    let _ : Subsingleton ((EChains A).X (Int.negSucc q)) := ModuleCat.isZero_iff_subsingleton.mp h₀
    exact fun _ _ _ ↦ Subsingleton.elim _ _
  | ofNat q =>
    intro x y he
    apply (coverCoordinates A q).injective
    apply jointBlockSum (Simplex (TopCat.of M) q)
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change (projectionChain A).f (q : ℤ) x = (projectionChain A).f (q : ℤ) y at h₁
    rw [absProjection_degree A h] at h₁
    apply Prod.ext
    · exact (baseCoordinates (TopCat.of M) q).symm.injective h₁
    · exact (twistedCoordinates A h q).symm.injective h₂

private theorem injection_projection_zero (q : ℤ) :
    signedInjectionTerm A h q ≫ (projectionChain A).f q = 0 := by
  cases q with
  | negSucc q => exact zero_comp
  | ofNat q =>
    change (absFirst A h q).f ≫ (projectionChain A).f (q : ℤ) = 0
    rw [absProjection_degree A h]
    exact (absFirst A h q).zero

private theorem transfer_quotient_zero (q : ℤ) :
    transferTerm A h q ≫ (signedQuotient A h).f q = 0 := by
  cases q with
  | negSucc q => exact zero_comp
  | ofNat q => exact (absSecond A h q).zero

private theorem injection_quotient_twice (q : ℤ) :
    signedInjectionTerm A h q ≫ (signedQuotient A h).f q = (𝟙 (OChains A) + 𝟙 (OChains A)).f q := by
  cases q with
  | negSucc q =>
    exact ((Top03.LocalSingular.zero_terms (TopCat.of M) (orientation A)).2 _
      (Int.negSucc_lt_zero q)).1.eq_of_src _ _
  | ofNat q =>
    apply twistedTerm_ext_generator (A := A) h (chosenGenerator A)
    intro σ
    let c := twistedBasis (orientation A) σ (signVector A h σ (chosenGenerator A σ))
    change (absSecond A h q).g.hom ((absFirst A h q).f c) = c + c
    rw [absFirst_f_chosen, map_sub]
    erw [absSecond_g_chosen A h σ 0, absSecond_g_chosen A h σ 1]
    change (1 : ℤ) • c - (-1 : ℤ) • c = c + c
    rw [one_zsmul, neg_one_zsmul, sub_neg_eq_add]

private theorem transfer_projection_twice (q : ℤ) :
    transferTerm A h q ≫ (projectionChain A).f q = (𝟙 (BChains A) + 𝟙 (BChains A)).f q := by
  cases q with
  | negSucc q =>
    exact (P202.SingularChains.ordinary_negative_chains ℤ ℤ (TopCat.of M) _
      (Int.negSucc_lt_zero q)).eq_of_src _ _
  | ofNat q =>
    apply ordinaryTerm_ext
    intro σ
    change ((projectionChain A).f (q : ℤ)).hom ((absSecond A h q).f (ordinaryBasis σ)) =
      ordinaryBasis σ + ordinaryBasis σ
    rw [absSecond_f_chosen, map_add, absProjection_degree A h]
    erw [absFirst_g_chosen A h σ 0, absFirst_g_chosen A h σ 1]

private def absoluteMaps : SheetMaps (OChains A) (EChains A) (BChains A) where
  i := chainMapOfJointlyInjective (projectionChain A) (signedQuotient A h)
    (projection_signedQuotient_joint A h) (signedInjectionTerm A h)
    0 (𝟙 _ + 𝟙 _) (injection_projection_zero A h) (injection_quotient_twice A h)
  p := projectionChain A
  t := chainMapOfJointlyInjective (projectionChain A) (signedQuotient A h)
    (projection_signedQuotient_joint A h) (transferTerm A h)
    (𝟙 _ + 𝟙 _) 0 (transfer_projection_twice A h) (transfer_quotient_zero A h)
  s := signedQuotient A h
  ip := HomologicalComplex.Hom.ext (funext (injection_projection_zero A h))
  ts := HomologicalComplex.Hom.ext (funext (transfer_quotient_zero A h))

private theorem absoluteMaps_split : (absoluteMaps A h).Split := by
  intro q
  cases q with
  | negSucc q =>
    have hO := ((Top03.LocalSingular.zero_terms (TopCat.of M) (orientation A)).2 _
      (Int.negSucc_lt_zero q)).1
    have hE := P202.SingularChains.ordinary_negative_chains ℤ ℤ (coverSpace A) _
      (Int.negSucc_lt_zero q)
    have hB := P202.SingularChains.ordinary_negative_chains ℤ ℤ (TopCat.of M) _
      (Int.negSucc_lt_zero q)
    exact ⟨⟨ShortComplex.Splitting.ofIsZero _ hO hE hB⟩, ⟨ShortComplex.Splitting.ofIsZero _ hB hE hO⟩⟩
  | ofNat q =>
    let o := (twistedCoordinates A h q).toModuleIso
    let e := (coverCoordinates A q).toModuleIso
    let b := (baseCoordinates (TopCat.of M) q).toModuleIso
    let K := HomologicalComplex.eval (ModuleCat.{u} ℤ) (ComplexShape.down ℤ) (q : ℤ)
    let e₁ : absFirst A h q ≅ (absoluteMaps A h).first.map K :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by change 𝟙 _ ≫ (absFirst A h q).f = (absFirst A h q).f ≫ 𝟙 _; simp)
        (by
          change 𝟙 _ ≫ (projectionChain A).f (q : ℤ) = (absFirst A h q).g ≫ 𝟙 _
          simpa only [id_comp, comp_id] using absProjection_degree A h q)
    let e₂ : absSecond A h q ≅ (absoluteMaps A h).second.map K :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by change 𝟙 _ ≫ (absSecond A h q).f = (absSecond A h q).f ≫ 𝟙 _; simp)
        (by change 𝟙 _ ≫ (absSecond A h q).g = (absSecond A h q).g ≫ 𝟙 _; simp)
    let d₁ : (sumOfBlocks (fun _ : Simplex (TopCat.of M) q ↦ blockFirst)) ≅ absFirst A h q :=
      @coordinateShortIso ((OChains A).X (q : ℤ)) ((EChains A).X (q : ℤ))
        ((BChains A).X (q : ℤ)) (sumOfBlocks (fun _ : Simplex (TopCat.of M) q ↦ blockFirst)) o e b
    let d₂ : (sumOfBlocks (fun _ : Simplex (TopCat.of M) q ↦ blockSecond)) ≅ absSecond A h q :=
      @coordinateShortIso ((BChains A).X (q : ℤ)) ((EChains A).X (q : ℤ))
        ((OChains A).X (q : ℤ)) (sumOfBlocks (fun _ : Simplex (TopCat.of M) q ↦ blockSecond)) b e o
    exact ⟨⟨(firstBlockSumSplitting _).ofIso (d₁ ≪≫ e₁)⟩,
      ⟨(secondBlockSumSplitting _).ofIso (d₂ ≪≫ e₂)⟩⟩

private theorem signedInjection_formula {σ : Simplex (TopCat.of M) q}
    {g : IntegralFiber A (LocalSingular.vertex σ 0)} {τpos τneg : Simplex (coverSpace A) q}
    (hp : IsSignedLift A σ g τpos)
    (hm : IsSignedLift A σ (OrientationSignSystem.negGenerator g) τneg) :
    (absFirst A h q).f (twistedBasis (orientation A) σ (signVector A h σ g)) =
      ordinaryBasis τpos - ordinaryBasis τneg := by
  rcases signedLift_choices A hp hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact absFirst_f_chosen A h σ
  · rw [signVector_neg]
    change (absFirst A h q).f.hom ((LocalSingular.chainDegree (orientation A) q).inv.hom
      (LocalSingular.generator (orientation A) σ (-_))) = _
    rw [map_neg, map_neg, map_neg]
    erw [absFirst_f_chosen]
    exact neg_sub _ _

private def absoluteData : AbsoluteData A where
  fiberId := h
  projectionContinuous := cover_continuous A
  maps := absoluteMaps A h
  projection_eq := rfl
  existsSignedLift q σ g := existsUniqueSignedLift A (cover_isCovering A) σ g
  simplexFormula q σ g τpos τneg hp hm := by
    refine ⟨signedInjection_formula A h hp hm, ?_, ?_, ?_, absSecond_g_lift A h hp, ?_⟩
    · exact (ordinaryMap_basis (coverProjection A) τpos).trans
        (congrArg ordinaryBasis (signedLift_projects A hp))
    · exact (ordinaryMap_basis (coverProjection A) τneg).trans
        (congrArg ordinaryBasis (signedLift_projects A hm))
    · change (absSecond A h q).f (ordinaryBasis σ) = _
      rcases signedLift_choices A hp hm with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact absSecond_f_chosen A h σ
      · exact (absSecond_f_chosen A h σ).trans (add_comm _ _)
    · change (absSecond A h q).g (ordinaryBasis τneg) =
        -twistedBasis (orientation A) σ (signVector A h σ g)
      have hh := absSecond_g_lift A h hm
      rw [signVector_neg] at hh
      exact hh.trans (by
        change (LocalSingular.chainDegree (orientation A) q).inv.hom
          (LocalSingular.generator (orientation A) σ (-_)) =
          -((LocalSingular.chainDegree (orientation A) q).inv.hom
            (LocalSingular.generator (orientation A) σ _))
        rw [map_neg, map_neg])
  split := absoluteMaps_split A h

end Absolute

theorem absolute : Expected.absolute.{u} := by
  intro n M _ _ _ A
  exact ⟨absoluteData A (Top03.OrientationSignSystem.system_fiber A)⟩

section QuotientTerms

private def degreeCokernelIso {K L : Chains.{u}} (f : K ⟶ L) (q : ℤ) :
    (cokernel f).X q ≅ cokernel (f.f q) :=
  PreservesCokernel.iso (HomologicalComplex.eval (ModuleCat.{u} ℤ) _ q) f

private theorem degreeCokernelIso_fac {K L : Chains.{u}} (f : K ⟶ L) (q : ℤ) :
    (cokernel.π f).f q ≫ (degreeCokernelIso f q).hom = cokernel.π (f.f q) :=
  PreservesCokernel.π_iso_hom (HomologicalComplex.eval (ModuleCat.{u} ℤ) _ q) f

private instance degreeCokernel_epi {K L : Chains.{u}} (f : K ⟶ L) (q : ℤ) :
    Epi ((cokernel.π f).f q) :=
  (epi_comp_iff_of_isIso _ (degreeCokernelIso f q).hom).mp (by
    rw [degreeCokernelIso_fac]; infer_instance)

private theorem degreeCokernel_surjective {K L : Chains.{u}} (f : K ⟶ L) (q : ℤ) :
    Function.Surjective ((cokernel.π f).f q) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private def degreeCokernelDesc {K L : Chains.{u}} (f : K ⟶ L) (q : ℤ)
    {W : ModuleCat.{u} ℤ} (g : L.X q ⟶ W) (hg : f.f q ≫ g = 0) : (cokernel f).X q ⟶ W :=
  (degreeCokernelIso f q).hom ≫ cokernel.desc (f.f q) g hg

@[reassoc]
private theorem degreeCokernelDesc_fac {K L : Chains.{u}} (f : K ⟶ L) (q : ℤ)
    {W : ModuleCat.{u} ℤ} (g : L.X q ⟶ W) (hg : f.f q ≫ g = 0) :
    (cokernel.π f).f q ≫ degreeCokernelDesc f q g hg = g := by
  rw [degreeCokernelDesc, ← Category.assoc, degreeCokernelIso_fac, cokernel.π_desc]

private instance degreeKernel_mono {K L : Cochains.{u}} (f : K ⟶ L) (q : ℤ) :
    Mono ((kernel.ι f).f q) := by
  let e := PreservesKernel.iso (HomologicalComplex.eval (ModuleCat.{u} ℤ) _ q) f
  have h : e.inv ≫ (kernel.ι f).f q = kernel.ι (f.f q) :=
    PreservesKernel.iso_inv_ι (HomologicalComplex.eval (ModuleCat.{u} ℤ) _ q) f
  exact (mono_comp_iff_of_isIso e.inv _).mp (h ▸ inferInstanceAs (Mono (kernel.ι (f.f q))))

private theorem degreeCokernel_isZero {K L : Chains.{u}} (f : K ⟶ L) (q : ℤ)
    (h : IsZero (L.X q)) : IsZero ((cokernel f).X q) := by
  apply (ModuleCat.isZero_iff_subsingleton).mpr
  let _ : Subsingleton (L.X q) := ModuleCat.isZero_iff_subsingleton.mp h
  exact (degreeCokernel_surjective f q).subsingleton

end QuotientTerms

section RelativePairing

open Top03Specs
open P202Specs.SingularChains (Simplex)
open P202Specs.LocalOrientation (Manifold)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M} {D : AbsoluteData A}
  (J : AbsoluteDuality D) (S : Set M)

private abbrev pairChainIn := LocalSingular.chainInclusion (basePair S) (orientation A)
private abbrev pairCochainIn := LocalSingular.cochainInclusion (basePair S) (orientation A)
private abbrev pairChainOut := LocalSingular.chainProjection (basePair S) (orientation A)

private theorem annihilates_subspace_iff (q : ℤ) (a : (LocalSingular.cochains (orientation A)).X q) :
    (∀ c, (show (OChains A).X q →ₗ[ℤ] ℤ from J.pairingIso.hom.f q a)
      ((pairChainIn (A := A) S).f q c) = 0) ↔
      ∃ b, (pairCochainIn (A := A) S).f q b = a := by
  cases q with
  | negSucc q =>
    have hz : IsZero ((LocalSingular.cochains (orientation A)).X (Int.negSucc q)) :=
      ((Top03.LocalSingular.zero_terms (TopCat.of M) (orientation A)).2 _ (Int.negSucc_lt_zero q)).2
    let _ := ModuleCat.isZero_iff_subsingleton.mp hz
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    constructor
    · exact fun _ ↦ ⟨0, map_zero ((pairCochainIn (A := A) S).f (Int.negSucc q)).hom⟩
    · intro _ c
      change (show (OChains A).X (Int.negSucc q) →ₗ[ℤ] ℤ from
        (J.pairingIso.hom.f (Int.negSucc q)).hom 0) _ = 0
      rw [map_zero, LinearMap.zero_apply]
  | ofNat q =>
    let L := orientation A
    let P := basePair S
    let f := P.inclusion
    let e := LocalSingular.cochainDegree L q
    have hvan := Top03.LocalSingular.relative_cochains_vanishing P L q (e.hom a)
    have hrange :
        (∃ b, e.hom ((pairCochainIn (A := A) S).f (q : ℤ) b) = e.hom a) ↔
        ∃ b, (pairCochainIn (A := A) S).f (q : ℤ) b = a :=
      exists_congr (fun _ ↦ e.toLinearEquiv.injective.eq_iff)
    refine Iff.trans ?_ (hvan.symm.trans hrange)
    let ψ : (OChains A).X (q : ℤ) →ₗ[ℤ] ℤ := J.pairingIso.hom.f (q : ℤ) a
    let F (σ : Simplex (TopCat.of M) q) :=
      OrientationSignSystem.fiberIso A (LocalSingular.vertex σ 0) (D.fiberId _)
    constructor
    · intro hz σ hσ
      obtain ⟨τ, rfl⟩ := (P202.RelativeSingularChains.simplex_image P q σ).mpr hσ
      let σ := Top03Specs.LocalSingular.postcompose f τ
      suffices h0 : OrientationSignSystem.bilinear n (LocalSingular.vertex σ 0) (F σ (e.hom a σ)) = 0 by
        apply (F σ).injective
        change F σ (e.hom a σ) = F σ 0
        exact (Top03.OrientationSignSystem.pairingPerfect A _).1
          (h0.trans (by rw [map_zero (F σ), map_zero]))
      ext w
      let v := (F σ).symm w
      have hh := hz (twistedBasis (LocalSingular.pullback f L) τ v)
      change ψ ((LocalSingular.chainsPostcompose f L).f (q : ℤ) _) = 0 at hh
      rw [twistedPostcompose_basis] at hh
      have he := J.evaluate q σ a v
      change ψ (twistedBasis L σ v) = OrientationSignSystem.bilinear n
        (LocalSingular.vertex σ 0) (F σ (e.hom a σ)) (F σ v) at he
      rw [(F σ).apply_symm_apply w] at he
      exact he.symm.trans hh
    · intro hv
      have heq : ψ.comp ((pairChainIn (A := A) S).f (q : ℤ)).hom = 0 := by
        apply (LinearMap.cancel_right (LocalSingular.chainDegree
          (LocalSingular.pullback f L) q).toLinearEquiv.symm.surjective).mp
        apply DirectSum.linearMap_ext
        intro τ
        apply LinearMap.ext
        intro v
        let σ := Top03Specs.LocalSingular.postcompose f τ
        change ψ ((LocalSingular.chainsPostcompose f L).f (q : ℤ)
          (twistedBasis (LocalSingular.pullback f L) τ v)) = 0
        rw [twistedPostcompose_basis]
        have he := J.evaluate q σ a v
        change ψ (twistedBasis L σ v) = OrientationSignSystem.bilinear n
          (LocalSingular.vertex σ 0) (F σ (e.hom a σ)) (F σ v) at he
        have hz := hv σ ((P202.RelativeSingularChains.simplex_image P q σ).mp ⟨τ,rfl⟩)
        change e.hom a σ = 0 at hz
        rw [hz, map_zero, map_zero, LinearMap.zero_apply] at he
        exact he
      intro c
      exact congrArg (fun f ↦ f c) heq

private abbrev relativePairingInput (q : ℤ) :=
  (pairCochainIn (A := A) S).f q ≫ J.pairingIso.hom.f q

private theorem relativePairing_annihilate (q : ℤ) :
    (pairChainIn (A := A) S).f q ≫ ModuleCat.ofHom (relativePairingInput J S q).hom.flip = 0 := by
  apply ModuleCat.hom_ext
  ext c b
  exact (annihilates_subspace_iff J S q _).mpr ⟨b, rfl⟩ c

private def relativePairingTerm (q : ℤ) :
    (LocalSingular.relativeCochains (basePair S) (orientation A)).X q ⟶
      (dual (LocalSingular.relativeChains (basePair S) (orientation A))).X q :=
  ModuleCat.ofHom (degreeCokernelDesc (pairChainIn (A := A) S) q
    (ModuleCat.ofHom (relativePairingInput J S q).hom.flip) (relativePairing_annihilate J S q)).hom.flip

private theorem relativePairingTerm_fac (q : ℤ) :
    relativePairingTerm J S q ≫ (dualMap (pairChainOut (A := A) S)).f q =
      relativePairingInput J S q := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  apply LinearMap.ext
  intro c
  have h := degreeCokernelDesc_fac (pairChainIn (A := A) S) q
    (ModuleCat.ofHom (relativePairingInput J S q).hom.flip) (relativePairing_annihilate J S q)
  exact congrArg (fun f ↦ (show _ →ₗ[ℤ] ℤ from f c) b) h

private theorem dualProjection_injective {X Y : Chains.{u}} (f : X ⟶ Y) (q : ℤ)
    (h : Function.Surjective (f.f q)) : Function.Injective ((dualMap f).f q) := by
  intro a b he
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := h y
  exact congrArg (fun g : X.X q →ₗ[ℤ] ℤ ↦ g x) he

private theorem relativePairingTerm_bijective (q : ℤ) :
    Function.Bijective (relativePairingTerm J S q) := by
  let f := (pairCochainIn (A := A) S).f q
  let p := (pairChainOut (A := A) S).f q
  have hp := degreeCokernel_surjective (pairChainIn (A := A) S) q
  have he (b : (LocalSingular.relativeCochains (basePair S) (orientation A)).X q)
      (x : (OChains A).X q) :=
    congrArg (fun g : _ ⟶ (dual (OChains A)).X q ↦
      (show (OChains A).X q →ₗ[ℤ] ℤ from g b) x) (relativePairingTerm_fac J S q)
  constructor
  · intro b c h
    apply (ModuleCat.mono_iff_injective f).mp (degreeKernel_mono _ _)
    apply (HomologicalComplex.Hom.isoApp J.pairingIso q).toLinearEquiv.injective
    change J.pairingIso.hom.f q (f b) = J.pairingIso.hom.f q (f c)
    exact (congrArg (fun g ↦ g b) (relativePairingTerm_fac J S q)).symm.trans
      ((congrArg ((dualMap (pairChainOut (A := A) S)).f q).hom h).trans
        (congrArg (fun g ↦ g c) (relativePairingTerm_fac J S q)))
  · intro ψ
    obtain ⟨a, ha⟩ := (HomologicalComplex.Hom.isoApp J.pairingIso q).toLinearEquiv.surjective
      ((show (cokernel (pairChainIn (A := A) S)).X q →ₗ[ℤ] ℤ from ψ).comp p.hom)
    change J.pairingIso.hom.f q a = _ at ha
    have hann : ∀ c, (show (OChains A).X q →ₗ[ℤ] ℤ from J.pairingIso.hom.f q a)
        ((pairChainIn (A := A) S).f q c) = 0 := by
      intro c
      rw [ha]
      change (show _ →ₗ[ℤ] ℤ from ψ) (p ((pairChainIn (A := A) S).f q c)) = 0
      have hz := congrArg (fun g : LocalSingular.chains (Top03Specs.LocalSingular.subspaceSystem (basePair S) (orientation A)) ⟶
          LocalSingular.relativeChains (basePair S) (orientation A) ↦ g.f q)
        (cokernel.condition (pairChainIn (A := A) S))
      have hzc := congrArg (fun g ↦ ModuleCat.Hom.hom g c) hz
      change p ((pairChainIn (A := A) S).f q c) = 0 at hzc
      rw [hzc, map_zero]
    obtain ⟨b, hb⟩ := (annihilates_subspace_iff J S q a).mp hann
    refine ⟨b, LinearMap.ext (fun y ↦ ?_)⟩
    obtain ⟨x, rfl⟩ := hp y
    change (show _ →ₗ[ℤ] ℤ from relativePairingTerm J S q b) (p x) = _
    exact (he b x).trans (congrArg (fun a ↦ (show _ →ₗ[ℤ] ℤ from a) x)
      ((congrArg (J.pairingIso.hom.f q).hom hb).trans ha))

private def relativePairingIso :
    LocalSingular.relativeCochains (basePair S) (orientation A) ≅ dual
      (LocalSingular.relativeChains (basePair S) (orientation A)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ (LinearEquiv.ofBijective (relativePairingTerm J S q).hom
      (relativePairingTerm_bijective J S q)).toModuleIso) (by
    intro i j _
    change relativePairingTerm J S i ≫ _ = _ ≫ relativePairingTerm J S j
    let p := dualMap (pairChainOut (A := A) S)
    have : Mono (p.f j) := (ModuleCat.mono_iff_injective _).mpr
      (dualProjection_injective _ _ (degreeCokernel_surjective (pairChainIn (A := A) S) j))
    apply (cancel_mono (p.f j)).mp
    rw [Category.assoc, Category.assoc, ← p.comm, ← Category.assoc,
      relativePairingTerm_fac, relativePairingTerm_fac]
    change ((pairCochainIn (A := A) S).f i ≫ J.pairingIso.hom.f i) ≫ _ =
      _ ≫ (pairCochainIn (A := A) S).f j ≫ J.pairingIso.hom.f j
    rw [Category.assoc, J.pairingIso.hom.comm, ← Category.assoc, (pairCochainIn (A := A) S).comm,
      Category.assoc])

theorem relativeDuality : Expected.relativeDuality.{u} := by
  intro n M _ A D J S R
  let e := relativePairingIso J S
  refine ⟨⟨e, ?_, firstDualShortExact R.maps R.split e, secondDualShortExact R.maps R.split e⟩⟩
  apply HomologicalComplex.Hom.ext
  funext q
  exact (relativePairingTerm_fac J S q).symm

end RelativePairing

section RelativeCoordinates

attribute [local instance 1100] DirectSum.instModule

open Top03Specs
open P202Specs.SingularChains hiding Chains
open P202Specs.RelativeSingularChains (Pair InSubspace Outside)
open P202Specs.LocalOrientation (Manifold IntegralFiber IntegralCover)

private def outsideTerms {I : Type u} {V : Type} [AddCommGroup V] [Module ℤ V] (P : I → Prop) :
    (⨁ _ : I, V) →ₗ[ℤ] (⨁ _ : {i // ¬ P i}, V) :=
  DFinsupp.subtypeDomainLinearMap ℤ (fun _ ↦ V) (fun i ↦ ¬ P i)

private theorem outsideTerms_single {I : Type u} {V : Type} [AddCommGroup V] [Module ℤ V]
    (P : I → Prop) (i : I) (v : V) :
    outsideTerms P (DirectSum.lof ℤ I (fun _ ↦ V) i v) =
      if h : P i then 0 else DirectSum.lof ℤ _ (fun _ ↦ V) ⟨i, h⟩ v := by
  ext ⟨j, hj⟩
  change (DFinsupp.single (β := fun _ : I ↦ V) i v) j = _
  by_cases hi : P i
  · rw [dite_eq_left hi]
    exact DFinsupp.single_eq_of_ne (fun h ↦ hj (h ▸ hi))
  · rw [dite_eq_right hi]
    change (DFinsupp.single (β := fun _ : I ↦ V) i v) j = (DFinsupp.single (β := fun _ : {i // ¬ P i} ↦ V) ⟨i, hi⟩ v) ⟨j, hj⟩
    by_cases he : i = j
    · subst j
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
    · rw [DFinsupp.single_eq_of_ne (Ne.symm he), DFinsupp.single_eq_of_ne (fun h ↦ he (congrArg Subtype.val h.symm))]

private theorem outsideTerms_surjective {I : Type u} {V : Type} [AddCommGroup V] [Module ℤ V]
    (P : I → Prop) : Function.Surjective (outsideTerms (V := V) P) := by
  let s := DirectSum.toModule ℤ {i // ¬ P i} (⨁ _ : I, V)
    (fun i ↦ DirectSum.lof ℤ I (fun _ ↦ V) i.val)
  have hs : (outsideTerms P).comp s = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro v
    change outsideTerms P (s (DirectSum.lof ℤ _ (fun _ ↦ V) i v)) = _
    rw [DirectSum.toModule_lof, outsideTerms_single, dite_eq_right i.property]
    rfl
  intro x
  exact ⟨s x, congrArg (fun f ↦ f x) hs⟩

private theorem outsideTerms_ker {I W : Type u} {V : Type} [AddCommGroup V] [Module ℤ V]
    [AddCommGroup W] [Module ℤ W] (P : I → Prop) (f : W →ₗ[ℤ] (⨁ _ : I, V))
    (hz : (outsideTerms P).comp f = 0)
    (hi : ∀ (i : I), P i → ∀ v : V, DirectSum.lof ℤ I (fun _ ↦ V) i v ∈ f.range) :
    (outsideTerms P).ker = f.range := by
  apply le_antisymm
  · intro x hx
    have hx' : outsideTerms P x = 0 := hx
    have he : x.sum (fun i v ↦ DFinsupp.single i v) = x := DFinsupp.sum_single
    rw [← he]
    apply dfinsuppSum_mem
    intro i hi'
    apply hi i
    by_contra hn
    exact hi' (congrArg (fun z : ⨁ _ : {i // ¬ P i}, V ↦ z ⟨i, hn⟩) hx')
  · rintro x ⟨y, rfl⟩
    exact congrArg (fun g ↦ g y) hz

private theorem relative_coordinate_map_bijective {K L : Chains.{u}} (f : K ⟶ L) (q : ℤ)
    {W : ModuleCat.{u} ℤ} (g : L.X q ⟶ W) (hg : f.f q ≫ g = 0)
    (hker : g.hom.ker = (f.f q).hom.range) (honto : Function.Surjective g) :
    Function.Bijective (degreeCokernelDesc f q g hg) := by
  let T := ShortComplex.mk (f.f q) g hg
  have hT : T.Exact := ShortComplex.Exact.moduleCat_of_range_eq_ker _ _ hker.symm
  have hmono : Mono (cokernel.desc (f.f q) g hg) := T.exact_iff_mono_cokernel_desc.mp hT
  refine ⟨?_, ?_⟩
  · exact (ModuleCat.mono_iff_injective _).mp (show Mono
      ((degreeCokernelIso f q).hom ≫ cokernel.desc (f.f q) g hg) from inferInstance)
  · intro y
    obtain ⟨x, rfl⟩ := honto y
    exact ⟨(cokernel.π f).f q x, congrArg (fun g ↦ ModuleCat.Hom.hom g x)
      (degreeCokernelDesc_fac f q g hg)⟩

/-- A quotient by subspace simplices is obtained by restricting to the
complementary index set. -/
private def relativeCoordinatesOf {K L : Chains.{u}} (f : K ⟶ L) (q : ℤ)
    {I : Type u} {V : Type} [AddCommGroup V] [Module ℤ V] (P : I → Prop)
    (e : L.X q ≃ₗ[ℤ] (⨁ _ : I, V))
    (hz : (outsideTerms P).comp (e.toLinearMap.comp (f.f q).hom) = 0)
    (hi : ∀ (i : I), P i → ∀ v : V,
      DirectSum.lof ℤ I (fun _ ↦ V) i v ∈ (e.toLinearMap.comp (f.f q).hom).range) :
    (cokernel f).X q ≃ₗ[ℤ] (⨁ _ : {i // ¬ P i}, V) := by
  let g := ModuleCat.ofHom ((outsideTerms P).comp e.toLinearMap)
  have hg : f.f q ≫ g = 0 := ModuleCat.hom_ext hz
  have hk := outsideTerms_ker P (e.toLinearMap.comp (f.f q).hom) hz hi
  have he : g.hom.ker = (f.f q).hom.range := by
    ext x
    change outsideTerms P (e x) = 0 ↔ _
    calc
      _ ↔ e x ∈ (e.toLinearMap.comp (f.f q).hom).range := by
        rw [← hk]; rfl
      _ ↔ x ∈ (f.f q).hom.range := by
        constructor
        · rintro ⟨y, hy⟩
          exact ⟨y, e.injective hy⟩
        · rintro ⟨y, rfl⟩
          exact ⟨y, rfl⟩
  exact LinearEquiv.ofBijective (degreeCokernelDesc f q g hg).hom
    (relative_coordinate_map_bijective f q g hg he ((outsideTerms_surjective P).comp e.surjective))

private theorem relativeCoordinatesOf_apply {K L : Chains.{u}} (f : K ⟶ L) (q : ℤ)
    {I : Type u} {V : Type} [AddCommGroup V] [Module ℤ V] (P : I → Prop)
    (e : L.X q ≃ₗ[ℤ] (⨁ _ : I, V)) (hz) (hi) (x : L.X q) :
    relativeCoordinatesOf f q P e hz hi ((cokernel.π f).f q x) = outsideTerms P (e x) :=
  congrArg (fun g ↦ ModuleCat.Hom.hom g x)
    (degreeCokernelDesc_fac f q (ModuleCat.ofHom ((outsideTerms P).comp e.toLinearMap))
      (ModuleCat.hom_ext hz))

private abbrev ordinaryChainIn (P : Pair.{u}) :=
  P202Specs.RelativeSingularChains.inclusion (ordinaryFunctor ℤ ℤ) P

private abbrev ordinaryChainOut (P : Pair.{u}) :=
  P202Specs.RelativeSingularChains.projection (ordinaryFunctor ℤ ℤ) P

private theorem inside_ordinary_range (P : Pair.{u}) {q : ℕ} {σ : Simplex P.space q}
    (hσ : InSubspace P q σ) : ordinaryBasis σ ∈ ((ordinaryChainIn P).f (q : ℤ)).hom.range := by
  obtain ⟨τ, rfl⟩ := (P202.RelativeSingularChains.simplex_image P q σ).mpr hσ
  exact ⟨ordinaryBasis τ, ordinaryMap_basis P.inclusion τ⟩

private theorem inside_twisted_range (P : Pair.{u}) (L : LocalSystem.{u,u} P.space)
    {q : ℕ} {σ : Simplex P.space q} (hσ : InSubspace P q σ) (v : LocalSingular.Fiber L σ) :
    twistedBasis L σ v ∈ ((LocalSingular.chainInclusion P L).f (q : ℤ)).hom.range := by
  obtain ⟨τ, rfl⟩ := (P202.RelativeSingularChains.simplex_image P q σ).mpr hσ
  exact ⟨twistedBasis (LocalSingular.pullback P.inclusion L) τ v, twistedPostcompose_basis P.inclusion L τ v⟩

private theorem outsideOrdinary_kills {I : Type u} {V : Type} [AddCommGroup V] [Module ℤ V]
    (P : Pair.{u}) (q : ℕ) (H : I → Prop)
    (e : (ordinaryComplex ℤ ℤ P.space).X (q : ℤ) ≃ₗ[ℤ] (⨁ _ : I, V))
    (h : ∀ σ : Simplex P.space q, InSubspace P q σ → outsideTerms H (e (ordinaryBasis σ)) = 0) :
    (outsideTerms H).comp (e.toLinearMap.comp ((ordinaryChainIn P).f (q : ℤ)).hom) = 0 := by
  refine (ModuleCat.hom_ext_iff (f := ModuleCat.ofHom _)
    (g := (0 : _ ⟶ ModuleCat.of ℤ (⨁ _ : {i // ¬ H i}, V)))).mp ?_
  apply ordinaryTerm_ext
  intro τ
  change outsideTerms H (e ((ordinaryChainIn P).f (q : ℤ) (ordinaryBasis τ))) = 0
  erw [ordinaryMap_basis]
  exact h _ ((P202.RelativeSingularChains.simplex_image P q _).mp ⟨τ, rfl⟩)

private theorem outsideTwisted_kills {I : Type u} (P : Pair.{u}) (L : LocalSystem.{u,u} P.space)
    (q : ℕ) (H : I → Prop)
    (e : (LocalSingular.chains L).X (q : ℤ) ≃ₗ[ℤ] (⨁ _ : I, ℤ))
    (h : ∀ (σ : Simplex P.space q) (v : LocalSingular.Fiber L σ),
      InSubspace P q σ → outsideTerms H (e (twistedBasis L σ v)) = 0) :
    (outsideTerms H).comp (e.toLinearMap.comp ((LocalSingular.chainInclusion P L).f (q : ℤ)).hom) = 0 := by
  refine (ModuleCat.hom_ext_iff (f := ModuleCat.ofHom _)
    (g := (0 : _ ⟶ ModuleCat.of ℤ (⨁ _ : {i // ¬ H i}, ℤ)))).mp ?_
  apply twistedTerm_ext
  intro τ v
  change outsideTerms H (e ((LocalSingular.chainsPostcompose P.inclusion L).f (q : ℤ)
    (twistedBasis (LocalSingular.pullback P.inclusion L) τ v))) = 0
  erw [twistedPostcompose_basis]
  exact h _ _ ((P202.RelativeSingularChains.simplex_image P q _).mp ⟨τ, rfl⟩)

private theorem twistedCoordinates_at (n : ℕ) {M : Type u} [TopologicalSpace M]
    (A : Manifold n M) (h : SheetFiberId A) {q : ℕ} (σ : Simplex (TopCat.of M) q)
    (v : LocalSingular.Fiber (orientation A) σ) :
    ∃ a, twistedCoordinates A h q (twistedBasis (orientation A) σ v) = oneBlock σ a := by
  let e := (coordinatesOfGenerator (chosenGenerator A σ)).trans
    (OrientationSignSystem.fiberIso A _ (h _)).symm
  obtain ⟨a, rfl⟩ := e.surjective v
  have ha : e a = a • signVector A h σ (chosenGenerator A σ) := by
    have he : e 1 = signVector A h σ (chosenGenerator A σ) := by
      change (OrientationSignSystem.fiberIso A _ (h _)).symm
        (LinearMap.toSpanSingleton ℤ _ (chosenGenerator A σ).val 1) = _
      rw [LinearMap.toSpanSingleton_apply_one]
      rfl
    have hm := map_zsmul e.toLinearMap.toAddMonoidHom a (1 : ℤ)
    have h₁ : a • (1 : ℤ) = a := by simp
    rw [h₁] at hm
    exact hm.trans (congrArg (fun x ↦ a • x) he)
  refine ⟨a, ?_⟩
  rw [ha]
  let c := twistedBasis (orientation A) σ (signVector A h σ (chosenGenerator A σ))
  have hc : twistedBasis (orientation A) σ (a • signVector A h σ (chosenGenerator A σ)) =
      a • c := by
    exact map_zsmul (((LocalSingular.chainDegree (orientation A) q).inv.hom).comp
      (LocalSingular.generator (orientation A) σ)).toAddMonoidHom _ _
  rw [hc]
  calc
    _ = a • twistedCoordinates A h q c := map_zsmul (twistedCoordinates A h q).toLinearMap.toAddMonoidHom _ _
    _ = a • oneBlock σ 1 := congrArg _ (twistedCoordinates_basis A h σ)
    _ = _ := by
      have hh := map_zsmul (DirectSum.lof ℤ _ (fun _ ↦ ℤ) σ).toAddMonoidHom a (1 : ℤ)
      simpa using hh.symm

private def baseRelativeCoordinates (P : Pair.{u}) (q : ℕ) :
    (P202Specs.RelativeSingularChains.ordinary ℤ ℤ P).X (q : ℤ) ≃ₗ[ℤ] (⨁ _ : Outside P q, ℤ) :=
  relativeCoordinatesOf (ordinaryChainIn P) (q : ℤ) (InSubspace P q) (baseCoordinates P.space q)
    (outsideOrdinary_kills P q _ _ (fun σ hσ ↦ by rw [baseCoordinates_basis, outsideTerms_single, dite_eq_left hσ]))
    (fun σ hσ a ↦ by
      obtain ⟨c, hc⟩ := inside_ordinary_range P hσ
      refine ⟨a • c, ?_⟩
      let f := (baseCoordinates P.space q).toLinearMap.comp ((ordinaryChainIn P).f (q : ℤ)).hom
      change f (a • c) = oneBlock σ a
      have hfc : f c = oneBlock σ 1 :=
        (congrArg (baseCoordinates P.space q) hc).trans (baseCoordinates_basis σ)
      rw [show f (a • c) = a • f c from map_zsmul f.toAddMonoidHom _ _, hfc]
      simpa using (map_zsmul (DirectSum.lof ℤ _ (fun _ ↦ ℤ) σ).toAddMonoidHom a (1 : ℤ)).symm)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M) (S : Set M)

private def twistedRelativeCoordinates (h : SheetFiberId A) (q : ℕ) :
    (LocalSingular.relativeChains (basePair S) (orientation A)).X (q : ℤ) ≃ₗ[ℤ]
      (⨁ _ : Outside (basePair S) q, ℤ) :=
  relativeCoordinatesOf (pairChainIn (A := A) S) (q : ℤ) (InSubspace (basePair S) q)
    (twistedCoordinates A h q)
    (outsideTwisted_kills (basePair S) (orientation A) q _ _ (fun σ v hv ↦ by
      obtain ⟨a, ha⟩ := twistedCoordinates_at n A h σ v
      rw [ha, outsideTerms_single, dite_eq_left hv]))
    (fun σ hσ a ↦ by
      obtain ⟨c, hc⟩ := inside_twisted_range (basePair S) (orientation A) hσ
        (signVector A h σ (chosenGenerator A σ))
      refine ⟨a • c, ?_⟩
      let f := (twistedCoordinates A h q).toLinearMap.comp ((pairChainIn (A := A) S).f (q : ℤ)).hom
      change f (a • c) = oneBlock σ a
      have hfc : f c = oneBlock σ 1 :=
        (congrArg (twistedCoordinates A h q) hc).trans (twistedCoordinates_basis A h σ)
      rw [show f (a • c) = a • f c from map_zsmul f.toAddMonoidHom _ _, hfc]
      simpa using (map_zsmul (DirectSum.lof ℤ _ (fun _ ↦ ℤ) σ).toAddMonoidHom a (1 : ℤ)).symm)

private theorem chosenSheets_inside {q : ℕ} (σ : Simplex (TopCat.of M) q) (i : Fin 2) :
    InSubspace (coverPair A S) q (chosenSheets A q ⟨σ, i⟩) ↔ InSubspace (basePair S) q σ := by
  have h : Top03.SingularSimplexLifts.IsLift (OrientationSignSystem.projection A) σ
      (chosenSheets A q ⟨σ,i⟩) := by
    fin_cases i
    · exact (chosenLift_spec A σ (chosenGenerator A σ)).1
    · exact (chosenLift_spec A σ (OrientationSignSystem.negGenerator (chosenGenerator A σ))).1
  constructor
  · intro hz x
    exact h x ▸ hz x
  · intro hz x
    change OrientationSignSystem.projection A (simplexEquiv (coverSpace A) q _ x) ∈ S
    exact (h x).symm ▸ hz x

private def coverRelativeCoordinates (q : ℕ) :
    (P202Specs.RelativeSingularChains.ordinary ℤ ℤ (coverPair A S)).X (q : ℤ) ≃ₗ[ℤ]
      (⨁ _ : Outside (basePair S) q, ℤ × ℤ) :=
  relativeCoordinatesOf (ordinaryChainIn (coverPair A S)) (q : ℤ) (InSubspace (basePair S) q)
    (coverCoordinates A q)
    (outsideOrdinary_kills (coverPair A S) q _ _ (fun τ hτ ↦ by
      obtain ⟨⟨σ,i⟩, rfl⟩ := (chosenSheets A q).surjective τ
      have hσ := (chosenSheets_inside A S σ i).mp hτ
      rw [coverCoordinates_basis, outsideTerms_single, dite_eq_left hσ]))
    (fun σ hσ ↦ by
      rintro ⟨a,b⟩
      obtain ⟨c₁, hc₁⟩ := inside_ordinary_range (coverPair A S) ((chosenSheets_inside A S σ 0).mpr hσ)
      obtain ⟨c₂, hc₂⟩ := inside_ordinary_range (coverPair A S) ((chosenSheets_inside A S σ 1).mpr hσ)
      refine ⟨a • c₁ + b • c₂, ?_⟩
      let f := (coverCoordinates A q).toLinearMap.comp ((ordinaryChainIn (coverPair A S)).f (q : ℤ)).hom
      change f (a • c₁ + b • c₂) = twoBlock σ (a,b)
      have hc₁' : f c₁ = twoBlock σ (1,0) :=
        (congrArg (coverCoordinates A q) hc₁).trans (coverCoordinates_pos A σ)
      have hc₂' : f c₂ = twoBlock σ (0,1) :=
        (congrArg (coverCoordinates A q) hc₂).trans (coverCoordinates_neg A σ)
      rw [map_add, show f (a • c₁) = a • f c₁ from map_zsmul f.toAddMonoidHom _ _,
        show f (b • c₂) = b • f c₂ from map_zsmul f.toAddMonoidHom _ _, hc₁', hc₂']
      let l := DirectSum.lof ℤ _ (fun _ ↦ ℤ × ℤ) σ
      calc
        _ = l (a • (1,0)) + l (b • (0,1)) :=
          congrArg₂ (· + ·) (map_zsmul l.toAddMonoidHom a (1,0)).symm
            (map_zsmul l.toAddMonoidHom b (0,1)).symm
        _ = l (a • (1,0) + b • (0,1)) := (map_add l _ _).symm
        _ = _ := congrArg l (Prod.ext (by simp) (by simp)))

private theorem restrictingBlockMap {I : Type u} {V W : Type}
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W] (P : I → Prop)
    {X Y X' Y' : ModuleCat.{u} ℤ} (a : X ≃ₗ[ℤ] (⨁ _ : I, V))
    (b : Y ≃ₗ[ℤ] (⨁ _ : I, W)) (a' : X' ≃ₗ[ℤ] (⨁ _ : {i // ¬ P i}, V))
    (b' : Y' ≃ₗ[ℤ] (⨁ _ : {i // ¬ P i}, W)) (p : X ⟶ X') (r : Y ⟶ Y')
    (hp : ∀ x, a' (p x) = outsideTerms P (a x))
    (hr : ∀ y, b' (r y) = outsideTerms P (b y))
    (f : V →ₗ[ℤ] W) :
    ModuleCat.ofHom (b.symm.toLinearMap.comp ((DirectSum.lmap fun _ ↦ f).comp a.toLinearMap)) ≫ r =
      p ≫ ModuleCat.ofHom (b'.symm.toLinearMap.comp ((DirectSum.lmap fun _ ↦ f).comp a'.toLinearMap)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply b'.injective
  change b' (r (b.symm ((DirectSum.lmap fun _ ↦ f) (a x)))) =
    b' (b'.symm ((DirectSum.lmap fun _ ↦ f) (a' (p x))))
  rw [hr, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hp]
  apply DFinsupp.ext
  intro i
  rfl

private def quotientChainMap {K L K' L' : Chains.{u}} (f : K ⟶ L)
    (p : K ⟶ K') (r : L ⟶ L') (hp : ∀ q, Epi (p.f q))
    (g : ∀ q, K'.X q ⟶ L'.X q)
    (hg : ∀ q, f.f q ≫ r.f q = p.f q ≫ g q) : K' ⟶ L' where
  f := g
  comm' i j _ := by
    have := hp i
    apply (cancel_epi (p.f i)).mp
    calc
      _ = (p.f i ≫ g i) ≫ L'.d i j := (Category.assoc _ _ _).symm
      _ = (K.d i j ≫ f.f j) ≫ r.f j := by
        rw [← hg, Category.assoc, r.comm, ← Category.assoc, f.comm]
      _ = K.d i j ≫ p.f j ≫ g j := by rw [Category.assoc, hg]
      _ = _ := by rw [← Category.assoc, ← p.comm, Category.assoc]

private theorem quotientChainMap_fac {K L K' L' : Chains.{u}} (f : K ⟶ L)
    (p : K ⟶ K') (r : L ⟶ L') (hp : ∀ q, Epi (p.f q))
    (g : ∀ q, K'.X q ⟶ L'.X q)
    (hg : ∀ q, f.f q ≫ r.f q = p.f q ≫ g q) :
    f ≫ r = p ≫ quotientChainMap f p r hp g hg :=
  HomologicalComplex.Hom.ext (funext hg)

private abbrev relO := LocalSingular.relativeChains (basePair S) (orientation A)
private abbrev relE := P202Specs.RelativeSingularChains.ordinary ℤ ℤ (coverPair A S)
private abbrev relB := P202Specs.RelativeSingularChains.ordinary ℤ ℤ (basePair S)
private abbrev relOProj := pairChainOut (A := A) S
private abbrev relEProj := ordinaryChainOut (coverPair A S)
private abbrev relBProj := ordinaryChainOut (basePair S)

variable (h : SheetFiberId A)

private abbrev relativeFirstTerm (q : ℕ) :=
  blockFirstIn (twistedRelativeCoordinates A S h q) (coverRelativeCoordinates A S q)
    (baseRelativeCoordinates (basePair S) q)

private abbrev relativeSecondTerm (q : ℕ) :=
  blockSecondIn (twistedRelativeCoordinates A S h q) (coverRelativeCoordinates A S q)
    (baseRelativeCoordinates (basePair S) q)

private abbrev RelativeDegreeSquare {X Y X' Y' : ModuleCat.{u} ℤ}
    (p : X ⟶ X') (r : Y ⟶ Y') (f : X ⟶ Y) (g : X' ⟶ Y') := f ≫ r = p ≫ g

private theorem relative_block_squares (q : ℕ) :
    RelativeDegreeSquare ((relOProj A S).f (q : ℤ)) ((relEProj A S).f (q : ℤ))
      (absFirst A h q).f (relativeFirstTerm A S h q).f ∧
    RelativeDegreeSquare ((relEProj A S).f (q : ℤ)) ((relBProj S).f (q : ℤ))
      (absFirst A h q).g (relativeFirstTerm A S h q).g ∧
    RelativeDegreeSquare ((relBProj S).f (q : ℤ)) ((relEProj A S).f (q : ℤ))
      (absSecond A h q).f (relativeSecondTerm A S h q).f ∧
    RelativeDegreeSquare ((relEProj A S).f (q : ℤ)) ((relOProj A S).f (q : ℤ))
      (absSecond A h q).g (relativeSecondTerm A S h q).g := by
  let H := InSubspace (basePair S) q
  let o := twistedCoordinates A h q
  let e := coverCoordinates A q
  let b := baseCoordinates (TopCat.of M) q
  let o' := twistedRelativeCoordinates A S h q
  let e' := coverRelativeCoordinates A S q
  let b' := baseRelativeCoordinates (basePair S) q
  have ho : ∀ x, o' ((relOProj A S).f (q : ℤ) x) = outsideTerms H (o x) :=
    relativeCoordinatesOf_apply (pairChainIn (A := A) S) (q : ℤ) H o _ _
  have he : ∀ x, e' ((relEProj A S).f (q : ℤ) x) = outsideTerms H (e x) :=
    relativeCoordinatesOf_apply (ordinaryChainIn (coverPair A S)) (q : ℤ) H e _ _
  have hb : ∀ x, b' ((relBProj S).f (q : ℤ) x) = outsideTerms H (b x) :=
    relativeCoordinatesOf_apply (ordinaryChainIn (basePair S)) (q : ℤ) H b _ _
  exact ⟨restrictingBlockMap H o e o' e' _ _ ho he blockFirst.f.hom,
    restrictingBlockMap H e b e' b' _ _ he hb blockFirst.g.hom,
    restrictingBlockMap H b e b' e' _ _ hb he blockSecond.f.hom,
    restrictingBlockMap H e o e' o' _ _ he ho blockSecond.g.hom⟩

private theorem all_relative_degrees (q : ℤ) :
    ∃ (i : (relO A S).X q ⟶ (relE A S).X q) (p : (relE A S).X q ⟶ (relB S).X q)
      (t : (relB S).X q ⟶ (relE A S).X q) (s : (relE A S).X q ⟶ (relO A S).X q),
      RelativeDegreeSquare ((relOProj A S).f q) ((relEProj A S).f q) ((absoluteMaps A h).i.f q) i ∧
      RelativeDegreeSquare ((relEProj A S).f q) ((relBProj S).f q) ((absoluteMaps A h).p.f q) p ∧
      RelativeDegreeSquare ((relBProj S).f q) ((relEProj A S).f q) ((absoluteMaps A h).t.f q) t ∧
      RelativeDegreeSquare ((relEProj A S).f q) ((relOProj A S).f q) ((absoluteMaps A h).s.f q) s ∧
      ∃ (hip : i ≫ p = 0) (hts : t ≫ s = 0),
        Nonempty (ShortComplex.mk i p hip).Splitting ∧ Nonempty (ShortComplex.mk t s hts).Splitting := by
  cases q with
  | negSucc q =>
    have hO := ((Top03.LocalSingular.zero_terms (TopCat.of M) (orientation A)).2 _
      (Int.negSucc_lt_zero q)).1
    have hE := P202.SingularChains.ordinary_negative_chains ℤ ℤ (coverSpace A) _
      (Int.negSucc_lt_zero q)
    have hB := P202.SingularChains.ordinary_negative_chains ℤ ℤ (TopCat.of M) _
      (Int.negSucc_lt_zero q)
    have hO' := degreeCokernel_isZero (pairChainIn (A := A) S) _ hO
    have hE' := degreeCokernel_isZero (ordinaryChainIn (coverPair A S)) _ hE
    have hB' := degreeCokernel_isZero (ordinaryChainIn (basePair S)) _ hB
    exact ⟨0, 0, 0, 0, hO.eq_of_src _ _, hE.eq_of_src _ _, hB.eq_of_src _ _, hE.eq_of_src _ _,
      zero_comp, zero_comp, ⟨ShortComplex.Splitting.ofIsZero _ hO' hE' hB'⟩,
      ⟨ShortComplex.Splitting.ofIsZero _ hB' hE' hO'⟩⟩
  | ofNat q =>
    let F := relativeFirstTerm A S h q
    let T := relativeSecondTerm A S h q
    have hs := relative_block_squares A S h q
    have hp : (absoluteMaps A h).p.f (q : ℤ) = (absFirst A h q).g := absProjection_degree A h q
    refine ⟨F.f, F.g, T.f, T.g, hs.1, ?_, hs.2.2.1, hs.2.2.2, F.zero, T.zero, ?_, ?_⟩
    · exact hp ▸ hs.2.1
    · let is : (sumOfBlocks (fun _ : Outside (basePair S) q ↦ blockFirst)) ≅ F :=
        @coordinateShortIso ((relO A S).X (q : ℤ)) ((relE A S).X (q : ℤ)) ((relB S).X (q : ℤ))
          (sumOfBlocks (fun _ : Outside (basePair S) q ↦ blockFirst))
          (twistedRelativeCoordinates A S h q).toModuleIso (coverRelativeCoordinates A S q).toModuleIso
          (baseRelativeCoordinates (basePair S) q).toModuleIso
      exact ⟨(firstBlockSumSplitting _).ofIso is⟩
    · let is : (sumOfBlocks (fun _ : Outside (basePair S) q ↦ blockSecond)) ≅ T :=
        @coordinateShortIso ((relB S).X (q : ℤ)) ((relE A S).X (q : ℤ)) ((relO A S).X (q : ℤ))
          (sumOfBlocks (fun _ : Outside (basePair S) q ↦ blockSecond))
          (baseRelativeCoordinates (basePair S) q).toModuleIso (coverRelativeCoordinates A S q).toModuleIso
          (twistedRelativeCoordinates A S h q).toModuleIso
      exact ⟨(secondBlockSumSplitting _).ofIso is⟩

private theorem quotient_maps_exist :
    ∃ maps : SheetMaps (relO A S) (relE A S) (relB S),
      (absoluteMaps A h).Commutes maps (relOProj A S) (relEProj A S) (relBProj S) ∧ maps.Split := by
  choose i p t s hi hp ht hs hip hts hsplit using all_relative_degrees A S h
  let a := absoluteMaps A h
  let o₀ := relOProj A S
  let e₀ := relEProj A S
  let b₀ := relBProj S
  have ho (q : ℤ) : Epi (o₀.f q) := degreeCokernel_epi _ _
  have he (q : ℤ) : Epi (e₀.f q) := degreeCokernel_epi _ _
  have hb (q : ℤ) : Epi (b₀.f q) := degreeCokernel_epi _ _
  let i' := quotientChainMap a.i o₀ e₀ ho i hi
  let p' := quotientChainMap a.p e₀ b₀ he p hp
  let t' := quotientChainMap a.t b₀ e₀ hb t ht
  let s' := quotientChainMap a.s e₀ o₀ he s hs
  let Q : SheetMaps (relO A S) (relE A S) (relB S) :=
    ⟨i', p', t', s', HomologicalComplex.Hom.ext (funext hip), HomologicalComplex.Hom.ext (funext hts)⟩
  exact ⟨Q, ⟨quotientChainMap_fac a.i o₀ e₀ ho i hi, quotientChainMap_fac a.p e₀ b₀ he p hp,
    quotientChainMap_fac a.t b₀ e₀ hb t ht, quotientChainMap_fac a.s e₀ o₀ he s hs⟩, hsplit⟩

end RelativeCoordinates

section CanonicalMaps

open Top03Specs
open P202Specs.SingularChains hiding Chains
open P202Specs.LocalOrientation (Manifold IntegralFiber IntegralCover)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}

private theorem absoluteMaps_unique (D : AbsoluteData A) : D.maps = absoluteMaps A D.fiberId := by
  let D' := absoluteData A D.fiberId
  let eqs (q : ℕ) (σ : Simplex (TopCat.of M) q) :=
    D.simplexFormula q σ (chosenGenerator A σ) (posLift A σ) (negLift A σ)
      (chosenLift_spec A σ _) (chosenLift_spec A σ _)
  let eqs' (q : ℕ) (σ : Simplex (TopCat.of M) q) :=
    D'.simplexFormula q σ (chosenGenerator A σ) (posLift A σ) (negLift A σ)
      (chosenLift_spec A σ _) (chosenLift_spec A σ _)
  have hi : D.maps.i = D'.maps.i := by
    apply HomologicalComplex.Hom.ext
    funext q
    cases q with
    | negSucc q =>
      exact ((Top03.LocalSingular.zero_terms (TopCat.of M) (orientation A)).2 _
        (Int.negSucc_lt_zero q)).1.eq_of_src _ _
    | ofNat q =>
      apply twistedTerm_ext_generator (A := A) D.fiberId (chosenGenerator A)
      intro σ
      exact (eqs q σ).1.trans (eqs' q σ).1.symm
  have hp : D.maps.p = D'.maps.p := D.projection_eq.trans D'.projection_eq.symm
  have ht : D.maps.t = D'.maps.t := by
    apply HomologicalComplex.Hom.ext
    funext q
    cases q with
    | negSucc q =>
      exact (P202.SingularChains.ordinary_negative_chains ℤ ℤ (TopCat.of M) _
        (Int.negSucc_lt_zero q)).eq_of_src _ _
    | ofNat q =>
      apply ordinaryTerm_ext
      intro σ
      exact (eqs q σ).2.2.2.1.trans (eqs' q σ).2.2.2.1.symm
  have hs : D.maps.s = D'.maps.s := by
    apply HomologicalComplex.Hom.ext
    funext q
    cases q with
    | negSucc q =>
      exact (P202.SingularChains.ordinary_negative_chains ℤ ℤ (coverSpace A) _
        (Int.negSucc_lt_zero q)).eq_of_src _ _
    | ofNat q =>
      apply ordinaryTerm_ext
      intro τ
      obtain ⟨⟨σ,i⟩, rfl⟩ := (chosenSheets A q).surjective τ
      fin_cases i
      · exact (eqs q σ).2.2.2.2.1.trans (eqs' q σ).2.2.2.2.1.symm
      · exact (eqs q σ).2.2.2.2.2.trans (eqs' q σ).2.2.2.2.2.symm
  have ext {S T : SheetMaps (OChains A) (EChains A) (BChains A)}
      (a : S.i = T.i) (b : S.p = T.p) (c : S.t = T.t) (d : S.s = T.s) : S = T := by
    cases S
    cases T
    cases a
    cases b
    cases c
    cases d
    rfl
  exact ext hi hp ht hs

theorem relative : Expected.relative.{u} := by
  intro n M _ A D S
  obtain ⟨maps, hq, hs⟩ := quotient_maps_exist A S D.fiberId
  exact ⟨⟨maps, (absoluteMaps_unique D).symm ▸ hq, hs⟩⟩

end CanonicalMaps

section CoefficientNaturality

open Top03Specs
open P202Specs.SingularChains hiding Chains
open P202Specs.LocalOrientation (Manifold IntegralFiber IntegralCover)
open scoped unitInterval

variable {n n' : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {A : Manifold n M} {A' : Manifold n' N} (f : CoverMap A A')

private def imageGenerator (x : M) (g : IntegralFiber A x) : IntegralFiber A' (f.base x) :=
  (f.over ⟨x,g⟩) ▸ (f.cover ⟨x,g⟩).2

private theorem imageGenerator_spec (x : M) (g : IntegralFiber A x) :
    f.cover ⟨x,g⟩ = ⟨f.base x, imageGenerator f x g⟩ := by
  apply Sigma.ext (f.over ⟨x,g⟩)
  exact (eqRec_heq _ _).symm

private theorem imageGenerator_neg (x : M) (g : IntegralFiber A x) :
    imageGenerator f x (OrientationSignSystem.negGenerator g) =
      OrientationSignSystem.negGenerator (imageGenerator f x g) := by
  have h := (imageGenerator_spec f x (OrientationSignSystem.negGenerator g)).symm.trans
    ((f.swap ⟨x,g⟩).trans (congrArg (OrientationSignSystem.sheetSwap A') (imageGenerator_spec f x g)))
  exact (Sigma.mk.inj_iff.mp h).2.eq

private def vertexGenerator (x : M) : IntegralFiber A x :=
  (Classical.choice ((Top03.OrientationSignSystem.doubleCover A).2 x)).symm false

private theorem onGenerator_ext {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    [Module ℤ V] [Module ℤ W] (g : P202Specs.LocalOrientation.Generators ℤ V)
    {a b : V →ₗ[ℤ] W} (h : a g.val = b g.val) : a = b := by
  let e := coordinatesOfGenerator g
  apply (LinearMap.cancel_right e.surjective).mp
  apply LinearMap.ext_ring
  change a (LinearMap.toSpanSingleton ℤ _ g.val 1) = b (LinearMap.toSpanSingleton ℤ _ g.val 1)
  rw [LinearMap.toSpanSingleton_apply_one]
  exact h

private def imageOnFiber (x : M) :
    OrientationSignSystem.fiber n x →ₗ[ℤ] OrientationSignSystem.fiber n' (f.base x) :=
  (LinearMap.toSpanSingleton ℤ _ (imageGenerator f x (vertexGenerator (A := A) x)).val).comp
    (coordinatesOfGenerator (vertexGenerator (A := A) x)).symm.toLinearMap

private theorem imageOnFiber_generator (x : M) (g : IntegralFiber A x) :
    imageOnFiber f x g.val = (imageGenerator f x g).val := by
  let g₀ := vertexGenerator (A := A) x
  have h₀ : imageOnFiber f x g₀.val = (imageGenerator f x g₀).val := by
    let e := coordinatesOfGenerator g₀
    have he : e 1 = g₀.val := LinearMap.toSpanSingleton_apply_one ℤ _ g₀.val
    change LinearMap.toSpanSingleton ℤ _ _ (e.symm g₀.val) = _
    rw [← he, e.symm_apply_apply, LinearMap.toSpanSingleton_apply_one]
  rcases (Top03.OrientationSignSystem.swapsSheets A).2.2 ⟨x,g₀⟩ |>.2.2
      (⟨x,g⟩ : IntegralCover A) rfl with hh | hh
  · have he : g = g₀ := (Sigma.mk.inj_iff.mp hh).2.eq
    rwa [he]
  · have he : g = OrientationSignSystem.negGenerator g₀ := (Sigma.mk.inj_iff.mp hh).2.eq
    rw [he, imageGenerator_neg]
    change imageOnFiber f x (-g₀.val) = -((imageGenerator f x g₀).val)
    rw [map_neg, h₀]

private theorem imageOnFiber_path {x y : M} (p : Path x y) :
    (imageOnFiber f y).comp (OrientationSignSystem.classMap A (Path.Homotopic.Quotient.mk p)) =
      (OrientationSignSystem.classMap A'
        (Path.Homotopic.Quotient.mk (p.map f.base.hom.continuous))).comp (imageOnFiber f x) := by
  let g := vertexGenerator (A := A) x
  apply onGenerator_ext g
  obtain ⟨L, hL, _⟩ := Top03.OrientationSignSystem.liftsUniquely A p g
  obtain ⟨g₁, h₁, he₁⟩ := (Top03.OrientationSignSystem.transportUnique A
    (Path.Homotopic.Quotient.mk p)).1 p rfl g L hL
  let p' := p.map f.base.hom.continuous
  let L' := f.cover.hom.comp L
  have hL' : Top03Specs.OrientationSignSystem.Lifts A' p' (imageGenerator f x g) L' := by
    refine ⟨fun t ↦ (f.over (L t)).trans (congrArg f.base (hL.1 t)), ?_⟩
    change f.cover (L 0) = _
    rw [hL.2]
    exact imageGenerator_spec f x g
  obtain ⟨g₂, h₂, he₂⟩ := (Top03.OrientationSignSystem.transportUnique A'
    (Path.Homotopic.Quotient.mk p')).1 p' rfl (imageGenerator f x g) L' hL'
  have hh : g₂ = imageGenerator f y g₁ := by
    have h' : (⟨f.base y,g₂⟩ : IntegralCover A') = ⟨f.base y,imageGenerator f y g₁⟩ := by
      change f.cover (L 1) = _ at h₂
      rw [h₁] at h₂
      exact h₂.symm.trans (imageGenerator_spec f y g₁)
    exact (Sigma.mk.inj_iff.mp h').2.eq
  change imageOnFiber f y (OrientationSignSystem.classMap A (Path.Homotopic.Quotient.mk p) g.val) =
    OrientationSignSystem.classMap A' (Path.Homotopic.Quotient.mk p') (imageOnFiber f x g.val)
  rw [he₁, imageOnFiber_generator, imageOnFiber_generator, he₂, hh]

private abbrev fiberIdentification (D : AbsoluteData A) (x : M) :=
  OrientationSignSystem.fiberIso A x (D.fiberId x)

private def coveringCoefficient (D : AbsoluteData A) (D' : AbsoluteData A') :
    orientation A ⟶ LocalSingular.pullback f.base (orientation A') where
  app x := ModuleCat.ofHom (((fiberIdentification D' (f.base x.as)).symm.toLinearMap.comp
    (imageOnFiber f x.as)).comp (fiberIdentification D x.as).toLinearMap)
  naturality x y k := by
    let γ := FundamentalGroupoid.toPath k
    let γ' := FundamentalGroupoid.toPath ((FundamentalGroupoid.map f.base.hom).map k)
    have hn : (imageOnFiber f y.as).comp (OrientationSignSystem.classMap A γ) =
        (OrientationSignSystem.classMap A' γ').comp (imageOnFiber f x.as) := by
      obtain ⟨p, hp⟩ := Quotient.exists_rep γ
      have h' : γ' = Path.Homotopic.Quotient.mk (p.map f.base.hom.continuous) := by
        change γ.map f.base.hom = _
        rw [← hp]
        rfl
      rw [← hp, h']
      exact imageOnFiber_path f p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply (fiberIdentification D' (f.base y.as)).injective
    change fiberIdentification D' (f.base y.as)
      ((fiberIdentification D' (f.base y.as)).symm
        (imageOnFiber f y.as (fiberIdentification D y.as (Top03Specs.LocalSystem.transport (orientation A) γ v)))) =
      fiberIdentification D' (f.base y.as)
        (Top03Specs.LocalSystem.transport (orientation A') γ'
          ((fiberIdentification D' (f.base x.as)).symm (imageOnFiber f x.as (fiberIdentification D x.as v))))
    rw [LinearEquiv.apply_symm_apply]
    have hT := Top03.OrientationSignSystem.system_transport A γ v
    have hT' := Top03.OrientationSignSystem.system_transport A' γ'
      ((fiberIdentification D' (f.base x.as)).symm (imageOnFiber f x.as (fiberIdentification D x.as v)))
    change fiberIdentification D y.as _ = _ at hT
    change fiberIdentification D' (f.base y.as) _ = _ at hT'
    rw [hT, hT']
    change imageOnFiber f y.as (OrientationSignSystem.classMap A γ
        (fiberIdentification D x.as v)) =
      OrientationSignSystem.classMap A' γ' (fiberIdentification D' (f.base x.as)
        ((fiberIdentification D' (f.base x.as)).symm (imageOnFiber f x.as (fiberIdentification D x.as v))))
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg (fun j ↦ j (fiberIdentification D x.as v)) hn

private theorem coveringCoefficient_induces (D : AbsoluteData A) (D' : AbsoluteData A') :
    f.Induces D D' (coveringCoefficient f D D') := by
  intro x g g' hg
  have hgg : imageGenerator f x g = g' :=
    (Sigma.mk.inj_iff.mp ((imageGenerator_spec f x g).symm.trans hg)).2.eq
  change fiberIdentification D' (f.base x) ((fiberIdentification D' (f.base x)).symm
    (imageOnFiber f x (fiberIdentification D x ((fiberIdentification D x).symm g.val)))) = g'.val
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, imageOnFiber_generator, hgg]

end CoefficientNaturality

section SheetNaturality

open Top03Specs
open P202Specs.SingularChains hiding Chains
open P202Specs.RelativeSingularChains (InSubspace)
open P202Specs.LocalOrientation (Manifold IntegralFiber IntegralCover)

variable {n n' : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {A : Manifold n M} {A' : Manifold n' N}
  (D : AbsoluteData A) (D' : AbsoluteData A') (f : CoverMap A A')
  {η : orientation A ⟶ LocalSingular.pullback f.base (orientation A')}

private theorem signedLift_map {q : ℕ} {σ : Simplex (TopCat.of M) q} {τ : Simplex (coverSpace A) q}
    {g : IntegralFiber A (LocalSingular.vertex σ 0)} (hτ : IsSignedLift A σ g τ) :
    IsSignedLift A' (Top03Specs.LocalSingular.postcompose f.base σ)
      (imageGenerator f (LocalSingular.vertex σ 0) g)
      (Top03Specs.LocalSingular.postcompose f.cover τ) := by
  constructor
  · intro x
    change OrientationSignSystem.projection A' (simplexEquiv (coverSpace A') q
      (Top03Specs.LocalSingular.postcompose f.cover τ) x) =
      simplexEquiv (TopCat.of N) q (Top03Specs.LocalSingular.postcompose f.base σ) x
    rw [P202.SingularChains.simplexEquiv_postcomp, P202.SingularChains.simplexEquiv_postcomp]
    exact (f.over _).trans (congrArg f.base (hτ.1 x))
  · change Top03.SingularSimplexLifts.vertex (Top03Specs.LocalSingular.postcompose f.cover τ) 0 =
      ⟨f.base (LocalSingular.vertex σ 0), imageGenerator f (LocalSingular.vertex σ 0) g⟩
    calc
      _ = Top03.SingularSimplexLifts.vertex (Top03.SingularSimplexLifts.postcompose f.cover.hom τ) 0 :=
        congrArg (fun τ' ↦ Top03.SingularSimplexLifts.vertex τ' 0)
          (Top03.SingularSimplexLifts.postcompose_eq_sSetMap f.cover τ).symm
      _ = f.cover (Top03.SingularSimplexLifts.vertex τ 0) :=
        Top03.SingularSimplexLifts.vertex_postcompose f.cover.hom τ 0
      _ = _ := (congrArg f.cover hτ.2).trans (imageGenerator_spec f _ _)

private theorem twistedMap_basis {q : ℕ} (σ : Simplex (TopCat.of M) q)
    (v : LocalSingular.Fiber (orientation A) σ) :
    (f.twistedMap η).f (q : ℤ) (twistedBasis (orientation A) σ v) =
      twistedBasis (orientation A') (Top03Specs.LocalSingular.postcompose f.base σ)
        (LocalSystem.homApp η _ v) := by
  change (LocalSingular.chainsPostcompose f.base (orientation A')).f (q : ℤ)
    ((LocalSingular.chainsCoeff η).f (q : ℤ) (twistedBasis (orientation A) σ v)) = _
  exact (congrArg ((LocalSingular.chainsPostcompose f.base (orientation A')).f (q : ℤ)).hom
    (twistedCoeff_basis η σ v)).trans (twistedPostcompose_basis f.base (orientation A') σ _)

private theorem twistedMap_signed (he : f.Induces D D' η) {q : ℕ}
    (σ : Simplex (TopCat.of M) q) (g : IntegralFiber A (LocalSingular.vertex σ 0)) :
    (f.twistedMap η).f (q : ℤ) (twistedBasis (orientation A) σ (signVector A D.fiberId σ g)) =
      twistedBasis (orientation A') (Top03Specs.LocalSingular.postcompose f.base σ)
        (signVector A' D'.fiberId (Top03Specs.LocalSingular.postcompose f.base σ)
          (imageGenerator f _ g)) := by
  rw [twistedMap_basis]
  apply congrArg (twistedBasis (orientation A') (Top03Specs.LocalSingular.postcompose f.base σ))
  apply (fiberIdentification D' (f.base (LocalSingular.vertex σ 0))).injective
  exact (he _ g _ (imageGenerator_spec f _ g)).trans
    ((fiberIdentification D' (f.base (LocalSingular.vertex σ 0))).apply_symm_apply _).symm

private theorem signedQuotient_on_lift {q : ℕ} {σ : Simplex (TopCat.of M) q}
    {τ : Simplex (coverSpace A) q} {g : IntegralFiber A (LocalSingular.vertex σ 0)}
    (hτ : IsSignedLift A σ g τ) :
    D.maps.s.f (q : ℤ) (ordinaryBasis τ) =
      twistedBasis (orientation A) σ (signVector A D.fiberId σ g) :=
  (D.simplexFormula q σ g τ (chosenLift A σ (OrientationSignSystem.negGenerator g)) hτ
    (chosenLift_spec A σ _)).2.2.2.2.1

private theorem absolute_squares (he : f.Induces D D' η) : D.maps.Commutes D'.maps
    (f.twistedMap η) ((ordinaryFunctor ℤ ℤ).map f.cover) ((ordinaryFunctor ℤ ℤ).map f.base) := by
  let F := ordinaryFunctor ℤ ℤ
  have fv (q : ℕ) (σ : Simplex (TopCat.of M) q) := by
    let g := chosenGenerator A σ
    let σ' := Top03Specs.LocalSingular.postcompose f.base σ
    let τ' := Top03Specs.LocalSingular.postcompose f.cover (posLift A σ)
    let υ' := Top03Specs.LocalSingular.postcompose f.cover (negLift A σ)
    have hp := signedLift_map f (chosenLift_spec A σ g)
    have hm := signedLift_map f (chosenLift_spec A σ (OrientationSignSystem.negGenerator g))
    rw [imageGenerator_neg] at hm
    exact D'.simplexFormula q σ' (imageGenerator f _ g) τ' υ' hp hm
  have fa (q : ℕ) (σ : Simplex (TopCat.of M) q) :=
    D.simplexFormula q σ (chosenGenerator A σ) (posLift A σ) (negLift A σ)
      (chosenLift_spec A σ _) (chosenLift_spec A σ _)
  refine ⟨?_, projection_natural D D' f, ?_, ?_⟩
  · apply HomologicalComplex.Hom.ext
    funext q
    cases q with
    | negSucc q =>
      exact ((Top03.LocalSingular.zero_terms (TopCat.of M) (orientation A)).2 _
        (Int.negSucc_lt_zero q)).1.eq_of_src _ _
    | ofNat q =>
      apply twistedTerm_ext_generator (A := A) D.fiberId (chosenGenerator A)
      intro σ
      let c := twistedBasis (orientation A) σ (signVector A D.fiberId σ (chosenGenerator A σ))
      change ((F.map f.cover).f (q : ℤ)).hom (D.maps.i.f (q : ℤ) c) =
        D'.maps.i.f (q : ℤ) ((f.twistedMap η).f (q : ℤ) c)
      erw [(fa q σ).1, map_sub, ordinaryMap_basis, ordinaryMap_basis,
        twistedMap_signed D D' f he, (fv q σ).1]
  · apply HomologicalComplex.Hom.ext
    funext q
    cases q with
    | negSucc q =>
      exact (P202.SingularChains.ordinary_negative_chains ℤ ℤ (TopCat.of M) _
        (Int.negSucc_lt_zero q)).eq_of_src _ _
    | ofNat q =>
      apply ordinaryTerm_ext
      intro σ
      change ((F.map f.cover).f (q : ℤ)).hom (D.maps.t.f (q : ℤ) (ordinaryBasis σ)) =
        D'.maps.t.f (q : ℤ) ((F.map f.base).f (q : ℤ) (ordinaryBasis σ))
      erw [(fa q σ).2.2.2.1, map_add, ordinaryMap_basis, ordinaryMap_basis,
        ordinaryMap_basis, (fv q σ).2.2.2.1]
  · apply HomologicalComplex.Hom.ext
    funext q
    cases q with
    | negSucc q =>
      exact (P202.SingularChains.ordinary_negative_chains ℤ ℤ (coverSpace A) _
        (Int.negSucc_lt_zero q)).eq_of_src _ _
    | ofNat q =>
      apply ordinaryTerm_ext
      intro τ
      obtain ⟨⟨σ,i⟩, rfl⟩ := (chosenSheets A q).surjective τ
      suffices ∀ (g : IntegralFiber A (LocalSingular.vertex σ 0)) (τ : Simplex (coverSpace A) q),
          IsSignedLift A σ g τ →
          (f.twistedMap η).f (q : ℤ) (D.maps.s.f (q : ℤ) (ordinaryBasis τ)) =
            D'.maps.s.f (q : ℤ) ((F.map f.cover).f (q : ℤ) (ordinaryBasis τ)) by
        fin_cases i
        · exact this _ _ (chosenLift_spec A σ (chosenGenerator A σ))
        · exact this _ _ (chosenLift_spec A σ (OrientationSignSystem.negGenerator (chosenGenerator A σ)))
      intro g τ hτ
      erw [signedQuotient_on_lift D hτ, twistedMap_signed D D' f he, ordinaryMap_basis,
        signedQuotient_on_lift D' (signedLift_map f hτ)]
      rfl

private theorem twistedMap_subspace_zero {S : Set M} {S' : Set N} (h : Set.MapsTo f.base S S') :
    pairChainIn (A := A) S ≫ f.twistedMap η ≫ pairChainOut (A := A') S' = 0 := by
  apply HomologicalComplex.Hom.ext
  funext q
  cases q with
  | negSucc q =>
    exact ((Top03.LocalSingular.zero_terms (basePair S).sub
      (Top03Specs.LocalSingular.subspaceSystem (basePair S) (orientation A))).2 _
        (Int.negSucc_lt_zero q)).1.eq_of_src _ _
  | ofNat q =>
    apply twistedTerm_ext
    intro τ v
    let P := basePair S
    let σ := Top03Specs.LocalSingular.postcompose P.inclusion τ
    let σ' := Top03Specs.LocalSingular.postcompose f.base σ
    change (pairChainOut (A := A') S').f (q : ℤ)
      ((f.twistedMap η).f (q : ℤ) ((LocalSingular.chainsPostcompose P.inclusion (orientation A)).f (q : ℤ)
        (twistedBasis (LocalSingular.pullback P.inclusion (orientation A)) τ v))) = 0
    erw [twistedPostcompose_basis, twistedMap_basis]
    have hσ : InSubspace (basePair S') q σ' := by
      intro x
      change simplexEquiv (TopCat.of N) q σ' x ∈ S'
      rw [P202.SingularChains.simplexEquiv_postcomp, P202.SingularChains.simplexEquiv_postcomp]
      exact h (simplexEquiv P.sub q τ x).property
    obtain ⟨c, hc⟩ := inside_twisted_range (basePair S') (orientation A') hσ (LocalSystem.homApp η _ v)
    rw [← hc]
    exact congrArg (fun k : LocalSingular.chains
      (Top03Specs.LocalSingular.subspaceSystem (basePair S') (orientation A')) ⟶ relO A' S' ↦
      k.f (q : ℤ) c) (cokernel.condition (pairChainIn (A := A') S'))

private def relativeTwistedMap {S : Set M} {S' : Set N} (h : Set.MapsTo f.base S S') :
    relO A S ⟶ relO A' S' :=
  cokernel.desc (pairChainIn (A := A) S) (f.twistedMap η ≫ pairChainOut (A := A') S')
    (twistedMap_subspace_zero f h)

private theorem relativeTwistedMap_fac {S : Set M} {S' : Set N} (h : Set.MapsTo f.base S S') :
    f.twistedMap η ≫ pairChainOut (A := A') S' =
      pairChainOut (A := A) S ≫ relativeTwistedMap f (η := η) h :=
  (cokernel.π_desc _ _ _).symm

private theorem squareAfterQuotient {X Y X' Y' P Q P' Q' : Chains.{u}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {u : X ⟶ X'} {v : Y ⟶ Y'}
    {p₁ : X ⟶ P} {p₂ : Y ⟶ Q} {p₁' : X' ⟶ P'} {p₂' : Y' ⟶ Q'}
    {F : P ⟶ Q} {G : P' ⟶ Q'} {U : P ⟶ P'} {V : Q ⟶ Q'}
    [Epi p₁] (h : f ≫ v = u ≫ g)
    (hf : f ≫ p₂ = p₁ ≫ F) (hg : g ≫ p₂' = p₁' ≫ G)
    (hu : u ≫ p₁' = p₁ ≫ U) (hv : v ≫ p₂' = p₂ ≫ V) : F ≫ V = U ≫ G := by
  apply (cancel_epi p₁).mp
  calc
    p₁ ≫ F ≫ V = (f ≫ p₂) ≫ V := by rw [hf, Category.assoc]
    _ = (f ≫ v) ≫ p₂' := by rw [Category.assoc, ← hv, Category.assoc]
    _ = (u ≫ g) ≫ p₂' := by rw [h]
    _ = p₁ ≫ U ≫ G := by rw [Category.assoc, hg, ← Category.assoc, hu, Category.assoc]

theorem naturality : Expected.naturality.{u} := by
  intro n n' M N _ _ A A' D D' f
  let η := coveringCoefficient f D D'
  have hη := coveringCoefficient_induces f D D'
  have ha := absolute_squares D D' f hη
  refine ⟨η, hη, ha, ?_⟩
  intro S S' h R R'
  let F := ordinaryFunctor ℤ ℤ
  let r := relativeTwistedMap f (η := η) h
  have ho := relativeTwistedMap_fac f (η := η) h
  have he := (P202Specs.RelativeSingularChains.projection_map F (f.coverMap h)).symm
  have hb := (P202Specs.RelativeSingularChains.projection_map F (f.baseMap h)).symm
  have hq := R.quotient
  have hq' := R'.quotient
  exact ⟨r, ho.symm, squareAfterQuotient ha.1 hq.1 hq'.1 ho he,
    squareAfterQuotient ha.2.1 hq.2.1 hq'.2.1 he hb,
    squareAfterQuotient ha.2.2.1 hq.2.2.1 hq'.2.2.1 hb he,
    squareAfterQuotient ha.2.2.2 hq.2.2.2 hq'.2.2.2 he ho⟩

end SheetNaturality

end Top03.OrientationSheetExactSequences
