import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOSplitting
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOSplitting_OperationDegrees
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOSplitting_ThomModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CofiberTest
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Squares
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MO
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOSplitting_ConnectedAction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PT
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WedgeMap
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FreeModule
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOSplitting_OperationDegrees
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOSplitting_ThomModel
noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.MO.Specs JointGeometry.EM.Specs JointGeometry.StableWedges.Specs
open JointGeometry.WedgeMap.Specs
open JointGeometry.StableExact.Specs (Cohomology restriction)
open JointGeometry.EMSpaces.Specs (F₂)

namespace JointGeometry.MOSplitting

open private shiftNat_omega from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM

private theorem product_isOmega (D : Family.{0}) {J : Type} (e : J → ℕ) :
    IsOmegaSpectrum (productSpectrum (summands D e)).obj :=
  StableWedges.productIsOmega (summands D e) (fun i => shiftNat_omega D (e i))

private theorem product_connective (D : Family.{0}) {J : Type} (e : J → ℕ)
    (j : ℤ) (hj : j < 0) :
    Subsingleton (stablePi (productSpectrum (summands D e)).obj j) := by
  obtain ⟨_, b, _⟩ := WedgeMap.productHomotopy D e j
  letI : IsEmpty {i // (e i : ℤ) = j} :=
    ⟨fun i => (not_lt_of_ge (Int.natCast_nonneg (e i.val))) (i.property.symm ▸ hj)⟩
  exact b.injective.subsingleton

private theorem product_two_nsmul (D : Family.{0}) {J : Type} (e : J → ℕ)
    (j : ℤ) (x : stablePi (productSpectrum (summands D e)).obj j) :
    (2 : ℕ) • x = 0 := by
  obtain ⟨_, b, _⟩ := WedgeMap.productHomotopy D e j
  apply b.injective
  rw [map_nsmul, map_zero]
  funext i
  change (2 : ℕ) • (b x i) = 0
  rw [← Nat.cast_smul_eq_nsmul F₂, ZMod.natCast_self, zero_smul]

/-- Once the representing classes are proved to be a homogeneous free basis,
the assembled map is a stable equivalence and yields the bordism groups. -/
theorem realizeFreeBasis
    (pt : PT.Specs.pontryaginThomType)
    (double : PT.Specs.stablePiAddSelfType)
    [Preadditive stableCategory.{0}] (D : Family.{0}) (S : ShiftModel.{0})
    (maps : StructureMaps) (hm : UsesLineStabilization maps)
    (hc : convenientStages (thomSpectrum maps))
    {J : Type} (e : J → ℕ) (he : FinitePerDegree e)
    (negative : ∀ p : ℤ, p < 0 → Subsingleton (ShiftedClass S D (spectrum D) p))
    (x : ∀ i, Cohomology (MOClasses.Specs.stableThomSpectrum maps hc) (spectrum D) (e i : ℤ))
    (hx : IsFreeBasis S D (MOClasses.Specs.stableThomSpectrum maps hc) e x) :
    let E := MOClasses.Specs.stableThomSpectrum maps hc
    let P := productSpectrum (summands D e)
    ∃ f : stableMap E P, IsAssembly D E e x f ∧ IsIso f ∧
      (∀ d : ℕ, Module.finrank F₂ (Bordism.N d) = Nat.card {i // e i = d}) := by
  classical
  dsimp only
  let E := MOClasses.Specs.stableThomSpectrum maps hc
  let P := productSpectrum (summands D e)
  let L := stableLocalization.{0}
  obtain ⟨f, hf, _⟩ := WedgeMap.assembly D E e x
  obtain ⟨C, r, hC, _, hr⟩ := CWReplacement.cwReplacement E
  obtain ⟨g, hg⟩ := (StableModels.cwOmegaMaps C P hC (product_isOmega D e)).1 (L.map r ≫ f)
  change L.map g = L.map r ≫ f at hg
  haveI : IsIso (L.map r) := convenientStableEquivalence.Q_inverts r hr
  letI (j : ℤ) : IsIso (stablePiMap r.hom j) := hr j
  have hb (j : ℤ) := (asIso (stablePiMap r.hom j)).addCommGroupIsoToAddEquiv
  have hgStable : convenientStableEquivalence g := by
    apply CofiberTest.cofiberTest D g
    · intro j hj
      have := MO.connective.2 maps hm j hj
      exact (hb j).injective.subsingleton
    · exact product_connective D e
    · intro j y
      apply (hb j).injective
      rw [map_nsmul, map_zero]
      by_cases hj : j < 0
      · exact (MO.connective.2 maps hm j hj).elim _ _
      · have hd : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (le_of_not_gt hj)
        have killed (k : ℤ) (hk : (j.toNat : ℤ) = k)
            (v : stablePi (thomSpectrum maps) k) : (2 : ℕ) • v = 0 := by
          subst k
          exact (two_nsmul _).trans (double j.toNat maps hm v)
        exact killed j hd (hb j y)
    · exact product_two_nsmul D e
    · intro q
      obtain ⟨b, hbf⟩ := WedgeMap.cohomologyIso S D E e he negative x hx f hf q
      let pre := (asIso (L.map r)).symm.homFromEquiv (Z := L.obj (convenientShift q (spectrum D)))
      convert pre.bijective.comp b.bijective using 1
      funext a
      change L.map g ≫ a = L.map r ≫ b a
      calc
        L.map g ≫ a = (L.map r ≫ f) ≫ a :=
          congrArg (fun h : stableMap C P => h ≫ a) hg
        _ = L.map r ≫ (f ≫ a) := Category.assoc (L.map r) f a
        _ = L.map r ≫ b a := congrArg
          (fun h : Cohomology E (spectrum D) q => L.map r ≫ h) (hbf a).symm
  haveI : IsIso (L.map g) := convenientStableEquivalence.Q_inverts g hgStable
  haveI : IsIso (L.map r ≫ f) := hg ▸ inferInstanceAs (IsIso (L.map g))
  refine ⟨f, hf, IsIso.of_isIso_comp_left (L.map r) f, ?_⟩
  intro d
  obtain ⟨inv, _, _⟩ := pt d maps hm
  obtain ⟨_, c, _⟩ := WedgeMap.productHomotopy D e (d : ℤ)
  haveI : IsIso (stablePiMap g.hom (d : ℤ)) := hgStable (d : ℤ)
  let b := (inv.symm.trans (hb (d : ℤ)).symm).trans
    ((asIso (stablePiMap g.hom (d : ℤ))).addCommGroupIsoToAddEquiv.trans c)
  let i : {i // e i = d} ≃ {i // (e i : ℤ) = (d : ℤ)} :=
    Equiv.subtypeEquivRight (fun _ => Int.ofNat_inj.symm)
  let a : Bordism.N d ≃+ ({i // e i = d} → F₂) :=
    b.trans
      { toEquiv := Equiv.piCongrLeft' (fun _ => F₂) i.symm
        map_add' := fun _ _ => rfl }
  let lin : Bordism.N d ≃ₗ[F₂] ({i // e i = d} → F₂) :=
    { a with map_smul' := ZMod.map_smul a.toAddMonoidHom }
  letI : Finite {i // e i = d} := (he d).to_subtype
  letI := Fintype.ofFinite {i // e i = d}
  rw [lin.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]


private def generatorFiberEquiv (r : ℕ → ℕ) (d : ℕ) :
    {i : Specs.Generator r // i.1 = d} ≃ Fin (r d) where
  toFun i := i.property ▸ i.val.2
  invFun j := ⟨⟨d, j⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨e, j⟩, h⟩
    cases h
    rfl
  right_inv := fun _ => rfl

private theorem generatorFinitePerDegree (r : ℕ → ℕ) :
    FinitePerDegree (fun i : Specs.Generator r => i.1) := by
  intro d
  change {i : Specs.Generator r | i.1 = d}.Finite
  exact Set.finite_coe_iff.mp (Finite.of_injective (generatorFiberEquiv r d)
    (generatorFiberEquiv r d).injective)

/-- A degreewise finite generating family with the stable free-basis formula
gives the geometric wedge comparison and the bordism dimension count. -/
theorem realizeGradedFreeBasis
    (pt : PT.Specs.pontryaginThomType)
    (double : PT.Specs.stablePiAddSelfType)
    (W : MOCoalgebra.Specs.StableModel) (S : ShiftModel.{0})
    (r : ℕ → ℕ)
    (negative : ∀ p : ℤ, p < 0 → Subsingleton (ShiftedClass S W.D (spectrum W.D) p))
    (x : ∀ i : Specs.Generator r, Cohomology W.E (spectrum W.D) (i.1 : ℤ))
    (hx : letI := W.preadditive; IsFreeBasis S W.D W.E (fun i : Specs.Generator r => i.1) x) :
    letI := W.preadditive
    Specs.RealizesSplitting W S r x ∧
      (∀ d : ℕ, Module.finrank F₂ (Bordism.N d) = r d) := by
  letI := W.preadditive
  let e (i : Specs.Generator r) := i.1
  have he : FinitePerDegree e := generatorFinitePerDegree r
  obtain ⟨f, hf, hi, hd⟩ :=
    realizeFreeBasis pt double W.D S W.maps W.geometricStructure W.convenient
      e he negative x hx
  obtain ⟨C, c, h, hCW, hc, hdiag, hoff, hh⟩ := WedgeMap.wedgeComparison W.D e he
  refine ⟨⟨he, hx, C, c, h, f, hCW, hc, hdiag, hoff, hh, hf, hi⟩, fun d => ?_⟩
  exact (hd d).trans ((Nat.card_congr (generatorFiberEquiv r d)).trans (Nat.card_fin (r d)))

/-- A class in the range of the degree inclusion has a representing map in
that degree. -/
theorem chooseRepresentingClasses (W : MOCoalgebra.Specs.StableModel)
    (r : ℕ → ℕ) (lift : Specs.Generator r → MOCoalgebra.Specs.Total W)
    (hlift : ∀ i : Specs.Generator r, lift i ∈ LinearMap.range (MOCoalgebra.Specs.incl W i.1)) :
    ∃ x : ∀ i : Specs.Generator r, Cohomology W.E (spectrum W.D) (i.1 : ℤ),
      ∀ i : Specs.Generator r, MOCoalgebra.Specs.incl W i.1 (x i) = lift i :=
  ⟨fun i => Classical.choose (hlift i), fun i => Classical.choose_spec (hlift i)⟩

open JointGeometry.GradedModule (F positiveAction ConnectedAction Indecomposables quotientMap)
open P202Specs.AlexanderWhitney (Diagonal)
/-- The subspace generated by positive-degree actions is homogeneous. -/
theorem positiveAction_homogeneous {A M : Type*} [Ring A] [Bialgebra F A]
    [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
    (Agrade : ℕ → Submodule F A) (Mgrade : ℕ → Submodule F M)
    [DirectSum.Decomposition Mgrade]
    (h : ∀ i j, ∀ a ∈ Agrade i, ∀ m ∈ Mgrade j, a • m ∈ Mgrade (i + j)) :
    DirectSum.SetLike.IsHomogeneous Mgrade (positiveAction (M := M) Agrade) := by
  intro d m hm
  let P := positiveAction (M := M) Agrade
  let c : M →ₗ[F] M := (Mgrade d).subtype.comp
    ((DirectSum.component F ℕ (fun j => Mgrade j) d).comp
      (DirectSum.decomposeLinearEquiv Mgrade).toLinearMap)
  change c m ∈ P
  have hc : P ≤ P.comap c := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, a, y, ha, rfl⟩
    change c (a • y) ∈ P
    induction y using DirectSum.Decomposition.inductionOn Mgrade with
    | zero => simpa only [smul_zero, map_zero] using P.zero_mem
    | homogeneous z =>
      rename_i j
      have hd := h i j a ha z.val z.property
      change ((DirectSum.decompose Mgrade (a • z.val) d : Mgrade d) : M) ∈ P
      by_cases hEq : i + j = d
      · subst d
        rw [DirectSum.decompose_of_mem_same Mgrade hd]
        exact Submodule.subset_span ⟨i, hi, a, z.val, ha, rfl⟩
      · rw [DirectSum.decompose_of_mem_ne Mgrade hd hEq]
        exact P.zero_mem
    | add _ _ h₁ h₂ => simpa only [smul_add, map_add] using P.add_mem h₁ h₂
  exact hc hm

set_option maxHeartbeats 600000 in
/-- A quotient by a homogeneous subspace inherits a grading and admits a
linear section preserving degrees. -/
theorem homogeneousSection {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (V : ℕ → Submodule K M) [DirectSum.Decomposition V]
    (P : Submodule K M) (hP : DirectSum.SetLike.IsHomogeneous V P) :
    Nonempty (DirectSum.Decomposition (fun d => (V d).map P.mkQ)) ∧
    ∃ s : (M ⧸ P) →ₗ[K] M,
      (∀ q, P.mkQ (s q) = q) ∧
      (∀ d (q : M ⧸ P), q ∈ (V d).map P.mkQ → s q ∈ V d) := by
  classical
  let Q (d : ℕ) := (V d).map P.mkQ
  let a (d : ℕ) : V d →ₗ[K] Q d :=
    (P.mkQ.comp (V d).subtype).codRestrict (Q d)
      (fun m => Submodule.mem_map_of_mem m.property)
  have ha (d : ℕ) : Function.Surjective (a d) := by
    intro q
    obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp q.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  choose b hb using fun d =>
    (a d).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (ha d))
  let f : M →ₗ[K] ⨁ d, Q d :=
    (DirectSum.lmap a).comp (DirectSum.decomposeLinearEquiv V).toLinearMap
  have hf : P ≤ LinearMap.ker f := by
    intro m hm
    apply LinearMap.mem_ker.mpr
    ext d
    change P.mkQ (↑((DirectSum.decompose V m) d)) = 0
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hP d hm)
  let g : (M ⧸ P) →ₗ[K] (⨁ d, Q d) := P.liftQ (R₂ := K) (M₂ := (⨁ d, Q d)) (τ₁₂ := RingHom.id K) f hf
  let t : (⨁ d, Q d) →ₗ[K] M := DirectSum.toModule K ℕ M fun d => (V d).subtype.comp (b d)
  let s : (M ⧸ P) →ₗ[K] M := t.comp g
  have hg (d : ℕ) (m : V d) :
      g (P.mkQ m) = DirectSum.lof K ℕ (fun j => Q j) d (a d m) := by
    have de := DirectSum.decomposeLinearEquiv_apply_coe V d m
    exact (congrArg (DirectSum.lmap a) de).trans (DirectSum.lmap_lof a d m)
  have hg' (d : ℕ) (q : Q d) :
      g q.val = DirectSum.lof K ℕ (fun j => Q j) d q := by
    obtain ⟨m, rfl⟩ := ha d q
    exact hg d m
  have left : (DirectSum.coeLinearMap Q).comp g = LinearMap.id := by
    apply LinearMap.ext
    intro q
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective P q
    induction m using DirectSum.Decomposition.inductionOn V with
    | zero => simp only [map_zero]
    | homogeneous x =>
      change DirectSum.coeLinearMap Q (g (P.mkQ x)) = P.mkQ x
      rw [hg, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      rfl
    | add _ _ hx hy => simp only [map_add, hx, hy]
  have right : g.comp (DirectSum.coeLinearMap Q) = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro d
    apply LinearMap.ext
    intro q
    change g (DirectSum.coeLinearMap Q (DirectSum.lof K ℕ (fun j => Q j) d q)) =
      DirectSum.lof K ℕ (fun j => Q j) d q
    conv_lhs => rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
    exact hg' d q
  have hs (d : ℕ) (m : V d) : s (P.mkQ m) = (b d (a d m)).val := by
    change t (g (P.mkQ m)) = _
    rw [hg]
    exact DirectSum.toModule_lof K (φ := fun d => (V d).subtype.comp (b d)) d (a d m)
  refine ⟨⟨DirectSum.Decomposition.ofLinearMap Q g left right⟩, ?_⟩
  refine ⟨s, ?_, ?_⟩
  · intro q
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective P q
    induction m using DirectSum.Decomposition.inductionOn V with
    | zero => simp only [map_zero]
    | homogeneous x =>
      rw [hs]
      exact congrArg Subtype.val (DFunLike.congr_fun (hb _) (a _ x))
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  · intro d q hq
    obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.mp hq
    exact (hs d ⟨m, hm⟩).symm ▸ (b d (a d ⟨m, hm⟩)).property

private theorem gradedEquivPieces {K M : Type*} [Semiring K] [AddCommGroup M] [Module K M]
    (V : ℕ → Submodule K M) [DirectSum.Decomposition V]
    (Z : ℕ → Type*) [∀ d, AddCommGroup (Z d)] [∀ d, Module K (Z d)]
    (f : (⨁ d, Z d) ≃ₗ[K] M) (h : ∀ d x, f (DirectSum.lof K ℕ Z d x) ∈ V d) :
    ∃ e : ∀ d, Z d ≃ₗ[K] V d, ∀ d x, (e d x).val = f (DirectSum.lof K ℕ Z d x) := by
  let a (d : ℕ) : Z d →ₗ[K] V d :=
    (f.toLinearMap.comp (DirectSum.lof K ℕ Z d)).codRestrict (V d) (h d)
  have hd (z : ⨁ d, Z d) :
      DirectSum.decomposeLinearEquiv V (f z) = DirectSum.lmap a z := by
    have hm : (DirectSum.decomposeLinearEquiv V).toLinearMap.comp f.toLinearMap =
        DirectSum.lmap a := by
      apply DirectSum.linearMap_ext
      intro d
      apply LinearMap.ext
      intro x
      change DirectSum.decomposeLinearEquiv V (↑(a d x) : M) =
        DirectSum.lmap a (DirectSum.lof K ℕ Z d x)
      rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lmap_lof]
    exact DFunLike.congr_fun hm z
  have hb (d : ℕ) : Function.Bijective (a d) := by
    constructor
    · intro x y hxy
      exact (DirectSum.of_injective d) (f.injective (congrArg Subtype.val hxy))
    · intro y
      let z := f.symm y.val
      have hy := congrArg (fun w : ⨁ j, V j => w d) (hd z)
      rw [show f z = y.val from f.apply_symm_apply _, DirectSum.decomposeLinearEquiv_apply_coe,
        DirectSum.lof_apply, DirectSum.lmap_apply] at hy
      exact ⟨z d, hy.symm⟩
  exact ⟨fun d => LinearEquiv.ofBijective (a d) (hb d), fun _ _ => rfl⟩

private theorem tensorEquivPieces {A Q M : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup Q] [Module F Q] [AddCommGroup M] [Module F M]
    (U : ℕ → Submodule F A) (V : ℕ → Submodule F Q) (W : ℕ → Submodule F M)
    [DirectSum.Decomposition U] [DirectSum.Decomposition V] [DirectSum.Decomposition W]
    (f : (A ⊗[F] Q) ≃ₗ[F] M)
    (h : ∀ i j (x : U i) (y : V j), f (x.val ⊗ₜ[F] y.val) ∈ W (i + j)) :
    ∀ d, ∃ e : (⨁ i : Diagonal d, U i.val.1 ⊗[F] V i.val.2) ≃ₗ[F] W d,
      ∀ i (x : U i.val.1) (y : V i.val.2),
        (e (DirectSum.of _ i (x ⊗ₜ[F] y))).val = f (x.val ⊗ₜ[F] y.val) := by
  classical
  let Z d := ⨁ i : Diagonal d, U i.val.1 ⊗[F] V i.val.2
  let (d : ℕ) : AddCommGroup (Z d) :=
    inferInstanceAs (AddCommGroup (⨁ i : Diagonal d, U i.val.1 ⊗[F] V i.val.2))
  let (d : ℕ) : Module F (Z d) :=
    inferInstanceAs (Module F (⨁ i : Diagonal d, U i.val.1 ⊗[F] V i.val.2))
  let deg (i : ℕ × ℕ) := i.1 + i.2
  let sumPieces :
      (⨁ i : ℕ × ℕ, U i.1 ⊗[F] V i.2) ≃+ (⨁ d, Z d) := DirectSum.sigmaFiberAddEquiv deg
  let grouped : (⨁ i : ℕ × ℕ, U i.1 ⊗[F] V i.2) ≃ₗ[F] (⨁ d, Z d) :=
    { sumPieces with map_smul' := ZMod.map_smul sumPieces.toAddMonoidHom }
  let dist := TensorProduct.directSum F F (fun i => U i) (fun j => V j)
  let shiftToTensor := TensorProduct.congr (DirectSum.decomposeLinearEquiv U).symm
    (DirectSum.decomposeLinearEquiv V).symm
  let g : (⨁ d, Z d) ≃ₗ[F] M := grouped.symm.trans (dist.symm.trans (shiftToTensor.trans f))
  have hg (d : ℕ) (i : Diagonal d) (x : U i.val.1) (y : V i.val.2) :
      g (DirectSum.lof F ℕ Z d (DirectSum.of _ i (x ⊗ₜ[F] y))) =
        f (x.val ⊗ₜ[F] y.val) := by
    obtain ⟨⟨p, q⟩, rfl⟩ := i
    have hgroup :
        grouped.symm (DirectSum.lof F ℕ Z (p + q)
          (DirectSum.of _ ⟨(p, q), rfl⟩ (x ⊗ₜ[F] y))) =
        DirectSum.lof F _ _ (p, q) (x ⊗ₜ[F] y) := by
      apply grouped.injective
      rw [grouped.apply_symm_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      exact (DirectSum.sigmaFiberAddEquiv_of (β := fun i : ℕ × ℕ => U i.1 ⊗[F] V i.2) deg (p, q) (x ⊗ₜ[F] y)).symm
    change f (shiftToTensor (dist.symm (grouped.symm _))) = _
    rw [hgroup, TensorProduct.directSum_symm_lof_tmul]
    simp only [shiftToTensor, TensorProduct.congr_tmul, DirectSum.decomposeLinearEquiv_symm_lof]
  have hdeg (d : ℕ) (z : Z d) : g (DirectSum.lof F ℕ Z d z) ∈ W d := by
    induction z using DirectSum.induction_on with
    | zero => simp only [map_zero, Submodule.zero_mem]
    | add _ _ hx hy => simpa only [map_add] using (W d).add_mem hx hy
    | of i t =>
      induction t using TensorProduct.inductionOn with
      | add _ _ hx hy => simpa only [map_add] using (W d).add_mem hx hy
      | tmul x y =>
        rw [hg]
        simpa only [i.property] using h i.val.1 i.val.2 x y
  obtain ⟨e, he⟩ := gradedEquivPieces (K := F) W Z g hdeg
  exact fun d => ⟨e d, fun i x y => (he d _).trans (hg d i x y)⟩

/-- Apply graded freeness with a homogeneous quotient section, and choose a
finite basis for each degree of the indecomposables. -/
theorem freeIndecomposables {A M : Type*} [Ring A] [Bialgebra F A]
    [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M] [Coalgebra F M]
    (Agrade : ℕ → Submodule F A) (Mgrade : ℕ → Submodule F M)
    [GradedRing Agrade] [DirectSum.Decomposition Mgrade]
    (u : M) (h : ConnectedAction Agrade Mgrade u)
    (hu : Function.Injective (fun a : A => a • u))
    (hfinite : ∀ d, FiniteDimensional F (Mgrade d)) :
    let Q := Indecomposables (M := M) Agrade
    let π := quotientMap (M := M) Agrade
    let Qgrade (d : ℕ) := (Mgrade d).map π
    ∃ (σ : Q →ₗ[F] M) (e : (A ⊗[F] Q) ≃ₗ[A] M),
      (∀ q : Q, π (σ q) = q) ∧
      (∀ d (q : Qgrade d), σ q.val ∈ Mgrade d) ∧
      (∀ (a : A) (q : Q), e (a ⊗ₜ[F] q) = a • σ q) ∧
      (∀ d, ∃ φ : (⨁ i : Diagonal d, Agrade i.val.1 ⊗[F] Qgrade i.val.2) ≃ₗ[F] Mgrade d,
        ∀ i (a : Agrade i.val.1) (q : Qgrade i.val.2),
          (φ (DirectSum.of _ i (a ⊗ₜ[F] q))).val = e (a.val ⊗ₜ[F] q.val)) ∧
      Nonempty (∀ d, Module.Basis (Fin (Module.finrank F (Qgrade d))) F (Qgrade d)) := by
  dsimp only
  let P := GradedModule.positiveAction (M := M) Agrade
  obtain ⟨⟨hQ⟩, σ, hσ, hgraded⟩ := homogeneousSection Mgrade P
    (positiveAction_homogeneous Agrade Mgrade h.graded_smul)
  obtain ⟨e, he⟩ := GradedModule.freeModule A M Agrade Mgrade u h hu σ hσ hgraded
  letI := hQ
  refine ⟨σ, e, hσ, (fun d q => hgraded d q.val q.property), he, ?_, ⟨fun d => ?_⟩⟩
  · refine tensorEquivPieces Agrade (fun d => (Mgrade d).map P.mkQ) Mgrade
      (e.restrictScalars F) (fun i j a q => ?_)
    change e (a.val ⊗ₜ[F] q.val) ∈ Mgrade (i + j)
    rw [he]
    exact h.graded_smul i j a.val a.property _ (hgraded j q.val q.property)
  · letI := hfinite d
    exact Module.finBasis F ((Mgrade d).map P.mkQ)

private theorem directSumOmitZero {J : Type*} (G : J → Type*) [DecidableEq J] [∀ i, AddCommGroup (G i)]
    (p : J → Prop) (hp : ∀ i, ¬ p i → Subsingleton (G i)) :
    ∃ e : (⨁ i, G i) ≃+ (⨁ i : Subtype p, G i.val),
      (∀ i (hi : p i) a, e (DirectSum.of G i a) = DirectSum.of _ ⟨i, hi⟩ a) ∧
      ∀ i (_hi : ¬ p i) a, e (DirectSum.of G i a) = 0 := by
  classical
  let r (i : J) : G i →+ (⨁ j : Subtype p, G j.val) :=
    if h : p i then DirectSum.of (fun j : Subtype p => G j.val) ⟨i, h⟩ else 0
  let e := DirectSum.toAddMonoid r
  let f := DirectSum.toAddMonoid (fun i : Subtype p => DirectSum.of G i.val)
  have he (i : J) (hi : p i) (a : G i) :
      e (DirectSum.of G i a) = DirectSum.of _ ⟨i, hi⟩ a := by simp [e, r, hi]
  have he₀ (i : J) (hi : ¬ p i) (a : G i) :
      e (DirectSum.of G i a) = 0 := by simp [e, r, hi]
  have hf (i : Subtype p) (a : G i.val) : f (DirectSum.of _ i a) = DirectSum.of G i.val a := by
    exact DirectSum.toAddMonoid_of _ _ _
  have left : f.comp e = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro i a
    change f (e (DirectSum.of G i a)) = DirectSum.of G i a
    by_cases hi : p i
    · rw [he i hi, hf]
    · rw [he₀ i hi, map_zero, (hp i hi).elim a 0, map_zero]
  have right : e.comp f = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro i a
    change e (f (DirectSum.of _ i a)) = DirectSum.of _ i a
    rw [hf, he i.val i.property]
  let b : (⨁ i, G i) ≃+ (⨁ i : Subtype p, G i.val) :=
    { toFun := e
      invFun := f
      left_inv := DFunLike.congr_fun left
      right_inv := DFunLike.congr_fun right
      map_add' := e.map_add }
  exact ⟨b, he, he₀⟩


open private placeOperationEquiv from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_WedgeMap in
/-- Degreewise descriptions over generators of degree at most the target
degree give the stable free-basis formula over the full index set. -/
theorem isFreeBasisOfNonnegativePieces [Preadditive stableCategory.{0}]
    (S : ShiftModel.{0}) (D : Family.{0}) (E : ConvenientSpectrum.{0}) {J : Type}
    (e : J → ℕ) (x : ∀ i, Cohomology E (spectrum D) (e i : ℤ))
    (negativeOps : ∀ p : ℤ, p < 0 → Subsingleton (ShiftedClass S D (spectrum D) p))
    (negativeClasses : ∀ p : ℤ, p < 0 → Subsingleton (Cohomology E (spectrum D) p))
    (pieces : by
      classical
      exact ∀ d : ℕ,
        ∃ b : (⨁ i : {i // e i ≤ d}, ShiftedClass S D (spectrum D) ((d : ℤ) - e i.val)) ≃+
            Cohomology E (spectrum D) d,
          ∀ i a, b (DirectSum.of _ i a) = x i.val ≫ placeOperation S D (e i.val) d a) :
    IsFreeBasis S D E e x := by
  classical
  intro q
  by_cases hq : q < 0
  · letI := negativeClasses q hq
    letI (i : J) : Subsingleton (ShiftedClass S D (spectrum D) (q - e i)) :=
      negativeOps _ (by have := Int.natCast_nonneg (e i); omega)
    let zeroMap : (⨁ i, ShiftedClass S D (spectrum D) (q - e i)) →+
        Cohomology E (spectrum D) q := 0
    refine ⟨AddEquiv.ofBijective zeroMap
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hq)
    let G i := ShiftedClass S D (spectrum D) ((d : ℤ) - e i)
    obtain ⟨c, hc, hc₀⟩ := directSumOmitZero G (fun i => e i ≤ d)
      (fun i hi => negativeOps _ (by omega))
    obtain ⟨b, hb⟩ := pieces d
    refine ⟨c.trans b, fun i a => ?_⟩
    change b (c (DirectSum.of G i a)) = _
    by_cases hi : e i ≤ d
    · rw [hc i hi, hb]
    · have ha := (negativeOps ((d : ℤ) - e i) (by omega)).elim a 0
      rw [hc₀ i hi, map_zero, ha]
      have hzero : placeOperation S D (e i) d 0 = 0 :=
        (placeOperationEquiv S D (e i) d).map_zero
      rw [hzero, Limits.comp_zero]

private abbrev diagonalGeneratorEquiv (r : ℕ → ℕ) (d : ℕ) :
    (Σ i : Diagonal d, Fin (r i.val.2)) ≃ {i : Specs.Generator r // i.1 ≤ d} where
  toFun i := ⟨⟨i.1.val.2, i.2⟩, by change i.1.val.2 ≤ d; have := i.1.property; omega⟩
  invFun i := ⟨⟨(d - i.val.1, i.val.1), by have := i.property; omega⟩, i.val.2⟩
  left_inv := by
    rintro ⟨⟨⟨p, q⟩, h⟩, j⟩
    change p + q = d at h
    subst d
    change (⟨⟨(p + q - q, q), _⟩, j⟩ : Σ i : Diagonal (p + q), Fin (r i.val.2)) =
      ⟨⟨(p, q), rfl⟩, j⟩
    simp
  right_inv := by
    rintro ⟨⟨k, j⟩, h⟩
    rfl

/-- Reindex a graded tensor piece by the generators of degree at most its total degree. -/
theorem diagonalTensorBasis {K : Type*} [Field K] (U V : ℕ → Type*)
    [∀ d, AddCommGroup (U d)] [∀ d, Module K (U d)]
    [∀ d, AddCommGroup (V d)] [∀ d, Module K (V d)]
    (r : ℕ → ℕ) (b : ∀ d, Module.Basis (Fin (r d)) K (V d)) (d : ℕ) :
    ∃ e : (⨁ i : {i : Specs.Generator r // i.1 ≤ d}, U (d - i.val.1)) ≃ₗ[K]
        (⨁ i : Diagonal d, U i.val.1 ⊗[K] V i.val.2),
      ∀ (i : {i : Specs.Generator r // i.1 ≤ d}) a,
        e (DirectSum.of _ i a) =
          DirectSum.of (fun j : Diagonal d => U j.val.1 ⊗[K] V j.val.2)
            ⟨(d - i.val.1, i.val.1), Nat.sub_add_cancel i.property⟩
            (a ⊗ₜ[K] b i.val.1 i.val.2) := by
  classical
  let basisEquiv (i : Diagonal d) :
      (U i.val.1 ⊗[K] V i.val.2) ≃ₗ[K] (⨁ _ : Fin (r i.val.2), U i.val.1) :=
    (TensorProduct.equivFinsuppOfBasisRight (b i.val.2)).trans
      (finsuppLEquivDirectSum K (U i.val.1) (Fin (r i.val.2)))
  let e := (DirectSum.congrLinearEquiv basisEquiv).trans
    (DirectSum.sigmaLcurryEquiv (R := K)).symm
  let s := DirectSum.lequivCongrLeft (M := fun j : Σ i : Diagonal d, Fin (r i.val.2) => U j.1.val.1)
    K (diagonalGeneratorEquiv r d)
  refine ⟨s.symm.trans e.symm, ?_⟩
  intro i a
  have he := DirectSum.lequivCongrLeft_symm_lof (R := K) (M := fun j : Σ i : Diagonal d, Fin (r i.val.2) => U j.1.val.1)
    (h := diagonalGeneratorEquiv r d)
    (k := i) (x := a)
  -- The reindexing sends the generator to the unique complementary bidegree.
  change e.symm (s.symm (DirectSum.of _ i a)) = _
  have hs :
      s.symm (DirectSum.of (fun i : {i : Specs.Generator r // i.1 ≤ d} => U (d - i.val.1)) i a) =
      DirectSum.of (fun j : Σ i : Diagonal d, Fin (r i.val.2) => U j.1.val.1)
        ((diagonalGeneratorEquiv r d).symm i) a := he
  refine (congrArg (fun t => e.symm t) hs).trans ?_
  obtain ⟨⟨k, j⟩, hk⟩ := i
  let pair : Diagonal d := ⟨(d - k, k), Nat.sub_add_cancel hk⟩
  change e.symm (DirectSum.of _ ⟨pair, j⟩ a) = DirectSum.of _ pair (a ⊗ₜ[K] b k j)
  apply e.injective
  rw [e.apply_symm_apply]
  change _ = (DirectSum.sigmaLcurryEquiv (R := K)).symm
    ((DirectSum.congrLinearEquiv basisEquiv) (DirectSum.of _ pair (a ⊗ₜ[K] b k j)))
  apply (DirectSum.sigmaLcurryEquiv (R := K)
    (δ := fun (p : Diagonal d) (_ : Fin (r p.val.2)) => U p.val.1)).injective
  rw [LinearEquiv.apply_symm_apply]
  change DirectSum.sigmaCurry (δ := fun (p : Diagonal d) (_ : Fin (r p.val.2)) => U p.val.1)
    (DirectSum.of _ ⟨pair, j⟩ a) = _
  rw [DirectSum.sigmaCurry_of]
  change _ = DirectSum.lmap (fun p => (basisEquiv p).toLinearMap) (DirectSum.of _ pair _)
  rw [DirectSum.lmap_of]
  apply congrArg (DirectSum.of _ pair)
  change DirectSum.of _ j a =
    finsuppLEquivDirectSum K _ _ ((TensorProduct.equivFinsuppOfBasisRight (b k)) (a ⊗ₜ[K] b k j))
  apply (finsuppLEquivDirectSum K _ _).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  rw [← DirectSum.lof_eq_of K, finsuppLEquivDirectSum_symm_lof]
  simp

private theorem cast_operationAction (S : ShiftModel.{0}) (D : Family.{0})
    {E : ConvenientSpectrum.{0}} {p q p' d : ℤ}
    (a : ShiftedClass S D (spectrum D) p) (x : ShiftedClass S D E q)
    (hp : p = p') (hd : p + q = d) (hd' : p' + q = d) :
    letI := S.shift
    cast (congrArg (ShiftedClass S D E) hd) (operationAction S D a x) =
      x.comp (cast (congrArg (ShiftedClass S D (spectrum D)) hp) a) hd' := by
  subst p'
  subst d
  rfl

private def operationDegreeCast [Preadditive stableCategory.{0}]
    (S : ShiftModel.{0}) (D : Family.{0}) {i j : ℤ} (h : i = j) :
    ShiftedClass S D (spectrum D) i ≃+ ShiftedClass S D (spectrum D) j := by
  subst j
  exact AddEquiv.refl _

private theorem operationDegreeCast_apply [Preadditive stableCategory.{0}]
    (S : ShiftModel.{0}) (D : Family.{0}) {i j : ℤ} (h : i = j)
    (a : ShiftedClass S D (spectrum D) i) :
    operationDegreeCast S D h a = cast (congrArg (ShiftedClass S D (spectrum D)) h) a := by
  subst j
  rfl

open MOCoalgebra.Specs (StableModel Grade Total incl)

private theorem incl_injective (W : StableModel) (d : ℕ) : Function.Injective (incl W d) :=
  DFinsupp.single_injective (β := Grade W) (i := d)

set_option maxHeartbeats 1600000 in
/-- A normalized homogeneous tensor basis induces the cohomology equivalence
on the same representing maps used to assemble the splitting. -/
theorem gradedTensorBasis_realizesLifts
    (pt : PT.Specs.pontryaginThomType) (double : PT.Specs.stablePiAddSelfType)
    (W : StableModel) (S : ShiftModel.{0})
    (A : Type 1) [AddCommGroup A] [Module F₂ A]
    (Agrade : ℕ → Submodule F₂ A)
    (Q : Type 1) [AddCommGroup Q] [Module F₂ Q]
    (Qgrade : ℕ → Submodule F₂ Q)
    (r : ℕ → ℕ) (basis : ∀ d, Module.Basis (Fin (r d)) F₂ (Qgrade d))
    (σ : Q →ₗ[F₂] Total W)
    (hσ : ∀ d (q : Qgrade d), σ q.val ∈ LinearMap.range (incl W d))
    (act : A →ₗ[F₂] Module.End F₂ (Total W))
    (negative : ∀ p : ℤ, p < 0 → Subsingleton (ShiftedClass S W.D (spectrum W.D) p))
    (ops : letI := W.preadditive
      ∀ k : ℕ, ShiftedClass S W.D (spectrum W.D) k ≃+ Agrade k)
    (normalize : letI := W.preadditive
      ∀ (p q : ℕ) (a : ShiftedClass S W.D (spectrum W.D) p) (y : Grade W q),
        act (ops p a).val (incl W q y) = incl W (p + q)
          ((shiftedClassEquiv S W.D W.E (p + q : ℕ)).symm
            (cast (congrArg (ShiftedClass S W.D W.E) (Nat.cast_add p q).symm)
              (operationAction S W.D a (shiftedClassEquiv S W.D W.E q y)))))
    (pieces : ∀ d, ∃ φ : (⨁ i : Diagonal d, Agrade i.val.1 ⊗[F₂] Qgrade i.val.2) ≃ₗ[F₂]
      LinearMap.range (incl W d),
      ∀ i (a : Agrade i.val.1) (q : Qgrade i.val.2),
        (φ (DirectSum.of _ i (a ⊗ₜ[F₂] q))).val = act a.val (σ q.val)) :
    letI := W.preadditive
    Specs.RealizesLifts W S r (fun i => σ (basis i.1 i.2).val) := by
  classical
  letI := W.preadditive
  let lift (i : Specs.Generator r) := σ (basis i.1 i.2).val
  obtain ⟨x, hx⟩ := chooseRepresentingClasses W r lift (fun i => hσ i.1 (basis i.1 i.2))
  refine ⟨x, hx, realizeGradedFreeBasis pt double W S r negative x ?_⟩
  apply isFreeBasisOfNonnegativePieces S W.D W.E Sigma.fst x negative W.negative
  intro d
  obtain ⟨φ, hφ⟩ := pieces d
  obtain ⟨e, he⟩ := diagonalTensorBasis (fun k => ↥(Agrade k)) (fun k => ↥(Qgrade k)) r basis d
  let J := {i : Specs.Generator r // i.1 ≤ d}
  let h (i : J) : (d : ℤ) - i.val.1 = ((d - i.val.1 : ℕ) : ℤ) :=
    (Int.ofNat_sub i.property).symm
  let c := DirectSum.congrAddEquiv (fun i : J =>
    (operationDegreeCast S W.D (h i)).trans (ops (d - i.val.1)))
  let m := LinearEquiv.ofInjective (incl W d) (incl_injective W d)
  refine ⟨c.trans (e.toAddEquiv.trans (φ.toAddEquiv.trans m.symm.toAddEquiv)), ?_⟩
  intro i a
  simp only [AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
  let decJ : DecidableEq J := inferInstance
  have hc (dec : DecidableEq J) :
      c (@DirectSum.of J _ _ dec i a) =
        @DirectSum.of J _ _ decJ i (ops (d - i.val.1) (operationDegreeCast S W.D (h i) a)) := by
    have hdec : dec = decJ := Subsingleton.elim _ _
    subst dec
    exact DirectSum.map_of _ _ _
  rw [hc]
  have he' (i : J) (b : Agrade (d - i.val.1)) (dec : DecidableEq J) :
      e (@DirectSum.of J _ _ dec i b) =
        DirectSum.of (fun k : Diagonal d => Agrade k.val.1 ⊗[F₂] Qgrade k.val.2)
          ⟨(d - i.val.1, i.val.1), Nat.sub_add_cancel i.property⟩
          (b ⊗ₜ[F₂] basis i.val.1 i.val.2) := by
    have hdec : dec = decJ := Subsingleton.elim _ _
    subst dec
    exact he i b
  refine (congrArg (fun z => m.symm (φ z))
    (he' i (ops (d - i.val.1) (operationDegreeCast S W.D (h i) a)) decJ)).trans ?_
  apply incl_injective W d
  have hm (z : LinearMap.range (incl W d)) : incl W d (m.symm z) = z.val := by
    change (m (m.symm z)).val = z.val
    rw [LinearEquiv.apply_symm_apply]
  have hx' := hx i.val
  dsimp only [lift] at hx'
  rw [hm, hφ, ← hx']
  obtain ⟨⟨k, j⟩, hk⟩ := i
  change k ≤ d at hk
  let i : J := ⟨⟨k, j⟩, hk⟩
  let p := d - k
  let a' := operationDegreeCast S W.D (h i) a
  have hd : p + k = d := Nat.sub_add_cancel hk
  change act (ops p a').val (incl W k (x i.val)) =
    incl W d (x i.val ≫ placeOperation S W.D k d a)
  have compare (d' : ℕ) (hd' : p + k = d')
      (z : ShiftedClass S W.D (spectrum W.D) ((d' : ℤ) - k))
      (hz : (d' : ℤ) - k = (p : ℤ)) :
      act (ops p (operationDegreeCast S W.D hz z)).val (incl W k (x i.val)) =
        incl W d' (x i.val ≫ placeOperation S W.D k d' z) := by
    subst d'
    rw [normalize]
    apply congrArg (incl W (p + k))
    apply (shiftedClassEquiv S W.D W.E (p + k : ℕ)).injective
    rw [Equiv.apply_symm_apply]
    have place := WedgeMap.shiftedClassEquiv_comp_placeOperation S W.D (E := W.E) k
      ((p + k : ℕ) : ℤ) (x i.val) z
    refine Eq.trans ?_ place.symm
    rw [cast_operationAction S W.D _ _ hz.symm
      (Nat.cast_add p k).symm (sub_add_cancel _ _)]
    rw [operationDegreeCast_apply, cast_cast]
    rfl
  exact compare d hd a (h i)

set_option maxHeartbeats 2400000 in
/-- Assemble the splitting on the model that carries the normalized block coproduct. -/
theorem moSplitting_conditional
    (block : MOCoalgebra.Specs.Expected.blockCoproduct)
    (degrees : OperationDegrees.Specs.Expected.operationDegrees)
    (thom : ThomModel.Specs.Expected.thomModel) :
    Specs.Expected.moSplitting := by
  classical
  obtain ⟨W, r, cross, β, Δ, C, _, _, _, _, hcompare, _, hcomul, _,
    hcounitPos, hzeroM, hcounitU, hcomulU, compatible⟩ := block
  obtain ⟨O, absSq, relSq, redSq, hO, hAW, hLaws⟩ := Squares.squares.{0}
  obtain ⟨S, _, G, V, g, B, _, act, _, _, _, hunit, hmul, hsumScalar, _, _, _, _, _,
    hact, hcompatible⟩ := compatible O absSq relSq redSq hO hAW hLaws
  letI := W.preadditive
  letI := G
  letI := V
  letI := g
  letI := B
  letI := C
  let A := OperationCoproduct.Specs.Total S W.D
  letI : Module F₂ A := Algebra.toModule
  letI : SMul F₂ A := Algebra.toSMul
  -- The additive inclusions are linear for the bialgebra scalar action over F₂.
  have hscalar (d : ℕ) (t : F₂) (a : OperationCoproduct.Specs.Grade S W.D d) :
      DirectSum.of (OperationCoproduct.Specs.Grade S W.D) d (t • a) =
        @SMul.smul F₂ A Algebra.toSMul t (DirectSum.of (OperationCoproduct.Specs.Grade S W.D) d a) :=
    ZMod.map_smul (DirectSum.of (OperationCoproduct.Specs.Grade S W.D) d) t a
  let Agrade (d : ℕ) := (OperationDegrees.Specs.inclusion S W.D hscalar d).range
  let Mgrade (d : ℕ) := (incl W d).range
  obtain ⟨negative, hfiniteA, _, hseriesA, hzeroA⟩ := degrees W.D S G V g B hscalar
  obtain ⟨orbit, hfiniteM, hseriesM⟩ := thom O absSq relSq redSq hO hAW hLaws W C hcounitU S
  have orbit_injective (p : ℕ) :
      Function.Injective (fun a => ConnectedAction.stableAction W S p 0 a W.u) :=
    fun _ _ h => orbit p (congrArg (incl W (p + 0)) h)
  have zero_scalar (a : A) (ha : a ∈ Agrade 0) : ∃ t : F₂, a = algebraMap F₂ A t := by
    obtain ⟨t, ht⟩ := (hzeroA hunit a).mp ha
    exact ⟨t, ht.symm⟩
  obtain ⟨⟨gradingA⟩, ⟨gradingM⟩, hconnected, hinj, rangeEquiv⟩ :=
    @ConnectedAction.connectedActionOfOrbit W S G V g B C act Δ hsumScalar hunit hmul
      hact hcompatible hcomul hcounitPos hzeroM hcounitU hcomulU zero_scalar orbit_injective
  letI : Ring A := Specs.operationRing S W.D
  letI : Module A (Total W) := Module.compHom _ act.toRingHom
  letI : IsScalarTower F₂ A (Total W) := IsScalarTower.of_algebraMap_smul (A := A)
    (fun t x => show act (algebraMap F₂ A t) x = t • x by rw [AlgHom.commutes]; rfl)
  letI : GradedRing Agrade := gradingA
  letI : DirectSum.Decomposition Mgrade := gradingM
  obtain ⟨σ, free, hsection, hgraded, hfree, pieces, ⟨basis⟩⟩ :=
    freeIndecomposables Agrade Mgrade (incl W 0 W.u) hconnected hinj hfiniteM
  let Q := Indecomposables (M := Total W) Agrade
  let Qgrade (d : ℕ) := (Mgrade d).map (quotientMap (M := Total W) Agrade)
  let ops (p : ℕ) : @AddEquiv (OperationCoproduct.Specs.Grade S W.D p) (Agrade p)
      (ConnectedAction.stableAddGroup W S p).toAdd (inferInstance : Add (Agrade p)) :=
    Classical.choose (rangeEquiv p)
  have hnormalize (p q : ℕ) (a : ShiftedClass S W.D (spectrum W.D) p) (y : Grade W q) :
      act (ops p a).val (incl W q y) =
        incl W (p + q) (ConnectedAction.stableAction W S p q a y) := by
    have he := Classical.choose_spec (rangeEquiv p) a
    change (ops p a).val = DirectSum.of _ p a at he
    rw [he]
    exact hact p q a y
  have realizes : Specs.RealizesLifts W S (fun d => Module.finrank F₂ (Qgrade d))
      (fun i => σ (basis i.1 i.2).val) := by
    refine gradedTensorBasis_realizesLifts PT.pontryaginThom PT.stablePiAddSelf W S
      A Agrade Q Qgrade _ basis σ hgraded act.toLinearMap negative ops hnormalize ?_
    intro d
    obtain ⟨φ, hφ⟩ := pieces d
    exact ⟨φ, fun i a q => (hφ i a q).trans (hfree a.val q.val)⟩
  exact ⟨W, S, G, g, B, C, act, Agrade, Mgrade, r, cross, β, Δ,
    (fun _ _ => Iff.rfl), (fun _ => rfl), hunit, hmul, hact, hcomul, hcompare, hconnected,
    (fun d => ⟨(hfiniteA d).2, hfiniteM d⟩), hseriesA, hseriesM,
    σ, basis, free, hsection, hgraded, hfree, pieces, realizes⟩

end JointGeometry.MOSplitting

theorem _root_.«JointGeometry».«MOSplitting».«moSplitting» : _root_.«JointGeometry».«MOSplitting».«Specs».«Expected».«moSplitting» :=
  @_root_.«JointGeometry».«MOSplitting».«moSplitting_conditional» (@_root_.«JointGeometry».«MOCoalgebra».«blockCoproduct») (@_root_.«JointGeometry».«MOSplitting».«OperationDegrees».«operationDegrees») (@_root_.«JointGeometry».«MOSplitting».«ThomModel».«thomModel»)
