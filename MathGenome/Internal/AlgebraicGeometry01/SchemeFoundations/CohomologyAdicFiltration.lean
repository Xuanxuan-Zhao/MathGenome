import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CohomologyAdicFiltration
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReesCohomologyFiniteness
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry DirectSum

universe u

namespace SchemeFoundations.CohomologyAdicFiltration

open Specs.SchemeFoundations.CohomologyAdicFiltration
open Specs.SchemeFoundations.ReesCohomologyFiniteness
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue cohomologyValue)
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors

attribute [local instance] Classical.propDecidable

section Cohomology

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
  (I : Ideal A) (F : X.Modules)

private abbrev H (q : ℕ) := baseCohomologyValue f ⊤ q

set_option backward.isDefEq.respectTransparency false in
private def scalarTransformation (a : A) : 𝟭 X.Modules ⟶ 𝟭 X.Modules where
  app M := baseMul f M a
  naturality M N k := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact k.val.app U |>.hom.map_smul (baseSection f U.unop a) x |>.symm

set_option backward.isDefEq.respectTransparency false in
private theorem cohomology_scalar (q : ℕ) (a : A) (x : (H f q).obj F) :
    ((H f q).map (baseMul f F a)).hom x = a • x := by
  let U : X.Opens := ⊤
  let T := DerivedSchemeSections.sections U
  let b := baseSection f U a
  let P := injectiveResolution F
  let φ : P.cocomplex ⟶ P.cocomplex :=
    (NatTrans.mapHomologicalComplex (scalarTransformation f a) (.up ℕ)).app P.cocomplex
  have hw : P.ι.f 0 ≫ φ.f 0 = baseMul f F a ≫ P.ι.f 0 :=
    ((scalarTransformation f a).naturality (P.ι.f 0))
  let K := (T.mapHomologicalComplex (.up ℕ)).obj P.cocomplex
  let ψ : K ⟶ K := (T.mapHomologicalComplex (.up ℕ)).map φ
  have hψ (n : ℕ) : ψ.f n = b • 𝟙 (K.X n) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    rfl
  have hc : HomologicalComplex.cyclesMap ψ q = b • 𝟙 (K.cycles q) := by
    apply (cancel_mono (K.iCycles q)).mp
    rw [HomologicalComplex.cyclesMap_i, hψ, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  have hh : HomologicalComplex.homologyMap ψ q = b • 𝟙 (K.homology q) := by
    apply (cancel_epi (K.homologyπ q)).mp
    rw [HomologicalComplex.homologyπ_naturality, hc, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  have hmap : (T.rightDerived q).map (baseMul f F a) = b • 𝟙 _ := by
    apply (cancel_mono (P.isoRightDerivedObj T q).hom).mp
    rw [InjectiveResolution.isoRightDerivedObj_hom_naturality _ P P φ hw]
    let g : (T.rightDerived q).obj F ⟶ K.homology q := (P.isoRightDerivedObj T q).hom
    change g ≫ HomologicalComplex.homologyMap ψ q = (b • 𝟙 _) ≫ g
    rw [hh, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  exact congrArg (fun g : (T.rightDerived q).obj F ⟶ (T.rightDerived q).obj F =>
    g.hom (show (T.rightDerived q).obj F from x)) hmap

private def scalarToPower (m : ℕ) (a : (I ^ m : Ideal A)) : F ⟶ power f I F m :=
  Sigma.ι (fun _ : (I ^ m : Ideal A) => F) a ≫ factorThruImage (powerAction f I F m)

@[reassoc]
private theorem scalarToPower_ι (m : ℕ) (a : (I ^ m : Ideal A)) :
    scalarToPower f I F m a ≫ powerι f I F m = baseMul f F a.1 := by
  unfold scalarToPower
  rw [Category.assoc, image.fac]
  simp [powerAction]

private theorem multiplication_then_inclusion (μ : Multiplication f I F)
    (r k m : ℕ) (a : (I ^ r : Ideal A)) (hr : m ≤ r) (hm : m ≤ r + k) :
    μ.map r k a ≫ powerInclusion f I F hm =
      powerι f I F k ≫ scalarToPower f I F m ⟨a.1, Ideal.pow_le_pow_right hr a.2⟩ := by
  apply (cancel_mono (powerι f I F m)).mp
  rw [Category.assoc, Category.assoc, powerInclusion_ι, scalarToPower_ι, μ.factors]

private def quotientSequence (m : ℕ) : ShortComplex X.Modules :=
  ShortComplex.mk (powerι f I F m) (quotientπ f I F m) (cokernel.condition _)

private theorem quotientSequence_exact (m : ℕ) : (quotientSequence f I F m).ShortExact :=
  { exact := ShortComplex.exact_cokernel _
    mono_f := inferInstanceAs (Mono (powerι f I F m))
    epi_g := inferInstanceAs (Epi (quotientπ f I F m)) }

private def sequenceTransition {m l : ℕ} (h : m ≤ l) :
    quotientSequence f I F l ⟶ quotientSequence f I F m :=
  { τ₁ := powerInclusion f I F h
    τ₂ := 𝟙 F
    τ₃ := quotientTransition f I F h
    comm₁₂ := by
      change powerInclusion f I F h ≫ powerι f I F m = powerι f I F l ≫ 𝟙 F
      rw [Category.comp_id, powerInclusion_ι]
    comm₂₃ := by
      change 𝟙 F ≫ quotientπ f I F m = quotientπ f I F l ≫ quotientTransition f I F h
      rw [Category.id_comp, quotientπ_transition] }

end Cohomology

section Generation

variable {A : CommRingCat.{u}} {I : Ideal A}
  {V : ℕ → Type u} [∀ k, AddCommGroup (V k)]
  [Module (reesAlgebra I) (⨁ k, V k)]

/-- Every element is a finite sum of its homogeneous components. Applied to
both inputs, this reduces an additive membership test to homogeneous products. -/
private theorem smul_mem_of_monomials {W : Type*} [AddCommGroup W]
    (p : (⨁ k, V k) →+ W) (S : AddSubgroup W) (b : reesAlgebra I) (z : ⨁ k, V k)
    (h : ∀ k ∈ z.support, ∀ r (a : (I ^ r : Ideal A)),
      p (monomial I r a • DirectSum.of V k (z k)) ∈ S) : p (b • z) ∈ S := by
  classical
  have hz : (∑ k ∈ z.support, DirectSum.of V k (z k)) = z := DirectSum.sum_support_of z
  conv in b • z => rw [← hz]
  rw [Finset.smul_sum, map_sum]
  apply S.sum_mem
  intro k hk
  rw [reesAlgebra.as_sum_support b, Finset.sum_smul, map_sum]
  exact S.sum_mem fun r _ => h k hk r ⟨b.1.coeff r, b.2 r⟩

private theorem exists_support_bound (N : Submodule (reesAlgebra I) (⨁ k, V k)) (hN : N.FG) :
    ∃ c : ℕ, ∃ s : Finset (⨁ k, V k), Submodule.span (reesAlgebra I) (↑s : Set (⨁ k, V k)) = N ∧
      ∀ z ∈ s, ∀ k ∈ z.support, k ≤ c := by
  classical
  obtain ⟨s, hs⟩ := hN
  exact ⟨s.sup (fun z => z.support.sup id), s, hs,
    fun _ hz _ hk => (Finset.le_sup (f := id) hk).trans (Finset.le_sup (f := fun z => z.support.sup id) hz)⟩

private theorem span_map_mem {W : Type*} [AddCommGroup W] (p : (⨁ k, V k) →+ W)
    (S : AddSubgroup W) {s : Set (⨁ k, V k)} {z : ⨁ k, V k}
    (hz : z ∈ Submodule.span (reesAlgebra I) s)
    (hs : ∀ y ∈ s, ∀ b : reesAlgebra I, p (b • y) ∈ S) : p z ∈ S := by
  have h : ∀ b : reesAlgebra I, p (b • z) ∈ S := by
    refine Submodule.span_induction (p := fun y _ => ∀ b : reesAlgebra I, p (b • y) ∈ S)
      hs ?_ ?_ ?_ hz
    · intro b
      simp
    · intro x y _ _ hx hy b
      rw [smul_add, map_add]
      exact S.add_mem (hx b) (hy b)
    · intro a y _ hy b
      rw [smul_smul]
      exact hy (b * a)
  simpa using h 1

end Generation

section Bounds

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
  (I : Ideal A) (F : X.Modules) (q : ℕ)

private abbrev piece (k : ℕ) := cohomologyPiece f I F q k

private abbrev included (k : ℕ) := ((H f q).map (powerι f I F k)).hom

private abbrev restricted {m l : ℕ} (h : m ≤ l) := ((H f q).map (powerInclusion f I F h)).hom

private theorem included_mul (μ : Multiplication f I F)
    (r k : ℕ) (a : (I ^ r : Ideal A)) (x : piece f I F q k) :
    included f I F q (r + k) (((H f q).map (μ.map r k a)).hom x) =
      a.1 • included f I F q k x := by
  have he := congrArg (fun g => (H f q).map g) (μ.factors r k a)
  rw [Functor.map_comp, Functor.map_comp] at he
  have hx := congrArg (fun g : (H f q).obj (power f I F k) ⟶ (H f q).obj F => g.hom x) he
  exact hx.trans (cohomology_scalar f F q a.1 _)

private theorem restricted_mul (μ : Multiplication f I F)
    (r k m : ℕ) (a : (I ^ r : Ideal A)) (hr : m ≤ r) (hm : m ≤ r + k)
    (x : piece f I F q k) (hx : included f I F q k x = 0) :
    restricted f I F q hm (((H f q).map (μ.map r k a)).hom x) = 0 := by
  have he := congrArg (fun g => (H f q).map g)
    (multiplication_then_inclusion f I F μ r k m a hr hm)
  rw [Functor.map_comp, Functor.map_comp] at he
  have he' := congrArg (fun g : (H f q).obj (power f I F k) ⟶
    (H f q).obj (power f I F m) => g.hom x) he
  refine he'.trans ?_
  change ((H f q).map (scalarToPower f I F m _)).hom (included f I F q k x) = 0
  rw [hx, map_zero]

variable (μ : Multiplication f I F) [Module (reesAlgebra I) (gradedCohomology f I F q)]

private theorem upper_bound
    (hfinite : Module.Finite (reesAlgebra I) (gradedCohomology f I F q))
    (hact : ∀ r k (a : (I ^ r : Ideal A)) (x : piece f I F q k),
      monomial I r a • DirectSum.of (fun k => piece f I F q k) k x =
        DirectSum.of (fun k => piece f I F q k) (r + k) (((H f q).map (μ.map r k a)).hom x)) :
    ∃ c : ℕ, ∀ m : ℕ, c ≤ m → ∀ x : piece f I F q m,
      included f I F q m x ∈ (I ^ (m - c) : Ideal A) • (⊤ : Submodule A ((H f q).obj F)) := by
  classical
  have hfg := hfinite.fg_top
  obtain ⟨c, s, hs, hc⟩ := exists_support_bound (I := I) (V := fun k => ↥(piece f I F q k)) _ hfg
  refine ⟨c, ?_⟩
  intro m _ x
  let V (k : ℕ) := ↥(piece f I F q k)
  let Q := (I ^ (m - c) : Ideal A) • (⊤ : Submodule A ((H f q).obj F))
  let p := ((included f I F q m).comp
    (DirectSum.component A ℕ (fun k => ↥(piece f I F q k)) m)).toAddMonoidHom
  have hz : DirectSum.of (fun k => piece f I F q k) m x ∈
      Submodule.span (reesAlgebra I) (↑s : Set (gradedCohomology f I F q)) := by rw [hs]; trivial
  have hp := span_map_mem p Q.toAddSubgroup hz (fun y hy b => by
    apply smul_mem_of_monomials p Q.toAddSubgroup b y
    intro k hk r a
    rw [hact]
    by_cases hm : m = r + k
    · subst m
      change included f I F q (r + k) ((DirectSum.of V (r + k) (((H f q).map (μ.map r k a)).hom (y k))) (r + k)) ∈ Q
      rw [DirectSum.of_eq_same, included_mul]
      exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right (by have := hc y hy k hk; omega) a.2)
        Submodule.mem_top
    · change included f I F q m ((DirectSum.of V (r + k) (((H f q).map (μ.map r k a)).hom (y k))) m) ∈ Q
      rw [DirectSum.of_eq_of_ne _ _ _ hm, map_zero]
      exact Q.zero_mem)
  change included f I F q m ((DirectSum.of V m x) m) ∈ Q at hp
  rwa [DirectSum.of_eq_same] at hp

private theorem kernel_transition [IsNoetherianRing A]
    (hfinite : Module.Finite (reesAlgebra I) (gradedCohomology f I F q))
    (hact : ∀ r k (a : (I ^ r : Ideal A)) (x : piece f I F q k),
      monomial I r a • DirectSum.of (fun k => piece f I F q k) k x =
        DirectSum.of (fun k => piece f I F q k) (r + k) (((H f q).map (μ.map r k a)).hom x)) :
    ∃ c : ℕ, ∀ (m l : ℕ) (h : m ≤ l), m + c ≤ l → ∀ x : piece f I F q l,
      included f I F q l x = 0 → restricted f I F q h x = 0 := by
  classical
  let E := gradedCohomology f I F q
  let V (k : ℕ) := ↥(piece f I F q k)
  let p (k : ℕ) := ((included f I F q k).comp (DirectSum.component A ℕ V k)).toAddMonoidHom
  let D : Submodule (reesAlgebra I) E :=
    { carrier := {z | ∀ k, p k z = 0}
      zero_mem' := fun k => map_zero (p k)
      add_mem' := by
        intro x y hx hy k
        rw [map_add, hx k, hy k, add_zero]
      smul_mem' := by
        intro b z hz k
        change p k (b • z) ∈ (⊥ : AddSubgroup ((H f q).obj F))
        apply smul_mem_of_monomials (p k) ⊥ b z
        intro i hi r a
        rw [hact]
        change included f I F q k ((DirectSum.of V (r + i) _) k) = 0
        by_cases hk : k = r + i
        · subst k
          rw [DirectSum.of_eq_same, included_mul, show included f I F q i (z i) = 0 from hz i,
            smul_zero]
        · rw [DirectSum.of_eq_of_ne _ _ _ hk, map_zero] }
  let _ := hfinite
  obtain ⟨c, s, hs, hc⟩ := exists_support_bound D (IsNoetherian.noetherian D)
  refine ⟨c, ?_⟩
  intro m l h hl x hx
  let P := ((restricted f I F q h).comp (DirectSum.component A ℕ V l)).toAddMonoidHom
  have hz : DirectSum.of V l x ∈ Submodule.span (reesAlgebra I) (↑s : Set E) := by
    rw [hs]
    intro k
    change included f I F q k ((DirectSum.of V l x) k) = 0
    by_cases hk : k = l
    · subst k
      rwa [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hk, map_zero]
  have hp := span_map_mem P ⊥ hz (fun y hy b => by
    have hyD : y ∈ D := by rw [← hs]; exact Submodule.subset_span hy
    apply smul_mem_of_monomials P ⊥ b y
    intro k hk r a
    rw [hact]
    change restricted f I F q h ((DirectSum.of V (r + k) _) l) = 0
    by_cases he : l = r + k
    · subst l
      rw [DirectSum.of_eq_same]
      exact restricted_mul f I F q μ r k m a (by have := hc y hy k hk; omega) h _ (hyD k)
    · rw [DirectSum.of_eq_of_ne _ _ _ he, map_zero])
  change restricted f I F q h ((DirectSum.of V l x) l) = 0 at hp
  rwa [DirectSum.of_eq_same] at hp

end Bounds

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false in
/-- Cohomological adic bounds derived conditionally from the frozen Rees results. -/
theorem adicFiltration_conditional (hAll : finiteCohomologyType.{u})
    (hMultiplication : multiplicationType.{u}) (hSheaf : reesSheafType.{u}) :
    adicFiltrationType.{u} := by
  intro A _ X f _ I F hF j
  obtain ⟨μ⟩ := hMultiplication f I F
  obtain ⟨G⟩ := hSheaf f I F hF μ
  obtain ⟨_, e, _, hfinite, hact⟩ := hAll f I F hF μ G j
  obtain ⟨_, e', _, hfinite', hact'⟩ := hAll f I F hF μ G (j + 1)
  let _ : Module (reesAlgebra I) (gradedCohomology f I F j) := e.module (ring I)
  let _ : Module (reesAlgebra I) (gradedCohomology f I F (j + 1)) := e'.module (ring I)
  obtain ⟨c₀, hc₀⟩ := upper_bound f I F j μ hfinite hact
  obtain ⟨c₁, hc₁⟩ := kernel_transition f I F (j + 1) μ hfinite' hact'
  obtain ⟨iso, hT⟩ := DerivedSchemeSections.cohomologyLongExact.2.2 f ⊤
  let T := Specs.SchemeFoundations.DerivedSchemeSections.transportSystem
    (rightSystem (DerivedSchemeSections.sections (⊤ : X.Opens) ⋙ DerivedSchemeSections.baseScalars f ⊤))
    (baseCohomologyValue f ⊤) iso
  have hT : IsCohomological T := hT
  let δ (m : ℕ) := T.δ (quotientSequence_exact f I F m) j
  have hkernel (m : ℕ) :
      (included f I F j m).range = ((H f j).map (quotientπ f I F m)).hom.ker :=
    (hT.exact₂ (quotientSequence_exact f I F m) j).exact.moduleCat_range_eq_ker
  have hrange (m : ℕ) : ((H f j).map (quotientπ f I F m)).hom.range = (δ m).hom.ker :=
    (hT.exact₃ (quotientSequence_exact f I F m) j).exact.moduleCat_range_eq_ker
  have hconnecting (m : ℕ) : (δ m).hom.range ≤ (included f I F (j + 1) m).ker :=
    (hT.exact₁ (quotientSequence_exact f I F m) j).exact.moduleCat_range_eq_ker.le
  refine ⟨max c₀ c₁, ?_, ?_, ?_⟩
  · intro m y hy
    change y ∈ ((H f j).map (quotientπ f I F m)).hom.ker
    rw [← hkernel]
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro a ha x _
      refine ⟨((H f j).map (scalarToPower f I F m ⟨a, ha⟩)).hom x, ?_⟩
      have e := congrArg (fun g => (H f j).map g) (scalarToPower_ι f I F m ⟨a, ha⟩)
      rw [Functor.map_comp] at e
      exact (congrArg (fun g : (H f j).obj F ⟶ (H f j).obj F => g.hom x) e).trans
        (cohomology_scalar f F j a x)
    · exact fun a b ha hb => (included f I F j m).range.add_mem ha hb
  · intro m hm y hy
    change y ∈ ((H f j).map (quotientπ f I F m)).hom.ker at hy
    rw [← hkernel] at hy
    obtain ⟨x, rfl⟩ := hy
    exact (Submodule.smul_mono_left (Ideal.pow_le_pow_right
      (Nat.sub_le_sub_left (le_max_left c₀ c₁) m))) (hc₀ m ((le_max_left c₀ c₁).trans hm) x)
  · intro m l h hl
    change ((H f j).map (quotientTransition f I F h)).hom.range =
      ((H f j).map (quotientπ f I F m)).hom.range
    apply le_antisymm
    · rw [hrange]
      rintro _ ⟨x, rfl⟩
      have hδ := hT.naturality (quotientSequence_exact f I F l)
        (quotientSequence_exact f I F m) (sequenceTransition f I F h) j
      have he := congrArg (fun g : (H f j).obj (quotient f I F l) ⟶
        (H f (j + 1)).obj (power f I F m) => g.hom x) hδ
      exact he.trans (hc₁ m l h (by have := le_max_right c₀ c₁; omega) _ (hconnecting l ⟨x, rfl⟩))
    · rintro _ ⟨x, rfl⟩
      refine ⟨((H f j).map (quotientπ f I F l)).hom x, ?_⟩
      have he := congrArg (fun g => (H f j).map g) (quotientπ_transition f I F h)
      rw [Functor.map_comp] at he
      exact congrArg (fun g : (H f j).obj F ⟶ (H f j).obj (quotient f I F m) => g.hom x) he

end SchemeFoundations.CohomologyAdicFiltration

universe v8_closure_540b5ef37edd4d2b_u0
theorem _root_.«SchemeFoundations».«CohomologyAdicFiltration».«adicFiltration» : _root_.«Specs».«SchemeFoundations».«CohomologyAdicFiltration».«adicFiltrationType».{v8_closure_540b5ef37edd4d2b_u0} :=
  @_root_.«SchemeFoundations».«CohomologyAdicFiltration».«adicFiltration_conditional».{v8_closure_540b5ef37edd4d2b_u0} (@_root_.«SchemeFoundations».«ReesCohomologyFiniteness».«finiteCohomology».{v8_closure_540b5ef37edd4d2b_u0}) (@_root_.«SchemeFoundations».«ReesCohomologyFiniteness».«multiplication».{v8_closure_540b5ef37edd4d2b_u0}) (@_root_.«SchemeFoundations».«ReesCohomologyFiniteness».«reesSheaf».{v8_closure_540b5ef37edd4d2b_u0})
