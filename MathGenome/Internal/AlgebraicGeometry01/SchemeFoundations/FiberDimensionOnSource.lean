import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiberDimensionOnSource
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DimensionAtPointComponents
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.TensorProduct.MvPolynomial

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open SchemeFoundations.DimensionAtPointComponents
open scoped TensorProduct

namespace SchemeFoundations.FiberDimensionOnSource

universe u

noncomputable section

/-- The dimension at a point of a fibre is attained on an open neighbourhood and
has a finite natural value. -/
theorem finiteFiberDimensionAt {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) : ∃ d : ℕ, f.fiberDimensionAt x = (d : WithBot ℕ∞) := by
  let z := f.asFiber x
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
  let g := f.fiberToSpecResidueField (f x)
  have : LocallyOfFiniteType g := by
    change LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField (f x)))
    infer_instance
  obtain ⟨d, _, _, _, hd, _⟩ := @dimensionAtComponents _ _ _ g ‹LocallyOfFiniteType g› U hU ⟨z, hxU⟩
  exact ⟨d, hd⟩

private theorem dimensionAt_le_of_mem {X : Scheme.{u}} {x : X}
    {U : X.Opens} (hx : x ∈ U) : X.dimensionAt x ≤ topologicalKrullDim U :=
  iInf_le _ (⟨U, hx⟩ : {V : X.Opens // x ∈ V})

private theorem dimensionAt_le_dim {X : Scheme.{u}} (x : X) :
    X.dimensionAt x ≤ topologicalKrullDim X :=
  (dimensionAt_le_of_mem (Opens.mem_top x)).trans (topologicalKrullDim_subspace_le _ _)

private abbrev fiberMap {U X S : Scheme.{u}} (i : U ⟶ X) (f : X ⟶ S) (s : S) :
    (i ≫ f).fiber s ⟶ f.fiber s :=
  pullback.map _ _ _ _ i (𝟙 _) (𝟙 _) (by simp) (by simp)

private theorem fiberMap_ι {U X S : Scheme.{u}} (i : U ⟶ X) (f : X ⟶ S) (s : S) :
    fiberMap i f s ≫ f.fiberι s = (i ≫ f).fiberι s ≫ i := by
  simp [fiberMap, Scheme.Hom.fiberι, Scheme.Hom.fiber]

private theorem fiberMap_isPullback {U X S : Scheme.{u}} (i : U ⟶ X) (f : X ⟶ S)
    (s : S) : IsPullback (fiberMap i f s) ((i ≫ f).fiberι s) (f.fiberι s) i := by
  have h₂ : fiberMap i f s ≫ f.fiberToSpecResidueField s =
      (i ≫ f).fiberToSpecResidueField s := by
    simp [fiberMap, Scheme.Hom.fiberToSpecResidueField, Scheme.Hom.fiber]
  apply IsPullback.of_right _ (fiberMap_ι i f s)
    (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip
  change IsPullback (fiberMap i f s ≫ f.fiberToSpecResidueField s) _ _ _
  rw [h₂]
  exact (IsPullback.of_hasPullback (i ≫ f) (S.fromSpecResidueField s)).flip

private theorem fiberDimensionAt_open_source {U X S : Scheme.{u}} (i : U ⟶ X)
    [IsOpenImmersion i] (f : X ⟶ S) (x : U) :
    (i ≫ f).fiberDimensionAt x = f.fiberDimensionAt (i x) := by
  let s := f (i x)
  let j := fiberMap i f s
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (fiberMap_isPullback i f s).flip
      inferInstance
  have hpt : j ((i ≫ f).asFiber x) = f.asFiber (i x) := by
    apply (f.fiberι s).isEmbedding.injective
    calc
      f.fiberι s (j ((i ≫ f).asFiber x)) = i ((i ≫ f).fiberι s ((i ≫ f).asFiber x)) :=
        congrFun (congrArg (fun h : (i ≫ f).fiber s ⟶ X => (h : _ → _))
          (fiberMap_ι i f s)) _
      _ = i x := congrArg i ((i ≫ f).fiberι_asFiber x)
      _ = _ := (f.fiberι_asFiber (i x)).symm
  exact (dimensionAtOpenImmersion j _).trans (congrArg _ hpt)

private theorem fiberDimensionAt_open_target {X U S : Scheme.{u}} (f : X ⟶ U)
    (i : U ⟶ S) [IsOpenImmersion i] (x : X) :
    (f ≫ i).fiberDimensionAt x = f.fiberDimensionAt x := by
  have H : IsPullback (𝟙 X) f (f ≫ i) i := .of_horiz_isIso_mono ⟨by simp⟩
  let h := isPullback_fiberToSpecResidueField_of_isPullback H (f x)
  let j : f.fiber (f x) ⟶ (f ≫ i).fiber (i (f x)) :=
    pullback.map f (U.fromSpecResidueField (f x)) (f ≫ i) (S.fromSpecResidueField (i (f x)))
      (𝟙 X) (Spec.map (i.residueFieldMap (f x))) i H.w.symm (by simp)
  change IsPullback j _ _ _ at h
  have : IsIso j := h.isIso_fst_of_isIso
  have hpt : j (f.asFiber x) = (f ≫ i).asFiber x := by
    apply ((f ≫ i).fiberι (i (f x))).isEmbedding.injective
    have hj : j ≫ (f ≫ i).fiberι (i (f x)) = f.fiberι (f x) := by
      change pullback.map _ _ _ _ (𝟙 X) _ _ _ _ ≫ pullback.fst _ _ = pullback.fst _ _
      simp
    calc
      _ = f.fiberι (f x) (f.asFiber x) := congrFun (congrArg
        (fun h : f.fiber (f x) ⟶ X => (h : _ → _)) hj) _
      _ = x := f.fiberι_asFiber x
      _ = _ := ((f ≫ i).fiberι_asFiber x).symm
  exact ((dimensionAtOpenImmersion j _).trans (congrArg _ hpt)).symm

private theorem fiberDimensionAt_of_comm {U V X S : Scheme.{u}}
    {g : U ⟶ V} {i : U ⟶ X} {j : V ⟶ S} {f : X ⟶ S}
    [IsOpenImmersion i] [IsOpenImmersion j] (h : g ≫ j = i ≫ f) (x : U) :
    g.fiberDimensionAt x = f.fiberDimensionAt (i x) := by
  rw [← fiberDimensionAt_open_target g j, h, fiberDimensionAt_open_source]

attribute [local instance] specializationOrder in
/-- A map with discrete fibres sends strict specialization chains to strict
specialization chains. The specialization orders compute dimension by sobriety. -/
private theorem krullDim_le_of_discrete_fibers {X Y : Scheme.{u}} (g : X ⟶ Y)
    (hg : ∀ y : Y, _root_.IsDiscrete (g ⁻¹' {y})) :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [topologicalKrullDim, topologicalKrullDim,
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  refine Order.krullDim_le_of_strictMono g fun a b hab ↦ ?_
  have h : b ⤳ a := hab.le
  have hm : g b ⤳ g a := h.map g.continuous
  refine lt_of_le_of_ne hm fun e ↦ ?_
  let a' : g ⁻¹' {g b} := ⟨a, e⟩
  let b' : g ⁻¹' {g b} := ⟨b, rfl⟩
  have : DiscreteTopology (g ⁻¹' {g b}) := isDiscrete_iff_discreteTopology.mp (hg (g b))
  have hh : b' ⤳ a' := (IsInducing.subtypeVal.specializes_iff (x := b') (y := a')).mp h
  have hh' := hh.mem_closure
  rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hh'
  have heq : b' = a' := hh'.symm
  exact hab.ne (congrArg Subtype.val heq.symm)

private theorem isIso_residueFieldMap_of_preimmersion {X Y : Scheme.{u}}
    (i : X ⟶ Y) [IsPreimmersion i] (x : X) : IsIso (i.residueFieldMap x) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨(i.residueFieldMap x).hom.injective, ?_⟩
  have hs : Function.Surjective (i.stalkMap x ≫ X.residue x) :=
    (X.residue_surjective x).comp (i.stalkMap_surjective x)
  rw [← Scheme.residue_residueFieldMap] at hs
  intro r
  obtain ⟨a, ha⟩ := hs r
  exact ⟨Y.residue (i x) a, ha⟩

private theorem quasiFiniteAt_of_pullback_preimmersion {P X Y Z : Scheme.{u}}
    {j : P ⟶ X} {g' : P ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ Z}
    (pb : IsPullback j g' g i) [IsPreimmersion i] [LocallyQuasiFinite g']
    [LocallyOfFiniteType g] (x : P) : g.QuasiFiniteAt (j x) := by
  have : LocallyOfFiniteType g' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) pb inferInstance
  let y := g' x
  have : IsIso (i.residueFieldMap y) := isIso_residueFieldMap_of_preimmersion i y
  let m : g'.fiber y ⟶ g.fiber (i y) :=
    pullback.map _ _ _ _ j (Spec.map (i.residueFieldMap y)) i pb.w.symm (by simp)
  have hm : IsIso m := (isPullback_fiberToSpecResidueField_of_isPullback pb y).isIso_fst_of_isIso
  have hxy : g (j x) = i y :=
    congrFun (congrArg (fun t : P ⟶ Z => (t : P → Z)) pb.w) x
  have hopen : IsOpen ({m (g'.asFiber x)} : Set (g.fiber (i y))) := by
    have ho := (g'.quasiFiniteAt x).isClopen_singleton_asFiber.isOpen
    simpa only [Set.image_singleton] using m.isOpenEmbedding.isOpenMap _ ho
  have hpt : g.fiberι (i y) (m (g'.asFiber x)) = j x := by
    have hcomp : m ≫ g.fiberι (i y) = g'.fiberι y ≫ j := by
      simp [m, Scheme.Hom.fiberι, Scheme.Hom.fiber]
    change (m ≫ g.fiberι (i y)) (g'.asFiber x) = _
    rw [hcomp, Scheme.Hom.comp_apply, g'.fiberι_asFiber]
  have transport (s : Z) (e : g (j x) = s) :
      IsOpen ({(g.fiberHomeo s).symm ⟨j x, e⟩} : Set (g.fiber s)) := by
    obtain rfl : s = i y := e.symm.trans hxy
    have hp : (g.fiberHomeo (i y)).symm ⟨j x, e⟩ = m (g'.asFiber x) := by
      apply (g.fiberι (i y)).isEmbedding.injective
      rw [g.fiberι_fiberHomeo_symm, hpt]
    rwa [hp]
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (transport _ rfl)

private theorem fiberDimensionAt_comp_le {X Y S : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ S)
    [LocallyQuasiFinite g] (x : X) :
    (g ≫ h).fiberDimensionAt x ≤ topologicalKrullDim (h.fiber (h (g x))) := by
  let s := h (g x)
  let m := fiberMap g h s
  have : LocallyQuasiFinite m :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) (fiberMap_isPullback g h s).flip
      inferInstance
  exact (dimensionAt_le_dim ((g ≫ h).asFiber x)).trans
    (krullDim_le_of_discrete_fibers m m.isDiscrete_preimage_singleton)

open Algebra.TensorProduct

private abbrev specAlg (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))

private abbrev specRing {R B : Type u} [CommRing R] [CommRing B] (f : R →+* B) :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom f)

private theorem specRing_comp {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    (f : R →+* B) (g : B →+* C) : specRing (g.comp f) = specRing g ≫ specRing f := by
  rw [specRing, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem dim_fiber_specAlg (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (p : PrimeSpectrum R) :
    topologicalKrullDim ((specAlg R B).fiber p) = ringKrullDim (p.asIdeal.Fiber B) := by
  let e := Arrow.leftFunc.mapIso (Spec.fiberToSpecResidueFieldIso R B p)
  exact (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

private theorem ringKrullDim_polynomial (K : Type u) [Field K] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) K) = (n : WithBot ℕ∞) := by
  simp [ringKrullDim_eq_zero_of_field]

private theorem ringKrullDim_le_of_finite_injective {R B : Type u} [CommRing R] [CommRing B]
    (f : R →+* B) (hf : f.Finite) (hi : Function.Injective f) :
    ringKrullDim R ≤ ringKrullDim B := by
  let : Algebra R B := f.toAlgebra
  have hmap : algebraMap R B = f := rfl
  have : Module.Finite R B := RingHom.finite_algebraMap.mp (hmap ▸ hf)
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr (hmap ▸ hi)
  refine iSup_le fun l ↦ ?_
  obtain ⟨q, hq⟩ := (Ideal.nonempty_primesOver (R := R) (S := B) l.head.asIdeal)
  let : q.IsPrime := hq.1
  let : q.LiesOver l.head.asIdeal := hq.2
  obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l q
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

/-- A finite fibre normalization can be lifted after scaling each coordinate by
a nonzero element of the residue field. -/
private theorem exists_finite_fiber_evaluation (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.FiniteType R B] (p : PrimeSpectrum R)
    [Nontrivial (p.asIdeal.Fiber B)] :
    ∃ (n : ℕ) (b : Fin n → B),
      (n : WithBot ℕ∞) ≤ ringKrullDim (p.asIdeal.Fiber B) ∧
      (MvPolynomial.aeval (R := p.asIdeal.ResidueField)
        (fun i ↦ (1 ⊗ₜ[R] b i : p.asIdeal.Fiber B))).Finite := by
  let K := p.asIdeal.ResidueField
  let C := p.asIdeal.Fiber B
  obtain ⟨n, φ, hφi, hφf⟩ := exists_finite_inj_algHom_of_fg K C
  choose a ha b hb using fun i : Fin n ↦
    Ideal.Fiber.exists_smul_eq_one_tmul p.asIdeal (φ (MvPolynomial.X i))
  let e : MvPolynomial (Fin n) K →ₐ[K] C := MvPolynomial.aeval (fun i ↦ 1 ⊗ₜ[R] b i)
  let ψ : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.C ((algebraMap R K (a i))⁻¹) * MvPolynomial.X i)
  have hφ : e.comp ψ = φ := by
    ext i
    change e (ψ (MvPolynomial.X i)) = φ (MvPolynomial.X i)
    simp only [ψ, MvPolynomial.aeval_X, map_mul, MvPolynomial.algHom_C, e]
    rw [← hb i, Algebra.smul_def, IsScalarTower.algebraMap_apply R K (p.asIdeal.Fiber B),
      ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (fun h ↦ ha i (Ideal.algebraMap_residueField_eq_zero.mp h)), map_one, one_mul]
  refine ⟨n, b, ?_, AlgHom.Finite.of_comp_finite (hφ.symm ▸ hφf)⟩
  rw [← ringKrullDim_polynomial K n]
  exact ringKrullDim_le_of_finite_injective φ.toRingHom hφf hφi


private abbrev tensorFiberι (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (p : PrimeSpectrum R) : Spec (CommRingCat.of (p.asIdeal.Fiber B)) ⟶ Spec (.of B) :=
  specRing (includeRight (R := R) (A := p.asIdeal.ResidueField) (B := B)).toRingHom

private theorem tensorFiber_isPullback (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (p : PrimeSpectrum R) :
    IsPullback (tensorFiberι R B p) (specAlg p.asIdeal.ResidueField (p.asIdeal.Fiber B))
      (specAlg R B) (specAlg R p.asIdeal.ResidueField) :=
  ((CommRingCat.isPushout_tensorProduct R p.asIdeal.ResidueField B).op.flip.map
    Scheme.Spec).flip

private theorem tensorFiberι_isPreimmersion (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (p : PrimeSpectrum R) : IsPreimmersion (tensorFiberι R B p) := by
  have h : IsPreimmersion (specAlg R p.asIdeal.ResidueField) :=
    IsPreimmersion.mk_SpecMap (IsEmbedding.of_subsingleton _)
      p.asIdeal.surjectiveOnStalks_residueField
  exact MorphismProperty.of_isPullback (P := @IsPreimmersion) (tensorFiber_isPullback R B p).flip h

private def tensorFiberMap {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (p : PrimeSpectrum R) (v : C →ₐ[R] B) :
    p.asIdeal.Fiber C →ₐ[p.asIdeal.ResidueField] p.asIdeal.Fiber B :=
  Algebra.TensorProduct.map (.id _ _) v

private theorem tensorFiberMap_isPullback {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (p : PrimeSpectrum R) (v : C →ₐ[R] B) :
    IsPullback (tensorFiberι R B p) (specRing (tensorFiberMap p v).toRingHom)
      (specRing v.toRingHom) (tensorFiberι R C p) := by
  have h₁ : specRing (tensorFiberMap p v).toRingHom ≫ tensorFiberι R C p =
      tensorFiberι R B p ≫ specRing v.toRingHom := by
    simp only [tensorFiberι, ← specRing_comp]
    congr 1
  have h₂ : specRing (tensorFiberMap p v).toRingHom ≫
      specAlg p.asIdeal.ResidueField (p.asIdeal.Fiber C) =
      specAlg p.asIdeal.ResidueField (p.asIdeal.Fiber B) := by
    change specRing (tensorFiberMap p v).toRingHom ≫ specRing (algebraMap _ _) = specRing _
    rw [← specRing_comp]
    apply congrArg specRing
    exact RingHom.ext (fun a ↦ (tensorFiberMap p v).commutes a)
  have h₃ : specRing v.toRingHom ≫ specAlg R C = specAlg R B := by
    change specRing v.toRingHom ≫ specRing (algebraMap _ _) = specRing _
    rw [← specRing_comp]
    apply congrArg specRing
    exact RingHom.ext (fun a ↦ v.commutes a)
  refine (IsPullback.of_right ?_ h₁ (tensorFiber_isPullback R C p).flip).flip
  rw [h₂, h₃]
  exact (tensorFiber_isPullback R B p).flip

private theorem tensorFiberMap_aeval {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {n : ℕ} (p : PrimeSpectrum R) (b : Fin n → B) :
    (tensorFiberMap p (MvPolynomial.aeval b)).comp
      (MvPolynomial.algebraTensorAlgEquiv R p.asIdeal.ResidueField).symm.toAlgHom =
      MvPolynomial.aeval (fun i ↦ (1 ⊗ₜ[R] b i : p.asIdeal.Fiber B)) := by
  ext i
  simp [tensorFiberMap]

private theorem affinePolynomial_fiber_dim (R : Type u) [CommRing R] (n : ℕ)
    (p : PrimeSpectrum R) :
    topologicalKrullDim ((specAlg R (MvPolynomial (Fin n) R)).fiber p) = (n : WithBot ℕ∞) := by
  rw [dim_fiber_specAlg]
  exact (MvPolynomial.algebraTensorAlgEquiv R p.asIdeal.ResidueField).toRingEquiv.ringKrullDim.trans
    (ringKrullDim_polynomial _ n)
/-- When the fibre over the chosen point has bounded dimension, normalization
gives a map to affine space whose quasi-finite locus supplies the neighbourhood. -/
private theorem affine_open_bounded_fiberDimension (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.FiniteType R B] (x : Spec (.of B)) (d : ℕ)
    (hd : topologicalKrullDim ((specAlg R B).fiber (specAlg R B x)) ≤ (d : WithBot ℕ∞)) :
    ∃ V : (Spec (.of B)).Opens, x ∈ V ∧
      ∀ y ∈ V, (specAlg R B).fiberDimensionAt y ≤ (d : WithBot ℕ∞) := by
  let f := specAlg R B
  let p : PrimeSpectrum R := f x
  have : p.asIdeal.IsPrime := p.isPrime
  have hx : (PrimeSpectrum.comap (algebraMap R B)) x ∈ ({p} : Set (PrimeSpectrum R)) := rfl
  let x' := PrimeSpectrum.preimageEquivFiber R B p ⟨x, hx⟩
  have hxx : tensorFiberι R B p x' = x := by
    exact congrArg Subtype.val ((PrimeSpectrum.preimageEquivFiber R B p).symm_apply_apply ⟨x, hx⟩)
  have : Nontrivial (p.asIdeal.Fiber B) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨x'⟩
  obtain ⟨n, b, hdim, hb⟩ := exists_finite_fiber_evaluation R B p
  let C := MvPolynomial (Fin n) R
  let v : C →ₐ[R] B := MvPolynomial.aeval b
  let g := specRing v.toRingHom
  let h := specAlg R C
  have hfac : g ≫ h = f := by
    change specRing v.toRingHom ≫ specRing (algebraMap R C) = specRing (algebraMap R B)
    rw [← specRing_comp]
    apply congrArg specRing
    exact RingHom.ext (fun a ↦ v.commutes a)
  have : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (g ≫ h) := hfac.symm ▸ ‹LocallyOfFiniteType f›
  have : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g h
  let g' := specRing (tensorFiberMap p v).toRingHom
  have hfinite : (tensorFiberMap p v).Finite :=
    AlgHom.Finite.of_comp_finite ((tensorFiberMap_aeval p b).symm ▸ hb)
  have : IsFinite g' := (IsFinite.SpecMap_iff _).mpr hfinite
  have : IsPreimmersion (tensorFiberι R C p) := tensorFiberι_isPreimmersion R C p
  have hq : g.QuasiFiniteAt x := hxx ▸
    quasiFiniteAt_of_pullback_preimmersion (tensorFiberMap_isPullback p v) x'
  refine ⟨g.quasiFiniteLocus, hq, fun y hy ↦ ?_⟩
  let i := g.quasiFiniteLocus.ι
  let z : g.quasiFiniteLocus := ⟨y, hy⟩
  have hz : (i ≫ f).fiberDimensionAt z = f.fiberDimensionAt y :=
    fiberDimensionAt_open_source i f z
  rw [← hz, ← hfac, ← Category.assoc]
  refine (fiberDimensionAt_comp_le (i ≫ g) h z).trans ?_
  exact (affinePolynomial_fiber_dim R n (h ((i ≫ g) z))).trans_le
    (hdim.trans ((dim_fiber_specAlg R B p).symm ▸ hd))

private theorem exists_fiber_neighborhood_dimension_eq {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) :
    ∃ W : (f.fiber (f x)).Opens, f.asFiber x ∈ W ∧
      topologicalKrullDim W = f.fiberDimensionAt x := by
  let z := f.asFiber x
  obtain ⟨T, hT, hzT, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
  let q := f.fiberToSpecResidueField (f x)
  have hq : LocallyOfFiniteType q := by
    change LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField (f x)))
    infer_instance
  obtain ⟨n, _, r, _, hd, _, _, hz, hr, _⟩ :=
    @dimensionAtComponents _ _ _ q hq T hT ⟨z, hzT⟩
  let V := T.toScheme.basicOpen r
  let W := T.ι ''ᵁ V
  let e := (T.ι.isoImage V).hom.homeomorph
  refine ⟨W, T.ι.apply_mem_image_iff.mpr hz, ?_⟩
  exact (e.isHomeomorph.topologicalKrullDim_eq e).symm.trans (hr.trans hd.symm)

private theorem exists_open_neighborhood_of_affine_base {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) [LocallyOfFiniteType f] (d : ℕ) (x : X)
    (hx : f.fiberDimensionAt x ≤ (d : WithBot ℕ∞)) :
    ∃ V : X.Opens, x ∈ V ∧ ∀ y ∈ V, f.fiberDimensionAt y ≤ (d : WithBot ℕ∞) := by
  obtain ⟨W, hxW, hW⟩ := exists_fiber_neighborhood_dimension_eq f x
  obtain ⟨Z, hZ, hZW⟩ := (f.fiberι (f x)).isEmbedding.isInducing.isOpen_iff.mp W.2
  have hxZ : x ∈ Z := by
    have h : f.asFiber x ∈ (f.fiberι (f x)) ⁻¹' Z := hZW ▸ hxW
    rwa [Set.mem_preimage, f.fiberι_asFiber] at h
  obtain ⟨U, hU, hxU, hUZ⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⟨Z, hZ⟩ : X.Opens)) hxZ
  let i := hU.fromSpec
  obtain ⟨y, hy⟩ : x ∈ Set.range i := hU.range_fromSpec.symm ▸ hxU
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (i ≫ f)
  let B := Γ(X, U)
  let : Algebra R B := φ.hom.toAlgebra
  have he : specAlg R B = i ≫ f := hφ
  have hi : LocallyOfFiniteType (i ≫ f) := by
    change LocallyOfFiniteType (hU.fromSpec ≫ f)
    infer_instance
  have hf : LocallyOfFiniteType (Spec.map φ) := hφ.symm ▸ hi
  have : Algebra.FiniteType R B :=
    RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hf)
  let j := fiberMap i f (f x)
  have hj : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (fiberMap_isPullback i f (f x)).flip
      (inferInstanceAs (IsOpenImmersion hU.fromSpec))
  have hjW (z : (i ≫ f).fiber (f x)) : j z ∈ W := by
    have hjz : j z ∈ (f.fiberι (f x)) ⁻¹' Z := by
      change (fiberMap i f (f x) ≫ f.fiberι (f x)) z ∈ Z
      rw [fiberMap_ι, Scheme.Hom.comp_apply]
      apply hUZ
      apply hU.range_fromSpec.le
      exact ⟨_, rfl⟩
    exact Eq.mp (congrArg (fun A : Set (f.fiber (f x)) ↦ j z ∈ A) hZW) hjz
  have hdim : topologicalKrullDim ((i ≫ f).fiber (f x)) ≤ (d : WithBot ℕ∞) :=
    (j.isOpenEmbedding.isInducing.codRestrict hjW).topologicalKrullDim_le.trans (hW.le.trans hx)
  have hdim' : topologicalKrullDim ((specAlg R B).fiber (specAlg R B y)) ≤ (d : WithBot ℕ∞) := by
    rw [he, Scheme.Hom.comp_apply, hy]
    exact hdim
  obtain ⟨V, hyV, hV⟩ := affine_open_bounded_fiberDimension R B y d hdim'
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  refine ⟨i ''ᵁ V, hy ▸ i.apply_mem_image_iff.mpr hyV, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  change f.fiberDimensionAt (i w) ≤ _
  rw [← fiberDimensionAt_open_source i f w, ← he]
  exact hV w hw

/-- Fibre dimension at a source point is upper semicontinuous for every locally
finite type morphism of schemes. -/
theorem isOpen_fiberDimensionAt_le {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (d : ℕ) :
    IsOpen {x : X | f.fiberDimensionAt x ≤ (d : WithBot ℕ∞)} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨a, s, hs⟩ := S.affineCover.exists_eq (f x)
  let j := S.affineCover.f a
  obtain ⟨y, hy, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := j) x s hs.symm
  let i := pullback.fst f j
  let g := pullback.snd f j
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (S.affineCover.f a))
  have : IsOpenImmersion i := by dsimp [i]; infer_instance
  have : LocallyOfFiniteType g := by dsimp [g]; infer_instance
  have hcomm : g ≫ j = i ≫ f := pullback.condition.symm
  have hdim (w : ↥(pullback f j)) : g.fiberDimensionAt w = f.fiberDimensionAt (i w) :=
    fiberDimensionAt_of_comm hcomm w
  have hy' : g.fiberDimensionAt y ≤ (d : WithBot ℕ∞) := by
    rw [hdim]
    change f.fiberDimensionAt (pullback.fst f j y) ≤ _
    rwa [hy]
  obtain ⟨V, hyV, hV⟩ :=
    @exists_open_neighborhood_of_affine_base _ _ g ‹LocallyOfFiniteType g› d y hy'
  refine ⟨i ''ᵁ V, ?_, (i ''ᵁ V).2, hy ▸ i.apply_mem_image_iff.mpr hyV⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (hdim w).symm.trans_le (hV w hw)
end

end SchemeFoundations.FiberDimensionOnSource
