import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactDatumFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactRootDatum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.TransportLieRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.MaximalToriConjugate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality

set_option linter.style.haveILetI false

open scoped ContDiff Manifold TensorProduct

namespace GeoEleven.D02.CompactDatumFunctor

open Specs.GeoEleven
open Specs.GeoEleven.D02.CompactDatumFunctor
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.Complexification (space ofReal)
open Specs.GeoEleven.C05.ComplexLieBaseChange (map mapEquiv)
open Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open Specs.GeoEleven.PeriodNormalization
open Specs.GeoEleven.CharacterDefs
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open IntegralRootDatum

noncomputable section

local notation "𝔡" L => LieAlgebra.derivedSeries ℝ L 1
local notation "ζ" => ((2 * (Real.pi : ℂ)) * Complex.I)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem markingExists : markingExistsType := by
  classical
  intro E G _ _ _ _ _ _ _ _ _ _ _ _
  intro T hT
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨A, hA, atlas, grp, emb, e, he, core, ρ, _, c, a, p, datum, r, hΛ,
    hp, _, ha, _, hroots, hmatch, hspan, hker, _⟩ :=
    C05.CompactRootDatum.compactRootDatum (V := E) (G := G) T hT
  obtain ⟨A', hA', _, _, _, _, hmax, _⟩ :=
    C05.AdjointWeights.adjointWeights (E := E) (G := G) T hT
  have hAA : A' = A := SetLike.coe_injective (hA'.trans hA.symm)
  subst A'
  obtain ⟨_, _, _, _, _, _, _, hss⟩ :=
    C05.CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := E) (G := G)
  let U : Submodule ℝ E := A.toSubmodule
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  letI : ChartedSpace U T := atlas
  letI : LieGroup 𝓘(ℝ, U) ∞ T := grp
  letI : SecondCountableTopology T := emb.2.secondCountableTopology
  letI : NormedAddCommGroup (space L) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ (space L) := InnerProductSpace.ofCore core.toCore
  let Λ := periodLatticeValue U T
  let W := characterWeightSpaceValue (E := U) (unitaryToRepresentation ρ)
  let R := {χ : SmoothCharacterValue U T | χ ≠ 0 ∧ W χ ≠ ⊥}
  let bFun (χ : R) : datum.roots := ⟨a χ.val, hroots.symm ▸ ⟨χ.val, χ.property, rfl⟩⟩
  have hb : Function.Bijective bFun := by
    refine ⟨fun x y h => Subtype.ext (a.injective (congrArg Subtype.val h)), ?_⟩
    intro β
    have hβ : β.val ∈ a '' R := hroots ▸ β.property
    obtain ⟨χ, hχ, heq⟩ := hβ
    exact ⟨⟨χ, hχ⟩, Subtype.ext heq⟩
  let b := Equiv.ofBijective bFun hb
  let p' : Realification Λ ≃ₗ[ℝ] U := p
  let e' : U ≃ₗ[ℝ] A := e
  let j : Realification Λ ≃ₗ[ℝ] A := p'.trans e'
  have hp' (x : Λ) : p' (toReal x) = (x : U) := by
    change p ((1 : ℝ) ⊗ₜ[ℤ] x) = _
    exact (hp 1 x).trans (one_smul ℝ (x : U))
  have hj' (x : Λ) : j (toReal x) = e' (x : U) := congrArg e' (hp' x)
  have hexp (x : U) :
      (Exponential.expValue (G := T) x : G) =
        Exponential.expValue (G := G) (e' x : L) :=
    (GeoEleven.Exponential.map_exp (E := U) (F := E) T.subtype emb.1.1 x).trans
      (congrArg (Exponential.expValue (G := G)) (he x).symm)
  have hreal (χ : SmoothCharacterValue U T) :
      realRoot (a χ) = (realCharacterValue χ).comp p'.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro q x
    have hq : q ⊗ₜ[ℤ] x = q • toReal x := by
      change q ⊗ₜ[ℤ] x = q • ((1 : ℝ) ⊗ₜ[ℤ] x)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, realRoot_toReal]
    change q • (a χ x : ℝ) = q • realCharacterValue χ (p' (toReal x))
    rw [hp', ha]
  refine ⟨Λ, inferInstance, inferInstance, ⟨{
    torus := A
    torus_eq := hA
    realify := j
    datum := datum
    lattice_injective := ?_
    periods := ?_
    semisimple := hss
    maximal_toral := hmax
    rootEquiv := b.symm.trans r
    root_eval := ?_
    coroot_eq := ?_
    coroot_span := hspan
    root_kernel := hker }⟩⟩
  · intro x y h
    exact Subtype.ext ((hp' x).symm.trans ((congrArg p' h).trans (hp' y)))
  · intro X
    obtain ⟨x, rfl⟩ := e'.surjective X
    rw [← hexp]
    constructor
    · intro h
      exact ⟨⟨x, (hΛ x).2 (T.subtype_injective h)⟩, hj' _⟩
    · rintro ⟨y, hy⟩
      have hxy := e'.injective ((hj' y).symm.trans hy)
      exact congrArg Subtype.val ((hΛ x).1 (hxy ▸ y.property))
  · intro β y
    obtain ⟨χ, rfl⟩ := b.surjective β
    change (r (b.symm (b χ))).val _ = ζ * (realRoot (a χ.val) (j.symm _) : ℂ)
    rw [b.symm_apply_apply, hreal]
    change (r χ).val _ = ζ * (realCharacterValue χ.val (p' (p'.symm _)) : ℂ)
    rw [p'.apply_symm_apply]
    exact (hmatch χ).1 y
  · intro _ β
    obtain ⟨χ, rfl⟩ := b.surjective β
    change ofReal L (j (toReal (datum.pairing (b χ)).val) : L) =
      ζ • map (𝔡 L).incl (coroot_value _ (r (b.symm (b χ))).val : space (𝔡 L))
    rw [hj', b.symm_apply_apply]
    exact (hmatch χ).2


private theorem map_subalgebra_eq {R L M : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]
    (d : L ≃ₗ⁅R⁆ M) (A : LieSubalgebra R L) (B : LieSubalgebra R M)
    (h : ∀ x, d x ∈ B ↔ x ∈ A) : A.map d.toLieHom = B := by
  ext y
  obtain ⟨x, rfl⟩ := d.surjective y
  change d x ∈ A.map d.toLieHom ↔ d x ∈ B
  rw [h, LieSubalgebra.mem_map]
  exact ⟨fun ⟨w, hw, heq⟩ => (d.injective heq) ▸ hw, fun hx => ⟨x, hx, rfl⟩⟩

section Algebra

variable {L M G H Λ Μ : Type*}
  [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
  [Group G] [Group H] [AddCommGroup Λ] [Module ℤ Λ] [AddCommGroup Μ] [Module ℤ Μ]
  {expG : L → G} {expH : M → H} {dirG : Set L} {dirH : Set M}
  (A : Marking expG dirG Λ) (B : Marking expH dirH Μ)

private def latticeMap (A : Marking expG dirG Λ) : Λ →ₗ[ℤ] A.torus :=
  (A.realify.restrictScalars ℤ).toLinearMap.comp toReal

private theorem latticeTransport (d : A.torus ≃ₗ[ℝ] B.torus)
    (h : ∀ x : A.torus, expH (d x) = 1 ↔ expG x = 1) :
    ∃ l : Λ ≃ₗ[ℤ] Μ, ∀ x, latticeMap B (l x) = d (latticeMap A x) := by
  classical
  have hA : Function.Injective (latticeMap A) := A.realify.injective.comp A.lattice_injective
  have hB : Function.Injective (latticeMap B) := B.realify.injective.comp B.lattice_injective
  have hf (x : Λ) : ∃ y, latticeMap B y = d (latticeMap A x) :=
    (B.periods _).mp ((h _).mpr ((A.periods _).mpr ⟨x, rfl⟩))
  choose f hf using hf
  let fL : Λ →+ Μ :=
    { toFun := f
      map_zero' := hB (by
        change latticeMap B (f 0) = latticeMap B 0
        rw [hf, map_zero, map_zero, map_zero])
      map_add' := fun x y => hB (by
        change latticeMap B (f (x + y)) = _
        rw [hf, map_add, map_add, map_add, hf, hf]) }
  have hbij : Function.Bijective fL := by
    constructor
    · intro x y hxy
      apply hA
      apply d.injective
      rw [← hf, ← hf]
      exact congrArg (latticeMap B) hxy
    · intro y
      obtain ⟨x, hx⟩ := (A.periods (d.symm (latticeMap B y))).mp
        ((h _).mp (by rw [d.apply_symm_apply]; exact (B.periods _).mpr ⟨y, rfl⟩))
      refine ⟨x, hB ?_⟩
      change latticeMap B (f x) = latticeMap B y
      rw [hf]
      exact (congrArg d hx).trans (d.apply_symm_apply _)
  exact ⟨(AddEquiv.ofBijective fL hbij).toIntLinearEquiv, hf⟩

private theorem zero_on_center (α : A.datum.roots) (x : A.torus)
    (hx : (x : L) ∈ LieAlgebra.center ℝ L) :
    realRoot α.val (A.realify.symm x) = 0 := by
  have hx' : (x : L) ∈ (rootKernel A.datum.roots).map
      (A.torus.incl.toLinearMap.comp A.realify.toLinearMap) := A.root_kernel.symm ▸ hx
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hx'
  have he' : A.realify y = x := Subtype.ext he
  have hy' : y = A.realify.symm x := (A.realify.symm_apply_apply y).symm.trans
    (congrArg A.realify.symm he')
  rw [← hy']
  rw [rootKernel, Submodule.mem_iInf] at hy
  exact hy α

private theorem split_torus (x : A.torus) :
    ∃ y : A.torus.comap (𝔡 L).incl, ∃ z : A.torus,
      (z : L) ∈ LieAlgebra.center ℝ L ∧ x = ⟨(y : 𝔡 L), y.property⟩ + z := by
  let j := A.torus.incl.toLinearMap.comp A.realify.toLinearMap
  have he : (𝔡 L).toSubmodule ⊓ A.torus.toSubmodule ⊔
      (LieAlgebra.center ℝ L).toSubmodule = j.range := by
    rw [← A.coroot_span, ← A.root_kernel, ← Submodule.map_sup,
      A.datum.isCompl.sup_eq_top, Submodule.map_top]
  have hx : (x : L) ∈ j.range := ⟨A.realify.symm x, congrArg Subtype.val (A.realify.apply_symm_apply x)⟩
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (he.symm ▸ hx)
  have hzA : z ∈ A.torus := by
    have heq : z = (x : L) - y := by rw [← hyz, add_sub_cancel_left]
    exact heq ▸ A.torus.sub_mem x.property hy.2
  exact ⟨⟨⟨y, hy.1⟩, hy.2⟩, ⟨z, hzA⟩, hz, Subtype.ext hyz.symm⟩

private theorem map_center (d : L ≃ₗ⁅ℝ⁆ M) {x : L}
    (hx : x ∈ LieAlgebra.center ℝ L) :
    d x ∈ LieAlgebra.center ℝ M := by
  rw [LieModule.mem_maxTrivSubmodule] at hx ⊢
  intro y
  obtain ⟨z, rfl⟩ := d.surjective y
  change ⁅d z, d x⁆ = 0
  rw [← d.map_lie, hx, map_zero]

private theorem complex_natural {P Q : Type*} [LieRing P] [LieAlgebra ℝ P]
    [LieRing Q] [LieAlgebra ℝ Q]
    (f : P →ₗ⁅ℝ⁆ L) (g : Q →ₗ⁅ℝ⁆ M) (d : L ≃ₗ⁅ℝ⁆ M) (c : P ≃ₗ⁅ℝ⁆ Q)
    (h : ∀ x, d (f x) = g (c x)) (x : space P) :
    mapEquiv d (map f x) = map g (mapEquiv c x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z x => exact congrArg (fun y : M => z ⊗ₜ[ℝ] y) (h x)
  | add x y hx hy => simp only [map_add, hx, hy]


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
private theorem datumTransport [FiniteDimensional ℂ (space (𝔡 L))]
    [FiniteDimensional ℂ (space (𝔡 M))]
    (d : L ≃ₗ⁅ℝ⁆ M) (hAB : ∀ x, d x ∈ B.torus ↔ x ∈ A.torus)
    (hperiod : ∀ x, expH (d x) = 1 ↔ expG x = 1) :
    ∃ e : Iso A.datum B.datum, ∀ x : Λ,
      (B.realify (toReal (e.latticeEquiv x)) : M) = d (A.realify (toReal x) : L) := by
  classical
  let a := d.ofSubalgebras A.torus B.torus (map_subalgebra_eq d _ _ hAB)
  obtain ⟨l, hl⟩ := latticeTransport A B a.toLinearEquiv (fun x => hperiod x)
  have hD : ∀ x : L, d x ∈ (𝔡 M) ↔ x ∈ (𝔡 L) := by
    intro x
    rw [← LieIdeal.derivedSeries_map_eq (f := d.toLieHom) 1 d.surjective]
    constructor
    · intro hx
      obtain ⟨y, heq⟩ := LieIdeal.mem_map_of_surjective d.surjective hx
      exact (d.injective heq) ▸ y.property
    · exact LieIdeal.mem_map
  let d' := d.ofSubalgebras (𝔡 L).toLieSubalgebra (𝔡 M).toLieSubalgebra
    (map_subalgebra_eq d _ _ hD)
  let C := A.torus.comap (𝔡 L).incl
  let C' := B.torus.comap (𝔡 M).incl
  let c := d'.ofSubalgebras C C' (map_subalgebra_eq d' C C' (fun x => hAB (x : L)))
  let K := complexSubalgebra C
  let K' := complexSubalgebra C'
  let v := mapEquiv d'
  have hv' (x : space C) : v (map C.incl x) = map C'.incl (mapEquiv c x) :=
    complex_natural C.incl C'.incl d' c (fun _ => rfl) x
  have hv : K.map v.toLieHom = K' := by
    ext x
    rw [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨mapEquiv c y, (hv' y).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨w, rfl⟩ := (mapEquiv c).surjective y
      exact ⟨map C.incl w, ⟨w, rfl⟩, hv' w⟩
  let k := v.ofSubalgebras K K' hv
  have hpoint (y : C) : k (cartanPoint C 1 y) = cartanPoint C' 1 (c y) :=
    Subtype.ext (hv' ((1 : ℂ) ⊗ₜ[ℝ] y))
  obtain ⟨_, ⟨r, hr⟩, _, hcoroot⟩ := GeoEleven.TransportLieRoots.transportsRoots
    A.semisimple B.semisimple v K K' hv A.maximal_toral B.maximal_toral
  let roots := (A.rootEquiv.trans r).trans B.rootEquiv.symm
  have hroots (α : A.datum.roots) :
      (B.rootEquiv (roots α)).val = k.symm.toLinearEquiv.dualMap (A.rootEquiv α).val := by
    change (B.rootEquiv (B.rootEquiv.symm (r (A.rootEquiv α)))).val = _
    rw [B.rootEquiv.apply_symm_apply]
    exact hr _
  have hζ : ζ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hEval (α : A.datum.roots) (x : A.torus) :
      realRoot (roots α).val (B.realify.symm (a x)) =
        realRoot α.val (A.realify.symm x) := by
    obtain ⟨y, z, hz, rfl⟩ := split_torus A x
    have hza : (a z : M) ∈ LieAlgebra.center ℝ M := map_center d hz
    rw [map_add, map_add, map_add, map_add, map_add,
      zero_on_center B _ _ hza, zero_on_center A _ _ hz, add_zero, add_zero]
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ hζ
    have hc : a ⟨(y : 𝔡 L), y.property⟩ =
        ⟨(c y : 𝔡 M), (c y).property⟩ := Subtype.ext rfl
    rw [hc, ← B.root_eval (roots α) (c y), ← A.root_eval α y, hroots,
      ← hpoint, LinearEquiv.dualMap_apply]
    exact congrArg (A.rootEquiv α).val (k.symm_apply_apply _)
  have hlRoot (α : A.datum.roots) : (roots α).val = transportRoot l α.val := by
    ext y
    obtain ⟨x, rfl⟩ := l.surjective y
    have he := hEval α (latticeMap A x)
    change realRoot (roots α).val (B.realify.symm (a (A.realify (toReal x)))) =
      realRoot α.val (A.realify.symm (A.realify (toReal x))) at he
    have hl' : B.realify (toReal (l x)) = a (A.realify (toReal x)) := hl x
    rw [← hl', B.realify.symm_apply_apply, A.realify.symm_apply_apply,
      realRoot_toReal, realRoot_toReal] at he
    change (roots α).val (l x) = α.val (l.symm (l x))
    rw [l.symm_apply_apply]
    exact_mod_cast he
  have hmem (α : Module.Dual ℤ Λ) : transportRoot l α ∈ B.datum.roots ↔ α ∈ A.datum.roots := by
    constructor
    · intro hα
      obtain ⟨β, hβ⟩ := roots.surjective ⟨transportRoot l α, hα⟩
      have he : transportRoot l β.val = transportRoot l α :=
        (hlRoot β).symm.trans (congrArg Subtype.val hβ)
      exact (l.symm.dualMap.injective he) ▸ β.property
    · intro hα
      exact hlRoot ⟨α, hα⟩ ▸ (roots ⟨α, hα⟩).property
  refine ⟨⟨l, hmem, ?_⟩, fun x => congrArg Subtype.val (hl x)⟩
  intro α
  have he : (⟨transportRoot l α.val, (hmem _).mpr α.property⟩ : B.datum.roots) = roots α :=
    Subtype.ext (hlRoot α).symm
  rw [he]
  apply B.lattice_injective
  apply B.realify.injective
  apply Subtype.val_injective
  apply LieAlgebrasAndRepresentations.RealForms.one_tmul_injective
  change ofReal M (latticeMap B (l (A.datum.pairing α).val) : M) = _
  rw [hl]
  change mapEquiv d (ofReal L (A.realify (toReal (A.datum.pairing α).val) : L)) =
    ofReal M (B.realify (toReal (B.datum.pairing (roots α)).val) : M)
  rw [A.coroot_eq, B.coroot_eq, map_smul, complex_natural (𝔡 L).incl (𝔡 M).incl d d' (fun _ => rfl)]
  congr 2
  exact congrArg Subtype.val ((hcoroot (A.rootEquiv α).val).trans
    (congrArg (coroot_value K') (hroots α).symm))


end Algebra

private theorem torus_map {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (e : G →* H) (he : Continuous e)
    {T : Subgroup G} (hT : TorusDefs.IsTorusValue T) : TorusDefs.IsTorusValue (T.map e) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact hT.1.image he
  · rw [Subgroup.coe_map]
    exact hT.2.1.image e he.continuousOn
  · rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
    apply Subtype.ext
    change e x * e y = e y * e x
    rw [← e.map_mul, ← e.map_mul]
    exact congrArg e (congrArg Subtype.val (hT.2.2 ⟨x, hx⟩ ⟨y, hy⟩))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem compactDatumFunctor : compactDatumFunctorType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ F H _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only
  intro f T S hT hS Λ _ _ Μ _ _ A B
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  let M := GroupLieAlgebra 𝓘(ℝ, F) H
  letI : LieRing L := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  letI : LieRing M := TangentLie.tangentLieRingValue (E := F) (G := H)
  letI : LieAlgebra ℝ M := TangentLie.tangentLieAlgebraValue (E := F) (G := H)
  letI : FiniteDimensional ℝ (𝔡 L) := FiniteDimensional.of_injective
    ((tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap.comp (𝔡 L).incl.toLinearMap)
    ((tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective.comp Subtype.val_injective)
  letI : FiniteDimensional ℝ (𝔡 M) := FiniteDimensional.of_injective
    ((tangentSpaceCastModel 𝓘(ℝ, F) (1 : H)).toLinearEquiv.toLinearMap.comp (𝔡 M).incl.toLinearMap)
    ((tangentSpaceCastModel 𝓘(ℝ, F) (1 : H)).injective.comp Subtype.val_injective)
  letI : FiniteDimensional ℂ (space (𝔡 L)) :=
    inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] (𝔡 L)))
  letI : FiniteDimensional ℂ (space (𝔡 M)) :=
    inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] (𝔡 M)))
  have hMax : TorusDefs.IsMaximalTorusValue (T.map f.val.toMonoidHom) := by
    refine ⟨torus_map _ f.property.1.continuous hT.1, ?_⟩
    intro S' hS' hle
    have hPull : TorusDefs.IsTorusValue (S'.comap f.val.toMonoidHom) := by
      rw [Subgroup.comap_equiv_eq_map_symm' f.val S']
      exact torus_map _ f.property.2.continuous hS'
    have he := hT.2 _ hPull (Subgroup.map_le_iff_le_comap.mp hle)
    exact ((congrArg (Subgroup.map f.val.toMonoidHom) he.symm).trans
      (Subgroup.map_comap_eq_self_of_surjective f.val.surjective S')).symm
  obtain ⟨k, hk⟩ := C05.maximalToriConjugate (E := F) (T.map f.val.toMonoidHom) S hMax hS
  let q := f.val.trans (MulAut.conj k)
  have hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ q :=
    ((contMDiff_const.mul contMDiff_id).mul contMDiff_const).comp f.property.1
  have hqi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ q.symm :=
    f.property.2.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const)
  have hTS : T.map q.toMonoidHom = S := by
    change T.map ((MulAut.conj k).toMonoidHom.comp f.val.toMonoidHom) = S
    rwa [← Subgroup.map_map]
  let d := lieEquivDifferential q hq hqi
  have hexp (x : L) :
      Exponential.expValue (E := F) (d x) = q (Exponential.expValue (E := E) x) :=
    (GeoEleven.Exponential.map_exp q.toMonoidHom hq x).symm
  have hab (x : L) : d x ∈ B.torus ↔ x ∈ A.torus := by
    change d x ∈ (B.torus : Set M) ↔ x ∈ (A.torus : Set L)
    rw [A.torus_eq, B.torus_eq]
    change (∀ t : ℝ, Exponential.expValue (E := F) (t • d x) ∈ S) ↔
      (∀ t : ℝ, Exponential.expValue (E := E) (t • x) ∈ T)
    have ht (t : ℝ) :
        Exponential.expValue (E := F) (t • d x) ∈ S ↔
          Exponential.expValue (E := E) (t • x) ∈ T := by
      have heq : Exponential.expValue (E := F) (t • d x) =
          q (Exponential.expValue (E := E) (t • x)) :=
        (congrArg (Exponential.expValue (E := F)) (d.map_smul t x).symm).trans (hexp _)
      rw [heq, ← hTS, Subgroup.mem_map_equiv, q.symm_apply_apply]
    exact forall_congr' ht
  have hperiod (x : L) : Exponential.expValue (E := F) (d x) = 1 ↔
      Exponential.expValue (E := E) x = 1 := by
    rw [hexp, ← q.map_one, q.injective.eq_iff]
  exact ⟨k, hTS, datumTransport A B d hab hperiod⟩

end
end GeoEleven.D02.CompactDatumFunctor
