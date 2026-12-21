import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactAlgebraReconstruction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactSimpleRoots
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.MatchedSerreTriples
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactTriple
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ComplexLieBaseChange
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold TensorProduct

set_option linter.style.haveILetI false

namespace GeoEleven.D02.CompactAlgebraReconstruction

open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs
open Specs.GeoEleven.D02.CompactAlgebraReconstruction
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open Specs.LieAlgebrasAndRepresentations
open RootDecomposition (rootSet_value rootSpace_value)
open RootForm (coroot_value)
open SerreRelations (simple)
open Reconstruction (NormalizedSimpleVectors)
open LieAlgebrasAndRepresentations.RealForms
open GeoEleven.Complexification (ofReal realStructure)

local notation "cc" => GeoEleven.Complexification.conjugation
local notation "cx" => Specs.GeoEleven.C05.Complexification.space
local notation "τ" => (2 * Real.pi)
local notation "κ" => ((τ : ℂ) * Complex.I)

private theorem fullTurnCast : (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = κ := by
  push_cast
  rfl

noncomputable section

section Lattice

variable {Λ Λ' : Type*} [AddCommGroup Λ] [Module ℤ Λ]
  [AddCommGroup Λ'] [Module ℤ Λ'] {a : IntegralRootDatum Λ} {a' : IntegralRootDatum Λ'}
  (σ : Iso a a')

private def rootsEquiv : a.roots ≃ a'.roots where
  toFun α := ⟨transportRoot σ.latticeEquiv α.val, (σ.root_mem_iff α.val).2 α.property⟩
  invFun β := ⟨β.val.comp σ.latticeEquiv.toLinearMap, (σ.root_mem_iff _).1 (by
    convert β.property using 1
    ext x
    simp [transportRoot])⟩
  left_inv α := by ext x; simp [transportRoot]
  right_inv β := by ext x; simp [transportRoot]

private theorem root_eval (α : a.roots) (x : Realification Λ) :
    realRoot (rootsEquiv σ α).val (realExtension σ.latticeEquiv x) = realRoot α.val x := by
  have h : (realRoot (rootsEquiv σ α).val).comp (realExtension σ.latticeEquiv).toLinearMap =
      realRoot α.val := by
    apply LinearMap.restrictScalars_injective ℤ
    apply TensorProduct.ext'
    intro t x
    change realRoot (rootsEquiv σ α).val ((LinearEquiv.baseChange ℤ ℝ Λ Λ' σ.latticeEquiv)
      (t ⊗ₜ[ℤ] x)) = realRoot α.val (t ⊗ₜ[ℤ] x)
    rw [LinearEquiv.baseChange_tmul]
    simp [realRoot, LinearMap.liftBaseChange_tmul, rootsEquiv, transportRoot]
  exact DFunLike.congr_fun h x

private theorem coroot_eval (α : a.roots) :
    realExtension σ.latticeEquiv (corootVector a α).val =
      (corootVector a' (rootsEquiv σ α)).val := by
  change (LinearEquiv.baseChange ℤ ℝ Λ Λ' σ.latticeEquiv) (1 ⊗ₜ[ℤ] (a.pairing α).val) =
    (1 : ℝ) ⊗ₜ[ℤ] (a'.pairing (rootsEquiv σ α)).val
  rw [LinearEquiv.baseChange_tmul, σ.map_coroot]
  rfl

private theorem mem_rootKernel (x : Realification Λ) :
    x ∈ rootKernel a.roots ↔ realExtension σ.latticeEquiv x ∈ rootKernel a'.roots := by
  simp only [rootKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h β
    obtain ⟨α, rfl⟩ := (rootsEquiv σ).surjective β
    rw [root_eval]
    exact h α
  · intro h α
    exact (root_eval σ α x).symm.trans (h (rootsEquiv σ α))

end Lattice

section CompactRestriction

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]

private theorem restrictCompact (g : cx L ≃ₗ⁅ℂ⁆ cx M)
    (hg : ∀ x, cc M (g x) = g (cc L x)) :
    ∃ e : L ≃ₗ⁅ℝ⁆ M, ∀ x, ofReal M (e x) = g (ofReal L x) := by
  let S := (realStructure L).fixed
  let T := (realStructure M).fixed
  let f : S →ₗ⁅ℝ⁆ T :=
    { toFun := fun x => ⟨g (x : cx L), by
        change cc M (g (x : cx L)) = g (x : cx L)
        rw [hg, show cc L (x : cx L) = (x : cx L) from x.property]⟩
      map_add' := fun x y => Subtype.ext (map_add g (x : cx L) (y : cx L))
      map_smul' := fun r x => Subtype.ext (by
        change g ((r : ℂ) • (x : cx L)) = (r : ℂ) • g (x : cx L)
        rw [map_smul])
      map_lie' := fun {x y} => Subtype.ext (g.map_lie (x : cx L) (y : cx L)) }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (g.injective (congrArg Subtype.val h))
    · intro y
      let x : S := ⟨g.symm (y : cx M), by
        change cc L (g.symm (y : cx M)) = g.symm (y : cx M)
        apply g.injective
        change g (cc L (g.symm (y : cx M))) = g (g.symm (y : cx M))
        rw [← hg, g.apply_symm_apply]
        exact y.property⟩
      exact ⟨x, Subtype.ext (g.apply_symm_apply (y : cx M))⟩
  obtain ⟨a, ha⟩ := GeoEleven.Complexification.fixedEquiv (L := L)
  obtain ⟨b, hb⟩ := GeoEleven.Complexification.fixedEquiv (L := M)
  let k := LieEquiv.ofBijective f hf
  refine ⟨a.trans (k.trans b.symm), fun x => ?_⟩
  change ofReal M (b.symm (k (a x))) = _
  rw [← hb, b.apply_symm_apply]
  change g (a x : cx L) = _
  rw [ha]

end CompactRestriction

open private complexMap_injective comparison from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CompactSimpleRoots

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem periodDatum : periodDatumType := by
  classical
  intro V G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  let L := GroupLieAlgebra 𝓘(ℝ, V) G
  letI : LieRing L := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := V) (G := G)
  letI : LieAlgebra ℝ L :=
    Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := V) (G := G)
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ V›
  let D := LieAlgebra.derivedSeries ℝ L 1
  letI : FiniteDimensional ℂ (cx D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
  obtain ⟨A, hA, atlas, grp, emb, e, he, core, ρ, _, c, a, p, datum, rr, _, hp, _, ha,
    _, hroots, hnorm, hspan, hz, _⟩ := C05.CompactRootDatum.compactRootDatum (V := V) T hT
  letI := atlas
  letI := grp
  letI := core.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore core.toCore
  let m : TorusModel (V := V) T := ⟨A, hA, atlas, grp, emb, e, he⟩
  refine ⟨m, ⟨⟨datum, p, hp, ?_⟩⟩⟩
  change Realizes datum A (p.trans e)
  let C := A.comap D.incl
  let S := corootSpan datum.coroots
  let f : Realification _ →ₗ[ℝ] L := A.incl.toLinearMap.comp (e.toLinearMap.comp p.toLinearMap)
  let j : C →ₗ[ℝ] L := D.incl.toLinearMap.comp C.incl.toLinearMap
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  let j₀ := j.codRestrict (D.toSubmodule ⊓ A.toSubmodule)
    (fun x => ⟨(x : D).property, x.property⟩)
  let eC : C ≃ₗ[ℝ] (D.toSubmodule ⊓ A.toSubmodule : Submodule ℝ L) :=
    LinearEquiv.ofBijective j₀ ⟨fun x y h => hj
      (show j x = j y from congrArg (fun z : (D.toSubmodule ⊓ A.toSubmodule : Submodule ℝ L) =>
        (z : L)) h),
      fun x => ⟨⟨⟨x.val, x.property.1⟩, x.property.2⟩, rfl⟩⟩
  have hf : Function.Injective f := Subtype.val_injective.comp (e.injective.comp p.injective)
  let q : S ≃ₗ[ℝ] C :=
    (Submodule.equivMapOfInjective f hf S).trans ((LinearEquiv.ofEq _ _ hspan).trans eC.symm)
  have hq (x : S) : ((q x : D) : L) = f x.val :=
    congrArg Subtype.val (eC.apply_symm_apply ((LinearEquiv.ofEq _ _ hspan) (Submodule.equivMapOfInjective f hf S x)))
  let U : Submodule ℝ V := A.toSubmodule
  let R := {χ : Specs.GeoEleven.CharacterDefs.SmoothCharacterValue U T |
    χ ≠ 0 ∧ Specs.GeoEleven.CharacterDefs.characterWeightSpaceValue
      (Specs.GeoEleven.D03.ComplexActions.unitaryToRepresentation ρ) χ ≠ ⊥}
  let eR : R ≃ datum.roots := (Equiv.Set.image a R a.injective).trans
    (Equiv.subtypeEquivRight (fun x => by rw [hroots]))
  let r := eR.symm.trans rr
  have hr (χ : R) : r (eR χ) = rr χ := congrArg rr (eR.symm_apply_apply χ)
  refine ⟨hz, q, r, hq, ?_, ?_⟩
  · intro α y
    obtain ⟨χ, rfl⟩ := eR.surjective α
    rw [hr, (hnorm χ).1]
    have heq : e.symm ⟨(q y : D), (q y).property⟩ = p y.val := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext (hq y)
    rw [heq, fullTurnCast]
    let χr := Specs.GeoEleven.PeriodNormalization.realCharacterValue (E := U) (T := T) χ.val
    have hreal : χr.comp p.toLinearMap = realRoot (a χ.val) := by
      apply LinearMap.restrictScalars_injective ℤ
      apply TensorProduct.ext'
      intro t x
      change χr (p (t ⊗ₜ[ℤ] x)) = realRoot (a χ.val) (t ⊗ₜ[ℤ] x)
      rw [hp, map_smul, show χr (x : _) = (a χ.val x : ℝ) from ha χ.val x]
      rfl
    exact congrArg (fun t : ℝ => κ * (t : ℂ)) (DFunLike.congr_fun hreal y.val)
  · intro α
    obtain ⟨χ, rfl⟩ := eR.surjective α
    rw [hr, fullTurnCast]
    apply Subtype.ext
    let j := Specs.GeoEleven.C05.ComplexLieBaseChange.map D.incl
    apply complexMap_injective (f := D.incl) Subtype.val_injective
    change (1 : ℂ) ⊗ₜ[ℝ] ((q (corootVector datum (eR χ)) : D) : L) =
      j (κ • (coroot_value (complexSubalgebra C) (rr χ).val : cx D))
    rw [map_smul, hq]
    change ofReal L (e (p (toReal _)) : L) = _
    rw [show p (toReal ((datum.pairing (eR χ)).val)) =
      ((datum.pairing (eR χ)).val : _) from (hp 1 _).trans (one_smul ℝ _)]
    exact (hnorm χ).2


private def twist {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing M] [LieAlgebra ℂ M] (s : Conjugation L) (t : Conjugation M)
    (g : L ≃ₗ⁅ℂ⁆ M) : L →ₗ⁅ℂ⁆ M where
  toFun x := t.map (g (s.map x))
  map_add' x y := by simp
  map_smul' a x := by rw [RingHom.id_apply, s.antilinear, map_smul, t.antilinear, star_star]
  map_lie' := by intro x y; simp only [LieHom.map_lie, LieEquiv.map_lie]

private theorem chooseTriples {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℂ (cx L)] (H : LieSubalgebra ℂ (cx L))
    (p : VermaModules.Direction H)
    (hn : ∀ α : rootSet_value H, ∃ x ∈ rootSpace_value H α.val, x ≠ 0 ∧
      -cc L x ∈ rootSpace_value H (-α.val) ∧
      ⁅x, -cc L x⁆ = (coroot_value H α.val : cx L)) :
    ∃ E F : simple H p → cx L, NormalizedSimpleVectors H p E F ∧
      ∀ i, F i = -cc L (E i) := by
  classical
  have h (i : simple H p) := hn (⟨i.val, i.property.1.1⟩ : rootSet_value H)
  choose E hE hE0 hF hb using h
  refine ⟨E, fun i => -cc L (E i), ?_, fun _ => rfl⟩
  intro i
  refine ⟨hE i, hF i, hE0 i, ?_, hb i⟩
  intro he
  apply hE0 i
  have hh : cc L (E i) = 0 := neg_eq_zero.mp he
  exact (GeoEleven.Complexification.conjugation_involutive L).injective (by rw [hh, map_zero])


set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem derivedIso {Λ Λ' L M : Type*} [AddCommGroup Λ] [Module ℤ Λ]
    [AddCommGroup Λ'] [Module ℤ Λ']
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℂ (cx L)]
    [LieRing M] [LieAlgebra ℝ M] [FiniteDimensional ℂ (cx M)]
    {a : IntegralRootDatum Λ} {a' : IntegralRootDatum Λ'} (σ : Iso a a')
    (C : LieSubalgebra ℝ L) (C' : LieSubalgebra ℝ M)
    (hL : SolvableRadical.IsSemisimple_value ℂ (cx L))
    (hM : SolvableRadical.IsSemisimple_value ℂ (cx M))
    (hC : MaximalTori.IsMaximalToral_value (complexSubalgebra C))
    (hC' : MaximalTori.IsMaximalToral_value (complexSubalgebra C'))
    (q : corootSpan a.coroots ≃ₗ[ℝ] C) (q' : corootSpan a'.coroots ≃ₗ[ℝ] C')
    (r : a.roots ≃ rootSet_value (complexSubalgebra C))
    (r' : a'.roots ≃ rootSet_value (complexSubalgebra C'))
    (hcomp : Specs.GeoEleven.D02.CompactSimpleRoots.Comparison r ((cartanPoint C 1).comp q.toLinearMap))
    (hcomp' : Specs.GeoEleven.D02.CompactSimpleRoots.Comparison r' ((cartanPoint C' 1).comp q'.toLinearMap))
    (htr : ∀ α : rootSet_value (complexSubalgebra C),
      cc L (coroot_value (complexSubalgebra C) α.val : cx L) = -(coroot_value _ α.val : cx L) ∧
      ∃ x ∈ rootSpace_value _ α.val, x ≠ 0 ∧ -cc L x ∈ rootSpace_value _ (-α.val) ∧
        ⁅x, -cc L x⁆ = (coroot_value _ α.val : cx L))
    (htr' : ∀ α : rootSet_value (complexSubalgebra C'),
      cc M (coroot_value (complexSubalgebra C') α.val : cx M) = -(coroot_value _ α.val : cx M) ∧
      ∃ x ∈ rootSpace_value _ α.val, x ≠ 0 ∧ -cc M x ∈ rootSpace_value _ (-α.val) ∧
        ⁅x, -cc M x⁆ = (coroot_value _ α.val : cx M)) :
    ∃ e : L ≃ₗ⁅ℝ⁆ M, ∀ α : a.roots,
      e (q (corootVector a α) : L) = (q' (corootVector a' (rootsEquiv σ α)) : M) := by
  classical
  let H := complexSubalgebra C
  let K := complexSubalgebra C'
  let u := rootsEquiv σ
  let v : rootSet_value H ≃ rootSet_value K := r.symm.trans (u.trans r')
  have hv (α : a.roots) : v (r α) = r' (u α) :=
    congrArg (fun b => r' (u b)) (r.symm_apply_apply α)
  have entries (b d : a.roots) :
      (r d).val (coroot_value H (r b).val) =
        (r' (u d)).val (coroot_value K (r' (u b)).val) := by
    have hk : κ ≠ 0 := mul_ne_zero (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)) Complex.I_ne_zero
    apply mul_left_cancel₀ hk
    rw [← smul_eq_mul, ← map_smul, ← hcomp.2.1 b,
      ← smul_eq_mul, ← map_smul, ← hcomp'.2.1 (u b)]
    rw [hcomp.1, hcomp'.1]
    change κ * (realRoot d.val (corootVector a b).val : ℂ) =
      κ * (realRoot (u d).val (corootVector a' (u b)).val : ℂ)
    rw [← coroot_eval σ b, root_eval]
  have hvpair (b d : rootSet_value H) :
      (v d).val (coroot_value K (v b).val) = d.val (coroot_value H b.val) := by
    obtain ⟨b, rfl⟩ := r.surjective b
    obtain ⟨d, rfl⟩ := r.surjective d
    rw [hv, hv, entries]
  obtain ⟨p, p', s, _, _, _, _, _, _, hp, hp', hs, _, _, _, _, _⟩ :=
    LieAlgebrasAndRepresentations.root_system_reconstruction hL hM H K hC hC' v hvpair
  have hs' (i : simple H p) : (s i).val = (v ⟨i.val, i.property.1.1⟩).val := hs i
  have hpairs (i j : simple H p) :
      j.val (coroot_value H i.val) = (s j).val (coroot_value K (s i).val) := by
    rw [hs', hs']
    exact (hvpair ⟨i.val, i.property.1.1⟩ ⟨j.val, j.property.1.1⟩).symm
  obtain ⟨E, F, hn, hF⟩ := chooseTriples H p (fun α => (htr α).2)
  obtain ⟨E', F', hn', hF'⟩ := chooseTriples K p' (fun α => (htr' α).2)
  obtain ⟨g, hg⟩ := matchedSerreTriples hL hM H K hC hC' p p' hp hp' s hpairs E F E' F' hn hn'
  have he (i : simple H p) : cc L (E i) = -F i := by rw [hF, neg_neg]
  have he' (i : simple K p') : cc M (E' i) = -F' i := by rw [hF', neg_neg]
  have hf (i : simple H p) : cc L (F i) = -E i := by
    rw [hF, map_neg, GeoEleven.Complexification.conjugation_involutive]
  have hf' (i : simple K p') : cc M (F' i) = -E' i := by
    rw [hF', map_neg, GeoEleven.Complexification.conjugation_involutive]
  obtain ⟨B, b, _, hb, _⟩ := LieAlgebrasAndRepresentations.serre_reconstruction hL H hC p hp E F hn
  have htw : (twist (realStructure L) (realStructure M) g).comp b.toLieHom =
      g.toLieHom.comp b.toLieHom := by
    apply LieAlgebrasAndRepresentations.Serre.hom_ext B
    · intro i
      change cc M (g (cc L (b _))) = g (b _)
      rw [(hb i).1, he, map_neg, (hg i).2.1, map_neg, hf', neg_neg, (hg i).1]
    · intro i
      change cc M (g (cc L (b _))) = g (b _)
      rw [(hb i).2.1, hf, map_neg, (hg i).1, map_neg, he', neg_neg, (hg i).2.1]
    · intro i
      change cc M (g (cc L (b _))) = g (b _)
      rw [(hb i).2.2, (htr ⟨i.val, i.property.1.1⟩).1, map_neg, (hg i).2.2,
        map_neg, (htr' ⟨(s i).val, (s i).property.1.1⟩).1, neg_neg]
  have hcomm (x : cx L) : cc M (g x) = g (cc L x) := by
    obtain ⟨y, hy⟩ := b.surjective (cc L x)
    change b y = cc L x at hy
    have ht := LieHom.congr_fun htw y
    change cc M (g (cc L (b y))) = g (b y) at ht
    rw [hy, GeoEleven.Complexification.conjugation_involutive] at ht
    exact ht
  obtain ⟨e, heq⟩ := restrictCompact g hcomm
  -- Compare on all coroots by extending from the basis of simple coroots.
  obtain ⟨x, hx⟩ := hcomp.2.2.2.1 p hp
  obtain ⟨_, hsimple, basis, hbasis, _⟩ := hcomp.2.2.2.2 x p hx
  let S := corootSpan a.coroots
  let S' := corootSpan a'.coroots
  have hk : S ≤ S'.comap (realExtension σ.latticeEquiv).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨α, hα⟩ := a.pairing.surjective ⟨y, hy⟩
    change realExtension σ.latticeEquiv (toReal y) ∈ S'
    rw [← show (a.pairing α).val = y from congrArg Subtype.val hα]
    exact (coroot_eval σ α).symm ▸ (corootVector a' (u α)).property
  let k : S →ₗ[ℝ] S' :=
    (((realExtension σ.latticeEquiv).toLinearMap).comp S.subtype).codRestrict S' (fun y => hk y.property)
  have hk' (α : a.roots) : k (corootVector a α) = corootVector a' (u α) :=
    Subtype.ext (coroot_eval σ α)
  have hmaps : e.toLinearEquiv.toLinearMap.comp (C.incl.toLinearMap.comp q.toLinearMap) =
      C'.incl.toLinearMap.comp (q'.toLinearMap.comp k) := by
    apply basis.ext
    intro i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieHom.coe_toLinearMap,
      hbasis]
    change e (q (corootVector a (simpleRoot a i)) : L) =
      (q' (k (corootVector a (simpleRoot a i))) : M)
    rw [hk' (simpleRoot a i)]
    let α := simpleRoot a i
    have hi : (r α).val ∈ simple H p := hsimple ▸ ⟨α, i.property, rfl⟩
    let j : simple H p := ⟨(r α).val, hi⟩
    apply one_tmul_injective
    change ofReal M (e (q (corootVector a α) : L)) = ofReal M (q' (corootVector a' (u α)) : M)
    rw [heq]
    have h1 := congrArg (fun w : H => (w : cx L)) (hcomp.2.1 α)
    have h2 := congrArg (fun w : K => (w : cx M)) (hcomp'.2.1 (u α))
    change ofReal L (q (corootVector a α) : L) = κ • (coroot_value H (r α).val : cx L) at h1
    change ofReal M (q' (corootVector a' (u α)) : M) = κ • (coroot_value K (r' (u α)).val : cx M) at h2
    rw [h1, h2, map_smul]
    have hgg := (hg j).2.2
    change g (coroot_value H (r α).val : cx L) = (coroot_value K (s j).val : cx M) at hgg
    rw [hs', show (⟨j.val, j.property.1.1⟩ : rootSet_value H) = r α from rfl, hv] at hgg
    rw [hgg]
  refine ⟨e, fun α => ?_⟩
  exact (congrArg (fun l : S →ₗ[ℝ] M => l (corootVector a α)) hmaps).trans
    (congrArg (fun y : S' => (q' y : M)) (hk' α))

private def restrictLinear {R X Y : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y] [Module R Y] (f : X →ₗ[R] Y) (S : Submodule R X) (T : Submodule R Y)
    (h : S.map f = T) (hf : Function.Injective f) : S ≃ₗ[R] T :=
  LinearEquiv.ofBijective ((f.comp S.subtype).codRestrict T (fun x =>
    h ▸ ⟨x.val, x.property, rfl⟩)) (by
      constructor
      · intro x y hxy
        exact Subtype.ext (hf (congrArg Subtype.val hxy))
      · intro y
        have hy : y.val ∈ S.map f := h.symm ▸ y.property
        obtain ⟨x, hx, he⟩ := hy
        exact ⟨⟨x, hx⟩, Subtype.ext he⟩)

private def centerProduct {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (D : LieIdeal ℝ L) (h : IsCompl (LieAlgebra.center ℝ L) D) :
    (LieAlgebra.center ℝ L × D) ≃ₗ⁅ℝ⁆ L := by
  let Z := LieAlgebra.center ℝ L
  let e := Submodule.prodEquivOfIsCompl Z.toSubmodule D.toSubmodule (LieSubmodule.isCompl_toSubmodule.mpr h)
  refine { e with map_lie' := ?_ }
  intro x y
  have hz (z : Z) (v : L) : ⁅v, (z : L)⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule ℝ L L (z : L)).1 z.property v
  have hz' (z : Z) (v : L) : ⁅(z : L), v⁆ = 0 := by rw [← lie_skew, hz, neg_zero]
  change ⁅(x.1 : L), (y.1 : L)⁆ + ⁅(x.2 : L), (y.2 : L)⁆ =
    ⁅(x.1 : L) + (x.2 : L), (y.1 : L) + (y.2 : L)⁆
  simp only [add_lie, lie_add, hz, hz', zero_add]

private theorem assemble {Λ Λ' L M : Type*} [AddCommGroup Λ] [Module ℤ Λ]
    [AddCommGroup Λ'] [Module ℤ Λ'] [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    {a : IntegralRootDatum Λ} {a' : IntegralRootDatum Λ'} (σ : Iso a a')
    (j : Realification Λ →ₗ[ℝ] L) (j' : Realification Λ' →ₗ[ℝ] M)
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (hz : (rootKernel a.roots).map j = (LieAlgebra.center ℝ L).toSubmodule)
    (hz' : (rootKernel a'.roots).map j' = (LieAlgebra.center ℝ M).toSubmodule)
    (D : LieIdeal ℝ L) (D' : LieIdeal ℝ M)
    (hc : IsCompl (LieAlgebra.center ℝ L) D) (hc' : IsCompl (LieAlgebra.center ℝ M) D')
    (e : D ≃ₗ⁅ℝ⁆ D')
    (q : corootSpan a.coroots →ₗ[ℝ] D) (q' : corootSpan a'.coroots →ₗ[ℝ] D')
    (hq : ∀ y : corootSpan a.coroots, (q y : L) = j y.val)
    (hq' : ∀ y : corootSpan a'.coroots, (q' y : M) = j' y.val)
    (he : ∀ α : a.roots, e (q (corootVector a α)) = q' (corootVector a' (rootsEquiv σ α))) :
    ∃ g : L ≃ₗ⁅ℝ⁆ M, ∀ x, g (j x) = j' (realExtension σ.latticeEquiv x) := by
  let k := realExtension σ.latticeEquiv
  have hk : (rootKernel a.roots).map k.toLinearMap = rootKernel a'.roots := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_rootKernel σ x).1 hx
    · intro hy
      obtain ⟨x, rfl⟩ := k.surjective y
      exact ⟨x, (mem_rootKernel σ x).2 hy, rfl⟩
  let z := restrictLinear j _ _ hz hj
  let z' := restrictLinear j' _ _ hz' hj'
  let l := restrictLinear k.toLinearMap _ _ hk k.injective
  let Z := LieAlgebra.center ℝ L
  let Z' := LieAlgebra.center ℝ M
  let c : Z ≃ₗ[ℝ] Z' := z.symm.trans (l.trans z')
  let cLie : Z ≃ₗ⁅ℝ⁆ Z' := by
    refine { c with map_lie' := ?_ }
    intro x y
    have h1 : ⁅x, y⁆ = 0 := Subtype.ext
      ((LieModule.mem_maxTrivSubmodule ℝ L L (y : L)).1 y.property x)
    have h2 : ⁅(c x : Z'), (c y : Z')⁆ = 0 := Subtype.ext
      ((LieModule.mem_maxTrivSubmodule ℝ M M (c y : M)).1 (c y).property (c x))
    change c ⁅x, y⁆ = ⁅(c x : Z'), (c y : Z')⁆
    rw [h1, h2, map_zero]
  let ce : (Z × D) ≃ₗ⁅ℝ⁆ (Z' × D') :=
    { c.prodCongr e.toLinearEquiv with
      map_lie' := by
        intro x y
        exact Prod.ext (cLie.map_lie x.1 y.1) (e.map_lie x.2 y.2) }
  let g := (centerProduct D hc).symm.trans (ce.trans (centerProduct D' hc'))
  have hgZ (x : rootKernel a.roots) : g (j x.val) = j' (k x.val) := by
    have hh : (centerProduct D hc) (z x, 0) = j x.val := by
      change (z x : L) + 0 = _
      rw [add_zero]; rfl
    rw [← hh]
    simp only [g, LieEquiv.trans_apply, LieEquiv.symm_apply_apply]
    change (c (z x) : M) + (e 0 : D') = _
    rw [map_zero, ZeroMemClass.coe_zero, add_zero]
    change (z' (l (z.symm (z x))) : M) = _
    rw [z.symm_apply_apply]
    rfl
  have hgS (x : Realification Λ) (hx : x ∈ corootSpan a.coroots) :
      g (j x) = j' (k x) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨α, hα⟩ := a.pairing.surjective ⟨y, hy⟩
      rw [← show (a.pairing α).val = y from congrArg Subtype.val hα]
      change g (j (corootVector a α).val) = j' (k (corootVector a α).val)
      rw [coroot_eval, ← hq, ← hq']
      have hh : (centerProduct D hc) (0, q (corootVector a α)) = (q (corootVector a α) : L) :=
        zero_add _
      rw [← hh]
      simp only [g, LieEquiv.trans_apply, LieEquiv.symm_apply_apply]
      change (c 0 : M) + (e (q (corootVector a α)) : D') = _
      rw [map_zero, ZeroMemClass.coe_zero, zero_add, he]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul t x _ hx => simp only [map_smul, hx]
  refine ⟨g, fun x => ?_⟩
  let split := Submodule.prodEquivOfIsCompl _ _ a.isCompl
  obtain ⟨⟨u, v⟩, rfl⟩ := split.surjective x
  change g (j (u.val + v.val)) = j' (k (u.val + v.val))
  simp only [map_add, hgZ v, hgS u.val u.property]

open Specs.GeoEleven

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem groupConditions
    {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    [CompactSpace G] [ConnectedSpace G] (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T) :
    let L := GroupLieAlgebra 𝓘(ℝ, V) G
    letI := TangentLie.tangentLieRingValue (E := V) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
    letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ V›
    let D := LieAlgebra.derivedSeries ℝ L 1
    letI : FiniteDimensional ℂ (cx D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
    ∀ A : LieSubalgebra ℝ L, (A : Set L) = ClosedDirections.directionsValue T →
      let H := complexSubalgebra (A.comap D.incl)
      IsCompl (LieAlgebra.center ℝ L) D ∧
      SolvableRadical.IsSemisimple_value ℂ (cx D) ∧ MaximalTori.IsMaximalToral_value H ∧
      ∀ α : rootSet_value H,
        cc (D : Type _) (coroot_value H α.val : cx D) = -(coroot_value H α.val : cx D) ∧
        ∃ x ∈ rootSpace_value H α.val, x ≠ 0 ∧ -cc (D : Type _) x ∈ rootSpace_value H (-α.val) ∧
          ⁅x, -cc (D : Type _) x⁆ = (coroot_value H α.val : cx D) := by
  classical
  dsimp only
  intro A hA
  obtain ⟨_, _, _, _, hs, _, _, hss⟩ :=
    GeoEleven.C05.CompactLieStructure.exists_biInvariantMetric_with_derived_split (E := V) (G := G)
  obtain ⟨B, hB, _, _, _, _, hmax, _⟩ := GeoEleven.C05.AdjointWeights.adjointWeights (E := V) T hT
  have hBA : B = A := SetLike.coe_injective (hB.trans hA.symm)
  subst B
  obtain ⟨B, hB, atlas, grp, _, e, _, core, ρ, _, i, _, r, _, _, _, _, hn⟩ :=
    GeoEleven.C05.CompactTriple.compactTriple (E := V) T hT
  have hBA : B = A := SetLike.coe_injective (hB.trans hA.symm)
  subst B
  refine ⟨hs, hss, hmax, ?_⟩
  intro α
  obtain ⟨χ, rfl⟩ := r.surjective α
  obtain ⟨x, hx, hx0⟩ := (rootSpace_value _ (r χ).val).ne_bot_iff.1 (r χ).property.2
  obtain ⟨_, hτ, _, _, hnorm⟩ := hn χ
  obtain ⟨_, t, _, ht0, ht, ht', _, _, hb, _⟩ := hnorm x hx hx0
  exact ⟨hτ, _, ht, ht0, ht', hb⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem reconstruction : reconstructionType := by
  classical
  intro V G V' G' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T T' hT hT' m m' a a' σ
  let L := GroupLieAlgebra 𝓘(ℝ, V) G
  let M := GroupLieAlgebra 𝓘(ℝ, V') G'
  let D := LieAlgebra.derivedSeries ℝ L 1
  let D' := LieAlgebra.derivedSeries ℝ M 1
  letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ V›
  letI : FiniteDimensional ℝ M := ‹FiniteDimensional ℝ V'›
  letI : FiniteDimensional ℂ (cx D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
  letI : FiniteDimensional ℂ (cx D') := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D'))
  let A := m.algebra
  let A' := m'.algebra
  let C := A.comap D.incl
  let C' := A'.comap D'.incl
  obtain ⟨hc, hss, hmax, htr⟩ := groupConditions T hT A m.directions
  obtain ⟨hc', hss', hmax', htr'⟩ := groupConditions T' hT' A' m'.directions
  obtain ⟨hz, q, r, hq, hroot, hcoroot⟩ := a.realizes
  obtain ⟨hz', q', r', hq', hroot', hcoroot'⟩ := a'.realizes
  simp only [fullTurnCast] at hroot hroot' hcoroot hcoroot'
  have hcomp := comparison a.datum C q r hroot hcoroot
  have hcomp' := comparison a'.datum C' q' r' hroot' hcoroot'
  obtain ⟨e, he⟩ := derivedIso σ C C' hss hss' hmax hmax' q q' r r' hcomp hcomp' htr htr'
  let j := A.incl.toLinearMap.comp (a.extend.trans m.differential).toLinearMap
  let j' := A'.incl.toLinearMap.comp (a'.extend.trans m'.differential).toLinearMap
  have hj : Function.Injective j := Subtype.val_injective.comp (a.extend.trans m.differential).injective
  have hj' : Function.Injective j' :=
    Subtype.val_injective.comp (a'.extend.trans m'.differential).injective
  exact assemble σ j j' hj hj' hz hz' D D' hc hc' e
    (C.incl.toLinearMap.comp q.toLinearMap)
    (C'.incl.toLinearMap.comp q'.toLinearMap)
    hq hq' he

end
end GeoEleven.D02.CompactAlgebraReconstruction
