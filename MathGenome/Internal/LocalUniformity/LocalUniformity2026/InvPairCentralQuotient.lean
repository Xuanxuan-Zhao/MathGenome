import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPairCentralQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPairModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvSize
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Basis.Basic

open scoped BigOperators

namespace LocalUniformity.InvPairCentralQuotient

open InvPairSpec InvPolySpec InvSizeSpec InvPairModel InvPairCentralQuotientSpec

noncomputable section

universe u v

/-- The kernel of the difference frequency is a central Lie ideal in the
ambient product. It is also contained in the relative square. -/
def centralKernelIdeal {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ}
    (hcentral : ∀ (z : (N.lowerCentral s).toSubmodule) (x : N.Algebra), ⁅z.val, x⁆ = 0) :
    LieIdeal ℝ (N.Algebra × N.Algebra) where
  carrier := centralKernel N s η
  zero_mem' := ⟨0, 0, rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl, h₁⟩ ⟨c, d, rfl, h₂⟩
    refine ⟨a + c, b + d, rfl, ?_⟩
    rw [add_sub_add_comm, map_add, h₁, h₂, add_zero]
  smul_mem' := by
    rintro t _ ⟨a, b, rfl, h⟩
    exact ⟨t • a, t • b, rfl, by rw [← smul_sub, map_smul, h, smul_zero]⟩
  lie_mem := by
    rintro ⟨x, y⟩ _ ⟨a, b, rfl, _⟩
    have hx : ⁅x, a.val⁆ = 0 := by rw [← lie_skew, hcentral, neg_zero]
    have hy : ⁅y, b.val⁆ = 0 := by rw [← lie_skew, hcentral, neg_zero]
    exact ⟨0, 0, Prod.ext hx hy, by simp⟩

theorem lift_pairKernel {N P R : NilpotentLieGroup.{u,v}} {s : ℕ}
    {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)} (U : Subgroup (N.G × N.G))
    (f : P.G ≃* U) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (q : P.G →* R.G) (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra)
    {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ}
    (he : ∀ z, (f (P.exp z)).val = (N.exp (l z).val.1, N.exp (l z).val.2))
    (hq : ∀ z, q (P.exp z) = R.exp (L z))
    (hL : ∀ z, L z = 0 ↔ (l z).val ∈ centralKernel N s η)
    (z : P.G) (hz : z ∈ q.ker) :
    ∃ a b : (N.lowerCentral s).toSubmodule, (f z).val = (N.exp a, N.exp b) ∧ η (a - b) = 0 := by
  obtain ⟨x, rfl⟩ := (LocalUniformity.Bch.diffeomorphism P).2.1.surjective z
  have hg : R.exp (L x) = R.exp 0 := by
    rw [← hq, (ExpDerivative.exponential R).1.1]
    exact hz
  obtain ⟨a, b, hl, hη⟩ := (hL x).mp ((LocalUniformity.Bch.diffeomorphism R).1.injective hg)
  exact ⟨a, b, by rw [he, hl], hη⟩

private def centralSource {N P : NilpotentLieGroup.{u,v}} {s : ℕ}
    {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)} (l : P.Algebra ≃ₗ⁅ℝ⁆ S) :
    Submodule ℝ P.Algebra :=
  let C := (N.lowerCentral s).toSubmodule
  (C.prod C).comap ((S).toSubmodule.subtype.comp l.toLinearEquiv.toLinearMap)

theorem inducedPairFrequency {N P R : NilpotentLieGroup.{u,v}} {s : ℕ}
    {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)} (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra) {η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ}
    (hL : ∀ z, L z = 0 ↔ (l z).val ∈ centralKernel N s η) :
    ∃ (T : Submodule ℝ R.Algebra) (ξ : T →ₗ[ℝ] ℝ),
      (T : Set R.Algebra) = {w | ∃ z : P.Algebra,
        (l z).val.1 ∈ (N.lowerCentral s).toSubmodule ∧
        (l z).val.2 ∈ (N.lowerCentral s).toSubmodule ∧ L z = w} ∧
      ∀ (z : P.Algebra) (a b : (N.lowerCentral s).toSubmodule) (hw : L z ∈ T),
        (l z).val = (a.val, b.val) → ξ ⟨L z, hw⟩ = η (a - b) := by
  let C := (N.lowerCentral s).toSubmodule
  let Z := centralSource (s := s) l
  let A := L.toLinearMap.comp Z.subtype
  let D : Z →ₗ[ℝ] C × C :=
    { toFun := fun z => (⟨(l z.val).val.1, z.property.1⟩, ⟨(l z.val).val.2, z.property.2⟩)
      map_add' := by
        intro x y
        apply Prod.ext <;> apply Subtype.ext
        · exact congrArg (fun t : S => t.val.1) (l.map_add x.val y.val)
        · exact congrArg (fun t : S => t.val.2) (l.map_add x.val y.val)
      map_smul' := by
        intro t x
        apply Prod.ext <;> apply Subtype.ext
        · exact congrArg (fun w : S => w.val.1) (l.map_smul t x.val)
        · exact congrArg (fun w : S => w.val.2) (l.map_smul t x.val) }
  let E := η.comp ((LinearMap.fst ℝ C C - LinearMap.snd ℝ C C).comp D)
  have hE : A.ker ≤ E.ker := by
    intro z hz
    change L z.val = 0 at hz
    obtain ⟨u, v, he, hη⟩ := (hL z.val).mp hz
    change η ((D z).1 - (D z).2) = 0
    have he₁ : (D z).1 = u := Subtype.ext (congrArg Prod.fst he)
    have he₂ : (D z).2 = v := Subtype.ext (congrArg Prod.snd he)
    rw [he₁, he₂, hη]
  let ξ := (A.ker.liftQ E hE).comp A.quotKerEquivRange.symm.toLinearMap
  refine ⟨A.range, ξ, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z.val, z.property.1, z.property.2, hz⟩
    · rintro ⟨z, hz₁, hz₂, rfl⟩
      exact ⟨⟨z, hz₁, hz₂⟩, rfl⟩
  · intro z a b hw hab
    let z' : Z := ⟨z, by
      change (l z).val.1 ∈ C ∧ (l z).val.2 ∈ C
      rw [hab]
      exact ⟨a.property, b.property⟩⟩
    change ξ ⟨A z', hw⟩ = _
    have h₁ : (D z').1 = a := Subtype.ext (congrArg Prod.fst hab)
    have h₂ : (D z').2 = b := Subtype.ext (congrArg Prod.snd hab)
    change A.ker.liftQ E hE (A.quotKerEquivRange.symm ⟨A z', hw⟩) = _
    have hw' : A z' ∈ A.range := ⟨z', rfl⟩
    change A.ker.liftQ E hE (A.quotKerEquivRange.symm ⟨A z', hw'⟩) = _
    rw [A.quotKerEquivRange_symm_apply_image z' hw']
    change η ((D z').1 - (D z').2) = _
    rw [h₁, h₂]

open private height_divInt_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps

/-- Integrality on the actual central lattice controls the frequency on a
rational direction. The inner logarithmic grid supplies the multiple that
lies in the lattice. -/
theorem rationalValue_of_integralFrequency {N : NilpotentLieGroup.{u,v}}
    {k d inner outer p : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) {T : Submodule ℝ N.Algebra} (η : T →ₗ[ℝ] ℝ)
    (hη : InvPolySpec.IntegralFrequency M η)
    (hgrid : GridsSpec.HasLogarithmicGrids B.basis M.lattice outer inner)
    (z : T) (hp : 0 < p) (hz : B.basis.equivFun z.val ∈ GridsSpec.DenominatorGrid d p)
    (V : ℝ) (hV : |η z| ≤ V) :
    RationalEntryHeightAtMost (η z) (max ((inner : ℝ) * p * V) ((inner : ℝ) * p)) := by
  classical
  choose a ha using hz
  have hfac : 0 < (inner : ℝ) * p := by
    exact mul_pos (Nat.cast_pos.mpr hgrid.2.1) (Nat.cast_pos.mpr hp)
  let w : T := ((inner : ℝ) * p) • z
  have hw : N.exp (w : N.Algebra) ∈ M.lattice := by
    convert hgrid.2.2.1 a using 2
    unfold ChartSpec.fromCoords
    rw [← B.basis.equivFun_symm_apply]
    apply B.basis.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    change B.basis.equivFun (((inner : ℝ) * p) • z.val) j = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ha j]
  obtain ⟨m, hm⟩ := hη w hw
  have hval : η z = (m : ℝ) / ((inner : ℝ) * p) :=
    (eq_div_iff hfac.ne').mpr (by simpa [w, mul_comm] using hm)
  have hm' : |(m : ℝ)| ≤ (inner : ℝ) * p * V := by
    rw [← hm, show η w = ((inner : ℝ) * p) * η z by exact η.map_smul _ _,
      abs_mul, abs_of_pos hfac]
    exact mul_le_mul_of_nonneg_left hV hfac.le
  let t : ℕ := inner * p
  have ht : 0 < t := Nat.mul_pos hgrid.2.1 hp
  let q : ℚ := Rat.divInt m (t : ℤ)
  have hq : (q : ℝ) = η z := by
    rw [show q = Rat.divInt m (t : ℤ) from rfl, Rat.cast_divInt, hval]
    push_cast
    rw [show (t : ℝ) = (inner : ℝ) * p from Nat.cast_mul _ _]
  have ht' : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  have hqheight := height_divInt_le (a := m) ht'
  refine ⟨q, hq, ?_⟩
  calc
    (rationalHeight q : ℝ) ≤ (max m.natAbs (t : ℤ).natAbs : ℕ) := by exact_mod_cast hqheight
    _ ≤ _ := by
      have habs : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
        cases m with
        | ofNat m => simp
        | negSucc m =>
          simp [Int.natAbs, abs_of_nonpos (show (-1 + -(m : ℝ)) ≤ 0 by
            linarith [Nat.cast_nonneg (α := ℝ) m])]
      rw [Int.natAbs_natCast, Nat.cast_max, habs]
      exact max_le (hm'.trans (le_max_left ..)) (by simp [t])

/-- In the central quotient the full image of the two central layers is a
line. Any lift with nonzero frequency spans it. -/
theorem inducedPairFrequency_line {N P R : NilpotentLieGroup.{u,v}} {s : ℕ}
    {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)} (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (L : P.Algebra →ₗ⁅ℝ⁆ R.Algebra) (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (hL : ∀ z, L z = 0 ↔ (l z).val ∈ centralKernel N s η)
    {T : Submodule ℝ R.Algebra} {ξ : T →ₗ[ℝ] ℝ}
    (hT : (T : Set R.Algebra) = {w | ∃ z : P.Algebra,
      (l z).val.1 ∈ (N.lowerCentral s).toSubmodule ∧
      (l z).val.2 ∈ (N.lowerCentral s).toSubmodule ∧ L z = w})
    (hξ : ∀ (z : P.Algebra) (a b : (N.lowerCentral s).toSubmodule) (hw : L z ∈ T),
      (l z).val = (a.val, b.val) → ξ ⟨L z, hw⟩ = η (a - b))
    (w₀ : T) (hw₀ : ξ w₀ ≠ 0) :
    ∀ w : T, w = (ξ w / ξ w₀) • w₀ := by
  have hlift (w : T) : ∃ x : P.Algebra, ∃ a b : (N.lowerCentral s).toSubmodule,
      L x = w.val ∧ (l x).val = (a.val, b.val) ∧ ξ w = η (a - b) := by
    have hw := w.property
    change w.val ∈ (T : Set R.Algebra) at hw
    rw [hT] at hw
    obtain ⟨x, ha, hb, hx⟩ := hw
    have hxT : L x ∈ T := hx.symm ▸ w.property
    refine ⟨x, ⟨_, ha⟩, ⟨_, hb⟩, hx, rfl, ?_⟩
    exact (congrArg ξ (show (⟨L x, hxT⟩ : T) = w from Subtype.ext hx)).symm.trans
      (hξ x ⟨_, ha⟩ ⟨_, hb⟩ hxT rfl)
  intro w
  obtain ⟨x, a, b, hx, hxab, hva⟩ := hlift w
  obtain ⟨y, c, d, hy, hycd, hvb⟩ := hlift w₀
  let r := ξ w / ξ w₀
  have hK : (l (x - r • y)).val ∈ centralKernel N s η := by
    refine ⟨a - r • c, b - r • d, ?_, ?_⟩
    · rw [map_sub, map_smul]
      change (l x).val - r • (l y).val = _
      rw [hxab, hycd]
      rfl
    · rw [show a - r • c - (b - r • d) = (a - b) - r • (c - d) by module]
      rw [map_sub, map_smul, ← hva, ← hvb]
      change ξ w - r * ξ w₀ = 0
      exact sub_eq_zero.mpr (by dsimp [r]; field_simp)
  have hEq := (hL _).mpr hK
  rw [map_sub, map_smul, hx, hy] at hEq
  exact Subtype.ext (sub_eq_zero.mp hEq)

theorem frequencyBound_of_line {R : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.Algebra) {T : Submodule ℝ R.Algebra} {ξ : T →ₗ[ℝ] ℝ}
    (w₀ : T) (hline : ∀ w : T, w = (ξ w / ξ w₀) • w₀)
    (j : Fin d) (hj : b.repr w₀.val j ≠ 0) :
    ∀ w : T, |ξ w| ≤ (|ξ w₀| / |b.repr w₀.val j|) * ‖b.equivFun w.val‖ := by
  intro w
  have hc : b.repr w.val j = (ξ w / ξ w₀) * b.repr w₀.val j := by
    have he := congrArg (fun z : T => b.repr z.val j) (hline w)
    simpa only [Submodule.coe_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] using he
  have hn : |b.repr w.val j| ≤ ‖b.equivFun w.val‖ :=
    by simpa [Real.norm_eq_abs] using norm_le_pi_norm (b.equivFun w.val) j
  have hp : 0 < |b.repr w₀.val j| := abs_pos.mpr hj
  by_cases hz : ξ w₀ = 0
  · have hw : w = 0 := by simpa [hz] using hline w
    simp [hw, hz]
  have he : |ξ w| = (|ξ w₀| / |b.repr w₀.val j|) * |b.repr w.val j| := by
    rw [hc, abs_mul, abs_div]
    field_simp [abs_ne_zero.mpr hj, abs_ne_zero.mpr hz]
  exact he.le.trans (mul_le_mul_of_nonneg_left hn (by positivity))



open private bracket_series from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bracket
open private entryHeight_mono entryHeight_sum_mul budget_mono_depth sumBound_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsInducedCoordinates
open private budget_ge doubled_square_control from MathGenome.Internal.LocalUniformity.LocalUniformity2026.InvPairModel

private theorem lastCentral {N : NilpotentLieGroup.{u,v}} {s : ℕ}
    (hs : 0 < s) (hcut : N.lowerCentral (s + 1) = ⊥)
    (z : (N.lowerCentral s).toSubmodule) (x : N.Algebra) : ⁅z.val, x⁆ = 0 := by
  have h := bracket_series (N := N) (n := s - 1) (x := x) z.property
  have he : s - 1 + 1 = s + 1 - 1 := by omega
  rw [he] at h
  change ⁅x, z.val⁆ ∈ N.lowerCentral (s + 1) at h
  rw [hcut] at h
  rw [← lie_skew _ x, (LieSubmodule.mem_bot _).mp h, neg_zero]

private def relativeKernel {N P : NilpotentLieGroup.{u,v}} {s : ℕ}
    {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)}
    (l : P.Algebra ≃ₗ⁅ℝ⁆ S) (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (hc : ∀ (z : (N.lowerCentral s).toSubmodule) (x : N.Algebra), ⁅z.val, x⁆ = 0) :
    LieIdeal ℝ P.Algebra :=
  (centralKernelIdeal (η := η) hc).comap (S.incl.comp l.toLieHom)

private theorem relativeKernel_central {N P : NilpotentLieGroup.{u,v}} {s : ℕ}
    {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)}
    (l : P.Algebra ≃ₗ⁅ℝ⁆ S) (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (hc : ∀ (z : (N.lowerCentral s).toSubmodule) (x : N.Algebra), ⁅z.val, x⁆ = 0)
    (z : relativeKernel l η hc) (x : P.Algebra) : ⁅z.val, x⁆ = 0 := by
  have hz : (l z.val).val ∈ centralKernel N s η := z.property
  obtain ⟨a, b, hab, _⟩ := hz
  apply l.injective
  apply Subtype.ext
  change (l ⁅z.val, x⁆).val = (l 0).val
  rw [LieEquiv.map_lie, map_zero]
  change ⁅(l z.val).val, (l x).val⁆ = 0
  rw [hab]
  exact Prod.ext (hc _ _) (hc _ _)

private theorem centralPair_mem {N : NilpotentLieGroup.{u,v}} {k s : ℕ}
    (M : FilteredNilmanifold N k) (hs : 2 ≤ s)
    (a b : (N.lowerCentral s).toSubmodule) :
    (a.val,b.val) ∈ pairLayer M 0 := by
  refine ⟨M.decreasing (by omega : 1 ≤ s)
    (central_mem_filtration M (by omega : 0 < s) b.property), ?_⟩
  exact M.decreasing hs (central_mem_filtration M (by omega : 0 < s) (a - b).property)

private def liftCentralPair {N P : NilpotentLieGroup.{u,v}} {k s : ℕ}
    {M : FilteredNilmanifold N k} {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)}
    (hS : (S : Set _) = pairLayer M 0) (hs : 2 ≤ s) (l : P.Algebra ≃ₗ⁅ℝ⁆ S) :
    (N.lowerCentral s).toSubmodule × (N.lowerCentral s).toSubmodule →ₗ[ℝ] P.Algebra :=
  let C := (N.lowerCentral s).toSubmodule
  l.symm.toLinearEquiv.toLinearMap.comp
    ((C.subtype.prodMap C.subtype).codRestrict S.toSubmodule (fun z => by
      change (z.1.val, z.2.val) ∈ (S : Set (N.Algebra × N.Algebra))
      rw [hS]
      exact centralPair_mem M hs z.1 z.2))

private theorem liftCentralPair_apply {N P : NilpotentLieGroup.{u,v}} {k s : ℕ}
    {M : FilteredNilmanifold N k} {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)}
    (hS : (S : Set _) = pairLayer M 0) (hs : 2 ≤ s) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (z : (N.lowerCentral s).toSubmodule × (N.lowerCentral s).toSubmodule) :
    (l (liftCentralPair hS hs l z)).val = (z.1.val, z.2.val) := by
  change (l (l.symm _)).val = _
  rw [l.apply_symm_apply]
  rfl

private theorem linearMap_entry {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {d e : ℕ}
    (a : Module.Basis (Fin d) ℝ V) (b : Module.Basis (Fin e) ℝ W)
    (f : V →ₗ[ℝ] W) (x : V) (j : Fin e) :
    b.repr (f x) j = ∑ i, a.repr x i * b.repr (f (a i)) j := by
  conv_lhs => rw [← a.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

private theorem controlledBasis {N : NilpotentLieGroup.{u,v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) {V : Submodule ℝ N.Algebra}
    {A : ℝ} {D : ℕ}
    (hV : ControlledSubspace A D (V.map b.equivFun.toLinearMap)) :
    ∃ (m : ℕ) (a : Module.Basis (Fin m) ℝ V), m ≤ d ∧
      ∀ i j, RationalEntryHeightAtMost (b.repr (a i : N.Algebra) j) (Q A D) := by
  obtain ⟨m, K, _, _, hK, hli, hspan⟩ := hV
  let E := V.equivMapOfInjective b.equivFun.toLinearMap b.equivFun.injective
  let a := ((Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)).map E.symm
  have ha (i : Fin m) : b.equivFun (a i : N.Algebra) = fun j => (K j i : ℝ) := by
    change ((E (a i)).val : Fin d → ℝ) = _
    simp [a]
  have hle : m ≤ d := by
    simpa using hli.fintype_card_le_finrank
  exact ⟨m, a, hle, fun i j => ⟨K j i, (congrFun (ha i) j).symm, hK j i⟩⟩

private theorem height_abs_le {x : ℝ} {H : ℕ}
    (hx : RationalEntryHeightAtMost x H) : |x| ≤ (H : ℝ) := by
  obtain ⟨a, ha, hh⟩ := hx
  have hden : (1 : ℝ) ≤ a.den := by exact_mod_cast a.pos
  have hn : (a.num.natAbs : ℝ) ≤ H := (Nat.cast_le.mpr (le_max_left _ _)).trans hh
  have he := congrArg ((↑) : ℚ → ℝ) (Rat.num_div_den a)
  rw [← ha, ← he]
  push_cast
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a.den), ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast]
  exact (div_le_self (by positivity) hden).trans hn

private theorem height_inv {x : ℝ} {H : ℕ}
    (hx : RationalEntryHeightAtMost x H) : RationalEntryHeightAtMost x⁻¹ H := by
  obtain ⟨a, ha, hh⟩ := hx
  exact ⟨a⁻¹, by simp only [Rat.cast_inv, ha],
    (Nat.cast_le.mpr (RationalOps.arithmetic a a).2.2.2).trans hh⟩

private theorem height_mul_entry {x y : ℝ} {H : ℕ}
    (hx : RationalEntryHeightAtMost x H) (hy : RationalEntryHeightAtMost y H) :
    RationalEntryHeightAtMost (x * y) (H * H : ℕ) := by
  obtain ⟨a, ha, hh⟩ := hx
  obtain ⟨b, hb, hk⟩ := hy
  refine ⟨a * b, by simp [ha, hb], ?_⟩
  exact_mod_cast (RationalOps.arithmetic a b).1.trans
    (Nat.mul_le_mul (Nat.cast_le.mp hh) (Nat.cast_le.mp hk))

private theorem height_sub_entry {x y : ℝ} {H : ℕ}
    (hx : RationalEntryHeightAtMost x H) (hy : RationalEntryHeightAtMost y H) :
    RationalEntryHeightAtMost (x - y) (2 * (H * H) : ℕ) := by
  obtain ⟨a, ha, hh⟩ := hx
  obtain ⟨b, hb, hk⟩ := hy
  refine ⟨a - b, by simp [ha, hb], ?_⟩
  exact_mod_cast (RationalOps.arithmetic a b).2.2.1.trans
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.cast_le.mp hh) (Nat.cast_le.mp hk)))

private theorem height_neg_entry {x : ℝ} {H : ℕ}
    (hx : RationalEntryHeightAtMost x H) : RationalEntryHeightAtMost (-x) H := by
  obtain ⟨a, ha, hh⟩ := hx
  exact ⟨-a, by simp [ha], by simpa [rationalHeight] using hh⟩

private theorem integral_basis_values {N : NilpotentLieGroup.{u,v}} {k d m inner outer H : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    {V : Submodule ℝ N.Algebra} (a : Module.Basis (Fin m) ℝ V) (η : V →ₗ[ℝ] ℝ)
    (hη : IntegralFrequency M η)
    (hgrid : GridsSpec.HasLogarithmicGrids B.basis M.lattice outer inner)
    (hH : 1 ≤ H) (hi : inner ≤ H)
    (ha : ∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) H)
    (hb : ∀ z : V, |η z| ≤ (H : ℝ) * ‖B.basis.equivFun z.val‖) :
    ∀ i, RationalEntryHeightAtMost (η (a i)) (H ^ (d + 3) : ℕ) := by
  intro i
  choose w hw hh using ha i
  obtain ⟨p, hp, hpp, hclear⟩ := RationalOps.commonDenominator w H hH
    (fun j => (le_max_right _ _).trans (Nat.cast_le.mp (hh j)))
  have hg : B.basis.equivFun (a i).val ∈ GridsSpec.DenominatorGrid d p := by
    intro j
    obtain ⟨g, hg⟩ := hclear j
    refine ⟨g, ?_⟩
    change (p : ℝ) * B.basis.repr (a i : N.Algebra) j = _
    rw [← hw j, hg]
    push_cast
    field_simp [show (p : ℝ) ≠ 0 by positivity]
  have hn : ‖B.basis.equivFun (a i).val‖ ≤ (H : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    exact height_abs_le (ha i j)
  have hval : |η (a i)| ≤ (H : ℝ) * H := (hb _).trans (by gcongr)
  have hh' := rationalValue_of_integralFrequency B η hη hgrid (a i) hpp hg _ hval
  obtain ⟨q, hq, hh⟩ := hh'
  have hp' : (p : ℝ) ≤ (H : ℝ) ^ d := by simpa using (Nat.cast_le.mpr hp : (p : ℝ) ≤ _)
  have hhi : (inner : ℝ) ≤ H := by exact_mod_cast hi
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  refine ⟨q, hq, hh.trans ?_⟩
  push_cast
  apply max_le
  · calc
      (inner : ℝ) * p * ((H : ℝ) * H) ≤ (H : ℝ) * H ^ d * (H * H) := by gcongr
      _ = (H : ℝ) ^ (d + 3) := by rw [pow_add]; ring
  · calc
      (inner : ℝ) * p ≤ (H : ℝ) * H ^ d * (H * H) := by
        have hsq : (1 : ℝ) ≤ (H : ℝ) * H := by nlinarith
        calc
          _ ≤ (H : ℝ) * H ^ d := by gcongr
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hsq
      _ = (H : ℝ) ^ (d + 3) := by rw [pow_add]; ring

private theorem budget_sum {n m H : ℕ} (hH : 1 ≤ H) (hm : m ≤ n) :
    RationalOpsSpec.sumBound m (H * H) ≤ GridsSpec.budget n H 1 := by
  have hb := budget_ge n H 0 hH
  exact (sumBound_mono (Nat.mul_le_mul hb hb)).trans
    (RationalOps.iteratedGrowth n H 0 m hH hm).1.2.2.1

private theorem budget_arithmetic {n H : ℕ} (hn : 2 ≤ n) (hH : 1 ≤ H) :
    2 * (H * H) ≤ GridsSpec.budget n H 1 := by
  apply le_trans _ (budget_sum hH hn)
  simp only [RationalOpsSpec.sumBound, max_eq_right (by decide : 1 ≤ 2)]
  exact Nat.mul_le_mul_left 2 (le_self_pow₀ (Nat.mul_pos hH hH) (by decide))

private theorem budget_power {n p H : ℕ} (hp : p ≤ n) (hH : 1 ≤ H) :
    H ^ p ≤ GridsSpec.budget n H 1 := by
  unfold GridsSpec.budget RationalOpsSpec.iteratedBudget
  have hbase : H ≤ (n + 2) * H := by nlinarith
  apply (Nat.pow_le_pow_left hbase _).trans
  apply Nat.pow_le_pow_right (by positivity)
  exact hp.trans ((by omega : n ≤ n + 2).trans
    (le_self_pow₀ (by omega : 1 ≤ n + 2) (by decide)))

private theorem liftCentralPair_height {N P : NilpotentLieGroup.{u,v}} {k d e s n H : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    {X : FilteredNilmanifold P k} (BX : AdaptedIntegralBasis X e)
    {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)}
    (hS : (S : Set _) = pairLayer M 0) (hs : 2 ≤ s) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (J : ((Fin d → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin e → ℝ))
    (hJ : ∀ j i, RationalEntryHeightAtMost (J (Pi.single j 1, 0) i) H ∧
      RationalEntryHeightAtMost (J (0, Pi.single j 1) i) H)
    (hrec : ∀ z, J (B.basis.equivFun (l z).val.1, B.basis.equivFun (l z).val.2) =
      BX.basis.equivFun z)
    (hH : 1 ≤ H) (hn : d ≤ n)
    (a : (N.lowerCentral s).toSubmodule)
    (ha : ∀ j, RationalEntryHeightAtMost (B.basis.repr a.val j) H) :
    ∀ i, RationalEntryHeightAtMost (BX.basis.repr (liftCentralPair hS hs l (a, 0)) i)
      (GridsSpec.budget n H 1) ∧
      RationalEntryHeightAtMost (BX.basis.repr (liftCentralPair hS hs l (0, a)) i)
        (GridsSpec.budget n H 1) := by
  let b := Pi.basisFun ℝ (Fin d)
  have hleft (x : Fin d → ℝ) (i : Fin e) :
      J (x, 0) i = ∑ j, x j * J (Pi.single j 1, 0) i := by
    conv_lhs => rw [← b.sum_repr x]
    let f := J.comp (LinearMap.inl ℝ (Fin d → ℝ) (Fin d → ℝ))
    change f (∑ j, b.repr x j • b j) i = _
    simp [f, b, Pi.basisFun_apply, smul_eq_mul]
  have hright (x : Fin d → ℝ) (i : Fin e) :
      J (0, x) i = ∑ j, x j * J (0, Pi.single j 1) i := by
    conv_lhs => rw [← b.sum_repr x]
    let f := J.comp (LinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ))
    change f (∑ j, b.repr x j • b j) i = _
    simp [f, b, Pi.basisFun_apply, smul_eq_mul]
  intro i
  have h (z : (N.lowerCentral s).toSubmodule × (N.lowerCentral s).toSubmodule) :
      BX.basis.repr (liftCentralPair hS hs l z) i =
        J (B.basis.equivFun z.1.val, B.basis.equivFun z.2.val) i := by
    have hh := congrFun (hrec (liftCentralPair hS hs l z)) i
    rw [liftCentralPair_apply] at hh
    exact hh.symm
  constructor
  · rw [h]
    change RationalEntryHeightAtMost (J (B.basis.equivFun a.val, B.basis.equivFun 0) i) _
    rw [map_zero, hleft]
    exact entryHeight_mono (budget_sum hH hn)
      (entryHeight_sum_mul hH _ _ ha (fun j => (hJ j i).1))
  · rw [h]
    change RationalEntryHeightAtMost (J (B.basis.equivFun 0, B.basis.equivFun a.val) i) _
    rw [map_zero, hright]
    exact entryHeight_mono (budget_sum hH hn)
      (entryHeight_sum_mul hH _ _ ha (fun j => (hJ j i).2))

private theorem basis_detects {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (a : Module.Basis (Fin m) ℝ V) (η : V →ₗ[ℝ] ℝ) (hη : η ≠ 0) :
    ∃ j, η (a j) ≠ 0 := by
  by_contra! h
  exact hη (a.ext fun i => by simpa using h i)

private theorem kernelBasis {N P : NilpotentLieGroup.{u,v}} {k e s m n H : ℕ}
    {M : FilteredNilmanifold N k} {X : FilteredNilmanifold P k}
    (BX : AdaptedIntegralBasis X e)
    {S : LieSubalgebra ℝ (N.Algebra × N.Algebra)}
    (hS : (S : Set _) = pairLayer M 0) (hs : 2 ≤ s) (l : P.Algebra ≃ₗ⁅ℝ⁆ S)
    (η : (N.lowerCentral s).toSubmodule →ₗ[ℝ] ℝ)
    (hc : ∀ (z : (N.lowerCentral s).toSubmodule) (x : N.Algebra), ⁅z.val, x⁆ = 0)
    (a : Module.Basis (Fin m) ℝ (N.lowerCentral s).toSubmodule) (j : Fin m)
    (hj : η (a j) ≠ 0) (hn : 2 ≤ n) (hH : 1 ≤ H)
    (hvalues : ∀ i, RationalEntryHeightAtMost (η (a i)) H)
    (hcoords : ∀ i r, RationalEntryHeightAtMost
        (BX.basis.repr (liftCentralPair hS hs l (a i, 0)) r) H ∧
      RationalEntryHeightAtMost (BX.basis.repr (liftCentralPair hS hs l (0, a i)) r) H) :
    let I := relativeKernel l η hc
    ∃ (f : ℕ) (b : Module.Basis (Fin f) ℝ I), f ≤ e ∧
      ∀ i r, RationalEntryHeightAtMost (BX.basis.repr (b i : P.Algebra) r)
        (GridsSpec.budget n (GridsSpec.budget n (GridsSpec.budget n H 1) 1) 1) := by
  classical
  dsimp only
  let I := relativeKernel l η hc
  let V := (N.lowerCentral s).toSubmodule
  let lift := liftCentralPair hS hs l
  let δ : V × V →ₗ[ℝ] ℝ := η.comp (LinearMap.fst ℝ V V - LinearMap.snd ℝ V V)
  let p : V × V := (a j, 0)
  have hp : δ p = η (a j) := by simp [δ, p]
  let proj : V × V →ₗ[ℝ] V × V :=
    LinearMap.id - (δ p)⁻¹ • δ.smulRight p
  have hproj (z : V × V) : proj z = z - (δ z * (δ p)⁻¹) • p := by
    simp [proj, mul_comm, smul_smul]
  have hzero (z : V × V) : δ (proj z) = 0 := by
    rw [hproj, map_sub, map_smul]
    change δ z - δ z * (δ p)⁻¹ * δ p = 0
    field_simp [hp, hj]
    ring
  let F := lift.comp proj
  have hF : LinearMap.range F = I.toSubmodule := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change (l (lift (proj z))).val ∈ centralKernel N s η
      exact ⟨(proj z).1, (proj z).2, liftCentralPair_apply hS hs l _, hzero z⟩
    · rintro ⟨v, w, hw, hδ⟩
      have hh : proj (v, w) = (v, w) := by
        rw [hproj, show δ (v, w) = 0 from hδ, zero_mul, zero_smul, sub_zero]
      refine ⟨(v,w), ?_⟩
      change lift (proj (v,w)) = x
      rw [hh]
      apply l.injective
      apply Subtype.ext
      exact (liftCentralPair_apply hS hs l _).trans hw.symm
  have hspan : Submodule.span ℝ (Set.range (F ∘ (a.prod a))) = I.toSubmodule := by
    rw [← hF, Set.range_comp]
    rw [← Submodule.map_span, (a.prod a).span_eq, Submodule.map_top]
  let : FiniteDimensional ℝ P.Algebra := Module.Finite.of_basis BX.basis
  obtain ⟨v, hv, hspan', hli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range (F ∘ (a.prod a)))
  let b := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (hspan'.trans hspan))
  have hb (i : _) : (b i : P.Algebra) = v i := by simp [b]
  have hdim : Module.finrank ℝ P.Algebra = e := by simpa using Module.finrank_eq_card_basis BX.basis
  refine ⟨_, b, ?_, ?_⟩
  · rw [hspan, ← hdim]
    exact Submodule.finrank_le _
  · intro i r
    obtain ⟨q, hq⟩ := hv i
    rw [hb, ← hq]
    change RationalEntryHeightAtMost (BX.basis.repr (lift (proj ((a.prod a) q))) r) _
    rw [hproj, map_sub, map_smul, map_sub, map_smul, Finsupp.sub_apply,
      Finsupp.smul_apply, smul_eq_mul]
    have hb₁ : RationalEntryHeightAtMost (BX.basis.repr (lift ((a.prod a) q)) r) H := by
      cases q with
      | inl i => rw [Module.Basis.prod_apply]; exact (hcoords i r).1
      | inr i => rw [Module.Basis.prod_apply]; exact (hcoords i r).2
    have hδ : RationalEntryHeightAtMost (δ ((a.prod a) q)) H := by
      cases q with
      | inl i => simpa [δ] using hvalues i
      | inr i => simpa [δ] using height_neg_entry (hvalues i)
    let H₁ := GridsSpec.budget n H 1
    let H₂ := GridsSpec.budget n H₁ 1
    have h₁ : H ≤ H₁ := budget_ge _ _ _ hH
    have h₂ : H₁ ≤ H₂ := budget_ge _ _ _ (hH.trans h₁)
    have ha₁ := entryHeight_mono
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (budget_arithmetic hn hH))
      (height_mul_entry hδ (height_inv (hp.symm ▸ hvalues j)))
    have ha₂ := entryHeight_mono
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (budget_arithmetic hn (hH.trans h₁)))
      (height_mul_entry ha₁ (entryHeight_mono h₁ (hcoords j r).1))
    exact entryHeight_mono (budget_arithmetic hn ((hH.trans h₁).trans h₂))
      (height_sub_entry (entryHeight_mono (h₁.trans h₂) hb₁) ha₂)

open private budget_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.GridsQuotient

private theorem map_equiv_image {G H K : Type*} [Group G] [Group H] [Group K]
    (f : H ≃* K) (π : G →* K) (V : Subgroup H) (W : Subgroup G)
    (h : V.map f.toMonoidHom = W.map π) :
    V = W.map (f.symm.toMonoidHom.comp π) := by
  have he := congrArg (Subgroup.map f.symm.toMonoidHom) h
  rw [Subgroup.map_map, Subgroup.map_map] at he
  exact (show (V.map (f.symm.toMonoidHom.comp f.toMonoidHom)) = V by
    have hid : f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id H :=
      MonoidHom.ext f.symm_apply_apply
    rw [hid, Subgroup.map_id]) ▸ he

private theorem controlledFrequency_of_pivot {R : NilpotentLieGroup.{u,v}} {k t G E D : ℕ}
    {Y : FilteredNilmanifold R k} (BY : AdaptedIntegralBasis Y t)
    {T : Submodule ℝ R.Algebra} {ξ : T →ₗ[ℝ] ℝ} {A : ℝ}
    (w₀ : T) (i : Fin t) (hi : BY.basis.repr w₀.val i ≠ 0)
    (hline : ∀ w : T, w = (ξ w / ξ w₀) • w₀)
    (hPivot : RationalEntryHeightAtMost (BY.basis.repr w₀.val i) G)
    (hValue : RationalEntryHeightAtMost (ξ w₀) G)
    (hG : (G : ℝ) ≤ Q A E) (hA : 2 ≤ A) (hD : E + 2 ≤ D) :
    ControlledFrequency BY A D ξ := by
  have habs := height_abs_le (height_inv hPivot)
  rw [abs_inv] at habs
  have hval := height_abs_le hValue
  have hconst : |ξ w₀| / |BY.basis.repr w₀.val i| ≤ Q A D := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (G : ℝ) * G := by gcongr
      _ ≤ 2 * Q A E ^ 2 := by
        have hnonneg : 0 ≤ (G : ℝ) := Nat.cast_nonneg G
        nlinarith [mul_le_mul hG hG hnonneg (Real.exp_pos _).le]
      _ ≤ Q A D := (doubled_square_control A E hA).trans
        (InvSize.boundsMonotone A _ D hA hD).2
  intro z
  exact (frequencyBound_of_line BY.basis w₀ hline i hi z).trans
    (mul_le_mul_of_nonneg_right hconst (norm_nonneg _))

set_option maxHeartbeats 2500000 in
theorem quotient : quotientStatement.{u,v} := by
  classical
  intro k C
  obtain ⟨Bexp, hBases⟩ := Bracket.layerBases.{u,v} k C
  choose cg hg using fun j : Fin (k + 1) => Grids.ambientGrids.{u,v} j.val k
  choose cq hq using fun j : Fin (k + 1) => GridsQuotient.quotientGrids.{u,v} j.val k
  let gdepth := Finset.univ.sup cg
  let qdepth := Finset.univ.sup cq
  let E := max C Bexp
  let Depth := gdepth + 8 + qdepth + 5
  obtain ⟨Fexp, hFexp⟩ := Grids.budget.2.2 Depth (C + 3) (E + 2)
  let D := max C (Fexp + 2)
  refine ⟨D, ?_⟩
  intro A N P d e s M B X BX S l J₀ η hA hd he hs hN hP hB hBX hS hJ₀ hrec hη hηB hηI
  have hsk := class_le_degree_of_frequency M (by omega : 0 < s) η hη
  let j : Fin (k + 1) := ⟨s, by omega⟩
  let n := d + e + 3
  have hn : (n : ℝ) ≤ A ^ (C + 3) := by
    change (d : ℝ) ≤ A ^ C at hd
    change (e : ℝ) ≤ A ^ C at he
    have hp : (1 : ℝ) ≤ A ^ C := one_le_pow₀ (by linarith)
    have h8 : (8 : ℝ) ≤ A ^ 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ A ^ 3 := pow_le_pow_left₀ (by norm_num) hA 3
    dsimp [n]
    push_cast
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_left h8 (show 0 ≤ A ^ C by positivity)]
  let R₀ := Q A E
  let H₀ := ⌈R₀⌉₊
  have hR₀ : 1 ≤ R₀ := Real.one_le_exp (pow_nonneg (by linarith) _)
  have hH₀ : 1 ≤ H₀ := Nat.one_le_ceil_iff.mpr (by positivity : 0 < Real.exp (A ^ E))
  have hh₀ : (H₀ : ℝ) ≤ Q A (E + 2) := by
    have htwo := doubled_square_control A E hA
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ R₀)).le.trans
      ((show R₀ + 1 ≤ 2 * R₀ ^ 2 by nlinarith).trans htwo)
  have hC₀ : Q A C ≤ (H₀ : ℝ) :=
    ((InvSize.boundsMonotone A C E hA (le_max_left ..)).2).trans (Nat.le_ceil _)
  have hB₀ : Q A Bexp ≤ (H₀ : ℝ) :=
    ((InvSize.boundsMonotone A Bexp E hA (le_max_right ..)).2).trans (Nat.le_ceil _)
  have grow {x H K : ℝ} (h : H ≤ K) (hx : RationalEntryHeightAtMost x H) :
      RationalEntryHeightAtMost x K := by
    obtain ⟨a, ha, hh⟩ := hx
    exact ⟨a, ha, hh.trans h⟩
  let H := GridsSpec.budget n H₀ gdepth
  have h₀H : H₀ ≤ H := budget_ge _ _ _ hH₀
  have hH : 1 ≤ H := hH₀.trans h₀H
  have hgH : GridsSpec.budget d H₀ (cg j) ≤ H :=
    budget_mono (by dsimp [n]; omega) le_rfl (Finset.le_sup (Finset.mem_univ j)) hH₀
  have hBrat : ChartSpec.RationalBasis B.basis H₀ := fun i j r => grow hC₀ (hB i j r)
  obtain ⟨inner, outer, hi, _, hgrid, _⟩ := hg j N d H₀ M B hN hH₀ hBrat
  obtain ⟨m, a, _, ha⟩ := controlledBasis B.basis ((hBases B A hA hd hB).2.1 s)
  have haH (i j) : RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) H :=
    entryHeight_mono h₀H (grow hB₀ (ha i j))
  let H₁ := GridsSpec.budget n H 1
  have hHH₁ : H ≤ H₁ := budget_ge _ _ _ hH
  have hH₁ : 1 ≤ H₁ := hH.trans hHH₁
  have hvals (i) : RationalEntryHeightAtMost (η (a i)) H₁ :=
    entryHeight_mono (budget_power (show d + 3 ≤ n by dsimp [n]; omega) hH)
      (integral_basis_values B a η hηI hgrid hH (hi.trans hgH) haH
        (fun z => (hηB z).trans (mul_le_mul_of_nonneg_right
          (hC₀.trans (by exact_mod_cast h₀H)) (norm_nonneg _))) i)
  have hcoords := liftCentralPair_height B BX hS hs l J₀
    (fun j i => ⟨entryHeight_mono h₀H (grow hC₀ (hJ₀ j i).1),
      entryHeight_mono h₀H (grow hC₀ (hJ₀ j i).2)⟩)
    hrec hH (show d ≤ n by dsimp [n]; omega)
  obtain ⟨p, hp⟩ := basis_detects a η hη
  let hc := lastCentral (by omega : 0 < s) hN
  let I := relativeKernel l η hc
  let next := fun R => GridsSpec.budget n R 1
  obtain ⟨mI, bI, hmI, hbI⟩ :=
    kernelBasis BX hS hs l η hc a p hp (show 2 ≤ n by dsimp [n]; omega) hH₁ hvals
      (fun i => hcoords (a i) (haH i))
  let K := GridsSpec.budget n H₀ (gdepth + 8)
  have hnext {R c : ℕ} (h : R ≤ GridsSpec.budget n H₀ c) :
      next R ≤ GridsSpec.budget n H₀ (c + 2) := by
    exact (budget_mono le_rfl h le_rfl (hH₀.trans (budget_ge _ _ _ hH₀))).trans
      (GridsInducedCoordinates.iteratedBudget_comp hH₀)
  have hK : next (next (next H₁)) ≤ K :=
    hnext (hnext (hnext (hnext (le_refl H))))
  have hK₀ : H₀ ≤ K := budget_ge _ _ _ hH₀
  have hK₁ : H₁ ≤ K := (hnext (le_refl H)).trans
    (budget_mono_depth hH₀ (by omega))
  have h1K := hH₀.trans hK₀
  have hBI (i j) : RationalEntryHeightAtMost (BX.basis.repr (bI i : P.Algebra) j) K :=
    entryHeight_mono hK (hbI i j)
  obtain ⟨U, hUn, _hU, _hlattice, _hlayers,
    R, Y, f, L, J, t, b, ht, _hf, hfs, hR, hker, hRight, hExp, _hLog,
    hJlayer, hLat, hLayer, hLrat, hJrat, _hflag, _hb, _hgrids, BY, hChange, hBY, _⟩ :=
    hq j P e K X BX I mI bI hP h1K (fun i j r => entryHeight_mono hK₀ (grow hC₀ (hBX i j r))) hBI
  let π := QuotientGroup.mk' U
  let q := f.symm.toMonoidHom.comp π
  have hqExp (z : P.Algebra) : q (P.exp z) = R.exp (L z) :=
    f.symm_apply_eq.mpr (hExp z).symm
  have hL (z : P.Algebra) : L z = 0 ↔ (l z).val ∈ centralKernel N s η := by
    change z ∈ L.toLinearMap.ker ↔ _
    rw [hker]
    rfl
  let W := GridsSpec.budget e K (cq j)
  have hKW : K ≤ W := budget_ge _ _ _ h1K
  have hW : 1 ≤ W := h1K.trans hKW
  let V := GridsSpec.budget n W 1
  have hWV : W ≤ V := budget_ge _ _ _ hW
  have hV := hW.trans hWV
  have hLactual (i j) : RationalEntryHeightAtMost (BY.basis.repr (L (BX.basis i)) j) V := by
    rw [show BY.basis.repr (L (BX.basis i)) j = _ from
      by simpa only [LinearMap.id_apply] using
        linearMap_entry b BY.basis LinearMap.id (L (BX.basis i)) j]
    exact entryHeight_mono (budget_sum hW (show t ≤ n by dsimp [n]; omega))
      (entryHeight_sum_mul hW _ _ (hLrat i) (fun a => hChange.2 a j))
  have hJactual (i j) : RationalEntryHeightAtMost (BX.basis.repr (J (BY.basis i)) j) V := by
    rw [linearMap_entry b BX.basis J (BY.basis i) j]
    exact entryHeight_mono (budget_sum hW (show t ≤ n by dsimp [n]; omega))
      (entryHeight_sum_mul hW _ _ (hChange.1 i) (fun a => hJrat a j))
  have hWle : W ≤ GridsSpec.budget n H₀ (gdepth + 8 + qdepth + 1) :=
    (budget_mono (show e ≤ n by dsimp [n]; omega) le_rfl (Finset.le_sup (Finset.mem_univ j))
      h1K).trans (GridsInducedCoordinates.iteratedBudget_comp hH₀)
  have hVle := hnext hWle
  let G := GridsSpec.budget n V 1
  have hVG : V ≤ G := budget_ge _ _ _ hV
  have hGle : G ≤ GridsSpec.budget n H₀ Depth := by
    exact (hnext hVle).trans (budget_mono_depth hH₀ (by dsimp [Depth]; omega))
  have hGQ : (G : ℝ) ≤ Q A Fexp :=
    (Nat.cast_le.mpr hGle).trans (hFexp A n H₀ hA hH₀ hn hh₀)
  have hQD (x : ℕ) (hh : x ≤ D) : Q A x ≤ Q A D := (InvSize.boundsMonotone A x D hA hh).2
  have hGD : (G : ℝ) ≤ Q A D := hGQ.trans (hQD _ (by dsimp [D]; omega))
  have hcount (x : ℕ) (hx : x ≤ e) : ControlledCount A D x :=
    (Nat.cast_le.mpr hx).trans (he.trans (InvSize.boundsMonotone A C D hA (le_max_left ..)).1)
  obtain ⟨T, ξ, hT, hξ⟩ := inducedPairFrequency l L hL
  let z₀ := liftCentralPair hS hs l (a p, 0)
  have hz₀ : (l z₀).val = ((a p).val, (0 : N.Algebra)) := liftCentralPair_apply hS hs l _
  have hzT : L z₀ ∈ T := by
    change L z₀ ∈ (T : Set _)
    rw [hT]
    refine ⟨z₀, ?_, ?_, rfl⟩
    · rw [hz₀]; exact (a p).property
    · rw [hz₀]; exact Submodule.zero_mem _
  let w₀ : T := ⟨L z₀, hzT⟩
  have hwη : ξ w₀ = η (a p) := by
    simpa [w₀] using hξ z₀ (a p) 0 hzT hz₀
  have hw : ξ w₀ ≠ 0 := hwη.trans_ne hp
  have hw₀ : w₀.val ≠ 0 := by
    intro h
    exact hw (by rw [show w₀ = 0 from Subtype.ext h, map_zero])
  have hnr : ∃ i, BY.basis.repr w₀.val i ≠ 0 := by
    by_contra! h
    exact hw₀ (BY.basis.repr.injective (Finsupp.ext (by simpa using h)))
  obtain ⟨i, hi⟩ := hnr
  have hPivot : RationalEntryHeightAtMost (BY.basis.repr w₀.val i) G := by
    change RationalEntryHeightAtMost (BY.basis.repr (L z₀) i) G
    change RationalEntryHeightAtMost (BY.basis.repr (L.toLinearMap z₀) i) G
    rw [linearMap_entry BX.basis BY.basis L.toLinearMap z₀ i]
    have ha (j) : RationalEntryHeightAtMost (BX.basis.repr z₀ j) V :=
      entryHeight_mono ((hK₁.trans hKW).trans hWV) ((hcoords (a p) (haH p) j).1)
    exact entryHeight_mono (budget_sum hV (show e ≤ n by dsimp [n]; omega))
      (entryHeight_sum_mul hV _ _ ha (fun j => hLactual j i))
  have hξvalue : RationalEntryHeightAtMost (ξ w₀) G := by
    rw [hwη]
    exact entryHeight_mono (((hK₁.trans hKW).trans hWV).trans hVG) (hvals p)
  have hline : ∀ w : T, w = (ξ w / ξ w₀) • w₀ :=
    inducedPairFrequency_line l L η hL hT hξ w₀ hw
  have hξbound : ControlledFrequency BY A D ξ :=
    controlledFrequency_of_pivot BY w₀ i hi hline hPivot hξvalue hGQ hA (le_max_right ..)
  have hcast {x : ℝ} {H' : ℕ} (hH' : H' ≤ G) (hx : RationalEntryHeightAtMost x H') :
      RationalEntryHeightAtMost x (Q A D) :=
    grow ((Nat.cast_le.mpr hH').trans hGD) hx
  refine ⟨I, mI, bI, R, Y, t, BY, q, L, J, T, ξ, fun _ => Iff.rfl,
    relativeKernel_central l η hc, hcount _ hmI,
    fun i j => hcast (((hKW.trans hWV).trans hVG)) (hBI i j),
    hfs.comp continuous_quotient_mk',
    f.symm.surjective.comp (QuotientGroup.mk'_surjective U), hRight.surjective,
    hR, ht, hcount _ ht, fun i j r => hcast (hWV.trans hVG) (hBY i j r),
    fun i j => hcast hVG (hLactual i j), fun i j => hcast hVG (hJactual i j),
    hRight, hJlayer, hqExp, hL, map_equiv_image f π _ _ hLat,
    fun i => map_equiv_image f π _ _ (hLayer i), hT, hξ, hξbound⟩

end

end LocalUniformity.InvPairCentralQuotient
