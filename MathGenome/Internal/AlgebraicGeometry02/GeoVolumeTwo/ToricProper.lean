import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricProper
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ToricOrbits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SignTest
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Batteries.Tactic.OpenPrivate

noncomputable section
open AlgebraicGeometry CategoryTheory GeoVolumeTwo.Toric
namespace GeoVolumeTwo.ToricProper
open AddMonoidAlgebra
universe u
variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
  {Δ Θ : Set (Set (RealSpace N))} {σ τ : Set (RealSpace N)}

set_option backward.isDefEq.respectTransparency false in
lemma birational (A : Model k Δ) (B : Model k Θ) (p : A.X.left ⟶ B.X.left)
    (hp : Induced A B (RingHom.id k) LinearMap.id p) :
    A.embedding.left ≫ p = B.embedding.left := by
  have h := hp.2.2.2.1
  change _ = ToricCharts.torusMap _ _ ≫ _ at h
  rwa [ToricCharts.torus_id,Category.id_comp] at h

lemma fullOfIntegral (h : IsFan Δ) (hZ : ∀ w : N, toReal N w ∈ support Δ) :
    support Δ = Set.univ := by
  classical
  let _ := moduleTopology ℝ (RealSpace N)
  have hc : IsClosed (support Δ) := by
    apply h.2.1.1.isClosed_sUnion
    intro σ hs
    obtain ⟨S,hS⟩ := ConeDual.inequalities h.1 (h.2.1.2.1 _ hs).1
    rw [show σ = ⋂ m ∈ S, {x | 0 ≤ extendCharacter N m x} by
      ext x; simp only [Set.mem_iInter,Set.mem_ofPred_eq,hS]]
    exact isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_le continuous_const (IsModuleTopology.continuous_of_linearMap _)
  have hr : RationalPolyhedral (Set.univ : Set (RealSpace N)) := by
    obtain ⟨hf,hr⟩ := h.1
    let b := Module.Free.chooseBasis ℤ N
    apply ConeDual.generatedTop (toReal N) b
    intro x
    exact ⟨_, by simpa only [Module.Basis.baseChange_apply,toReal,TensorProduct.mk_apply]
      using! (b.baseChange ℝ).sum_repr x⟩
  apply Set.eq_univ_of_univ_subset
  refine (ConeDual.density h.1 hr).trans (closure_minimal ?_ hc)
  rintro x ⟨_,d,hd,w,hw⟩
  obtain ⟨σ,hs,hm⟩ := hZ w
  refine ⟨σ,hs,?_⟩
  rw [← hw, ← Nat.cast_smul_eq_nsmul ℝ] at hm
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  simpa only [inv_smul_smul₀ hp.ne'] using
    (ConeDual.genPrimal (h.2.1.2.1 _ hs).1).closed.scale (inv_pos.mpr hp).le hm

lemma inChart (A : Model k Δ) {R : Type u} [CommRing R] [IsLocalRing R]
    (f : Spec (CommRingCat.of R) ⟶ A.X.left) :
    ∃ σ, ∃ hs : σ ∈ Δ, ∃ q : chartRing k σ →+* R,
      Spec.map (CommRingCat.ofHom q) ≫ A.j σ hs = f := by
  obtain ⟨σ,hs,hx⟩ := A.covers (f (IsLocalRing.closedPoint R))
  let := A.immersion σ hs
  have sub : Set.range f ⊆ Set.range (A.j σ hs) := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map f.continuous).mem_open
      (A.j σ hs).opensRange.2 hx
  let g := IsOpenImmersion.lift (A.j σ hs) f sub
  refine ⟨σ,hs,(Spec.preimage g).hom,?_⟩
  change Spec.map (Spec.preimage g) ≫ _ = _
  rw [Spec.map_preimage,IsOpenImmersion.lift_fac]

abbrev sp {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :=
  Spec.map (CommRingCat.ofHom f)

lemma sp_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) : sp g ≫ sp f = sp (g.comp f) :=
  (Spec.map_comp _ _).symm

lemma sp_inj {R S : Type u} [CommRing R] [CommRing S] {f g : R →+* S}
    (h : sp f = sp g) : f = g := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

open private weightCriterion from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.TOR01

/-- The weight valuation on the Laurent fraction field tests the same signs as the
parameter with exponent w. Its valuation ring contains the coefficients. -/
lemma weightPoint (k : Type u) [Field k] (hl : IsLattice N) (w : N) :
    ∃ (K : Type u) (_ : Field K) (V : ValuationSubring K)
      (p : Laurent k (Character N) →+* K),
      (∀ a, p (algebraMap k _ a) ∈ V) ∧
      ∀ m, p (chi k m) ∈ V → 0 ≤ extendCharacter N m (toReal N w) := by
  classical
  have h := Laurent.characterLattice hl
  let := (Laurent.factorial k _ h).1
  let K := FractionRing (Laurent k (Character N))
  let e : Character N →+ ℤ := (LinearMap.applyₗ (R := ℤ) (M₂ := ℤ) w).toAddMonoidHom
  obtain ⟨v,hv⟩ := weightCriterion h k K e
  refine ⟨K,inferInstance,v.valuationSubring,algebraMap _ _,fun a => ?_,fun m hm => ?_⟩
  · apply (hv _).mpr
    intro m hm
    change (single (0 : Character N) a).coeff m ≠ 0 at hm
    by_cases he : m = 0
    · simp [he]
    simp [coeff_single,Ne.symm he] at hm
  · have he : 0 ≤ m w := (hv _).mp hm m (by simp [chi,coeff_single])
    change 0 ≤ pairing _ _
    rw [pairing_lattice]
    exact_mod_cast he

set_option maxHeartbeats 800000 in
lemma necessary (A : Model k Δ) (h : IsProper A.X.hom) : support Δ = Set.univ := by
  apply fullOfIntegral A.fan
  intro w
  obtain ⟨K,inst,V,p,hk,hw⟩ := weightPoint k A.fan.1 w
  let a := (p.comp (algebraMap k _)).codRestrict V.toSubring hk
  let i := sp p ≫ A.embedding.left
  have he : i ≫ A.X.hom = sp (algebraMap V K) ≫ sp a := by
    unfold i
    rw [Category.assoc, Over.w]
    exact (sp_comp (algebraMap k (Laurent k (Character N))) p).trans (sp_comp a (algebraMap V K)).symm
  let S : ValuativeCommSq A.X.hom :=
    { R := V, K := K, i₁ := i, i₂ := sp a, commSq := ⟨he⟩ }
  have hc : UniversallyClosed A.X.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  have : S.commSq.HasLift := hc.1 S
  obtain ⟨σ,hs,q,hq⟩ := inChart A S.commSq.lift
  have eq : sp (algebraMap V K) ≫ S.commSq.lift = i := S.commSq.fac_left
  have eq' : sp (algebraMap V K) ≫ sp q =
      sp p ≫ sp (inclusion k (chartMonoid σ)).toRingHom := by
    let := A.immersion σ hs
    apply (cancel_mono (A.j σ hs)).mp
    rw [Category.assoc,Category.assoc,hq]
    exact eq.trans (congrArg (sp p ≫ ·) (A.onChart σ hs).symm)
  rw [sp_comp,sp_comp] at eq'
  obtain ⟨s,H⟩ := ConeDual.inequalities A.fan.1 (A.fan.2.1.2.1 _ hs).1
  refine ⟨σ,hs,(H _).mpr fun m hm => hw m ?_⟩
  let M : chartMonoid σ := ⟨m,fun x hx => (H x).mp hx _ hm⟩
  have E := DFunLike.congr_fun (sp_inj eq') (single M 1)
  change (q _ : K) = p (inclusion k _ (single M 1)) at E
  rw [inclusion_single] at E
  exact E ▸ (q (single M 1)).property

lemma represent (hl : IsLattice N) (l : RealDual (Character N)) :
    ∃ x : RealSpace N, ∀ m, extendCharacter N m x = l (toReal _ m) := by
  classical
  obtain ⟨hf,hr⟩ := hl
  let b := Module.Free.chooseBasis ℤ N
  let f := (l.restrictScalars ℤ).comp (toReal (Character N))
  refine ⟨∑ i, f (b.dualBasis i) • toReal N (b i),fun m => ?_⟩
  rw [map_sum]
  change _ = f m
  conv => rhs; rw [← b.dualBasis.sum_repr m,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  change f _ • pairing (extendCharacter N m) (toReal N (b i)) = _
  rw [pairing_lattice,smul_eq_mul,zsmul_eq_mul,mul_comm]
  simp

variable {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {ρ : Set (RealSpace N)}

def mon (k : Type u) [Field k] (h : τ ⊆ σ) (m : chartMonoid σ) : chartRing k τ :=
  single (⟨m.val,fun x hx => m.property x (h hx)⟩ : chartMonoid τ) 1

/-- The live characters on the orbit form the dual of the quotient lattice.
Retract all characters onto this group before applying the finite sign test. -/
lemma signVector (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
    [Algebra R K] [IsFractionRing R K] (hl : IsLattice N) (ht : RationalPolyhedral τ)
    (q : chartRing k τ →+* K) (s : Finset (Character N)) :
    ∃ x : RealSpace N, ∀ m : chartMonoid τ, m.val ∈ s → annihilates τ m.val →
      (0 ≤ extendCharacter N m.val x ↔ q (single m 1) ∈ (algebraMap R K).range) := by
  obtain ⟨hc,r,hr⟩ := ToricOrbits.characters hl ht
  let f : Character N →+ chartMonoid τ :=
    { toFun := fun m => ⟨(r m).comp (spanLattice τ).mkQ,by
        have ha := (hc _).mpr (show ∃! n, n.comp (spanLattice τ).mkQ =
            (r m).comp (spanLattice τ).mkQ from
          ⟨r m,rfl,fun _ h => ToricOrbits.compInjective τ h⟩)
        exact fun x hx => (ha x hx).ge⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp [LinearMap.add_comp]) }
  let := (q.comp (algebraMap k _)).toAlgebra
  let p : Laurent k (Character N) →ₐ[k] K :=
    ({ toRingHom := q, commutes' := fun _ => rfl } : chartRing k τ →ₐ[k] K).comp
      (mapDomainAlgHom k k f)
  let V := (ValuationRing.valuation R K).valuationSubring
  obtain ⟨l,hs⟩ := SignTest.integralCharacters (Laurent.characterLattice hl) V p s
  obtain ⟨x,hx⟩ := represent hl l
  refine ⟨x,fun m hm ha => ?_⟩
  have he : f m.val = m := by
    obtain ⟨n,hn,_⟩ := (hc _).mp ha
    apply Subtype.ext
    change (r m.val).comp _ = m.val
    rw [← hn,hr]
  rw [hx,hs _ hm,V.valuation_le_one_iff]
  change q (mapDomain f (single m.val 1)) ∈ (ValuationRing.valuation R K).integer ↔ _
  rw [mapDomain_single,he,ValuationRing.range_algebraMap_eq]

open Filter Topology in
/-- The sum of the generators of τ lies on exactly the supporting hyperplanes
containing τ. A small positive step along w preserves the strict inequalities
of the target and avoids every source cone missing this point. -/
lemma perturb (H : IsFan Δ) (ht : τ ∈ Δ) (s : Finset (Character N))
    (hs : ∀ x, x ∈ ρ ↔ ∀ m ∈ s, 0 ≤ extendCharacter N m x) (i : τ ⊆ ρ)
    (cover : ∀ x ∈ ρ, ∃ σ ∈ Δ, σ ⊆ ρ ∧ x ∈ σ)
    (w : RealSpace N)
    (good : ∀ m ∈ s, annihilates τ m → 0 ≤ extendCharacter N m w) :
    ∃ σ ∈ Δ, τ ⊆ σ ∧ σ ⊆ ρ ∧
      ∀ m ∈ chartMonoid σ, annihilates τ m → 0 ≤ extendCharacter N m w := by
  obtain ⟨a,ha,he⟩ := ConeDual.sumPoint (ConeDual.genPrimal (H.2.1.2.1 _ ht).1)
  let v := toReal N a
  let y := fun t : ℝ => v + t • w
  have cont (m : Character N) :
      Tendsto (fun t => extendCharacter N m (y t)) (𝓝[>] (0 : ℝ)) (𝓝 (extendCharacter N m v)) := by
    simp only [y,map_add,map_smul,smul_eq_mul]
    simpa using! ((continuous_const.add (continuous_id.mul
      (continuous_const (y := extendCharacter N m w))) :
      Continuous (fun t : ℝ => extendCharacter N m v + t * extendCharacter N m w)).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  have inside : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t ∈ ρ := by
    simp_rw [hs]
    apply (eventually_all_finite s.finite_toSet).mpr
    intro m hm
    have h : m ∈ chartMonoid ρ := fun x hx => (hs x).mp hx m hm
    have hv : 0 ≤ extendCharacter N m v := h _ (i ha)
    rcases hv.eq_or_lt with hz|hp
    · have hw := good m hm ((he _ (fun x hx => h x (i hx))).mp hz.symm)
      filter_upwards [self_mem_nhdsWithin] with t ht'
      simp only [y,map_add,map_smul]
      exact add_nonneg hv (smul_nonneg (le_of_lt ht') hw)
    · exact ((cont m).eventually (lt_mem_nhds hp)).mono fun _ h => le_of_lt h
  have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ σ ∈ Δ, y t ∈ σ → τ ⊆ σ := by
    rw [eventually_all_finite H.2.1.1]
    intro σ hs
    by_cases h : v ∈ σ
    · obtain ⟨f,hf,hf'⟩ := (H.2.1.2.2.2 _ ht _ hs).1
      have hv : v ∈ τ ∩ σ := ⟨ha,h⟩
      rw [hf'] at hv
      refine Eventually.of_forall fun _ _ x hx => ?_
      suffices x ∈ τ ∩ σ from this.2
      rw [hf']
      exact ⟨hx,(he f hf).mp hv.2 x hx⟩
    obtain ⟨s,hh⟩ := ConeDual.inequalities H.1 (H.2.1.2.1 _ hs).1
    rw [hh] at h
    push Not at h
    obtain ⟨m,hm,hneg⟩ := h
    filter_upwards [(cont m).eventually (gt_mem_nhds hneg)] with t ht' hy
    exact (not_lt_of_ge ((hh _).mp hy m hm) ht').elim
  obtain ⟨t,hy,hn,hp⟩ := (inside.and (near.and self_mem_nhdsWithin)).exists
  obtain ⟨σ,hs,sub,hy'⟩ := cover _ hy
  refine ⟨σ,hs,hn _ hs hy',sub,fun m hm hz => ?_⟩
  have hh : 0 ≤ extendCharacter N m (v + t • w) := hm _ hy'
  rw [map_add,hz v ha,zero_add,map_smul,smul_eq_mul] at hh
  exact nonneg_of_mul_nonneg_right hh hp

omit [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] in
lemma factorRing {S : Type u} [CommRing S] (i : R →+* K) (hi : Function.Injective i)
    (f : S →+* K) (h : ∀ a, f a ∈ i.range) : ∃ g : S →+* R, i.comp g = f := by
  choose g hg using (show ∀ a, ∃ b, i b = f a from h)
  refine ⟨{ toFun := g
            map_one' := hi (by rw [hg,map_one,map_one])
            map_zero' := hi (by rw [hg,map_zero,map_zero])
            map_mul' := fun a b => hi (by rw [hg,map_mul,map_mul,hg,hg])
            map_add' := fun a b => hi (by rw [hg,map_add,map_add,hg,hg]) },RingHom.ext hg⟩

lemma integralChart (i : τ ⊆ σ) (q : chartRing k τ →+* K) (V : Subring K)
    (coeff : ∀ c, q (algebraMap k _ c) ∈ V)
    (s : Set (Character N)) (hs : AddSubmonoid.closure s = chartMonoid σ)
    (good : ∀ m : chartMonoid σ, m.val ∈ s → q (mon k i m) ∈ V) :
    ∀ x, q (restrictRing k i x) ∈ V := by
  have H : ∀ m (h : m ∈ AddSubmonoid.closure s),
      q (mon k i ⟨m,hs ▸ h⟩) ∈ V := by
    intro m hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx => exact good _ hx
    | zero =>
      change q 1 ∈ V
      rw [map_one]
      exact V.one_mem
    | add a b ha hb ha' hb' =>
      have h := V.mul_mem ha' hb'
      rw [← map_mul,mon,mon,single_mul_single,one_mul] at h
      exact h
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]; exact V.zero_mem
  | add a b ha hb => rw [map_add,map_add]; exact V.add_mem ha hb
  | single m c =>
    have h := V.mul_mem (coeff c) (H m.val (hs.symm ▸ m.property))
    rw [← map_mul] at h
    change q (single (0 : chartMonoid τ) c * mon k i _) ∈ V at h
    rw [mon,single_mul_single,zero_add,mul_one] at h
    change q (mapDomain _ (single m c)) ∈ V
    rw [mapDomain_single]
    exact h

/-- Test the target inequalities and all source monoid generators simultaneously.
On the selected chart the characters outside the orbit lattice vanish. -/
lemma selectChart (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
    [Algebra R K] [IsFractionRing R K] (H : IsFan Δ) (ht : τ ∈ Δ)
    (q : chartRing k τ →+* K)
    (dead : ∀ m : chartMonoid τ, ¬ annihilates τ m.val → q (single m 1) = 0)
    (coeff : ∀ c, q (algebraMap k _ c) ∈ (algebraMap R K).range)
    (s : Finset (Character N))
    (hs : ∀ x, x ∈ ρ ↔ ∀ m ∈ s, 0 ≤ extendCharacter N m x) (i : τ ⊆ ρ)
    (cover : ∀ x ∈ ρ, ∃ σ ∈ Δ, σ ⊆ ρ ∧ x ∈ σ)
    (target : ∀ m : chartMonoid ρ, m.val ∈ s → q (mon k i m) ∈ (algebraMap R K).range) :
    ∃ σ ∈ Δ, σ ⊆ ρ ∧ ∃ j : τ ⊆ σ, ∃ g : chartRing k σ →+* R,
      (algebraMap R K).comp g = q.comp (restrictRing k j).toRingHom := by
  classical
  choose! S hf he using (fun σ (h : σ ∈ Δ) => (TOR01.monoid H.1 (H.2.1.2.1 _ h)).1)
  have fin := s.finite_toSet.union (H.2.1.1.biUnion hf)
  obtain ⟨w,hw⟩ := signVector R H.1 (H.2.1.2.1 _ ht).1 q fin.toFinset
  have good (m) (hm : m ∈ s) (ha : annihilates τ m) : 0 ≤ extendCharacter N m w := by
    have h : m ∈ chartMonoid ρ := fun x hx => (hs x).mp hx m hm
    exact (hw ⟨m,fun x hx => h _ (i hx)⟩ (fin.mem_toFinset.mpr (.inl hm)) ha).mpr
      (target ⟨m,h⟩ hm)
  obtain ⟨σ,hσ,hj,hsub,hpos⟩ := perturb H ht s hs i cover w good
  refine ⟨σ,hσ,hsub,hj,factorRing _ (IsFractionRing.injective R K) _
    (integralChart hj q _ coeff _ (he σ hσ) ?_)⟩
  intro m hm
  let n : chartMonoid τ := ⟨m.val,fun x hx => m.property x (hj hx)⟩
  by_cases ha : annihilates τ m.val
  · exact (hw n (fin.mem_toFinset.mpr (.inr (Set.mem_iUnion₂.mpr ⟨σ,hσ,hm⟩))) ha).mp
      (hpos _ m.property ha)
  · change q (single n 1) ∈ _
    rw [dead n ha]
    exact Subring.zero_mem _

lemma genericChart (A : Model k Δ) (f : Spec (CommRingCat.of K) ⟶ A.X.left) :
    ∃ τ, ∃ ht : τ ∈ Δ, ∃ q : chartRing k τ →+* K, sp q ≫ A.j τ ht = f ∧
      (∀ m : chartMonoid τ, ¬ annihilates τ m.val → q (single m 1) = 0) ∧
      ∀ σ (hs : σ ∈ Δ), f (IsLocalRing.closedPoint K) ∈ Set.range (A.j σ hs) → τ ⊆ σ := by
  obtain ⟨τ,ht,hx,hmin⟩ := ToricOrbits.minimalChart A (f (IsLocalRing.closedPoint K))
  let := A.immersion τ ht
  have sub : Set.range f ⊆ Set.range (A.j τ ht) := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map f.continuous).mem_open
      (A.j τ ht).opensRange.2 hx
  let g := IsOpenImmersion.lift (A.j τ ht) f sub
  let q := (Spec.preimage g).hom
  have eq : sp q ≫ A.j τ ht = f := by
    change Spec.map (Spec.preimage g) ≫ _ = _
    rw [Spec.map_preimage,IsOpenImmersion.lift_fac]
  refine ⟨τ,ht,q,eq,?_,hmin⟩
  intro m hm
  have e : A.j τ ht (sp q (IsLocalRing.closedPoint K)) = f (IsLocalRing.closedPoint K) := by
    exact congrArg (fun g : Spec (CommRingCat.of K) ⟶ A.X.left => g (IsLocalRing.closedPoint K)) eq
  have h := ToricOrbits.minimalVanishing A ht (sp q (IsLocalRing.closedPoint K))
    (e.symm ▸ hmin) m hm
  change q (single m 1) ∈ IsLocalRing.maximalIdeal K at h
  exact of_not_not fun hn => h (isUnit_iff_ne_zero.mpr hn)

lemma targetCone (A : Model k Δ) (B : Model k Θ) (sub : Subdivides Δ Θ)
    (p : A.X.left ⟶ B.X.left) (hp : Induced A B (RingHom.id k) LinearMap.id p)
    (x : A.X.left) (hmin : ∀ σ (hs : σ ∈ Δ), x ∈ Set.range (A.j σ hs) → τ ⊆ σ)
    (hr : ρ ∈ Θ) (hx : p x ∈ Set.range (B.j ρ hr)) : τ ⊆ ρ := by
  obtain ⟨i,hi⟩ := ToricOrbits.strata A
  obtain ⟨j,hj⟩ := ToricOrbits.strata B
  obtain ⟨⟨σ,hs⟩,hy,_⟩ := hi.1 x
  have e := hmin σ hs (((hi.2 σ hs).2.1 σ hs x hy).mpr (Set.Subset.refl _))
  obtain ⟨δ,hd,hδ,_,f,_,h⟩ := ToricOrbits.refinement A B i j hi hj sub p hp σ hs
  refine e.trans (hδ.trans (((hj.2 δ hd).2.1 ρ hr (p x) ?_).mp hx))
  obtain ⟨y,rfl⟩ := hy
  rw [← Scheme.Hom.comp_apply,h,Scheme.Hom.comp_apply]
  exact Set.mem_range_self _

lemma inducedChart (A : Model k Δ) (B : Model k Θ) (p : A.X.left ⟶ B.X.left)
    (hp : Induced A B (RingHom.id k) LinearMap.id p) (hs : σ ∈ Δ) (hr : ρ ∈ Θ)
    (i : σ ⊆ ρ) : A.j σ hs ≫ p = faceMap k i ≫ B.j ρ hr := by
  have h : Set.MapsTo (realMap (LinearMap.id : N →ₗ[ℤ] N)) σ ρ := by
    rw [realMap,LinearMap.baseChange_id]
    exact fun _ hx => i hx
  obtain ⟨r,er,e⟩ := hp.2.2.1 σ hs ρ hr h
  have eq : r = (restrictRing k i).toRingHom := by
    apply RingHom.ext
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | single m c =>
      obtain ⟨_,hm⟩ := er m c
      rw [hm]
      symm
      exact mapDomain_single
  rw [eq] at e
  exact e

omit [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] in
/-- Two maps into a common affine chart agree if they agree over the fraction field. -/
lemma affineCancel {T : Type u} [CommRing T] (i : R →+* K) (hi : Function.Injective i)
    (f g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of T))
    (e : sp i ≫ f = sp i ≫ g) : f = g := by
  rw [← Spec.map_preimage f,← Spec.map_preimage g] at e ⊢
  unfold sp at e
  rw [← Spec.map_comp,← Spec.map_comp] at e
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x => hi (DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Spec.map_injective e)) x)

lemma absoluteLift (A : Model k Δ) (h : support Δ = Set.univ) :
    ValuativeCriterion.Existence A.X.hom := by
  intro S
  obtain ⟨τ,ht,q,hq,dead,_⟩ := genericChart A S.i₁
  let b : k →+* S.R := (Spec.preimage S.i₂).hom
  have eb : sp b = S.i₂ := Spec.map_preimage _
  let a := algebraMap S.R S.K
  have e : sp q ≫ sp (algebraMap k (chartRing k τ)) = sp a ≫ sp b := by
    rw [eb,← S.commSq.w,← hq,Category.assoc,A.over]
    rfl
  rw [sp_comp,sp_comp] at e
  have coeff (c) : q (algebraMap k _ c) ∈ a.range :=
    ⟨b c,DFunLike.congr_fun (sp_inj e).symm c⟩
  have cover (x : RealSpace N) (_ : x ∈ Set.univ) :
      ∃ σ ∈ Δ, σ ⊆ Set.univ ∧ x ∈ σ := by
    obtain ⟨σ,hs,hx⟩ := (show x ∈ support Δ by rw [h]; trivial)
    exact ⟨σ,hs,Set.subset_univ _,hx⟩
  obtain ⟨σ,hs,_,j,g,hg⟩ := selectChart S.R A.fan ht q dead coeff ∅
    (ρ := Set.univ) (by simp) (Set.subset_univ _) cover (by simp)
  have fac : sp a ≫ (sp g ≫ A.j σ hs) = S.i₁ := by
    rw [← Category.assoc,sp_comp,hg,← sp_comp,Category.assoc]
    exact (congrArg (sp q ≫ ·) (A.restrict σ hs τ ht j)).trans hq
  refine ⟨⟨⟨sp g ≫ A.j σ hs,fac,?_⟩⟩⟩
  rw [Category.assoc,A.over]
  apply affineCancel a (IsFractionRing.injective S.R S.K)
  rw [← A.over σ hs,← Category.assoc (sp g),← Category.assoc,fac]
  exact S.commSq.w

set_option maxHeartbeats 800000 in
lemma relativeLift (A : Model k Δ) (B : Model k Θ) (sub : Subdivides Δ Θ)
    (p : A.X.left ⟶ B.X.left) (hp : Induced A B (RingHom.id k) LinearMap.id p) :
    ValuativeCriterion.Existence p := by
  intro S
  let a := algebraMap S.R S.K
  obtain ⟨τ,ht,q,hq,dead,hmin⟩ := genericChart A S.i₁
  obtain ⟨ρ,hr,b,hb⟩ := inChart B S.i₂
  change sp b ≫ B.j ρ hr = S.i₂ at hb
  have sq : S.i₁ ≫ p = sp a ≫ sp b ≫ B.j ρ hr := S.commSq.w.trans
    (congrArg (sp a ≫ ·) hb.symm)
  have i : τ ⊆ ρ := by
    apply targetCone A B sub p hp _ hmin hr
    refine ⟨(sp b) (sp a (IsLocalRing.closedPoint S.K)),?_⟩
    exact congrArg (fun g : Spec (CommRingCat.of S.K) ⟶ B.X.left =>
      g (IsLocalRing.closedPoint S.K)) sq.symm
  let := B.immersion ρ hr
  have e : sp q ≫ sp (restrictRing k i).toRingHom = sp a ≫ sp b := by
    apply (cancel_mono (B.j ρ hr)).mp
    change (sp q ≫ faceMap k i) ≫ _ = _
    rw [Category.assoc,← inducedChart A B p hp ht hr i,← Category.assoc,hq,Category.assoc]
    exact sq
  rw [sp_comp,sp_comp] at e
  have integral (x) : q (restrictRing k i x) ∈ a.range :=
    ⟨b x,DFunLike.congr_fun (sp_inj e).symm x⟩
  have coeff (c) : q (algebraMap k _ c) ∈ a.range := by
    have h := integral (algebraMap k _ c)
    rwa [AlgHom.commutes] at h
  obtain ⟨s,hs⟩ := ConeDual.inequalities B.fan.1 (B.fan.2.1.2.1 _ hr).1
  have target (m : chartMonoid ρ) (_ : m.val ∈ s) : q (mon k i m) ∈ a.range := by
    have h := integral (single m 1)
    change q (mapDomain _ (single m 1)) ∈ a.range at h
    rw [mapDomain_single] at h
    exact h
  obtain ⟨σ,hσ,d,j,g,hg⟩ := selectChart S.R A.fan ht q dead coeff s hs i
    (sub.2 _ hr) target
  have fac : sp a ≫ (sp g ≫ A.j σ hσ) = S.i₁ := by
    rw [← Category.assoc,sp_comp,hg,← sp_comp,Category.assoc]
    exact (congrArg (sp q ≫ ·) (A.restrict σ hσ τ ht j)).trans hq
  refine ⟨⟨⟨sp g ≫ A.j σ hσ,fac,?_⟩⟩⟩
  rw [Category.assoc,inducedChart A B p hp hσ hr d,← Category.assoc,← hb]
  apply congrArg (· ≫ B.j ρ hr)
  apply affineCancel a (IsFractionRing.injective S.R S.K)
  apply (cancel_mono (B.j ρ hr)).mp
  rw [Category.assoc,Category.assoc,← inducedChart A B p hp hσ hr d,
    ← Category.assoc (sp g),← Category.assoc,fac,Category.assoc]
  exact sq

theorem completeness : ToricProperSpec.completeness.{u} := by
  intro k _ N _ Δ A
  refine ⟨necessary A,fun h => ?_⟩
  let := A.finiteType.2
  rw [isProper_iff]
  exact ⟨A.separated,UniversallyClosed.of_valuativeCriterion _ (absoluteLift A h),A.finiteType.1⟩

theorem subdivision : ToricProperSpec.subdivision.{u} := by
  intro k _ N _ Δ Θ A B sub p hp
  have e := hp.2.1
  change p ≫ B.X.hom = A.X.hom ≫ Spec.map (𝟙 _) at e
  rw [Spec.map_id,Category.comp_id] at e
  have sep : IsSeparated (p ≫ B.X.hom) := e.symm ▸ A.separated
  have qc : QuasiCompact (p ≫ B.X.hom) := e.symm ▸ A.finiteType.2
  have ft : LocallyOfFiniteType (p ≫ B.X.hom) := e.symm ▸ A.finiteType.1
  let := B.separated
  have := QuasiCompact.of_comp p B.X.hom
  rw [isProper_iff]
  exact ⟨⟨IsSeparated.of_comp p B.X.hom,
    UniversallyClosed.of_valuativeCriterion p (relativeLift A B sub p hp),
    locallyOfFiniteType_of_comp p B.X.hom⟩,birational A B p hp⟩

end GeoVolumeTwo.ToricProper
