import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsionBound
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSylowTransfer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaBrauer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaGaloisUnits
import MathGenome.Internal.FieldAndGaloisTheoryDeepening.GaloisFormalization.GH.PrimaryCohomologyVanishing
import MathGenome.Internal.FieldAndGaloisTheoryDeepening.GaloisFormalization.GH.KummerCoefficients
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.PGroup
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace GeoVolumeTwo.EtaTorsionBound
open GaloisFormalization GH.Model EtaContinuous
universe u v w z
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private subgroupAction subgroupContinuousSMul nsmul_ker_stable nsmul_range_stable
  from MathGenome.Internal.FieldAndGaloisTheoryDeepening.GaloisFormalization.GH.PrimaryCohomologyVanishing

section
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

omit [IsTopologicalGroup G] in
theorem cokernel {A : Type w} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    (i : A →+ M) (hi : Function.Injective i) (he : ∀ g : G, ∀ a, i (g • a) = g • i a) :
    ∃ Q : Coeff.{u,v} G, ∃ S : ShortExactCoefficients G A M Q.obj, S.i = i := by
  let K := LinearMap.range i.toIntLinearMap
  let p := K.mkQ
  let ρ (g : G) := (DistribSMul.toAddMonoidHom M g).toIntLinearMap
  have stable (g : G) : K ≤ K.comap (ρ g) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨g • a, he g a⟩
  let act (g : G) := K.mapQ K (ρ g) (stable g)
  let : DistribMulAction G (M ⧸ K) :=
    { smul := fun g x => act g x
      one_smul := by
        intro x
        obtain ⟨y,rfl⟩ := K.mkQ_surjective x
        exact congrArg p (one_smul G y)
      mul_smul := by
        intro g h x
        obtain ⟨y,rfl⟩ := K.mkQ_surjective x
        exact congrArg p (mul_smul g h y)
      smul_zero := fun g => map_zero (act g)
      smul_add := fun g => map_add (act g) }
  let : TopologicalSpace (M ⧸ K) := ⊥
  let : DiscreteTopology (M ⧸ K) := ⟨rfl⟩
  have : ContinuousSMul G (M ⧸ K) := by
    constructor
    apply continuous_prod_of_discrete_right.mpr
    intro x
    obtain ⟨y,rfl⟩ := K.mkQ_surjective x
    exact (continuous_of_discreteTopology (f := p)).comp
      (show Continuous (fun g : G => g • y) from continuous_id.smul continuous_const)
  exact ⟨{obj := M ⧸ K}, ⟨i,p.toAddMonoidHom,he,fun _ _ => rfl,hi,
    fun _ => Submodule.Quotient.mk_eq_zero K,K.mkQ_surjective⟩,rfl⟩

variable [CompactSpace G]

/-- The translates of the values of one cocycle generate a finite stable subgroup. -/
theorem finiteReduction (ht : ∀ m : M, ∃ n : ℕ, 0 < n ∧ n • m = 0)
    (h : ∀ (A : AddSubgroup M) [Finite A] [DistribMulAction G A] [ContinuousSMul G A],
      Subsingleton (ContinuousH G A 2)) : Subsingleton (ContinuousH G M 2) := by
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨c,rfl⟩ := GH.continuousClass_surjective 2 a
  let f := fun x : G × (Fin 2 → G) => x.1 • c.val.val x.2
  have hf : Continuous f := continuous_fst.smul (c.val.property.comp continuous_snd)
  have : Finite (Set.range f) := (isCompact_range hf).finite_of_discrete
  let A := AddSubgroup.closure (Set.range f)
  have : Finite A := AddCommGroup.finite_of_fg_isAddTorsion A fun x => by
    obtain ⟨n,hn,hx⟩ := ht x
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,Subtype.ext hx⟩
  have stable (g : G) (x : M) (hx : x ∈ A) : g • x ∈ A := by
    suffices A ≤ A.comap (DistribSMul.toAddMonoidHom M g) from this hx
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨⟨s,t⟩,rfl⟩
    exact AddSubgroup.subset_closure (show g • (s • c.val.val t) ∈ Set.range f from
      ⟨(g*s,t),mul_smul _ _ _⟩)
  let := subgroupAction A stable
  have := subgroupContinuousSMul A stable
  let P : Part G M := { obj := A, i := A.subtype, inj := Subtype.val_injective, eqv := fun _ _ => rfl }
  have hc (t) : c.val.val t ∈ A := AddSubgroup.subset_closure ⟨(1,t),one_smul G _⟩
  obtain ⟨b,hb⟩ := P.layer.liftCycle c ⟨⟨fun t => ⟨_,hc t⟩, c.val.property.subtype_mk _⟩,Subtype.ext rfl⟩
  rw [← hb]
  exact (congrArg (P.layer.H 2) ((h A).elim (continuousClass G A 2 b) 0)).trans (map_zero _)
end
section
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (p : ℕ) [Fact p.Prime]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

theorem fixedVector [Finite M] [Nontrivial M]
    (pro : ∀ V : OpenNormalSubgroup G, IsPGroup p (G ⧸ V.toSubgroup))
    (kill : ∀ m : M, p • m = 0) :
    ∃ b : M, b ≠ 0 ∧ ∀ g : G, g • b = b := by
  let f := MulAction.toPermHom G M
  have op : IsOpen (f.ker : Set G) := by
    have e : (f.ker : Set G) = ⋂ m : M, (MulAction.stabilizer G m : Set G) := by
      ext g
      rw [Set.mem_iInter]
      exact ⟨fun h m => DFunLike.congr_fun (show f g = 1 from h) m, fun h => Equiv.ext h⟩
    rw [e]
    exact isOpen_iInter_of_finite (continuousSMul_iff_stabilizer_isOpen.mp inferInstance)
  let U : OpenNormalSubgroup G := ⟨⟨f.ker,op⟩,inferInstance⟩
  have hp : IsPGroup p f.range := (pro U).of_equiv (QuotientGroup.quotientKerEquivRange f)
  obtain ⟨m,hm⟩ := exists_ne (0 : M)
  have hd : p ∣ Nat.card M := (addOrderOf_eq_prime (kill m) hm) ▸ addOrderOf_dvd_natCard m
  have hz : (0 : M) ∈ MulAction.fixedPoints f.range M := by
    rintro ⟨_,g,rfl⟩
    exact smul_zero g
  obtain ⟨b,hb,hn⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hd hz
  exact ⟨b,hn.symm,fun g => hb (f.rangeRestrict g)⟩

theorem zeroH [Subsingleton M] : Subsingleton (ContinuousH G M 2) := by
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := GH.continuousClass_surjective 2 x
  obtain ⟨b,rfl⟩ := GH.continuousClass_surjective 2 y
  exact congrArg (continuousClass G M 2) (Subtype.ext (Subtype.ext (funext fun _ => Subsingleton.elim _ _)))

theorem extension {A : Type w} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    {B : Type z} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    (S : ShortExactCoefficients G A M B)
    (ha : Subsingleton (ContinuousH G A 2)) (hb : Subsingleton (ContinuousH G B 2)) :
    Subsingleton (ContinuousH G M 2) := by
  obtain ⟨_,h⟩ := GH.continuousCohomology_longExact S
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨b,rfl⟩ := (h.exact_middle 2 a).mp (hb.elim _ _)
  rw [ha.elim b 0, map_zero]
end

section
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def TrivialVanishing (p : ℕ) : Prop :=
  ∀ (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M],
    Nat.card M = p → (∀ g : G, ∀ m : M, g • m = m) → Subsingleton (ContinuousH G M 2)

/-- Induct on the size of a finite module killed by p, removing one fixed line. -/
theorem filtration (p : ℕ) [Fact p.Prime]
    (pro : ∀ V : OpenNormalSubgroup G, IsPGroup p (G ⧸ V.toSubgroup))
    (base : TrivialVanishing.{u,v} G p) (n : ℕ)
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
    (card : Nat.card M ≤ n) (kill : ∀ m : M, p • m = 0) :
    Subsingleton (ContinuousH G M 2) := by
  induction n generalizing M with
  | zero => exact False.elim ((Nat.not_lt_of_ge card) Nat.card_pos)
  | succ n ih =>
    cases subsingleton_or_nontrivial M with
    | inl h => exact zeroH G M
    | inr h =>
      obtain ⟨b,hb,fix⟩ := fixedVector G p M pro kill
      let A := AddSubgroup.zmultiples b
      have triv (g : G) (x : M) (hx : x ∈ A) : g • x = x := by
        obtain ⟨i,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
        exact (map_zsmul (DistribSMul.toAddMonoidHom M g) i b).trans (congrArg (i • ·) (fix g))
      have stable (g : G) (x : M) (hx : x ∈ A) : g • x ∈ A := (triv g x hx).symm ▸ hx
      let := subgroupAction A stable
      have := subgroupContinuousSMul A stable
      obtain ⟨Q,S,hi⟩ := cokernel G M A.subtype Subtype.val_injective (fun _ _ => rfl)
      apply extension G M S
      · exact base A ((Nat.card_zmultiples b).trans (addOrderOf_eq_prime (kill b) hb))
          (fun g x => Subtype.ext (triv g x x.property))
      · have : Finite Q.obj := Finite.of_surjective S.p S.p_surjective
        apply ih Q.obj
        · have lt : Nat.card Q.obj < Nat.card M := by
            by_contra! le
            apply hb
            apply (S.p_surjective.bijective_of_nat_card_le le).1
            rw [map_zero]
            exact (S.exact b).mpr ⟨⟨b,AddSubgroup.mem_zmultiples b⟩,by rw [hi]; rfl⟩
          omega
        · intro x
          obtain ⟨m,rfl⟩ := S.p_surjective x
          rw [← map_nsmul,kill,map_zero]

def PrimeVanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : Type v) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] [Finite M],
    (∀ m : M, p • m = 0) → Subsingleton (ContinuousH G M 2)

/-- Split multiplication by a prime divisor of the annihilator into kernel and image. -/
theorem exponentInduction (base : PrimeVanishing.{u,v} G) (n : ℕ) (hn : 0 < n)
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M] (kill : ∀ m : M, n • m = 0) :
    Subsingleton (ContinuousH G M 2) := by
  induction n using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases e : n = 1
    · have : Subsingleton M := subsingleton_of_forall_eq 0 (by simpa [e] using kill)
      exact zeroH G M
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨r,rfl⟩ := d
    have : Fact p.Prime := ⟨hp⟩
    let f := nsmulAddMonoidHom (α := M) p
    let := subgroupAction f.ker (G := G) (nsmul_ker_stable p)
    have := subgroupContinuousSMul f.ker (G := G) (nsmul_ker_stable p)
    let := subgroupAction f.range (G := G) (nsmul_range_stable p)
    have := subgroupContinuousSMul f.range (G := G) (nsmul_range_stable p)
    let S : ShortExactCoefficients G f.ker M f.range :=
      ⟨f.ker.subtype,f.rangeRestrict,fun _ _ => rfl,
       fun g m => Subtype.ext (map_nsmul (DistribSMul.toAddMonoidHom M g) p m).symm,
       Subtype.val_injective,fun m => ⟨fun h => ⟨⟨m,congrArg Subtype.val h⟩,rfl⟩,
         by rintro ⟨a,rfl⟩; exact Subtype.ext a.property⟩, f.rangeRestrict_surjective⟩
    apply extension G M S (base p f.ker fun x => Subtype.ext x.property)
    have hr : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    apply ih r (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hr) hr f.range
    rintro ⟨_,m,rfl⟩
    apply Subtype.ext
    change r • (p • m) = 0
    rw [← mul_nsmul,kill]
end

section
open GH.KummerCoefficients
variable (k : Type u) (L : Type v) (E : Type w) [Field k] [Field L] [Field E]
  [Algebra k L] [IsAlgClosed k] [Algebra L E] [IsSepClosure L E]
local instance : TopologicalSpace Eˣ := ⊥
local instance : DiscreteTopology Eˣ := ⟨rfl⟩

theorem kummer (ht : Algebra.trdeg k L = 1) (p : ℕ) [hp : Fact p.Prime]
    (hn : (p : L) ≠ 0) : TrivialVanishing.{w,z} Gal(E/L) p := by
  have hu := isUnit_iff_ne_zero.mpr hn
  have hk : (p : k) ≠ 0 := by
    intro h
    exact hn (by simpa using congrArg (algebraMap k L) h)
  obtain ⟨ζ,hζ⟩ := primitiveRoot_exists k k hp.out.pos (isUnit_iff_ne_zero.mpr hk)
  have triv := (rootsInBase_iff_trivial L E p).mp
    (rootsInBase_of_primitiveRoot L E hp.out.pos
      ⟨_,hζ.map_of_injective (algebraMap k L).injective⟩)
  obtain ⟨ha,hb,_⟩ := continuous_additiveCoefficients L E p
  obtain ⟨inj,ex,sur⟩ := additiveCoefficients_exact L E hp.out.pos hu
  let S : ShortExactCoefficients Gal(E/L) (Additive (Roots E p)) (Additive Eˣ) (Additive Eˣ) :=
    ⟨additiveInclusion E p, additivePowerMap E p, additiveInclusion_equivariant,
     additivePowerMap_equivariant p, inj,ex,sur⟩
  have h1 : Subsingleton (ContinuousH Gal(E/L) (Additive Eˣ) 1) := EtaGaloisUnits.hOne L E
  have h2 : Subsingleton (ContinuousH Gal(E/L) (Additive Eˣ) 2) := by
    obtain ⟨g,_,⟨e⟩⟩ := EtaGaloisUnits.brauer.{v,w,0} L E
    have := etaBrauer.{u,v,max v w} k L ht
    exact e.surjective.subsingleton
  have h : Subsingleton (ContinuousH Gal(E/L) (Additive (Roots E p)) 2) := by
    obtain ⟨δ,hd⟩ := GH.continuousCohomology_longExact S
    exact Function.Surjective.subsingleton (f := δ 1)
      (fun x => (hd.exact_left 1 x).mp (h2.elim _ _))
  intro M _ _ _ _ _ card act
  let e : M ≃+ Additive (Roots E p) := addEquivOfPrimeCardEq card (roots_card L E hp.out.pos hu)
  have he (g : Gal(E/L)) (m : M) : e (g • m) = g • e m := by
    rw [act]
    exact congrArg Additive.ofMul (triv g (e m).toMul).symm
  exact (cohomologyEquiv e he 2).injective.subsingleton
end

theorem transport {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : G ≃* H) (he : Continuous e) (hs : Continuous e.symm) (p : ℕ)
    (h : TrivialVanishing.{w,v} H p) : TrivialVanishing.{u,v} G p := by
  intro M _ _ _ _ _ card act
  let : DistribMulAction H M := DistribMulAction.compHom M e.symm.toMonoidHom
  have : ContinuousSMul H M :=
    ⟨(hs.comp continuous_fst).smul continuous_snd⟩
  have act' (g : H) (m : M) : g • m = m := act (e.symm g) m
  have := h M card act'
  let f := continuousCohomologyMap e.symm.toMonoidHom hs (AddMonoidHom.id M)
    (fun _ _ => rfl) 2
  let r := continuousCohomologyMap e.toMonoidHom he (AddMonoidHom.id M)
    (fun g m => (act' (e g) m).trans (act g m).symm) 2
  have left : Function.LeftInverse r f := by
    intro x
    obtain ⟨c,rfl⟩ := GH.continuousClass_surjective 2 x
    apply congrArg (continuousClass G M 2)
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact congrArg c.val.val (funext fun i => e.symm_apply_apply (x i))
  exact left.injective.subsingleton

section
variable (k : Type u) (F : Type v) (E : Type w) [Field k] [Field F] [Field E]
    [Algebra k F] [IsAlgClosed k] [Algebra F E] [IsSepClosure F E]

/-- The graph is closed because agreement on each field element is closed. -/
theorem fixingContinuous (L : IntermediateField F E) [IsSepClosure L E] :
    Continuous L.fixingSubgroupEquiv := by
  let : TopologicalSpace E := ⊥
  have : DiscreteTopology E := ⟨rfl⟩
  have := GH.KrullLayers.continuous_fieldAction F E
  have := GH.KrullLayers.continuous_fieldAction L E
  apply continuous_of_isClosed_graph
  have graph : Function.graph L.fixingSubgroupEquiv =
      ⋂ x : E, {t : L.fixingSubgroup × Gal(E/L) | t.1.val • x = t.2 • x} := by
    ext ⟨a,b⟩
    rw [Function.mem_graph,Set.mem_iInter]
    exact ⟨fun h x => DFunLike.congr_fun h x, fun h => AlgEquiv.ext h⟩
  rw [graph]
  exact isClosed_iInter fun x => isClosed_eq
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    (continuous_snd.smul continuous_const)

theorem galHausdorff : T2Space Gal(E/F) := inferInstance

theorem fixedFieldVanishing (ht : Algebra.trdeg k F = 1) (p : ℕ) [Fact p.Prime]
    (hn : (p : F) ≠ 0) (S : Subgroup Gal(E/F)) (cl : IsClosed (S : Set Gal(E/F))) :
    TrivialVanishing.{w,z} S p := by
  let L := IntermediateField.fixedField S
  have eq : L.fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨S,cl⟩ : ClosedSubgroup Gal(E/F))
  rw [← eq]
  let : Algebra k L := (algebraMap F L).comp (algebraMap k F) |>.toAlgebra
  have : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsSepClosure L E :=
    ⟨IsSepClosure.sep_closed F, Algebra.isSeparable_tower_top_of_isSeparable F L E⟩
  have ht' : Algebra.trdeg k L = 1 := by
    have h := lift_trdeg_add_eq k F L
    simpa [ht, trdeg_eq_zero (R := F) (A := L),eq_comm] using h
  have hn' : (p : L) ≠ 0 := by
    intro h
    exact hn ((algebraMap F L).injective (by simpa using h))
  have hc := fixingContinuous F E L
  have := galHausdorff L E
  have : CompactSpace L.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed L).isCompact
  exact transport L.fixingSubgroupEquiv hc
    (L.fixingSubgroupEquiv.toEquiv.toHomeomorphOfContinuousClosed hc
      (Continuous.isClosedMap hc)).continuous_symm p (kummer k L E ht' p hn')

theorem primes (ht : Algebra.trdeg k F = 1) : PrimeVanishing.{w,z} Gal(E/F) := by
  intro p hp M _ _ _ _ _ _ kill
  have primary (m : M) : ∃ n : ℕ, p ^ n • m = 0 := ⟨1,by rw [pow_one,kill]⟩
  by_cases h : (p : F) = 0
  · have : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h
    exact GH.PrimaryCohomologyVanishing.vanishing p F E hp.out.pos M primary 2 le_rfl
  obtain ⟨S,cl,im,pro⟩ := EtaSylowTransfer.existence Gal(E/F) p
  have := filtration S p pro (fixedFieldVanishing k F E ht p h S cl)
    (Nat.card M) M le_rfl kill
  exact (EtaSylowTransfer.transfer Gal(E/F) p S cl im M primary).subsingleton
end

section
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

def Torsion (M : Type v) [AddCommGroup M] : Prop :=
  ∀ m : M, ∃ n : ℕ, 0 < n ∧ n • m = 0

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem second (base : PrimeVanishing.{u,v} G)
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (ht : Torsion M) :
    Subsingleton (ContinuousH G M 2) := by
  apply finiteReduction G M ht
  intro A _ _ _
  exact exponentInduction G base (Nat.card A) Nat.card_pos A
    fun m => addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard m)

omit [Group G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem coindTorsion (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    (ht : Torsion M) : Torsion (Coind G M) := by
  classical
  intro f
  choose n hn he using (show ∀ m : M, ∃ n : ℕ, 0 < n ∧ n • m = 0 from ht)
  let s := ((isCompact_range (ev G M f).continuous).finite_of_discrete).toFinset
  refine ⟨∏ x ∈ s, n x, Finset.prod_pos (fun x _ => hn x), ?_⟩
  change (∏ x ∈ s, n x) • (ev G M f) = (0 : C(G,M))
  apply ContinuousMap.ext
  intro g
  rw [ContinuousMap.nsmul_apply]
  have mem : ev G M f g ∈ s := Set.Finite.mem_toFinset _ |>.mpr ⟨g,rfl⟩
  obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem n mem
  rw [hd,mul_nsmul,he,nsmul_zero]
  rfl

theorem shift (q : ℕ)
    (prev : ∀ Q : Coeff.{u,max u v} G, Torsion Q.obj → Subsingleton (ContinuousH G Q.obj q))
    (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (ht : Torsion M) :
    Subsingleton (ContinuousH G M (q+1)) := by
  obtain ⟨inj,eqv,cont,acyc⟩ := effacement G M
  obtain ⟨Q,S,_⟩ := cokernel G (Coind G M) (orbit G M) inj eqv
  have tq : Torsion Q.obj := by
    intro x
    obtain ⟨f,rfl⟩ := S.p_surjective x
    obtain ⟨n,hn,hf⟩ := coindTorsion G M ht f
    exact ⟨n,hn,by rw [← map_nsmul,hf,map_zero]⟩
  have := prev Q tq
  obtain ⟨δ,hd⟩ := GH.continuousCohomology_longExact S
  exact Function.Surjective.subsingleton (f := δ q)
    (fun x => (hd.exact_left q x).mp ((acyc q).elim _ _))

/-- After the first dimension shift, coinduction stays in the same universe. -/
theorem higher (base : PrimeVanishing.{u,max u v} G) (n : ℕ)
    (Q : Coeff.{u,max u v} G) (t : Torsion Q.obj) :
    Subsingleton (ContinuousH G Q.obj (n+2)) := by
  induction n generalizing Q with
  | zero => exact second G base Q.obj t
  | succ n ih => exact shift G (n+2) ih Q.obj t
end
end GeoVolumeTwo.EtaTorsionBound

open GeoVolumeTwo.EtaTorsionBound
theorem GeoVolumeTwo.etaTorsionBound : Specs.GeoVolumeTwo.etaTorsionBound.{u,v,w,z} := by
  intro k F E _ _ _ _ _ _ _ ht M _ _ _ _ _ tors q hq
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hq
  cases n with
  | zero => exact second Gal(E/F) (primes k F E ht) M tors
  | succ n => exact shift Gal(E/F) (n+2) (higher Gal(E/F) (primes k F E ht) n) M tors
