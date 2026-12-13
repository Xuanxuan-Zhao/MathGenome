import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsionBound
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA02
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace GeoVolumeTwo.ETAA01
open GaloisFormalization GH.Model EtaContinuous EtaTorsionBound
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open private subgroupAction subgroupContinuousSMul nsmul_ker_stable nsmul_range_stable
  from MathGenome.Internal.FieldAndGaloisTheoryDeepening.GaloisFormalization.GH.PrimaryCohomologyVanishing

section
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

lemma composite {B : Type w} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    (i : M →+ B) (j : B →+ M)
    (hi : ∀ g : G, ∀ m, i (g • m) = g • i m)
    (hj : ∀ g : G, ∀ b, j (g • b) = g • j b)
    (n : ℕ) (h : ∀ m, j (i m) = n • m) (q : ℕ) (x : ContinuousH G M q) :
    continuousCohomologyMap (MonoidHom.id G) continuous_id j hj q
      (continuousCohomologyMap (MonoidHom.id G) continuous_id i hi q x) = n • x := by
  obtain ⟨c,rfl⟩ := GH.continuousClass_surjective q x
  rw [← map_nsmul]
  apply congrArg (continuousClass G M q)
  exact Subtype.ext (Subtype.ext (funext fun y => h (c.val.val y)))

variable [Fintype G]
def trace : Coind G M →+ M where
  toFun f := ∑ g : G, g⁻¹ • ev G M f g
  map_zero' := by simp [show ev G M 0 = 0 from rfl]
  map_add' f h := by
    simp only [show ev G M (f+h) = ev G M f + ev G M h from rfl,
      ContinuousMap.add_apply, smul_add, Finset.sum_add_distrib]

omit [ContinuousSMul G M] in
lemma trace_eqv (g : G) (f : Coind G M) :
    trace G M (g • f) = g • trace G M f := by
  change (∑ x : G, x⁻¹ • ev G M f (x*g)) = g • ∑ x : G, x⁻¹ • ev G M f x
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x => ?_
  simp [smul_smul]

omit [IsTopologicalGroup G] in
lemma trace_orbit (m : M) : trace G M (orbit G M m) = Fintype.card G • m := by
  change (∑ g : G, g⁻¹ • g • m) = _
  simp

/-- Multiplication by the group order factors through the acyclic coinduced module. -/
lemma finiteKill [DiscreteTopology G] (q : ℕ) (x : ContinuousH G M (q+1)) :
    Fintype.card G • x = 0 := by
  obtain ⟨_,eqv,cont,acyc⟩ := effacement G M
  rw [← composite G M (orbit G M) (trace G M) eqv (trace_eqv G M) _
    (trace_orbit G M) _ x]
  have := acyc q
  exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)
end

section
variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

lemma positiveTorsion (q : ℕ) : Torsion (ContinuousH G M (q+1)) := by
  intro x
  obtain ⟨fin,comp,_⟩ := finiteComparison G M
  obtain ⟨U,_⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := G) isOpen_univ (Set.mem_univ _)
  obtain ⟨V,_,y,rfl⟩ := (comp (q+1)).2.2.2.1 U x
  let L := finiteLayer G M V
  let : Finite L.Q := fin V
  let : Fintype L.Q := Fintype.ofFinite _
  let : DiscreteTopology L.Q := QuotientGroup.discreteTopology V.isOpen
  exact ⟨Fintype.card L.Q, Fintype.card_pos,
    (map_nsmul (L.H (q+1)) _ y).symm.trans
      ((congrArg (L.H (q+1)) (finiteKill L.Q L.A.obj q y)).trans (map_zero _))⟩

/-- The kernel and cokernel of multiplication by n are torsion. Exactness in
degrees q+1 and q therefore detects the zero class in degree q+1. -/
lemma higherVanishing
    (bound : ∀ (A : Type v) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A], Torsion A →
      ∀ r : ℕ, 1 < r → Subsingleton (ContinuousH G A r))
    (q : ℕ) (hq : 1 < q) : Subsingleton (ContinuousH G M (q+1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨n,hn,hx⟩ := positiveTorsion G M q x
  let f := nsmulAddMonoidHom (α := M) n
  let := subgroupAction f.ker (G := G) (nsmul_ker_stable n)
  have := subgroupContinuousSMul f.ker (G := G) (nsmul_ker_stable n)
  let := subgroupAction f.range (G := G) (nsmul_range_stable n)
  have := subgroupContinuousSMul f.range (G := G) (nsmul_range_stable n)
  let S : ShortExactCoefficients G f.ker M f.range :=
    ⟨f.ker.subtype, f.rangeRestrict, fun _ _ => rfl,
      fun g m => Subtype.ext (map_nsmul (DistribSMul.toAddMonoidHom M g) n m).symm,
      Subtype.val_injective, fun m => ⟨fun h => ⟨⟨m,congrArg Subtype.val h⟩,rfl⟩,
        by rintro ⟨a,rfl⟩; exact Subtype.ext a.property⟩, f.rangeRestrict_surjective⟩
  obtain ⟨Q,R,hi⟩ := cokernel G M f.range.subtype Subtype.val_injective (fun _ _ => rfl)
  have tq : Torsion Q.obj := by
    intro a
    obtain ⟨m,rfl⟩ := R.p_surjective a
    refine ⟨n,hn,?_⟩
    rw [← map_nsmul]
    exact (R.exact _).mpr ⟨f.rangeRestrict m,by rw [hi]; rfl⟩
  have hk := bound f.ker (fun a => ⟨n,hn,Subtype.ext a.property⟩) (q+1) (by omega)
  have hc := bound Q.obj tq q hq
  have hz : R.cohomologyI (q+1) (S.cohomologyP (q+1) x) = 0 :=
    (composite G M S.p R.i S.p_equivariant R.i_equivariant n
      (fun m => by rw [hi]; rfl) _ x).trans hx
  obtain ⟨δ,hr⟩ := GH.continuousCohomology_longExact R
  obtain ⟨a,ha⟩ := (hr.exact_left q _).mp hz
  rw [hc.elim a 0,map_zero] at ha
  obtain ⟨_,hs⟩ := GH.continuousCohomology_longExact S
  obtain ⟨b,hb⟩ := (hs.exact_middle (q+1) x).mp ha.symm
  rw [hk.elim b 0,map_zero] at hb
  exact hb.symm
end

open EtaGalSheaf EtaFiniteField Etale ETA02
section
variable (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
local instance : TopologicalSpace (SeparableClosure F)ˣ := ⊥
local instance : DiscreteTopology (SeparableClosure F)ˣ := ⟨rfl⟩
local instance : ContinuousSMul (G F) (SeparableClosure F)ˣ :=
  GH.KrullLayers.continuous_unitsAction F (SeparableClosure F)

lemma unitsVanishing (ht : Algebra.trdeg k F = 1) (q : ℕ) (hq : 0 < q) :
    Subsingleton (ContinuousH (G F) (Additive (SeparableClosure F)ˣ) q) := by
  match q with
  | 0 => omega
  | 1 => exact EtaGaloisUnits.hOne F (SeparableClosure F)
  | 2 =>
    obtain ⟨g,_,⟨e⟩⟩ := EtaGaloisUnits.brauer.{v,v,0} F (SeparableClosure F)
    have := etaBrauer.{u,v,v} k F ht
    exact e.surjective.subsingleton
  | n+3 =>
    have : T2Space (G F) := galHausdorff F (SeparableClosure F)
    exact higherVanishing (G F) (Additive (SeparableClosure F)ˣ)
      (etaTorsionBound k F (SeparableClosure F) ht) (n+2) (by omega)

attribute [local instance] ETA02.law

lemma stalkVanishing (ht : Algebra.trdeg k F = 1) (d : rootsDescent.{v})
    (q : ℕ) (hq : 0 < q) : Subsingleton (contH F q (Gm d (base F))) := by
  obtain ⟨e,he⟩ := unitsAb F d
  let a : M F (Gm d (base F)) ≃+ Additive (SeparableClosure F)ˣ := e
  have equiv (g : G F) (x : M F (Gm d (base F))) :
      a (g • x) = g • a x := Additive.toMul.injective (he g x)
  have := unitsVanishing k F ht q hq
  exact (cohomologyEquiv a equiv q).injective.subsingleton
end

end GeoVolumeTwo.ETAA01

universe u v
theorem GeoVolumeTwo.etaA01 : Specs.GeoVolumeTwo.etaA01.{u,v} := by
  intro k F _ _ _ _ ht d _ q hq
  obtain ⟨e,_⟩ := ETA02.compareAll F q
  have := ETAA01.stalkVanishing k F ht d q hq
  exact (e (Etale.Gm d (EtaGalSheaf.base F))).injective.subsingleton
