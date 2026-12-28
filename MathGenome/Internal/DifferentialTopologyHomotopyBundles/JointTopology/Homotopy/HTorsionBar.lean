import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HTorsionBar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HBarHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_2
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.Nat.Factorization.Induction

noncomputable section
open P202.Cellular P202Specs.SingularChains P202Specs.CellularChains P202Specs.Topology
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointTopology.Homotopy.Bar JointTopology.Homotopy.Bar.Normalized
universe u v w
namespace JointTopology.Homotopy.HTorsionBar

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {G : Type u} [CommGroup G] {R : Type w} [CommRing R]

private def killed (G : Type u) [CommGroup G] (R : Type w) [CommRing R] : Prop :=
  ∀ g : G, ∃ n : ℕ, 0 < n ∧ IsUnit (n : R) ∧ g ^ n = 1

private lemma cardUnit [Fintype G] (h : killed G R) :
    IsUnit (Fintype.card G : R) := by
  suffices ∀ a : ℕ, a ∣ Fintype.card G → IsUnit (a : R) from this _ dvd_rfl
  apply induction_on_primes
  · intro hz
    exact (Fintype.card_ne_zero (α := G) (zero_dvd_iff.mp hz)).elim
  · simp
  · intro p a hp ih hd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := G) p
      (dvd_trans (dvd_mul_right p a) hd)
    obtain ⟨n,_,hu,hn⟩ := h x
    have hpn := orderOf_dvd_of_pow_eq_one hn
    rw [hx] at hpn
    rw [Nat.cast_mul]
    exact (isUnit_of_dvd_unit (Nat.cast_dvd_cast hpn) hu).mul
      (ih (dvd_trans (dvd_mul_left a p) hd))

private lemma bounds (h : killed G R) (n : ℕ) (x : C G R (n+1))
    (hx : d G R R n x = 0) : ∃ y, d G R R (n+1) y = x := by
  classical
  let L (i : Finset G) := Subgroup.closure (i : Set G)
  have hd : Directed (· ≤ ·) L := fun i j => ⟨i ∪ j,
    Subgroup.closure_mono (by simp), Subgroup.closure_mono (by simp)⟩
  have hc : ∀ g, ∃ i, g ∈ L i := fun g =>
    ⟨{g}, Subgroup.subset_closure (by simp)⟩
  obtain ⟨comm,desc,_⟩ := filteredTheorem G R R _ L hd hc (n+1)
  obtain ⟨i,z,rfl,hz⟩ := desc x
  have hk : killed (L i) R := by
    intro g
    obtain ⟨m,hm,hu,he⟩ := h g.val
    exact ⟨m,hm,hu,Subtype.ext (by simpa using he)⟩
  let : Group.FG (L i) := (Group.fg_iff_subgroup_fg (L i)).mpr ((Subgroup.fg_iff _).mpr ⟨↑i,rfl,i.finite_toSet⟩)
  have : Finite (L i) := CommGroup.finite_of_fg_isMulTorsion _ (by
    intro g
    obtain ⟨m,hm,_,he⟩ := hk g
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,he⟩)
  let := Fintype.ofFinite (L i)
  obtain ⟨s,_,_,_,_,_,hs⟩ := contractionTheorem (L i) R R (cardUnit hk)
  refine ⟨push (L i) R R (L i).subtype (n+2) (s (n+1) z), ?_⟩
  have hzero : d (L i) R R n z = 0 := hz hx
  have eq := hs n z
  rw [hzero, map_zero, add_zero] at eq
  rw [comm, eq]

open P202.Homology.CellularDegrees.PositiveComparison

private lemma positive (h : killed G R) (n : ℕ) :
    IsZero (reducedHomology R R (TopCat.of (BG G)) ((n+1 : ℕ) : ℤ)) := by
  obtain ⟨W,_,_,b,_,_,hb,_⟩ := cellularTheorem G R R
  let : CWStructure (BG G) := W
  let X := TopCat.of (BG G)
  have := reducedToOrdinary_homology_isIso R R X n
  apply (asIso (homologyMap (reducedToOrdinary R R X) ((n+1 : ℕ) : ℤ))).isZero_iff.mpr
  apply (P202.Homology.CellularComparison.comparisonIso (BG G) R R (n+1)).isZero_iff.mp
  apply ExactAt.isZero_homology
  rw [exactAt_iff' _ (n+2) (n+1) n (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  change (cellularComplex (BG G) R R).d (n+1) n x = 0 at hx
  simp only [cellularComplex, ChainComplex.of_d] at hx
  change differential (BG G) R R n x = 0 at hx
  obtain ⟨y,hy⟩ := bounds h n (b (n+1) x) (by rw [← hb, hx, map_zero])
  refine ⟨(b (n+2)).symm y, ?_⟩
  change (cellularComplex (BG G) R R).d (n+1+1) (n+1) _ = x
  simp only [cellularComplex, ChainComplex.of_d]
  change differential (BG G) R R (n+1) ((b (n+2)).symm y) = x
  apply (b (n+1)).injective
  rw [hb, LinearEquiv.apply_symm_apply, hy]

private lemma barZero (h : killed G R) (j : ℤ) :
    IsZero (reducedHomology R R (TopCat.of (BG G)) j) := by
  have := (classifyingSpace.2.2.1 G).1
  have : PathConnectedSpace (BG G) :=
    (bar_quotient_map G).surjective.pathConnectedSpace (bar_quotient_map G).continuous
  let X := TopCat.of (BG G)
  by_cases hj : j < -1
  · exact (P202.SingularChains.reduced_below_minus_one R R X j hj).2
  by_cases he : j = -1
  · subst j
    exact P202.SingularDegreeZero.nonemptyReducedMinusOne R R X
  by_cases hz : j = 0
  · subst j
    obtain ⟨e⟩ := P202.SingularDegreeZero.reducedDegreeZero R R X
    have : Subsingleton (LinearMap.ker (P202Specs.SingularDegreeZero.componentSum R R X)) :=
      P202.SingularDegreeZero.sumKernel_subsingleton R R (ZerothHomotopy X)
    exact ModuleCat.isZero_iff_subsingleton.mpr e.injective.subsingleton
  have eq : j = ((j.toNat - 1 + 1 : ℕ) : ℤ) := by omega
  rw [eq]
  exact positive h _

private lemma equivalent {X : Type u} [TopologicalSpace X] [CWStructure X]
    [ConnectedSpace X] (x : X) (hx : x ∈ skeleton X 0)
    (ha : ∀ n : ℕ, Subsingleton (HigherPi (n+2) X x))
    (e : Pi1 X x ≃* G) : Nonempty (ContinuousMap.HomotopyEquiv X (BG G)) := by
  obtain ⟨cells,_,contr,_,asph,E,_⟩ := classifyingSpace.{u}
  have := (contr G).1
  have : PathConnectedSpace (BG G) :=
    (bar_quotient_map G).surjective.pathConnectedSpace (bar_quotient_map G).continuous
  obtain ⟨a,ha',hw⟩ := cells.1
  obtain ⟨W,idx,hc,_⟩ := hw (orbits G)
  let : CWStructure (BG G) := W
  let A : Charts (orbits G) := ⟨a,ha',idx,hc⟩
  obtain ⟨t,_,ht⟩ := (cells.2 G).2.2
  have hv : vertex G ∈ skeleton (BG G) 0 := by
    rw [ht]
    have hv := A.lands 0 ((projection G).app _ (fun _ => 1)) t
    rw [P202.Topology.CellularApproximation.Cylinder.skeletonLT_as_skeleton] at hv
    simpa using hv
  let φ := e.trans (E G).symm
  obtain ⟨f,hf⟩ := (C3_2.classification X (BG G) x _ hx hv (asph G)).1 φ.toMonoidHom
  obtain ⟨g,hg⟩ := (C3_2.classification (BG G) X _ x hv hx ha).1 φ.symm.toMonoidHom
  obtain ⟨l⟩ := ((C3_2.classification X X x x hx hx ha).2.1
    (g.comp f) (.id x)).mpr (by
      rw [P202.Topology.induced_comp, hf, hg, P202.Topology.induced_id]
      exact MonoidHom.ext fun y => φ.symm_apply_apply y)
  obtain ⟨r⟩ := ((C3_2.classification (BG G) (BG G) _ _ hv hv (asph G)).2.1
    (f.comp g) (.id _)).mpr (by
      rw [P202.Topology.induced_comp, hf, hg, P202.Topology.induced_id]
      exact MonoidHom.ext fun y => φ.apply_symm_apply y)
  exact ⟨⟨f.map,g.map,⟨l.toHomotopy⟩,⟨r.toHomotopy⟩⟩⟩

open HLocalData.Spec

private lemma posDen (P : Set Nat.Primes) (s : denominators P) : 0 < s.val := by
  have h : denominators P ≤ Submonoid.pos ℤ := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨p,_,rfl⟩
    exact Submonoid.mem_pos.mpr (by change (0 : ℤ) < (p.val : ℤ); exact_mod_cast p.property.pos)
  exact h s.property

/-- Use the fundamental group itself as the bar group so the space and
the bar construction belong to the same universe, regardless of T. -/
theorem acyclic : acyclicSpec.{u,v,w} := by
  intro P R _ _ T _ ht X _ _ K j
  have := K.connected
  let e : Pi1 X K.point ≃* Multiplicative T :=
    (higherPiOneEquiv K.point).symm.trans K.label
  let : CommGroup (Pi1 X K.point) :=
    { (inferInstance : Group (Pi1 X K.point)) with
      mul_comm := fun a b => e.injective (by rw [map_mul, map_mul, mul_comm]) }
  have hk : killed (Pi1 X K.point) R := by
    intro g
    obtain ⟨s,hs⟩ := ht (e g).toAdd
    have hp := posDen P s
    have he : (s.val.toNat : ℤ) = s.val := Int.toNat_of_nonneg hp.le
    refine ⟨s.val.toNat, by omega, ?_, ?_⟩
    · have hu := IsLocalization.map_units R s
      change IsUnit (algebraMap ℤ R s.val) at hu
      rw [← he, map_natCast] at hu
      exact hu
    · apply e.injective
      rw [map_pow, map_one]
      rw [← he, natCast_zsmul] at hs
      simpa only [ofAdd_nsmul, ofAdd_toAdd, ofAdd_zero] using
        congrArg Multiplicative.ofAdd hs
  obtain ⟨f⟩ := equivalent K.point K.vertex
    (fun n => K.vanishes (n+1) (by omega)) (MulEquiv.refl (Pi1 X K.point))
  exact (P202.SpheresDisks.reducedHomologyIsoOfHomotopyEquiv R R
    (X := TopCat.of X) (Y := TopCat.of (BG (Pi1 X K.point))) f j).isZero_iff.mpr
      (barZero hk j)

end JointTopology.Homotopy.HTorsionBar
