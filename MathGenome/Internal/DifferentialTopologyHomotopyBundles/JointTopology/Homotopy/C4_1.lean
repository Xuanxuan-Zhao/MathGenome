import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPageHomology
import Batteries.Tactic.OpenPrivate

namespace JointTopology.HPages.FilteredChain
noncomputable section
universe u
open private compareQuotients from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPageHomology
variable (C : FilteredChain.{u}) (r p n : ℤ)

private theorem outside (h : p < C.lo ∨ C.hi < p) : C.F p n ≤ C.F (p-1) n := by
  rcases h with h|h
  · rw [C.below _ h]
    exact bot_le
  · rw [C.above (p-1) (by omega)]
    exact le_top

theorem page_outside (h : p < C.lo ∨ C.hi < p) : Subsingleton (C.E r p n) := by
  have hz (a : C.E r p n) : a = 0 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change x.val ∈ C.denom r p n
    apply AddSubgroup.mem_sup_left
    refine ⟨outside C p n h x.property.1, ?_⟩
    rw [show p-1-(r-1) = p-r by omega]
    exact x.property.2
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

private theorem graded_outside (h : p < C.lo ∨ C.hi < p) : Subsingleton (C.graded p n) := by
  have hz (a : C.graded p n) : a = 0 := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    obtain ⟨z,hz,e⟩ := x.property
    exact ⟨z,outside C p n h hz,e⟩
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

private theorem closedCycle (h : p-r < C.lo) (x : C.Z r p n) : x.val ∈ C.cycles n := by
  have hx : C.d n (n-1) rfl x.val ∈ C.F (p-r) (n-1) := x.property.2
  rw [C.below _ h] at hx
  exact hx

private def toImage (h : p-r < C.lo) : C.Z r p n →+ C.imageFiltration p n :=
  let f := (C.Z r p n).subtype.codRestrict (C.cycles n) (closedCycle C r p n h)
  ((QuotientAddGroup.mk' (C.boundaries n)).comp f).codRestrict _
    fun x => ⟨f x,x.property.1,rfl⟩

private theorem liftCycle (z : C.cycles n) (hz : z.val ∈ C.F p n) :
    z.val ∈ C.Z r p n := by
  refine ⟨hz, ?_⟩
  change C.d n (n-1) rfl z.val ∈ C.F _ _
  rw [AddMonoidHom.mem_ker.mp z.property]
  exact AddSubgroup.zero_mem _

private theorem incoming (h : C.hi ≤ p+r-1) (k : ℤ) (e : n = k-1)
    (w : C.C k) (hw : C.d k n e w ∈ C.F p n) :
    w ∈ C.Z (r-1) (p+r-1) k := by
  subst n
  constructor
  · rw [C.above _ h]
    exact AddSubgroup.mem_top _
  · rw [show p+r-1-(r-1) = p by omega]
    exact hw

private theorem imageTest (h : p-r < C.lo) (hh : C.hi ≤ p+r-1)
    (x : C.Z r p n) :
    (toImage C r p n h x).val ∈ C.imageFiltration (p-1) n ↔ x.val ∈ C.denom r p n := by
  let z : C.cycles n := ⟨x.val,closedCycle C r p n h x⟩
  let d := C.d (n+1) n (by omega)
  constructor
  · rintro ⟨a,ha,eq⟩
    change QuotientAddGroup.mk (s := C.boundaries n) a = QuotientAddGroup.mk z at eq
    obtain ⟨w,hw⟩ := QuotientAddGroup.eq.mp eq
    change d w = -a.val + x.val at hw
    have hf : d w ∈ C.F p n := by
      rw [hw]
      exact AddSubgroup.add_mem _ (AddSubgroup.neg_mem _
        (C.mono (show p-1 ≤ p by omega) n ha)) x.property.1
    refine AddSubgroup.mem_sup.mpr ⟨a.val,liftCycle C _ _ _ a ha,d w,
      ⟨w,incoming C r p n hh _ _ w hf,rfl⟩,?_⟩
    rw [hw,add_neg_cancel_left]
  · intro hx
    obtain ⟨a,ha,b,hb,eq⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨w,_,rfl⟩ := hb
    let y : C.cycles n := ⟨a,closedCycle C (r-1) (p-1) n (by omega) ⟨a,ha⟩⟩
    refine ⟨y,ha.1,?_⟩
    change QuotientAddGroup.mk (s := C.boundaries n) y = QuotientAddGroup.mk z
    apply QuotientAddGroup.eq.mpr
    refine ⟨w,?_⟩
    change d w = -a + x.val
    rw [← eq,neg_add_cancel_left]

theorem stable_page : stabilization.{u} := by
  intro A t i j _ ht
  by_cases hout : i < A.lo ∨ A.hi < i
  · let := page_outside A t i j hout
    let := graded_outside A i j hout
    refine ⟨AddEquiv.ofBijective (0 : A.E t i j →+ A.graded i j)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0,Subsingleton.elim _ _⟩⟩,
      fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  have h : i-t < A.lo := by omega
  have sur : Function.Surjective (toImage A t i j h) := by
    intro y
    obtain ⟨z,hz,eq⟩ := y.property
    exact ⟨⟨z.val,liftCycle A t i j z hz⟩,Subtype.ext eq⟩
  obtain ⟨e,he⟩ := compareQuotients (A.rel t i j)
    ((A.imageFiltration (i-1) j).comap (A.imageFiltration i j).subtype)
    _ sur (imageTest A t i j h (by omega))
  refine ⟨e,?_⟩
  intro x z y hx hy
  rw [← he]
  apply congrArg (QuotientAddGroup.mk (s := (A.imageFiltration (i-1) j).comap
    (A.imageFiltration i j).subtype))
  apply Subtype.ext
  rw [hy]
  exact congrArg (QuotientAddGroup.mk (s := A.boundaries j))
    (show (⟨x.val,closedCycle A t i j h x⟩ : A.cycles j) = z from Subtype.ext hx)

theorem bounded_filtrations : boundedFiltrations.{u} := by
  refine ⟨differential_laws, differential_natural, first_page, page_step, stable_page,
    ?_, page_outside, ?_, ?_⟩
  · intro A i j
    refine ⟨A.hi - A.lo + 2, ?_⟩
    intro t ht ht'
    exact ⟨(stable_page A t i j ht' (by omega)).choose⟩
  · intro A t i j ht h
    exact ⟨(stable_page A.reverse t (-i) (-j) ht (by
      change -A.lo - -A.hi + 1 < t
      omega)).choose⟩
  · intro A t i j
    exact ⟨_,rfl,by omega⟩

end
end JointTopology.HPages.FilteredChain
