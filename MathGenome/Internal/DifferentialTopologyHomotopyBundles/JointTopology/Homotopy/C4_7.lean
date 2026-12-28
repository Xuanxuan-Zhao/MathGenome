import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHopf
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace JointTopology.Homotopy.C4_7
open HSerreCo C4_5 P202.Cellular JointTopology.HPages CategoryTheory
open Topology Set
open scoped OnePoint
set_option maxHeartbeats 1000000

inductive Index (r : ℕ) : ℕ → Type
| pole : Index r 0
| disk : Index r (r+1)

section Cells
variable {X : Type} [TopologicalSpace X] [T2Space X] {r : ℕ}
variable (b : X) (q : C(Disk (r+1),X))

@[instance_reducible] def cells : CellStructure X where
  Cell := Index r
  characteristic
    | _, .pole => .const _ b
    | _, .disk => q

def Sparse (X : Type) [TopologicalSpace X] [CellStructure X] (n : ℕ) : Prop :=
  (∀ k, k ≠ 0 → k ≠ n → IsEmpty (Cell X k)) ∧ Nonempty (Unique (Cell X n))

lemma sparseCW (hq : IsQuotientMap q)
    (hb : ∀ x, q x = b ↔ x.val ∈ Sphere (r+1))
    (hf : ∀ x y, q x = q y → x = y ∨ q x = b) :
    ∃ c : CWStructure X, @skeletonLT X _ c.toCellStructure (r+1+1) = univ ∧
      @Sparse X _ c.toCellStructure (r+1) := by
  classical
  let cs := cells b q
  let v : Cell X 0 := Index.pole
  let t : Cell X (r+1) := Index.disk
  have hv : b ∈ openCell X 0 v := ⟨⟨0,by simp⟩,rfl⟩
  have hn (x : OpenDisk (r+1)) : q (interiorInclusion _ x) ≠ b :=
    by
      intro h
      have he : x.val ∈ Sphere (r+1) := (hb (interiorInclusion _ x)).mp h
      exact (Metric.mem_ball.mp x.property).ne (Metric.mem_sphere.mp he)
  have cover (x : X) : x ∈ openCell X 0 v ∨ x ∈ openCell X (r+1) t := by
    obtain ⟨z,rfl⟩ := hq.surjective x
    rcases (Metric.mem_closedBall.mp z.property).lt_or_eq with h|h
    · exact .inr ⟨⟨z.val,Metric.mem_ball.mpr h⟩,rfl⟩
    · rw [(hb z).mpr (Metric.mem_sphere.mpr h)]
      exact .inl hv
  have dis : Disjoint (openCell X 0 v) (openCell X (r+1) t) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact hn y hy
  have emb : IsEmbedding (interiorMap X (r+1) t) := by
    let U := ({b} : Set X)ᶜ
    let j : OpenDisk (r+1) → q ⁻¹' U := fun x => ⟨interiorInclusion _ x,hn x⟩
    have ej : IsEmbedding j := by
      have h : IsEmbedding (interiorInclusion (r+1)) := IsEmbedding.subtypeVal.codRestrict _ _
      exact h.codRestrict (q ⁻¹' U) hn
    have er : IsHomeomorph (U.restrictPreimage q) := by
      refine isHomeomorph_iff_isQuotientMap_injective.mpr
        ⟨hq.restrictPreimage_isOpen isClosed_singleton.isOpen_compl,?_⟩
      intro x y h
      exact Subtype.ext ((hf _ _ (congrArg Subtype.val h)).resolve_right x.property)
    exact (IsEmbedding.subtypeVal (p := fun x => x ∈ U)).comp (er.isEmbedding.comp ej)
  refine ⟨P202.Topology.cwStructureOfWeak (X := X) ?_ ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  · intro n c
    change Index r n at c
    cases c
    · exact IsEmbedding.of_subsingleton _
    · exact emb
  · rintro ⟨i,c⟩ _ ⟨j,d⟩ _ h
    change Index r i at c
    change Index r j at d
    cases c <;> cases d
    · exact (h rfl).elim
    · exact dis
    · exact dis.symm
    · exact (h rfl).elim
  · apply eq_univ_of_forall
    intro x
    rcases cover x with h|h
    · exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨_,h⟩⟩
    · exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨_,h⟩⟩
  · intro n c
    change Index r n at c
    cases c
    · intro x _
      have h := Metric.mem_sphere.mp x.property
      rw [Subsingleton.elim x.val 0,dist_self] at h
      exact (zero_ne_one h).elim
    · intro x _
      change q (boundaryInclusion _ x) ∈ _
      rw [(hb (boundaryInclusion _ x)).mpr x.property]
      exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by omega,mem_iUnion.mpr ⟨v,hv⟩⟩⟩
  · intro n c
    refine ⟨{⟨0,v⟩,⟨r+1,t⟩},fun x _ => ?_⟩
    rcases cover x with h|h
    · exact mem_iUnion.mpr ⟨⟨0,v⟩,mem_iUnion.mpr ⟨by simp,h⟩⟩
    · exact mem_iUnion.mpr ⟨⟨r+1,t⟩,mem_iUnion.mpr ⟨by simp,h⟩⟩
  · intro A
    exact ⟨fun h n c => h.preimage (characteristic X n c).continuous,
      fun h => (isQuotientMap_iff_isClosed.mp hq).2 A |>.mpr (h _ t)⟩
  · apply eq_univ_of_forall
    intro x
    rcases cover x with h|h
    · exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by omega,mem_iUnion.mpr ⟨v,h⟩⟩⟩
    · exact mem_iUnion.mpr ⟨r+1,mem_iUnion.mpr ⟨by omega,mem_iUnion.mpr ⟨t,h⟩⟩⟩
  · constructor
    · intro k hk hl
      change IsEmpty (Index r k)
      exact ⟨fun c => by cases c <;> contradiction⟩
    · change Nonempty (Unique (Index r (r+1)))
      exact ⟨⟨⟨.disk⟩,fun c => by cases c; rfl⟩⟩

lemma sphereCells (e : X ≃ₜ C1_1.Spec.Sphere (r+1)) :
    ∃ c : CWStructure X, @skeletonLT X _ c.toCellStructure (r+1+1) = univ ∧
      @Sparse X _ c.toCellStructure (r+1) := by
  obtain ⟨d,hd⟩ := HCubeSphere.disk (r+1)
  obtain ⟨a,_,q,hq,hb,hf,_⟩ := HCubeSphere.oriented r
  apply sparseCW (e.symm (a ∞)) ((⟨e.symm,e.symm.continuous⟩ : C(_,X)).comp (q.comp ⟨d.symm,d.symm.continuous⟩))
    (e.symm.isQuotientMap.comp (hq.comp d.symm.isQuotientMap))
  · intro x
    change e.symm (q (d.symm x)) = _ ↔ _
    rw [e.symm.injective.eq_iff,hb,← hd,d.apply_symm_apply]
  · intro x y h
    exact (hf (d.symm x) (d.symm y) (e.symm.injective h)).imp (fun h => d.symm.injective h) (congrArg e.symm)
end Cells
set_option backward.isDefEq.respectTransparency false

section Algebra
variable (A : FilteredChain.{0})

lemma exactCycle (i : ℤ) [Subsingleton (A.homology i)] (x : A.C i)
    (hx : A.d i (i-1) rfl x = 0) : ∃ z, A.d (i+1) i (by omega) z = x := by
  let z : A.cycles i := ⟨x,hx⟩
  exact (QuotientAddGroup.eq_zero_iff z).mp
    (show (QuotientAddGroup.mk z : A.homology i) = 0 from Subsingleton.elim _ _)

lemma crosses (lo : A.lo = -2) (hi : A.hi = 0)
    [Subsingleton (A.homology (-1))] [Subsingleton (A.homology (-2))] :
    Function.Bijective (A.differential 2 0 (-1) (-2) (-2) rfl rfl) := by
  have small (i : ℤ) (x : A.C i) (h : x ∈ A.F (-3) i) : x = 0 := by
    rw [A.below _ (by omega)] at h
    exact h
  have large (i : ℤ) (x : A.C i) : x ∈ A.F 0 i := by
    rw [A.above _ (by omega)]
    exact AddSubgroup.mem_top _
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x⟩ h
    have hd : A.d (-1) (-2) rfl x.val ∈ A.denom 2 (-2) (-2) :=
      (QuotientAddGroup.eq_zero_iff (A.cycleD 2 0 (-1) (-2) (-2) rfl rfl x)).mp h
    obtain ⟨u,hu,_,⟨v,hv,rfl⟩,e⟩ := AddSubgroup.mem_sup.mp hd
    rw [small _ u hu.1,zero_add] at e
    let v₁ : A.C (-1) := v
    obtain ⟨z,hz⟩ := exactCycle A (-1) (x.val-v₁) (by rw [map_sub]; exact sub_eq_zero.mpr e.symm)
    apply (QuotientAddGroup.eq_zero_iff x).mpr
    change x.val ∈ A.denom 2 0 (-1)
    exact AddSubgroup.mem_sup.mpr ⟨v₁,hv,_,⟨z,⟨A.mono (by decide : (0:ℤ) ≤ 1) _ (large _ _),
      large _ _⟩,rfl⟩,by rw [hz,add_sub_cancel]⟩
  · rintro ⟨y⟩
    obtain ⟨z,hz⟩ := exactCycle A (-2) y.val
      (small _ _ (A.mono (by decide : (-4:ℤ) ≤ -3) _ y.property.2))
    have ez : A.d (-1) (-2) rfl z = y.val := hz
    let w : A.Z 2 0 (-1) := ⟨z,large _ _,show A.d (-1) (-2) rfl z ∈ A.F (-2) (-2)
      by rw [ez]; exact y.property.1⟩
    exact ⟨QuotientAddGroup.mk w,congrArg QuotientAddGroup.mk
      (show A.cycleD 2 0 (-1) (-2) (-2) rfl rfl w = y from Subtype.ext hz)⟩

lemma withSign (h : Function.Bijective (A.differential 2 0 (-1) (-2) (-2) rfl rfl))
    (b : ℤ ≃+ A.E 2 (-2) (-2)) : Transgression A := by
  let d := AddEquiv.ofBijective _ h
  refine ⟨h,⟨b.trans d.symm⟩,⟨b⟩,?_⟩
  intro x y
  let f := (x.trans d).trans y.symm
  obtain ⟨n,hn⟩ := f.surjective 1
  have e : n * f 1 = 1 := by
    simpa using (map_zsmul f n (1 : ℤ)).symm.trans (by simpa using hn : f (n • (1 : ℤ)) = 1)
  have u : IsUnit (f 1) := ⟨⟨_,n,(mul_comm _ _).trans e,e⟩,rfl⟩
  obtain ⟨z,hz⟩ := u
  rcases Int.units_eq_one_or z with rfl|rfl
  · exact .inl (y.symm_apply_eq.mp hz.symm)
  · right
    rw [← map_neg]
    exact y.symm_apply_eq.mp hz.symm
end Algebra

open Opposite HFiberSystem.Spec HFiberWeak.Spec HReplacements.Spec HCG
open P202Specs.SingularChains P202Specs.CohomologyPairs

lemma pointZero (U : TopCat.{0}) [Subsingleton U] (x : U) :
    Nonempty (↥((D ℤ 0).obj (op U)) ≃+ ℤ) := by
  let L : CochainComplex (ModuleCat ℤ) ℕ :=
    (dualComplexFunctor ℤ ℤ (.down ℕ)).obj (op (P202Specs.SingularChains.complex ℤ ℤ U))
  have hs (j : ℕ) : Subsingleton (Simplex U j) := (simplexEquiv U j).injective.subsingleton
  have e : boundary ℤ ℤ U 0 = 0 := by
    apply Finsupp.lhom_ext
    intro s m
    refine (P202.SingularChains.boundary_single ℤ ℤ U 0 s m).trans ?_
    simp [Fin.sum_univ_two,show face 1 s = face 0 s from Subsingleton.elim _ _]
  have d : L.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro l
    change Chains ℤ U 0 →ₗ[ℤ] ℤ at l
    apply LinearMap.ext
    intro y
    change l (boundary ℤ ℤ U 0 y) = 0
    rw [e,LinearMap.zero_apply,map_zero]
  let i := (L.isoHomologyπ 0 0 (by simp) (L.shape _ _ (by simp))).symm ≪≫
    L.iCyclesIso 0 1 (by simp) d
  let a := Finsupp.uniqueLinearEquiv ℤ ℤ ((simplexEquiv U 0).symm (.const _ x))
  exact ⟨i.toLinearEquiv.toAddEquiv.trans
    ((a.arrowCongr (LinearEquiv.refl ℤ ℤ)).trans
      (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ)).toAddEquiv⟩

open JointTopology.Compare
variable {a : pairsType.{0,0,0}} {X : BaseMap.{0}}

/-- Degree zero of each identity fiber is generated by the constant function. -/
lemma identityGroup (X : BaseMap.{0}) (b : X.B) :
    Nonempty (↥((D ℤ 0).obj (op (TopCat.of (hofib (identityBase X).s b)))) ≃+ ℤ) := by
  let Y := identityBase X
  have : Subsingleton (Fiber Y.s b) :=
    ⟨fun x y => forgetK.injective (Subtype.ext
      ((show (forgetK x).val = b from (forgetK x).property).trans
        (show (forgetK y).val = b from (forgetK y).property).symm))⟩
  obtain ⟨j,_,ej⟩ := HFiberSystem.comparison.{0,0} Y.s Y.serre b
  have := (ej ℤ 0).2
  obtain ⟨e⟩ := pointZero (TopCat.of (Fiber Y.s b)) (forgetK.symm ⟨b,rfl⟩)
  exact ⟨(asIso ((D ℤ 0).map (TopCat.ofHom j).op)).toLinearEquiv.toAddEquiv.trans e⟩

lemma diagonal (T : Sequence X ℤ a) (p : ℕ) :
    Nonempty ((complex T.h).E 1 (-p) (-p) ≃+
      (∀ c : Cell X.B p, ↥((D ℤ 0).obj (op (HLayer.fiber X.s p c))))) := by
  choose η hη using HLayer.generators
  obtain ⟨L,_,hq⟩ := signed_rows T η hη
  obtain ⟨e,_,_,hd,_⟩ := hq (0 : ℕ)
  obtain ⟨u,_⟩ := value_equiv (S := T) (q := 0) _ e (hd p)
  have h := index_eq p 0
  simp only [Nat.cast_zero,add_zero] at h
  let R := fun i : ℤ => (complex T.h).E 1 (-p) i ≃+ (∀ c, ↥(fiberGroup X ℤ 0 p c))
  exact ⟨Eq.mp (congrArg R h.symm) u⟩

lemma noCell (T : Sequence X ℤ a) (p : ℕ) (h : IsEmpty (Cell X.B p)) :
    Subsingleton ((complex T.h).E 1 (-p) (-p)) := by
  obtain ⟨u⟩ := diagonal T p
  exact u.injective.subsingleton

lemma isolated (A : FilteredChain.{0}) (p i : ℤ)
    [Subsingleton (A.E 1 (p-1) (i-1))] [Subsingleton (A.E 1 (p+1) (i+1))] :
    Nonempty (A.E 2 p i ≃+ A.E 1 p i) := by
  obtain ⟨e,_⟩ := FilteredChain.page_step A 1 p i le_rfl
  let f := A.differential 1 p i (p-1) (i-1) rfl rfl
  let g := A.differential 1 (p+1) (i+1) p i (by omega) (by omega)
  let N := g.range.comap f.ker.subtype
  have inj : Function.Injective (QuotientAddGroup.mk' N) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h : x.val ∈ g.range := (QuotientAddGroup.eq_zero_iff x).mp hx
    obtain ⟨y,hy⟩ := h
    exact Subtype.ext (hy.symm.trans ((congrArg g (Subsingleton.elim y 0)).trans (map_zero g)))
  let b := AddEquiv.ofBijective (QuotientAddGroup.mk' N) ⟨inj,QuotientAddGroup.mk_surjective⟩
  have bij : Function.Bijective f.ker.subtype :=
    ⟨fun _ _ h => Subtype.ext h,fun x => ⟨⟨x,show f x = 0 from Subsingleton.elim _ _⟩,rfl⟩⟩
  exact ⟨(e.trans b.symm).trans (AddEquiv.ofBijective _ bij)⟩

lemma bottomGroup (T : Sequence (identityBase X) ℤ a) (h : Sparse X.B 2) :
    Nonempty (ℤ ≃+ (complex T.h).E 2 (-2) (-2)) := by
  have : Subsingleton ((complex T.h).E 1 (-2-1) (-2-1)) :=
    noCell T 3 (h.1 3 (by decide) (by decide))
  have : Subsingleton ((complex T.h).E 1 (-2+1) (-2+1)) :=
    noCell T 1 (h.1 1 (by decide) (by decide))
  obtain ⟨e⟩ := isolated (complex T.h) (-2) (-2)
  obtain ⟨d⟩ := diagonal T 2
  let inst : Unique (Cell (identityBase X).B 2) := h.2.some
  obtain ⟨u⟩ := identityGroup X
    (characteristic (identityBase X).B 2 default (HLayer.origin 2))
  exact ⟨(((e.trans d).trans (AddEquiv.piUnique _)).trans u).symm⟩

lemma vanishes (T : Sequence (identityBase X) ℤ a) (ha : Abuts T) (h : Sparse X.B 3)
    (p : ℕ) (hp : p = 1 ∨ p = 2) : Subsingleton (Coh ℤ X.B (-p)) := by
  let A := complex T.h
  have zero (k : ℤ) : Subsingleton (A.E 1 k (-p)) := by
    by_cases hk : k = -(p : ℤ)
    · subst k
      exact noCell T p (h.1 p (by omega) (by omega))
    exact identityOff T k _ hk
  have tr : Subsingleton (A.homology (-p)) := by
    suffices H : ∀ x : A.homology (-p), x = 0 from ⟨fun x y => (H x).trans (H y).symm⟩
    rintro ⟨x⟩
    apply (QuotientAddGroup.eq_zero_iff x).mpr
    obtain ⟨z,hz,_⟩ := cycleLower A (A.hi+1) (-p) (fun k _ => zero k) x.val
      (by rw [A.above _ (by omega)]; exact AddSubgroup.mem_top _) x.property
    exact ⟨z,hz⟩
  obtain ⟨f,_⟩ := ha.2.2
  exact (f (-p)).injective.subsingleton

open HHopf

lemma connected (p : C(S,L)) (e : L ≃ₜ B)
    (h : ∀ l, ∃ x : S, p x = l ∧ ∃ j : Circle ≃ₜ {y : S // p y = l},
      ∀ z, (j z).val.val = (z : ℂ) • x.val) (b : B) :
    PathConnectedSpace (Fiber ((⟨e,e.continuous⟩ : C(L,B)).comp p) b) := by
  obtain ⟨_,_,j,_⟩ := h (e.symm b)
  let f : Circle → {x : S // e (p x) = b} :=
    fun z => ⟨(j z).val, e.eq_symm_apply.mp (j z).property⟩
  have hf : Continuous f := (continuous_subtype_val.comp j.continuous).subtype_mk _
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z,hz⟩ := j.surjective ⟨y.val,e.eq_symm_apply.mpr y.property⟩
    exact ⟨z,Subtype.ext (show (j z).val = y.val from congrArg (fun w : {x : S // p x = e.symm b} => w.val) hz)⟩
  exact (forgetK.symm.surjective.comp hs).pathConnectedSpace (HCGMaps.liftContinuous hf)

theorem hopfTransgression : result := by
  obtain ⟨⟨i⟩,a,p,e,hcol,hspan,_,hf,hs⟩ := HHopf.hopf
  obtain ⟨c,hc,sp⟩ := sphereCells (r := 1) (Homeomorph.refl B)
  obtain ⟨d,hd,sd⟩ := sphereCells (r := 2) i
  refine ⟨a,p,e,hs,c,hc,hcol,hspan,hf,?_⟩
  let X : BaseMap := {
    E := TopCat.of S
    B := TopCat.of B
    cw := c
    s := (⟨e,e.continuous⟩ : C(L,B)).comp p
    serre := hs
    dim := 2
    full := hc }
  let Y : BaseMap := {
    E := TopCat.of S
    B := TopCat.of S
    cw := d
    s := .id _
    serre := fun _ h _ k => ⟨h,fun x => (k x).symm,fun _ _ => rfl⟩
    dim := 3
    full := hd }
  obtain ⟨_,b,H⟩ := serreCohomologyEdges.{0,0}
  obtain ⟨T,_,t,ab,_,_,_,bot,_⟩ := H ℤ
  obtain ⟨_,_,bij,_⟩ := bot X (connected p e hf) 2
  obtain ⟨g⟩ := bottomGroup (T (identityBase X)) sp
  let A := complex (T X).h
  have vanish (n : ℕ) (hn : n = 1 ∨ n = 2) : Subsingleton (A.homology (-n)) := by
    have : Subsingleton (Coh ℤ X.E (-n)) :=
      vanishes (T (identityBase Y)) (ab _) sd n hn
    obtain ⟨u,_⟩ := (ab X).2.2
    exact (u (-n)).symm.injective.subsingleton
  have : Subsingleton (A.homology (-1)) := vanish 1 (.inl rfl)
  have : Subsingleton (A.homology (-2)) := vanish 2 (.inr rfl)
  exact ⟨(T X).h,withSign A (crosses A rfl rfl) (g.trans (AddEquiv.ofBijective _ bij))⟩

end JointTopology.Homotopy.C4_7
