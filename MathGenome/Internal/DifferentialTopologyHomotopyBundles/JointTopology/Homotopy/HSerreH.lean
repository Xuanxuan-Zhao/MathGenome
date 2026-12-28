import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPathFib
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreH
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFilteredNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreComponents

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreComponents
/-!
# Homological Serre sequence, construction and naturality

For paper.tex L8560–8596 use total degree n and column p throughout.
First compare the bounded filtration with ordinary singular chains on
skeletal pairs, then match their tensor windows with the signed cellular
models. All changes of coordinates are simultaneous across maps of bases.
-/

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open JointTopology.HPages
universe u v
namespace JointTopology.Homotopy.HSerreH
open HReplacements.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable (M : Type v) [AddCommGroup M] (X Y : Base.{u})

lemma stage_mono {p q : ℕ} (h : p ≤ q) :
    skeletonLT X.B (p+1) ⊆ skeletonLT X.B (q+1) := by
  intro x hx
  simp only [skeletonLT, Set.mem_iUnion] at hx ⊢
  obtain ⟨m,hm,c,hc⟩ := hx
  exact ⟨m,by omega,c,hc⟩

lemma bounds : Bounds M X where
  mono := by
    intro p q h n
    by_cases hp : p < 0
    · simp [fil,hp]
    have hq : ¬q < 0 := by omega
    simp only [fil, ite_eq_right hp, ite_eq_right hq]
    let j : (HLayer.layer X.s p.toNat).space ⟶ (HLayer.layer X.s q.toNat).space :=
      TopCat.ofHom ⟨fun x => ⟨x.val,stage_mono X (Int.toNat_le_toNat h) x.property⟩,
        continuous_subtype_val.subtype_mk _⟩
    rintro _ ⟨z,rfl⟩
    refine ⟨(((K M).map j).f n) z, ?_⟩
    change (((K M).map j ≫ (K M).map (inc X q.toNat)).f n) z = _
    rw [← Functor.map_comp]
    rfl
  stable := by
    intro p n m
    by_cases hp : p < 0
    · simp [fil,hp]
    simp only [fil,ite_eq_right hp]
    rintro _ ⟨z,rfl⟩
    let f := (K M).map (inc X p.toNat)
    refine ⟨(((K M).obj _).d n m) z, ?_⟩
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.comm n m).symm) z
  full := by
    intro p h n
    simp only [fil, ite_eq_right (show ¬p < 0 by omega)]
    let j : space X ⟶ (HLayer.layer X.s p.toNat).space :=
      TopCat.ofHom ⟨fun x => ⟨x, stage_mono X (show X.dim ≤ p.toNat by omega)
        (by rw [X.full]; exact Set.mem_univ _)⟩, continuous_id.subtype_mk _⟩
    apply top_unique
    intro x _
    refine ⟨(((K M).map j).f n) x, ?_⟩
    change (((K M).map j ≫ (K M).map (inc X p.toNat)).f n) x = x
    rw [← Functor.map_comp, show j ≫ inc X p.toNat = 𝟙 _ from rfl, (K M).map_id]
    rfl

/-- The filtration on the endpoint replacement, bounded by the base dimension. -/
abbrev spectral := sequence M X (bounds M X)

theorem converges : (spectral M X).Converges :=
  FilteredChain.bounded_filtrations.2.2.2.2.2.1 _

def induced (G : space X ⟶ space Y)
    (hG : ∀ n, Set.MapsTo G (pathProj X.s ⁻¹' skeletonLT X.B n)
      (pathProj Y.s ⁻¹' skeletonLT Y.B n)) :
    (spectral M X).FilteredMap (spectral M Y) where
  f n := (((K M).map G).f n).hom.toAddMonoidHom
  comm n m _ x := by
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (((K M).map G).comm n m).symm) x
  filtered := by
    intro p n
    change fil M X p n ≤ (fil M Y p n).comap _
    by_cases hp : p < 0
    · simp [fil,hp]
    simp only [fil,ite_eq_right hp]
    let j : (HLayer.layer X.s p.toNat).space ⟶ (HLayer.layer Y.s p.toNat).space :=
      TopCat.ofHom ⟨fun x => ⟨G x.val,hG _ x.property⟩,
        (G.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
    rintro _ ⟨z,rfl⟩
    refine ⟨(((K M).map j).f n) z, ?_⟩
    change (((K M).map j ≫ (K M).map (inc Y p.toNat)).f n) z =
      (((K M).map (inc X p.toNat) ≫ (K M).map G).f n) z
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

theorem quadrant_of_first (A : FilteredChain.{u}) (p n : ℤ)
    (h : Subsingleton (A.E 1 p n)) (r : ℤ) (hr : 1 ≤ r) :
    Subsingleton (A.E r p n) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, r = 1 + (k : ℤ) := ⟨(r-1).toNat, by omega⟩
  clear hr
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc]
    let i : ℤ := 1 + k
    obtain ⟨e,_⟩ := FilteredChain.bounded_filtrations.2.2.2.1 A i p n (by unfold i; omega)
    refine ⟨fun x y => e.injective ?_⟩
    generalize e x = a, e y = b
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    have hab : a = b := Subtype.ext (ih.elim _ _)
    rw [hab]

section
variable (C : ChainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)

abbrev triple := C.sc' (n+1) n (n-1)

def concreteCycles : C.cycles n ≅ (triple C n).moduleCatLeftHomologyData.K :=
  C.cyclesIsoSc' _ _ _ (ChainComplex.prev _ n) (ChainComplex.next _ n) ≪≫
    (triple C n).moduleCatCyclesIso

def concreteH : C.homology n ≅ (triple C n).moduleCatLeftHomologyData.H :=
  C.homologyIsoSc' _ _ _ (ChainComplex.prev _ n) (ChainComplex.next _ n) ≪≫
    (triple C n).moduleCatHomologyIso

lemma concrete_i : (concreteCycles C n).inv ≫ C.iCycles n =
    (triple C n).moduleCatLeftHomologyData.i := by
  simp only [concreteCycles, Iso.trans_inv, Category.assoc, cyclesIsoSc'_inv_iCycles]
  exact (triple C n).moduleCatCyclesIso_inv_iCycles

lemma concrete_π : (concreteCycles C n).inv ≫ C.homologyπ n =
    (triple C n).moduleCatLeftHomologyData.π ≫ (concreteH C n).inv := by
  simp only [concreteCycles, concreteH, Iso.trans_inv]
  rw [Category.assoc, ← π_homologyIsoSc'_inv, ← Category.assoc, ← Category.assoc,
    ← ShortComplex.moduleCatCyclesIso_inv_π]

attribute [-instance] AddCommGroup.toIntModule in
def incoming := (triple C n).moduleCatToCycles.range.toAddSubgroup

end

lemma boundaries_eq (n : ℤ) :
    (spectral M X).boundaries n =
      incoming (Cx M X) n := by
  ext z
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x, Subtype.ext hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- Compare the quotient by boundaries with categorical singular homology. -/
def totalEquiv (n : ℤ) : (spectral M X).homology n ≃+ (Cx M X).homology n :=
  (QuotientAddGroup.quotientAddEquivOfEq (boundaries_eq M X n)).trans
    (concreteH (Cx M X) n).symm.toLinearEquiv.toAddEquiv

lemma totalEquiv_read (n : ℤ) (z : (spectral M X).cycles n) :
    ∃ c : (Cx M X).cycles n, (Cx M X).iCycles n c = z.val ∧
      totalEquiv M X n (QuotientAddGroup.mk z) = (Cx M X).homologyπ n c := by
  refine ⟨(concreteCycles (Cx M X) n).inv z, ?_, ?_⟩
  · exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (concrete_i (Cx M X) n)) z
  · exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (concrete_π (Cx M X) n).symm) z

section
variable {C D : ChainComplex (ModuleCat.{u} ℤ) ℤ} (f : C ⟶ D) (n : ℤ)
lemma lift_element [Mono f] (x : C.X n) (z : D.cycles n)
    (hx : f.f n x = D.iCycles n z) : ∃ c : C.cycles n, cyclesMap f n c = z := by
  have hz : C.d n (n-1) x = 0 := by
    apply (ModuleCat.mono_iff_injective (f.f (n-1))).mp inferInstance
    rw [map_zero]
    change (C.d n (n-1) ≫ f.f (n-1)) x = 0
    rw [← f.comm, ModuleCat.comp_apply, hx]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (D.iCycles_d n (n-1))) z
  let y : (triple C n).moduleCatLeftHomologyData.K := ⟨x,hz⟩
  refine ⟨(concreteCycles C n).inv y, ?_⟩
  apply (ModuleCat.mono_iff_injective (D.iCycles n)).mp inferInstance
  change ((concreteCycles C n).inv ≫ cyclesMap f n ≫ D.iCycles n) y = _
  rw [cyclesMap_i, ← Category.assoc, concrete_i]
  exact hx

lemma push_class (c : C.cycles n) :
    homologyMap f n (C.homologyπ n c) = D.homologyπ n (cyclesMap f n c) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (homologyπ_naturality f n)) c
end

lemma stageMono (p : ℕ) : Mono ((K M).map (inc X p)) :=
  P202.RelativeSingularChains.ordinary_inclusion_mono ℤ M
    ⟨space X, {x | pathProj X.s x ∈ skeletonLT X.B (p+1)}⟩

lemma stages (short : space X ⟶ X.E) (a : Abut M X (bounds M X))
    (ha : Reads M X (bounds M X) short a) : Stages M X (bounds M X) short a := by
  intro p n y
  let f := (K M).map (inc X p)
  have : Mono f := stageMono M X p
  rw [Functor.map_comp, homologyMap_comp]
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨c,hc,h⟩ := ha n z
    change z.val ∈ fil M X (p : ℤ) n at hz
    rw [fil, ite_eq_right (by omega), Int.toNat_natCast] at hz
    obtain ⟨x,hx⟩ := hz
    obtain ⟨d,hd⟩ := lift_element f n x c (hx.trans hc.symm)
    refine ⟨((K M).obj (HLayer.layer X.s p).space).homologyπ n d,?_⟩
    rw [ModuleCat.comp_apply, push_class f, hd, ← h]
    exact (congrArg (a n) he).trans ((a n).apply_symm_apply y)
  · rintro ⟨w,rfl⟩
    obtain ⟨d,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi (((K M).obj (HLayer.layer X.s p).space).homologyπ n)) w
    let c := cyclesMap f n d
    let z : (spectral M X).cycles n := ⟨(Cx M X).iCycles n c,
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((Cx M X).iCycles_d n (n-1))) c⟩
    refine ⟨z,?_,?_⟩
    · change z.val ∈ fil M X (p : ℤ) n
      rw [fil, ite_eq_right (by omega), Int.toNat_natCast]
      exact ⟨_,DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (cyclesMap_i f n).symm) d⟩
    · obtain ⟨c',hc',h⟩ := ha n z
      have eq : c' = c := (ModuleCat.mono_iff_injective _).mp
        (inferInstance : Mono ((Cx M X).iCycles n)) hc'
      subst c'
      apply (a n).injective
      rw [AddEquiv.apply_symm_apply]
      rw [ModuleCat.comp_apply, push_class]
      exact h

open scoped unitInterval
def shorten : space X ⟶ X.E :=
  TopCat.ofHom ⟨pathSource X.s, (HPathFib.shrink X.s).2.1⟩

def sectionMap : X.E ⟶ space X :=
  TopCat.ofHom ⟨constantPath X.s, (HPathFib.shrink X.s).1⟩

lemma shrinkHomotopy : Nonempty (TopCat.Homotopy (shorten X ≫ sectionMap X) (𝟙 _)) := by
  obtain ⟨H,h₀,h₁,_⟩ := (HPathFib.shrink X.s).2.2.2
  exact ⟨⟨⟨fun z => H (HCG.forgetK.symm (z.2,z.1)),
    H.continuous.comp ((HCGMaps.product (mappingPath X.s) I).comp continuous_swap)⟩,
    fun x => h₀ x, fun x => h₁ x⟩⟩

def shortenIso (n : ℤ) : (Cx M X).homology n ≅ Htot M X n where
  hom := homologyMap ((K M).map (shorten X)) n
  inv := homologyMap ((K M).map (sectionMap X)) n
  hom_inv_id := by
    let F := P202Specs.SingularChains.homologyFunctor ℤ M n
    change F.map (shorten X) ≫ F.map (sectionMap X) = _
    rw [← F.map_comp]
    exact (P202.PrismHomotopy.homology ℤ M (shrinkHomotopy X).some n).1.trans (F.map_id _)
  inv_hom_id := by
    let F := P202Specs.SingularChains.homologyFunctor ℤ M n
    change F.map (sectionMap X) ≫ F.map (shorten X) = _
    rw [← F.map_comp, show sectionMap X ≫ shorten X = 𝟙 X.E from rfl, F.map_id]
    rfl

def abutment : Abut M X (bounds M X) :=
  fun n => (totalEquiv M X n).trans (shortenIso M X n).toLinearEquiv.toAddEquiv

lemma reads_abutment : Reads M X (bounds M X) (shorten X) (abutment M X) := by
  intro n z
  obtain ⟨c,hc,h⟩ := totalEquiv_read M X n z
  exact ⟨c,hc,congrArg (fun x => (shortenIso M X n).hom x) h⟩

lemma stages_abutment : Stages M X (bounds M X) (shorten X) (abutment M X) :=
  stages M X _ _ (reads_abutment M X)

lemma abutment_natural (e : X.E ⟶ Y.E) (G : space X ⟶ space Y)
    (hG : ∀ n, Set.MapsTo G (pathProj X.s ⁻¹' skeletonLT X.B n)
      (pathProj Y.s ⁻¹' skeletonLT Y.B n))
    (comm : G ≫ shorten Y = shorten X ≫ e)
    (n : ℤ) (z : (spectral M X).cycles n) :
    ∃ y : (spectral M Y).cycles n, y.val = (induced M X Y G hG).f n z.val ∧
      abutment M Y n (QuotientAddGroup.mk y) =
        homologyMap ((K M).map e) n (abutment M X n (QuotientAddGroup.mk z)) := by
  obtain ⟨c,hc,h⟩ := totalEquiv_read M X n z
  let f := (K M).map G
  let d := cyclesMap f n c
  let y : (spectral M Y).cycles n := ⟨(Cx M Y).iCycles n d,
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((Cx M Y).iCycles_d n (n-1))) d⟩
  refine ⟨y,?_,?_⟩
  · change (cyclesMap f n ≫ (Cx M Y).iCycles n) c = f.f n z.val
    rw [cyclesMap_i, ModuleCat.comp_apply,hc]
  obtain ⟨d',hd',h'⟩ := totalEquiv_read M Y n y
  have eq : d' = d := (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono ((Cx M Y).iCycles n)) hd'
  subst d'
  change homologyMap ((K M).map (shorten Y)) n (totalEquiv M Y n _) =
    homologyMap ((K M).map e) n (homologyMap ((K M).map (shorten X)) n (totalEquiv M X n _))
  rw [h,h',← push_class f]
  change (homologyMap f n ≫ homologyMap ((K M).map (shorten Y)) n) ((Cx M X).homologyπ n c) =
    (homologyMap ((K M).map (shorten X)) n ≫ homologyMap ((K M).map e) n) ((Cx M X).homologyπ n c)
  rw [← homologyMap_comp,← homologyMap_comp]
  unfold f
  rw [← Functor.map_comp,← Functor.map_comp,comm]

lemma valid_of_first (h : ∀ p n : ℤ, 0 ≤ p → n < p →
    Subsingleton ((spectral M X).E 1 p n)) :
    Valid M X (bounds M X) (abutment M X) := by
  refine ⟨⟨shorten X,fun _ => rfl,reads_abutment M X,stages_abutment M X⟩,?_⟩
  intro r p n hr hn
  by_cases hp : p < 0
  · exact FilteredChain.page_outside (spectral M X) r p n (Or.inl hp)
  exact quadrant_of_first (spectral M X) p n (h p n (by omega) (by omega)) r hr

open HCG HFiberSystem.Spec
lemma shorten_comm (e : C(X.E,Y.E)) (b : C(X.B,Y.B))
    (w : ∀ x, Y.s (e x) = b (X.s x))
    (c : C(X.B,Y.B)) (J : b.Homotopy c) (G : space X ⟶ space Y)
    (h : ∀ x (y : hofib X.s x), G (forgetK y).val =
      (forgetK (C4_2.Spec.move Y.s (J.evalAt x) (image X.s Y.s e b w y))).val) :
    G ≫ shorten Y = shorten X ≫ TopCat.ofHom e := by
  ext z : 1
  let y : hofib X.s (pathProj X.s z) := forgetK.symm ⟨z,rfl⟩
  exact congrArg (pathSource Y.s) (h _ y)

open P202Specs.RelativeSingularChains

section
variable {U V W : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]

lemma commonQuotient (a : U →+ V) (b : U →+ W)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : ∀ x, a x = 0 ↔ b x = 0) :
    ∃ e : V ≃+ W, ∀ x, e (a x) = b x := by
  let i := QuotientAddGroup.quotientKerEquivOfSurjective a ha
  let j := QuotientAddGroup.quotientKerEquivOfSurjective b hb
  have eq : a.ker = b.ker := AddSubgroup.ext h
  let k := QuotientAddGroup.quotientAddEquivOfEq eq
  refine ⟨i.symm.trans (k.trans j),fun x => ?_⟩
  change j (k (i.symm (i (QuotientAddGroup.mk x)))) = _
  rw [i.symm_apply_apply]
  rfl
end

variable (p : ℕ) (n : ℤ)
abbrev stageChains := (K M).obj (HLayer.layer X.s p).space
abbrev relativeChains := ordinary ℤ M (HLayer.layer X.s p)
abbrev project := projection (K M) (HLayer.layer X.s p)
abbrev includeStage := (K M).map (inc X p)

lemma stage_range (z : (Cx M X).X n) :
    z ∈ (spectral M X).F p n ↔ ∃ x, (includeStage M X p).f n x = z := by
  change z ∈ fil M X (p : ℤ) n ↔ _
  rw [fil,ite_eq_right (by omega),Int.toNat_natCast]
  rfl

def toLayer : (stageChains M X p).X n →+ (spectral M X).layer p n :=
  (QuotientAddGroup.mk' _).comp (((includeStage M X p).f n).hom.toAddMonoidHom.codRestrict
    ((spectral M X).F p n) fun x => (stage_range M X p n _).2 ⟨x,rfl⟩)

lemma toLayer_surj : Function.Surjective (toLayer M X p n) := by
  intro y
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨x,hx⟩ := (stage_range M X p n _).1 z.property
  exact ⟨x,congrArg (QuotientAddGroup.mk' ((spectral M X).lower p n)) (Subtype.ext hx)⟩

lemma project_exact (x : (stageChains M X p).X n) :
    (project M X p).f n x = 0 ↔
      ∃ y, (inclusion (K M) (HLayer.layer X.s p)).f n y = x := by
  have h := P202.RelativeSingularChains.sequence_shortExact (K M) (HLayer.layer X.s p) n
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact x

lemma project_surj : Function.Surjective ((project M X p).f n) :=
  (P202.RelativeSingularChains.sequence_shortExact (K M) (HLayer.layer X.s p) n).moduleCat_surjective_g

lemma previous_range (x : (stageChains M X p).X n) :
    (includeStage M X p).f n x ∈ (spectral M X).F ((p : ℤ)-1) n ↔
      (project M X p).f n x = 0 := by
  rw [project_exact]
  have hi := (ModuleCat.mono_iff_injective ((includeStage M X p).f n)).mp
    (by have := stageMono M X p; unfold includeStage; infer_instance)
  cases p with
  | zero =>
    have he : IsEmpty (HLayer.layer X.s 0).sub := by
      refine ⟨fun z => ?_⟩
      have hz : pathProj X.s z.val.val ∈ skeletonLT X.B 0 := z.property
      simp [skeletonLT] at hz
    have hz := P202.SingularDegreeZero.emptyOrdinaryX ℤ M (HLayer.layer X.s 0).sub n
    rw [(spectral M X).below _ (by change (↑(0 : ℕ) : ℤ) - 1 < 0; decide) n,
      AddSubgroup.mem_bot]
    have zero : (inclusion (K M) (HLayer.layer X.s 0)).f n = 0 := hz.eq_of_src _ _
    rw [zero]
    constructor
    · intro hx
      exact ⟨0,hi ((map_zero _).trans hx.symm)⟩
    · rintro ⟨z,rfl⟩
      exact map_zero _
  | succ p =>
    rw [show ((p+1 : ℕ) : ℤ)-1 = (p : ℤ) by omega, stage_range]
    let P := HLayer.layer X.s (p+1)
    let j : P.sub ⟶ (HLayer.layer X.s p).space :=
      TopCat.ofHom ⟨fun z => ⟨z.val.val,z.property⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    let k : (HLayer.layer X.s p).space ⟶ P.sub :=
      TopCat.ofHom ⟨fun z => ⟨⟨z.val,stage_mono X p.le_succ z.property⟩,z.property⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨((K M).map k).f n y,hi ?_⟩
      change (((K M).map k ≫ (K M).map P.inclusion ≫ (K M).map (inc X (p+1))).f n) y = _
      rw [← Functor.map_comp,← Functor.map_comp]
      exact hy
    · rintro ⟨y,rfl⟩
      refine ⟨((K M).map j).f n y,?_⟩
      change (((K M).map j ≫ (K M).map (inc X p)).f n) y =
        (((K M).map P.inclusion ≫ (K M).map (inc X (p+1))).f n) y
      rw [← Functor.map_comp,← Functor.map_comp]
      rfl

lemma layer_comparison :
    ∃ e : (spectral M X).layer p n ≃+ (relativeChains M X p).X n,
      ∀ x, e (toLayer M X p n x) = (project M X p).f n x := by
  apply commonQuotient (toLayer M X p n) ((project M X p).f n).hom.toAddMonoidHom
    (toLayer_surj M X p n) (project_surj M X p n)
  intro x
  exact (QuotientAddGroup.eq_zero_iff (N := (spectral M X).lower p n)
    ⟨(includeStage M X p).f n x,(stage_range M X p n _).2 ⟨x,rfl⟩⟩).trans
      (previous_range M X p n x)

open private compareQuotients from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPageHomology

section
variable {U V W : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  (f : U →+ V) (g : V →+ W) (S : ShortComplex (ModuleCat.{u} ℤ))

attribute [-instance] AddCommGroup.toIntModule in
def scIncoming := S.moduleCatToCycles.range.toAddSubgroup

lemma homologyComparison (i : V ≃+ S.X₂)
    (hk : ∀ x, S.g (i x) = 0 ↔ g x = 0)
    (hr : ∀ x, (∃ y, S.f y = i x) ↔ x ∈ f.range) :
    ∃ e : (g.ker ⧸ f.range.comap g.ker.subtype) ≃+ S.homology,
      ∀ z : g.ker, ∃ c : S.cycles, S.iCycles c = i z.val ∧
        e (QuotientAddGroup.mk z) = S.homologyπ c := by
  let k : g.ker →+ S.moduleCatLeftHomologyData.K :=
    { toFun := fun x => ⟨i x.val,(hk _).mpr x.property⟩
      map_zero' := Subtype.ext (map_zero i)
      map_add' := fun x y => Subtype.ext (map_add i x.val y.val) }
  have sur : Function.Surjective k := by
    intro y
    obtain ⟨x,hx⟩ := i.surjective y.val
    exact ⟨⟨x,(hk x).mp (hx.symm ▸ (show S.g y.val = 0 from y.property))⟩,Subtype.ext hx⟩
  have test : ∀ x, k x ∈ scIncoming S ↔ x ∈ f.range.comap g.ker.subtype := by
    intro x
    change _ ↔ x.val ∈ f.range
    rw [← hr]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,congrArg Subtype.val ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,Subtype.ext ha⟩
  obtain ⟨e,he⟩ := compareQuotients _ _ k sur test
  refine ⟨e.trans S.moduleCatHomologyIso.symm.toLinearEquiv.toAddEquiv,fun z =>
    ⟨S.moduleCatCyclesIso.inv (k z),?_,?_⟩⟩
  · exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_iCycles) (k z)
  · change S.moduleCatHomologyIso.inv (e _) = _
    rw [← he]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_π.symm) (k z)
end

def layerEquiv := (layer_comparison M X p n).choose
lemma layerEquiv_apply (x : (stageChains M X p).X n) :
    layerEquiv M X p n (toLayer M X p n x) = (project M X p).f n x :=
  (layer_comparison M X p n).choose_spec x

lemma layerEquiv_d (m : ℤ) (h : m = n-1) (x : (spectral M X).layer p n) :
    layerEquiv M X p m ((spectral M X).layerD p n m h x) =
      (relativeChains M X p).d n m (layerEquiv M X p n x) := by
  obtain ⟨z,rfl⟩ := toLayer_surj M X p n x
  have eq : (spectral M X).layerD p n m h (toLayer M X p n z) =
      toLayer M X p m ((stageChains M X p).d n m z) := by
    apply congrArg (QuotientAddGroup.mk' ((spectral M X).lower p m))
    exact Subtype.ext (DFunLike.congr_fun
      (congrArg ModuleCat.Hom.hom ((includeStage M X p).comm n m)) z)
  rw [eq,layerEquiv_apply,layerEquiv_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((project M X p).comm n m).symm) z

lemma layerH_comparison :
    ∃ e : (spectral M X).layerH p n ≃+ (relativeChains M X p).homology n,
      ∀ z : ((spectral M X).layerD p n (n-1) rfl).ker,
        ∃ c : (relativeChains M X p).cycles n,
          (relativeChains M X p).iCycles n c = layerEquiv M X p n z.val ∧
          e (QuotientAddGroup.mk z) = (relativeChains M X p).homologyπ n c := by
  let A := spectral M X
  let R := relativeChains M X p
  let S := triple R n
  let f := A.layerD p (n+1) n (by omega)
  let g := A.layerD p n (n-1) rfl
  let i := layerEquiv M X p n
  have hk : ∀ x, S.g (i x) = 0 ↔ g x = 0 := by
    intro x
    change (relativeChains M X p).d n (n-1) (layerEquiv M X p n x) = 0 ↔ _
    rw [← layerEquiv_d M X p n (n-1) rfl]
    exact (map_eq_zero_iff _ (layerEquiv M X p (n-1)).injective)
  have hr : ∀ x, (∃ y, S.f y = i x) ↔ x ∈ f.range := by
    intro x
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := (layerEquiv M X p (n+1)).surjective y
      refine ⟨z,i.injective ?_⟩
      exact (layerEquiv_d M X p (n+1) n (by omega) z).trans hy
    · rintro ⟨z,rfl⟩
      exact ⟨_,(layerEquiv_d M X p (n+1) n (by omega) z).symm⟩
  obtain ⟨e,he⟩ := homologyComparison f g S i hk hr
  let c := R.cyclesIsoSc' _ _ _ (ChainComplex.prev _ n) (ChainComplex.next _ n)
  let d := R.homologyIsoSc' _ _ _ (ChainComplex.prev _ n) (ChainComplex.next _ n)
  refine ⟨e.trans d.symm.toLinearEquiv.toAddEquiv, fun z => ?_⟩
  obtain ⟨a,ha,hb⟩ := he z
  refine ⟨c.inv a,?_,?_⟩
  · exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (R.cyclesIsoSc'_inv_iCycles _ _ _ (ChainComplex.prev _ n) (ChainComplex.next _ n))) a).trans ha
  · change d.inv (e _) = _
    rw [hb]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (R.π_homologyIsoSc'_inv _ _ _ (ChainComplex.prev _ n) (ChainComplex.next _ n))) a

lemma first_comparison :
    ∃ e : (spectral M X).E 1 p n ≃+ (relativeChains M X p).homology n,
      ∀ (z : (spectral M X).Z 1 p n) (x : (stageChains M X p).X n),
        (includeStage M X p).f n x = z.val →
        ∃ c : (relativeChains M X p).cycles n,
          (relativeChains M X p).iCycles n c = (project M X p).f n x ∧
          e (QuotientAddGroup.mk z) = (relativeChains M X p).homologyπ n c := by
  obtain ⟨e,_,h,_,_⟩ := FilteredChain.first_page (spectral M X)
  obtain ⟨i,hi⟩ := layerH_comparison M X p n
  refine ⟨(e p n).trans i,fun z x hx => ?_⟩
  obtain ⟨y,hy,hy'⟩ := h p n z
  obtain ⟨c,hc,hc'⟩ := hi y
  have he : y.val = toLayer M X p n x := hy.trans
    (congrArg (QuotientAddGroup.mk' ((spectral M X).lower p n)) (Subtype.ext hx.symm))
  rw [he,layerEquiv_apply] at hc
  rw [hy'] at hc'
  exact ⟨c,hc,hc'⟩

def firstEquiv := (first_comparison M X p n).choose

lemma first_read (z : (spectral M X).Z 1 p n) (x : (stageChains M X p).X n)
    (hx : (includeStage M X p).f n x = z.val) :
    ∃ c : (relativeChains M X p).cycles n,
      (relativeChains M X p).iCycles n c = (project M X p).f n x ∧
      firstEquiv M X p n (QuotientAddGroup.mk z) = (relativeChains M X p).homologyπ n c :=
  (first_comparison M X p n).choose_spec z x hx

/-- Lift a first-page class, take the actual chain boundary and reduce one stage lower. -/
lemma first_differential (a : (spectral M X).E 1 (↑(p+1 : ℕ)) n) :
    let d := (spectral M X).differential 1 (↑(p+1 : ℕ)) n p (n-1) (by omega) rfl
    ∃ (x : (stageChains M X (p+1)).X n) (y : (stageChains M X p).X (n-1))
      (c : (relativeChains M X (p+1)).cycles n) (b : (relativeChains M X p).cycles (n-1)),
      (Cx M X).d n (n-1) ((includeStage M X (p+1)).f n x) =
        (includeStage M X p).f (n-1) y ∧
      (relativeChains M X (p+1)).iCycles n c = (project M X (p+1)).f n x ∧
      (relativeChains M X p).iCycles (n-1) b = (project M X p).f (n-1) y ∧
      firstEquiv M X (p+1) n a = (relativeChains M X (p+1)).homologyπ n c ∧
      firstEquiv M X p (n-1) (d a) = (relativeChains M X p).homologyπ (n-1) b := by
  intro d
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective a
  let w := (spectral M X).cycleD 1 (↑(p+1 : ℕ)) n p (n-1) (by omega) rfl z
  obtain ⟨x,hx⟩ := (stage_range M X (p+1) n _).mp z.property.1
  obtain ⟨y,hy⟩ := (stage_range M X p (n-1) _).mp w.property.1
  obtain ⟨c,hc,hc'⟩ := first_read M X (p+1) n z x hx
  obtain ⟨b,hb,hb'⟩ := first_read M X p (n-1) w y hy
  refine ⟨x,y,c,b,?_,hc,hb,hc',hb'⟩
  rw [hx,hy]
  rfl

lemma first_natural (G : space X ⟶ space Y)
    (hG : ∀ k, Set.MapsTo G (pathProj X.s ⁻¹' skeletonLT X.B k)
      (pathProj Y.s ⁻¹' skeletonLT Y.B k))
    (L : HLayer.layer X.s p ⟶ HLayer.layer Y.s p)
    (sq : L.map ≫ inc Y p = inc X p ≫ G)
    (z : (spectral M X).Z 1 p n) :
    firstEquiv M Y p n (QuotientAddGroup.mk ((induced M X Y G hG).onZ 1 p n z)) =
      homologyMap (relativeMap (K M) L) n (firstEquiv M X p n (QuotientAddGroup.mk z)) := by
  obtain ⟨x,hx⟩ := (stage_range M X p n _).mp z.property.1
  let y := ((K M).map L.map).f n x
  let w := (induced M X Y G hG).onZ 1 p n z
  have hy : (includeStage M Y p).f n y = w.val := by
    change (((K M).map L.map ≫ (K M).map (inc Y p)).f n) x = ((K M).map G).f n z.val
    rw [← Functor.map_comp,sq,Functor.map_comp,comp_f,ModuleCat.comp_apply,← hx]
  obtain ⟨a,ha,ea⟩ := first_read M X p n z x hx
  obtain ⟨b,hb,eb⟩ := first_read M Y p n w y hy
  have eq : cyclesMap (relativeMap (K M) L) n a = b := by
    apply (ModuleCat.mono_iff_injective ((relativeChains M Y p).iCycles n)).mp inferInstance
    rw [hb]
    change (cyclesMap (relativeMap (K M) L) n ≫ (relativeChains M Y p).iCycles n) a = _
    rw [cyclesMap_i,ModuleCat.comp_apply,ha]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun t => HomologicalComplex.Hom.f t n) (projection_map (K M) L))) x
  rw [ea,push_class,eq]
  exact eb
open P202Specs.SingularChains P202Specs.UniversalCoefficientsHomology
open P202.Homology.Coefficients P202.Homology.CoefficientExtension
open P202.SpheresDisks.IntegralCoefficients
open CategoryTheory.Limits

section
variable (F : ModuleCat.{u} ℤ ⥤ ModuleCat.{v} ℤ) [F.Additive]
  (C : ChainComplex (ModuleCat.{u} ℤ) ℕ)
local notation "ε" => (degreeEmbedding 0)

def extensionAt (k : ℤ) :
    F.obj ((C.extend ε).X k) ≅ (((F.mapHomologicalComplex _).obj C).extend ε).X k := by
  classical
  exact if h : ∃ i, (ε).f i = k then
    F.mapIso (C.extendXIso ε h.choose_spec) ≪≫
      (((F.mapHomologicalComplex _).obj C).extendXIso ε h.choose_spec).symm
  else (F.map_isZero (C.isZero_extend_X ε k (not_exists.mp h))).iso
    (((F.mapHomologicalComplex _).obj C).isZero_extend_X ε k (not_exists.mp h))

lemma extensionAt_eq (k : ℤ) (i : ℕ) (h : (ε).f i = k) :
    extensionAt F C k = F.mapIso (C.extendXIso ε h) ≪≫
      (((F.mapHomologicalComplex _).obj C).extendXIso ε h).symm := by
  have hx : ∃ i, (ε).f i = k := ⟨i,h⟩
  rw [extensionAt,dite_eq_left hx]
  have hi : hx.choose = i := (ε).injective_f (hx.choose_spec.trans h.symm)
  subst i
  rfl

def extensionIso :
    (F.mapHomologicalComplex _).obj (C.extend ε) ≅
      ((F.mapHomologicalComplex _).obj C).extend ε :=
  HomologicalComplex.Hom.isoOfComponents (extensionAt F C) (by
    intro k l _
    by_cases hk : ∃ i, (ε).f i = k
    · by_cases hl : ∃ j, (ε).f j = l
      · obtain ⟨i,hi⟩ := hk
        obtain ⟨j,hj⟩ := hl
        change _ = F.map ((C.extend ε).d k l) ≫ _
        rw [extensionAt_eq F C k i hi,extensionAt_eq F C l j hj,
          extend_d_eq _ _ hi hj,extend_d_eq C _ hi hj]
        simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,
          Iso.inv_hom_id_assoc,Functor.map_comp, Iso.inv_hom_id_map_assoc]
        rfl
      · exact (((F.mapHomologicalComplex _).obj C).isZero_extend_X ε l (not_exists.mp hl)).eq_of_tgt _ _
    · exact (F.map_isZero (C.isZero_extend_X ε k (not_exists.mp hk))).eq_of_src _ _)
end

def swapTensor : tensorFunctor.{0,v,u} ℤ M ≅ integralTensorFunctor ℤ M :=
  NatIso.ofComponents (fun V => (TensorProduct.comm ℤ V M).toModuleIso) (by
    intro U V f
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext x y
    rfl)

/-- Put coefficients on the integral relative complex, commuting tensor
with extension by zero. This does not require flat coefficients. -/
def tensorRelative (P : Pair.{u}) :
    ((tensorFunctor ℤ M).mapHomologicalComplex (.down ℤ)).obj (ordinary ℤ ℤ P) ≅
      ordinary ℤ M P :=
  (NatIso.mapHomologicalComplex (swapTensor M) (.down ℤ)).app _ ≪≫
    ((integralTensorFunctor ℤ M).mapHomologicalComplex _).mapIso
      (ordinaryRelativeExtensionIso ℤ ℤ P) ≪≫
    extensionIso (integralTensorFunctor ℤ M) (nonnegative ℤ ℤ P) ≪≫
    ((degreeEmbedding 0).extendFunctor _).mapIso (tensorRelativeIso ℤ M P) ≪≫
    (ordinaryRelativeExtensionIso ℤ M P).symm

def relativeWindow (P : Pair.{u}) (n : ℤ) :
    (C4_3.homCoeff M).obj ((C4_3.win n).obj (ordinary ℤ ℤ P)) ≅ relativeHomology ℤ M P n :=
  let R := ((tensorFunctor ℤ M).mapHomologicalComplex (.down ℤ)).obj (ordinary ℤ ℤ P)
  (R.homologyIsoSc' _ _ _ (ChainComplex.prev _ n) (ChainComplex.next _ n)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (tensorRelative M P)

open C4_3

lemma degree_formula (q : ℤ) (p : ℕ) : deg q p = q + p := by
  induction p with
  | zero => simp [deg]
  | succ p ih => rw [deg,ih]; omega

lemma entry_negative (p : ℕ) (q : ℤ) (h : q < 0) (a : Cell X.B p) :
    IsZero ((homCoeff M).obj (entry X.s q p a)) := by
  let S := ((tensorFunctor ℤ M).mapShortComplex).obj (entry X.s q p a)
  apply S.isZero_homology_of_isZero_X₂
  exact (tensorFunctor ℤ M).map_isZero
    (P202.SingularChains.ordinary_negative_chains ℤ ℤ (HLayer.fiber X.s p a) q h)

lemma row_negative (p : ℕ) (q : ℤ) (hq : q < 0) (F : Charts X.s q)
    (hf : Decomposition M X.s q F p) :
    IsZero ((homCoeff M).obj (row X.s q p)) := by
  let f := Sigma.desc (fun a => (homCoeff M).map (F p a))
  have : IsIso f := hf.1
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi f).mp
  apply Sigma.hom_ext
  intro a
  exact (entry_negative M X p q hq a).eq_of_src _ _

lemma first_negative (cells : C4_3.result.{u,v}) (gen : HLayer.Spec.generators)
    (p : ℕ) (n : ℤ) (hn : n < p) :
    Subsingleton ((spectral M X).E 1 p n) := by
  let q := n - p
  obtain ⟨_,_,h⟩ := cells X.s (fun k _ => (gen k).choose) (fun k _ => (gen k).choose_spec)
  obtain ⟨F,_,_,decomp,_⟩ := h q
  have hq : q < 0 := by unfold q; omega
  have hz := row_negative M X p q hq F (decomp M p)
  have hr := (relativeWindow M (HLayer.layer X.s p) (deg q p)).isZero_iff.mp hz
  rw [show deg q p = n by rw [degree_formula]; unfold q; omega] at hr
  have : Subsingleton ((relativeChains M X p).homology n) := ModuleCat.subsingleton_of_isZero hr
  exact (firstEquiv M X p n).injective.subsingleton

lemma valid_of_cells (cells : C4_3.result.{u,v}) (gen : HLayer.Spec.generators) :
    Valid M X (bounds M X) (abutment M X) := by
  apply valid_of_first
  intro p n hp hn
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hp
  exact first_negative M X cells gen p n hn
section
local notation "ε" => (degreeEmbedding 0)

@[reassoc] lemma extension_natural (F : ModuleCat.{u} ℤ ⥤ ModuleCat.{v} ℤ) [F.Additive]
    {C D : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : C ⟶ D) :
    (F.mapHomologicalComplex _).map (extendMap f ε) ≫ (extensionIso F D).hom =
      (extensionIso F C).hom ≫ extendMap ((F.mapHomologicalComplex _).map f) ε := by
  apply HomologicalComplex.Hom.ext
  funext k
  change F.map ((extendMap f ε).f k) ≫ (extensionAt F D k).hom =
    (extensionAt F C k).hom ≫ (extendMap ((F.mapHomologicalComplex _).map f) ε).f k
  by_cases h : ∃ i, (ε).f i = k
  · obtain ⟨i,hi⟩ := h
    rw [extensionAt_eq F C k i hi,extensionAt_eq F D k i hi,
      extendMap_f f _ hi,extendMap_f _ _ hi]
    simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,
      Iso.inv_hom_id_assoc,Functor.map_comp,Iso.inv_hom_id_map_assoc]
    rfl
  · exact (F.map_isZero (C.isZero_extend_X ε k (not_exists.mp h))).eq_of_src _ _

local notation "L" => (integralTensorFunctor ℤ M)
local notation "T" => (tensorFunctor ℤ M)

def tensorAbsolute (A : TopCat.{u}) :
    ((T).mapHomologicalComplex (.down ℤ)).obj (ordinaryComplex ℤ ℤ A) ≅
      ordinaryComplex ℤ M A :=
  (NatIso.mapHomologicalComplex (swapTensor M) (.down ℤ)).app _ ≪≫
    extensionIso L (complex ℤ ℤ A) ≪≫
    ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).mapIso (tensorComplexIso ℤ M A)

lemma tensorAbsolute_natural {A B : TopCat.{u}} (f : A ⟶ B) :
    ((T).mapHomologicalComplex _).map ((K ℤ).map f) ≫ (tensorAbsolute M B).hom =
      (tensorAbsolute M A).hom ≫ (K M).map f := by
  let s := (NatIso.mapHomologicalComplex (swapTensor M) (.down ℤ)).hom
  change _ ≫ s.app _ ≫ _ ≫ _ = (s.app _ ≫ _ ≫ _) ≫ _
  rw [s.naturality_assoc]
  change s.app _ ≫ ((L).mapHomologicalComplex _).map (extendMap (chainMap ℤ ℤ f) ε) ≫
    (extensionIso L _).hom ≫ ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map (tensorComplexIso ℤ M B).hom =
    (s.app _ ≫ _ ≫ ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map (tensorComplexIso ℤ M A).hom) ≫ ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map (chainMap ℤ M f)
  rw [extension_natural_assoc,Category.assoc,Category.assoc]
  change _ ≫ _ ≫ ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map (((L).mapHomologicalComplex _).map (chainMap ℤ ℤ f)) ≫ _ = _
  rw [← ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map_comp,tensorComplexIso_natural,((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map_comp]

@[reassoc] lemma tensor_projection (P : Pair.{u}) :
    ((T).mapHomologicalComplex _).map (projection (K ℤ) P) ≫ (tensorRelative M P).hom =
      (tensorAbsolute M P.space).hom ≫ projection (K M) P := by
  let s := (NatIso.mapHomologicalComplex (swapTensor M) (.down ℤ)).hom
  apply (cancel_mono (ordinaryRelativeExtensionIso ℤ M P).hom).mp
  simp only [tensorRelative,tensorAbsolute,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,
    Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [P202.Homology.CoefficientExtension.ordinaryRelativeExtensionIso_projection]
  change _ ≫ s.app _ ≫ _ ≫ _ ≫ _ = s.app _ ≫ _ ≫ _ ≫ _
  rw [s.naturality_assoc,← ((L).mapHomologicalComplex (.down ℤ)).map_comp_assoc,
    P202.Homology.CoefficientExtension.ordinaryRelativeExtensionIso_projection,extension_natural_assoc]
  change _ ≫ _ ≫ ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map ((L).mapHomologicalComplex _ |>.map (projection (chainFunctor ℤ ℤ) P)) ≫
    ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map (tensorRelativeIso ℤ M P).hom =
    _ ≫ _ ≫ ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map (tensorComplexIso ℤ M P.space).hom ≫ ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map (projection (chainFunctor ℤ M) P)
  rw [← ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map_comp,tensorRelativeIso_projection,((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} ℤ)).map_comp]

lemma tensor_relative_natural {P Q : Pair.{u}} (f : P ⟶ Q) :
    ((T).mapHomologicalComplex _).map (relativeMap (K ℤ) f) ≫ (tensorRelative M Q).hom =
      (tensorRelative M P).hom ≫ relativeMap (K M) f := by
  let A := (T).mapHomologicalComplex (.down ℤ)
  have : Epi (A.map (projection (K ℤ) P)) := by
    have h : Epi (A.map (projection (K ℤ) P) ≫ (tensorRelative M P).hom) := by
      rw [tensor_projection]
      infer_instance
    have hh : Epi ((A.map (projection (K ℤ) P) ≫ (tensorRelative M P).hom) ≫ (tensorRelative M P).inv) := inferInstance
    simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using hh
  apply (cancel_epi (A.map (projection (K ℤ) P))).mp
  rw [← Category.assoc, ← A.map_comp,projection_map,A.map_comp,Category.assoc,
    tensor_projection,← Category.assoc,tensorAbsolute_natural,Category.assoc,
    tensor_projection_assoc,projection_map]
end
open C4_3
abbrev layerWindow (P : Pair.{u}) (n : ℤ) :=
  ((tensorFunctor ℤ M).mapShortComplex).obj ((win n).obj (ordinary ℤ ℤ P))

lemma relativeWindow_read (P : Pair.{u}) (n : ℤ) (z : (layerWindow M P n).cycles) :
    ∃ c : (ordinary ℤ M P).cycles n,
      (ordinary ℤ M P).iCycles n c = (tensorRelative M P).hom.f n ((layerWindow M P n).iCycles z) ∧
      (relativeWindow M P n).hom ((layerWindow M P n).homologyπ z) =
        (ordinary ℤ M P).homologyπ n c := by
  let A := ((tensorFunctor ℤ M).mapHomologicalComplex (.down ℤ)).obj (ordinary ℤ ℤ P)
  let t := (tensorRelative M P).hom
  let i := A.cyclesIsoSc' _ _ _ (ChainComplex.prev _ n) (ChainComplex.next _ n)
  let j := A.homologyIsoSc' _ _ _ (ChainComplex.prev _ n) (ChainComplex.next _ n)
  refine ⟨cyclesMap t n (i.inv z),?_,?_⟩
  · change (i.inv ≫ cyclesMap t n ≫ (ordinary ℤ M P).iCycles n) z = _
    rw [cyclesMap_i,← Category.assoc]
    have hi : i.inv ≫ A.iCycles n = (triple A n).iCycles :=
      A.cyclesIsoSc'_inv_iCycles _ _ _ (ChainComplex.prev _ n) (ChainComplex.next _ n)
    rw [hi]
    rfl
  · change ((triple A n).homologyπ ≫ j.inv ≫ homologyMap t n) z = _
    have hj : (triple A n).homologyπ ≫ j.inv = i.inv ≫ A.homologyπ n :=
      A.π_homologyIsoSc'_inv _ _ _ (ChainComplex.prev _ n) (ChainComplex.next _ n)
    rw [← Category.assoc,hj,Category.assoc,homologyπ_naturality]
    rfl

def firstTensor (p : ℕ) (n : ℤ) :
    (spectral M X).E 1 p n ≃+ (layerWindow M (HLayer.layer X.s p) n).homology :=
  (firstEquiv M X p n).trans (relativeWindow M (HLayer.layer X.s p) n).symm.toLinearEquiv.toAddEquiv

lemma firstTensor_read (p : ℕ) (n : ℤ) (z : (spectral M X).Z 1 p n)
    (x : (stageChains M X p).X n) (hx : (includeStage M X p).f n x = z.val)
    (c : (layerWindow M (HLayer.layer X.s p) n).cycles)
    (hc : (tensorRelative M (HLayer.layer X.s p)).hom.f n
      ((layerWindow M (HLayer.layer X.s p) n).iCycles c) = (project M X p).f n x) :
    firstTensor M X p n (QuotientAddGroup.mk z) =
      (layerWindow M (HLayer.layer X.s p) n).homologyπ c := by
  obtain ⟨a,ha,ea⟩ := first_read M X p n z x hx
  obtain ⟨b,hb,eb⟩ := relativeWindow_read M _ n c
  have h : a = b := (ModuleCat.mono_iff_injective _).mp
    (inferInstance : Mono ((relativeChains M X p).iCycles n)) (ha.trans (hb.trans hc).symm)
  subst b
  exact (relativeWindow M (HLayer.layer X.s p) n).toLinearEquiv.toAddEquiv.symm_apply_eq.mpr
    (ea.trans eb.symm)

lemma relativeWindow_natural {P Q : Pair.{u}} (f : P ⟶ Q) (n : ℤ) :
    (homCoeff M).map ((win n).map (relativeMap (K ℤ) f)) ≫ (relativeWindow M Q n).hom =
      (relativeWindow M P n).hom ≫ homologyMap (relativeMap (K M) f) n := by
  let S := layerWindow M P n
  let D := layerWindow M Q n
  let u : S ⟶ D := ((tensorFunctor ℤ M).mapShortComplex).map ((win n).map (relativeMap (K ℤ) f))
  let v := relativeMap (K M) f
  apply (cancel_epi S.homologyπ).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨a,ha,ea⟩ := relativeWindow_read M P n z
  obtain ⟨b,hb,eb⟩ := relativeWindow_read M Q n (ShortComplex.cyclesMap u z)
  have eq : cyclesMap v n a = b := by
    apply (ModuleCat.mono_iff_injective ((ordinary ℤ M Q).iCycles n)).mp inferInstance
    change (cyclesMap v n ≫ (ordinary ℤ M Q).iCycles n) a = _
    rw [cyclesMap_i,ModuleCat.comp_apply,ha,hb]
    have hu : D.iCycles (ShortComplex.cyclesMap u z) = u.τ₂ (S.iCycles z) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.cyclesMap_i u)) z
    rw [hu]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun t => HomologicalComplex.Hom.f t n) (tensor_relative_natural M f).symm)) (S.iCycles z)
  change (S.homologyπ ≫ ShortComplex.homologyMap u ≫ (relativeWindow M Q n).hom) z =
    homologyMap v n ((relativeWindow M P n).hom (S.homologyπ z))
  rw [← Category.assoc,ShortComplex.homologyπ_naturality,Category.assoc,
    ModuleCat.comp_apply,ModuleCat.comp_apply]
  subst b
  exact eb.trans ((push_class v n a).symm.trans (congrArg (fun x => homologyMap v n x) ea.symm))

lemma firstTensor_natural (p : ℕ) (n : ℤ) (G : space X ⟶ space Y)
    (hG : ∀ k, Set.MapsTo G (pathProj X.s ⁻¹' skeletonLT X.B k)
      (pathProj Y.s ⁻¹' skeletonLT Y.B k))
    (L : HLayer.layer X.s p ⟶ HLayer.layer Y.s p)
    (sq : L.map ≫ inc Y p = inc X p ≫ G)
    (z : (spectral M X).Z 1 p n) :
    firstTensor M Y p n (QuotientAddGroup.mk ((induced M X Y G hG).onZ 1 p n z)) =
      (homCoeff M).map ((win n).map (relativeMap (K ℤ) L)) (firstTensor M X p n (QuotientAddGroup.mk z)) := by
  let e := (relativeWindow M (HLayer.layer X.s p) n).toLinearEquiv.toAddEquiv
  let d := (relativeWindow M (HLayer.layer Y.s p) n).toLinearEquiv.toAddEquiv
  apply d.symm_apply_eq.mpr
  let u := firstEquiv M X p n (QuotientAddGroup.mk z)
  refine (first_natural M X Y p n G hG L sq z).trans ?_
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (relativeWindow_natural M L n)) (e.symm u)
  refine Eq.trans ?_ h.symm
  exact congrArg (fun x => homologyMap (relativeMap (K M) L) n x) (e.apply_symm_apply u).symm
open C4_3 HAttachBoundary
variable (p : ℕ) (q : ℤ)

lemma tensor_project_apply (P : Pair.{u}) (n : ℤ)
    (x : (tensorFunctor ℤ M).obj (((K ℤ).obj P.space).X n)) :
    (projection (K M) P).f n ((tensorAbsolute M P.space).hom.f n x) =
      (tensorRelative M P).hom.f n ((tensorFunctor ℤ M).map ((projection (K ℤ) P).f n) x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (congrArg (fun t => HomologicalComplex.Hom.f t n) (tensor_projection M P).symm)) x

lemma tensor_cycle (P : Pair.{u}) (n m : ℤ) (h : m = n-1) (c : (layerWindow M P n).cycles) :
    (tensorFunctor ℤ M).map ((ordinary ℤ ℤ P).d n m) ((layerWindow M P n).iCycles c) = 0 := by
  subst m
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (layerWindow M P n).iCycles_g) c

lemma tensor_lift
    (d : row X.s q (p+1) ⟶ row X.s q p) (hd : Triple X.s q p d)
    (z : (layerWindow M (HLayer.layer X.s (p+1)) (deg q p+1)).cycles) :
    let j := deg q p
    let P := HLayer.layer X.s p
    let Q := HLayer.layer X.s (p+1)
    let a := (layerWindow M Q (j+1)).iCycles z
    ∃ (x : (stageChains M X (p+1)).X (j+1)) (y : (stageChains M X p).X j),
      (project M X (p+1)).f (j+1) x = (tensorRelative M Q).hom.f (j+1) a ∧
      (project M X p).f j y = (tensorRelative M P).hom.f j ((tensorFunctor ℤ M).map d.τ₂ a) ∧
      (stageChains M X (p+1)).d (j+1) j x = ((K M).map (inclusionStage X.s p)).f j y := by
  intro j P Q a
  obtain ⟨l,k,b,hl,_,hb,hτ⟩ := hd
  let T := tensorFunctor ℤ M
  let i := inclusionStage X.s p
  let x := T.map l a
  let y := T.map b a
  refine ⟨(tensorAbsolute M Q.space).hom.f (j+1) x,(tensorAbsolute M P.space).hom.f j y,?_,?_,?_⟩
  · rw [show project M X (p+1) = projection (K M) Q from rfl,tensor_project_apply]
    have h : T.map l ≫ T.map ((projection (K ℤ) Q).f (j+1)) = 𝟙 _ := by
      rw [← T.map_comp,hl,T.map_id]
    exact congrArg (fun v => (tensorRelative M Q).hom.f (j+1) v)
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) a)
  · rw [show project M X p = projection (K M) P from rfl,tensor_project_apply,hτ,Functor.map_comp]
    rfl
  · have hz : T.map ((ordinary ℤ ℤ Q).d (j+1) j) a = 0 :=
      tensor_cycle M Q (j+1) j (by omega) z
    have h : T.map (((K ℤ).obj Q.space).d (j+1) j) x =
        T.map (((K ℤ).map i).f j) y := by
      have he := congrArg T.map hb
      rw [Functor.map_sub,Functor.map_comp,Functor.map_comp,Functor.map_comp] at he
      have hv := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) a
      change T.map (((K ℤ).obj Q.space).d (j+1) j) x -
        T.map k (T.map ((ordinary ℤ ℤ Q).d (j+1) j) a) = T.map (((K ℤ).map i).f j) y at hv
      rwa [hz,map_zero,sub_zero] at hv
    have h₁ := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((tensorAbsolute M Q.space).hom.comm (j+1) j)) x
    have h₂ := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun t => HomologicalComplex.Hom.f t j) (tensorAbsolute_natural M i))) y
    exact h₁.trans ((congrArg (fun v => (tensorAbsolute M Q.space).hom.f j v) h).trans h₂)

lemma first_cycle_of_lift (j : ℤ)
    (x : (stageChains M X (p+1)).X (j+1)) (y : (stageChains M X p).X j)
    (h : (stageChains M X (p+1)).d (j+1) j x = ((K M).map (inclusionStage X.s p)).f j y) :
    ∃ z : (spectral M X).Z 1 (↑(p+1 : ℕ)) (j+1),
      (includeStage M X (p+1)).f (j+1) x = z.val ∧
      (includeStage M X p).f j y =
        ((spectral M X).cycleD 1 (↑(p+1 : ℕ)) (j+1) p j (by omega) (by omega) z).val := by
  let v := (includeStage M X (p+1)).f (j+1) x
  have e : (Cx M X).d (j+1) j v = (includeStage M X p).f j y := by
    change ((includeStage M X (p+1)).f _ ≫ (Cx M X).d _ _) x = _
    rw [Hom.comm,ModuleCat.comp_apply,h]
    change (((K M).map (inclusionStage X.s p) ≫ (K M).map (inc X (p+1))).f j) y = _
    rw [← Functor.map_comp]
    rfl
  have hz : v ∈ (spectral M X).Z 1 (↑(p+1 : ℕ)) (j+1) := by
    refine ⟨(stage_range M X (p+1) _ _).mpr ⟨x,rfl⟩,?_⟩
    change (Cx M X).d (j+1) (j+1-1) v ∈ (spectral M X).F (↑(p+1 : ℕ)-1) (j+1-1)
    rw [show j+1-1 = j by omega,show (↑(p+1 : ℕ) : ℤ)-1 = p by omega,e]
    exact (stage_range M X p _ _).mpr ⟨y,rfl⟩
  exact ⟨⟨v,hz⟩,rfl,e.symm⟩

/-- The first differential is the positive triple boundary in integral
windows after tensoring with the chosen coefficient group. -/
lemma firstTensor_d (d : row X.s q (p+1) ⟶ row X.s q p) (hd : Triple X.s q p d)
    (a : (spectral M X).E 1 (↑(p+1 : ℕ)) (deg q (p+1))) :
    firstTensor M X p (deg q p)
      ((spectral M X).differential 1 (↑(p+1 : ℕ)) (deg q (p+1)) p (deg q p)
        (by omega) (by rw [deg]; omega) a) =
      (homCoeff M).map d (firstTensor M X (p+1) (deg q (p+1)) a) := by
  let j := deg q p
  let P := HLayer.layer X.s p
  let Q := HLayer.layer X.s (p+1)
  let S := layerWindow M Q (j+1)
  let D := layerWindow M P j
  let t : S ⟶ D := ((tensorFunctor ℤ M).mapShortComplex).map d
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance
    (firstTensor M X (p+1) (deg q (p+1)) a)
  obtain ⟨x,y,hx,hy,hxy⟩ := tensor_lift M X p q d hd c
  obtain ⟨z,hz,hz'⟩ := first_cycle_of_lift M X p j x y hxy
  have he : QuotientAddGroup.mk z = a :=
    (firstTensor M X (p+1) (deg q (p+1))).injective
      ((firstTensor_read M X (p+1) (j+1) z x hz c hx.symm).trans hc)
  subst a
  let w := (spectral M X).cycleD 1 (↑(p+1 : ℕ)) (j+1) p j (by omega) (by omega) z
  have ht : D.iCycles (ShortComplex.cyclesMap t c) = t.τ₂ (S.iCycles c) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.cyclesMap_i t)) c
  have hw := firstTensor_read M X p j w y hz' (ShortComplex.cyclesMap t c)
    ((congrArg (fun v => (tensorRelative M P).hom.f j v) ht).trans hy.symm)
  rw [← hc]
  exact hw.trans (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ShortComplex.homologyπ_naturality t).symm) c)

namespace Rows
variable (A : FilteredChain.{u}) (q : ℤ) (W : ChainComplex (ModuleCat.{u} ℤ) ℕ)

abbrev Coord := ∀ p : ℕ, A.E 1 p (deg q p) ≃+ W.X p
abbrev d₁ (p : ℕ) :=
  A.differential 1 (↑(p+1 : ℕ)) (deg q (p+1)) p (deg q p)
    (by omega) (by rw [deg]; omega)

def Compatible (i : Coord A q W) : Prop :=
  ∀ p x, i p (d₁ A q p x) = W.d (p+1) p (i (p+1) x)

abbrev outgoing (p n : ℤ) := A.differential 1 p n (p-1) (n-1) rfl rfl
abbrev entering (p n : ℤ) := A.differential 1 (p+1) (n+1) p n (by omega) (by omega)

lemma outgoing_zero (p n j k : ℤ) (hj : j = p-1) (hk : k = n-1) (x : A.E 1 p n) :
    outgoing A p n x = 0 ↔ A.differential 1 p n j k hj hk x = 0 := by
  subst j k
  rfl

lemma entering_range (p n j k : ℤ) (hj : p = j-1) (hk : n = k-1) (x : A.E 1 p n) :
    x ∈ (entering A p n).range ↔ ∃ y, A.differential 1 j k p n hj hk y = x := by
  obtain rfl : j = p+1 := by omega
  obtain rfl : k = n+1 := by omega
  rfl

/-- An identification of the second page specified on filtered cycles. -/
def Represents {A : FilteredChain.{u}} {q : ℤ} {W : ChainComplex (ModuleCat.{u} ℤ) ℕ}
    (i : Coord A q W) (p : ℕ) (e : A.E 2 p (deg q p) ≃+ W.homology p) : Prop :=
  ∀ z : A.Z 2 p (deg q p), ∃ c : W.cycles p,
    W.iCycles p c = i p (QuotientAddGroup.mk (A.forgetStep 1 p (deg q p) z)) ∧
    e (QuotientAddGroup.mk z) = W.homologyπ p c

section
variable (i : Coord A q W) (hi : Compatible A q W i)
include hi

lemma kernel (lo : A.lo = 0) (p : ℕ) (x : A.E 1 p (deg q p)) :
    (W.sc p).g (i p x) = 0 ↔ outgoing A p (deg q p) x = 0 := by
  change W.d p ((ComplexShape.down ℕ).next p) (i p x) = 0 ↔ _
  cases p with
  | zero =>
    rw [ChainComplex.next_nat_zero,W.shape 0 0 (by simp)]
    have hz := FilteredChain.page_outside A 1 ((↑(0 : ℕ) : ℤ)-1) (deg q 0 - 1)
      (Or.inl (by rw [lo]; decide))
    exact iff_of_true rfl (hz.elim _ _)
  | succ p =>
    rw [ChainComplex.next_nat_succ,← hi p x,
      outgoing_zero A _ _ p (deg q p) (by omega) (by rw [deg]; omega)]
    exact map_eq_zero_iff _ (i p).injective

lemma image (p : ℕ) (x : A.E 1 p (deg q p)) :
    (∃ y, (W.sc p).f y = i p x) ↔ x ∈ (entering A p (deg q p)).range := by
  change (∃ y, W.d ((ComplexShape.down ℕ).prev p) p y = i p x) ↔ _
  rw [ChainComplex.prev,entering_range A _ _ (↑(p+1 : ℕ)) (deg q (p+1))
    (by omega) (by rw [deg]; omega)]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (i (p+1)).surjective y
    exact ⟨z,(i p).injective ((hi p z).trans hy)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(hi p z).symm⟩

lemma second (lo : A.lo = 0) (p : ℕ) :
    ∃ e : A.E 2 p (deg q p) ≃+ W.homology p, Represents i p e := by
  obtain ⟨a,ha⟩ := FilteredChain.page_step A 1 p (deg q p) le_rfl
  obtain ⟨b,hb⟩ := homologyComparison (entering A p (deg q p)) (outgoing A p (deg q p))
    (W.sc p) (i p) (kernel A q W i hi lo p) (image A q W i hi p)
  refine ⟨a.trans b,fun z => ?_⟩
  obtain ⟨y,hy,hy'⟩ := ha z
  obtain ⟨c,hc,hc'⟩ := hb y
  rw [hy] at hc
  rw [hy'] at hc'
  exact ⟨c,hc,hc'⟩

end

/-- Reindex a page by equality of total degrees. -/
def reindex (A : FilteredChain.{u}) (p m n : ℤ) (h : m = n) : A.E 2 p m ≃+ A.E 2 p n := by
  subst n
  exact AddEquiv.refl _

lemma reindex_natural (A B : FilteredChain.{u}) (p m n : ℤ) (h : m = n)
    (f : ∀ j, A.E 2 p j →+ B.E 2 p j) (x : A.E 2 p m) :
    reindex B p m n h (f m x) = f n (reindex A p m n h x) := by
  subst n
  rfl

lemma second_natural {A B : FilteredChain.{u}} {q : ℤ}
    {W U : ChainComplex (ModuleCat.{u} ℤ) ℕ} {i : Coord A q W} {k : Coord B q U}
    (g : A.FilteredMap B) (t : W ⟶ U) (p : ℕ)
    (h : ∀ z : A.Z 1 p (deg q p), k p (QuotientAddGroup.mk (g.onZ 1 p (deg q p) z)) =
      t.f p (i p (QuotientAddGroup.mk z)))
    {e : A.E 2 p (deg q p) ≃+ W.homology p} {d : B.E 2 p (deg q p) ≃+ U.homology p}
    (he : Represents i p e) (hd : Represents k p d) (z : A.Z 2 p (deg q p)) :
    d (QuotientAddGroup.mk (g.onZ 2 p (deg q p) z)) =
      homologyMap t p (e (QuotientAddGroup.mk z)) := by
  obtain ⟨x,hx,hx'⟩ := he z
  obtain ⟨y,hy,hy'⟩ := hd (g.onZ 2 p (deg q p) z)
  have hxy : cyclesMap t p x = y := by
    apply (ModuleCat.mono_iff_injective (U.iCycles p)).mp inferInstance
    change (cyclesMap t p ≫ U.iCycles p) x = _
    rw [cyclesMap_i,ModuleCat.comp_apply,hx,hy]
    exact (h (A.forgetStep 1 p (deg q p) z)).symm
  rw [hx',hy',← hxy]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (homologyπ_naturality t p).symm) x

end Rows

end JointTopology.Homotopy.HSerreH

namespace JointTopology.Homotopy.HSerreH
open CategoryTheory.Limits P202Specs.RelativeSingularChains
open JointTopology.LocalSystems JointTopology.LocalHomology
open HReplacements.Spec HFiberSystem.Spec
open HFilteredNatural (HA DA pushH)
open HSerreConnected HSerreLifts C4_3
open HCG (forgetK)
open HLayerMap (onLayer)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-! ### Comparing the two coproducts over cells -/

section
variable {I : Type u} {V : I → ModuleCat.{max u v} ℤ} {W U : ModuleCat.{max u v} ℤ}

lemma matchCoproducts (s : ∀ a, V a ⟶ W) (t : ∀ a, V a ⟶ U)
    (hs : IsIso (Sigma.desc s)) (ht : IsIso (Sigma.desc t)) :
    ∃ e : W ≅ U, ∀ a, s a ≫ e.hom = t a := by
  refine ⟨(asIso (Sigma.desc s)).symm ≪≫ asIso (Sigma.desc t),fun a => ?_⟩
  change s a ≫ inv (Sigma.desc s) ≫ Sigma.desc t = t a
  rw [← Sigma.ι_comp_desc s a,Category.assoc,IsIso.hom_inv_id_assoc,Sigma.ι_comp_desc]

lemma outOfCoproduct (s : ∀ a, V a ⟶ W) (hs : IsIso (Sigma.desc s)) {f g : W ⟶ U}
    (h : ∀ a, s a ≫ f = s a ≫ g) : f = g := by
  apply (cancel_epi (Sigma.desc s)).mp
  apply Sigma.hom_ext
  intro a
  rw [Sigma.ι_comp_desc_assoc,Sigma.ι_comp_desc_assoc,h]

end

lemma weighted_apply {W U : ModuleCat.{u} ℤ} {n : ℕ} (w : Fin n → ℤ) (f : Fin n → (W ⟶ U)) (m : W) :
    (∑ i, w i • f i) m = ∑ i, w i • (f i m) := by
  let ev : (W ⟶ U) →+ U := ⟨⟨fun k => k m,rfl⟩,fun _ _ => rfl⟩
  exact (map_sum ev _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul ev _ _)

/-- Both decompositions have the same coefficients at the same cell centers.
The identification in every degree sends each summand to itself. -/
structure Row (M : Type v) [AddCommGroup M] (r : Rules.{u,v}) (η : ChainsByDim)
    (q : ℕ) (X : Base.{u}) (T : Moves X.s) (a : HA X.s T M q) where
  model : SignedModel r η X.B (system a)
  ι : HSerreCharts.Summands M q X
  coproduct : ∀ p, IsIso (Sigma.desc (ι p))
  boundary : HSerreCharts.Boundary M q η X T ι
  compare : ∀ p, (homCoeff M).obj (row X.s q p) ≅ model.W.X p
  onCell : ∀ p b, ι p b ≫ (compare p).hom = model.ι p b

namespace Row
variable {M : Type v} [AddCommGroup M] {r : Rules.{u,v}} {η : ChainsByDim}
    {q : ℕ} {X Y : Base.{u}} {T : Moves X.s} {U : Moves Y.s}
    {a : HA X.s T M q} {l : HA Y.s U M q}
    (R : Row M r η q X T a) (S : Row M r η q Y U l)

lemma exists_row (D : SignedModel r η X.B (system a)) (ι : HSerreCharts.Summands M q X)
    (hι : ∀ p, IsIso (Sigma.desc (ι p))) (hd : HSerreCharts.Boundary M q η X T ι) :
    ∃ R : Row M r η q X T a, R.model = D ∧ R.ι = ι := by
  choose e he using fun p => matchCoproducts (ι p) (D.ι p) (hι p) (D.coproduct p)
  exact ⟨⟨D,ι,hι,hd,e,he⟩,rfl,rfl⟩

def coord : Rows.Coord (spectral M X) q R.model.W :=
  fun p => (firstTensor M X p (deg q p)).trans (R.compare p).toLinearEquiv.toAddEquiv

lemma compatible : Rows.Compatible (spectral M X) q R.model.W R.coord := by
  obtain ⟨d,hd,formula⟩ := R.boundary
  intro p x
  have square : (homCoeff M).map (d p) ≫ (R.compare p).hom =
      (R.compare (p+1)).hom ≫ R.model.W.d (p+1) p := by
    apply outOfCoproduct (R.ι (p+1)) (R.coproduct _)
    intro b
    obtain ⟨n,N,w,hw,hl,he⟩ := formula p b
    rw [← Category.assoc,he,← Category.assoc (R.ι _ _),R.onCell,Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp,Category.assoc,R.onCell]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact (weighted_apply _ _ m).trans (R.model.boundary N w hw hl m).symm
  change (R.compare p).hom (firstTensor M X p (deg q p) _) =
    R.model.W.d (p+1) p ((R.compare (p+1)).hom (firstTensor M X (p+1) (deg q (p+1)) x))
  rw [firstTensor_d M X p q (d p) (hd p)]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom square) _

def page (p : ℕ) : (spectral M X).E 2 p (deg q p) ≃+ R.model.W.homology p :=
  (Rows.second _ _ _ R.coord R.compatible rfl p).choose

lemma represents (p : ℕ) : Rows.Represents R.coord p (R.page p) :=
  (Rows.second _ _ _ R.coord R.compatible rfl p).choose_spec

lemma totalDegree (p q : ℕ) : (p : ℤ) + q = deg q p := by
  rw [degree_formula,add_comm]

def second (p : ℕ) :
    (spectral M X).E 2 p ((p : ℤ)+q) ≃+ (chains r (emptyPair X.B) (system a)).homology p :=
  (Rows.reindex (spectral M X) p _ _ (totalDegree p q)).trans
    ((R.page p).trans (R.model.iso p).toLinearEquiv.toAddEquiv)

lemma second_natural (b : C(X.B,Y.B)) (α : system a ⟶ pullback (TopCat.ofHom b) (system l))
    (g : (spectral M X).FilteredMap (spectral M Y))
    (f : ∀ i p n, (spectral M X).E i p n →+ (spectral M Y).E i p n)
    (hf : ∀ i p n (x : (spectral M X).Z i p n), f i p n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (g.onZ i p n x))
    (t : R.model.W ⟶ S.model.W)
    (ht : ∀ p, homologyMap t p = pushH r p (R.model.iso p) (S.model.iso p)
      (baseMap (B := X.B) (Y := Y.B) b) α)
    (sq : ∀ (p : ℕ) (z : (spectral M X).Z 1 p (deg q p)),
      S.coord p (QuotientAddGroup.mk (g.onZ 1 p (deg q p) z)) = t.f p (R.coord p (QuotientAddGroup.mk z)))
    (p : ℕ) (x : (spectral M X).E 2 p ((p : ℤ)+q)) :
    S.second p (f 2 p ((p : ℤ)+q) x) =
      homologyMap (cov r (baseMap (B := X.B) (Y := Y.B) b) α) p (R.second p x) := by
  let k := cov r (baseMap (B := X.B) (Y := Y.B) b) α
  have eq : homologyMap t p ≫ (S.model.iso p).hom = (R.model.iso p).hom ≫ homologyMap k p := by
    rw [ht,pushH,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  let d := totalDegree p q
  change (S.model.iso p).hom (S.page p
      (Rows.reindex (spectral M Y) p _ _ d (f 2 p ((p : ℤ)+q) x))) =
    homologyMap k p ((R.model.iso p).hom (R.page p (Rows.reindex (spectral M X) p _ _ d x)))
  rw [Rows.reindex_natural (spectral M X) (spectral M Y) p _ _ d (f 2 p) x]
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective (Rows.reindex (spectral M X) p _ _ d x)
  rw [← hz,hf,Rows.second_natural g t p (sq p) (R.represents p) (S.represents p) z]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) _

variable
    (e : C(X.E,Y.E)) (b : C(X.B,Y.B)) (w : ∀ x, Y.s (e x) = b (X.s x))
    (c : CellularMap X.B Y.B) (J : b.Homotopy c.map)
    (G : C(mappingPath X.s,mappingPath Y.s)) (h : HLayerMap.Over X.s Y.s c.map G)
    (hG : ∀ x (y : hofib X.s x), G (forgetK y).val =
        (forgetK (C4_2.Spec.move Y.s (J.evalAt x) (image X.s Y.s e b w y))).val)
    (F : ∀ x, C(hofib X.s x,hofib Y.s (b x))) (hF : ∀ x y, F x y = image X.s Y.s e b w y)
    (α : system a ⟶ pullback (TopCat.ofHom b) (system l))
    (hα : ∀ x, α.app ⟨x⟩ = (H M q).map (TopCat.ofHom (F x)))

include hG hF hα in
/-- Use the same signed disks on both sides of the comparison for the
cellular approximation. The coefficient map itself lies over the original b. -/
lemma map_square
    (natural : HSerreCharts.Natural M q X Y U R.ι S.ι)
    (signed : SignedMap R.model S.model b c J α) :
    ∃ t : R.model.W ⟶ S.model.W,
      (∀ p, homologyMap t p = pushH r p (R.model.iso p) (S.model.iso p)
        (baseMap (B := X.B) (Y := Y.B) b) α) ∧
      ∀ p, (homCoeff M).map ((win (deg q p)).map (relativeMap (K ℤ)
        (onLayer X.s Y.s c.map p G h ⟨c.skeletal p,c.skeletal (p+1)⟩))) ≫ (S.compare p).hom =
        (R.compare p).hom ≫ t.f p := by
  obtain ⟨t,ht,ht'⟩ := signed
  refine ⟨t,ht',fun p => ?_⟩
  apply outOfCoproduct (R.ι p) (R.coproduct p)
  intro cell
  obtain ⟨D⟩ := HLayerMap.incidences c.map p ⟨c.skeletal p,c.skeletal (p+1)⟩ cell
  have hd := natural e b w c J G h hG F hF p cell D
  rw [← Category.assoc,hd,← Category.assoc (R.ι _ _),R.onCell,Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp,Category.assoc,S.onCell]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  have hm := ht D m
  rw [hα] at hm
  exact (weighted_apply _ _ m).trans hm.symm

include h hG hF hα in
lemma natural
    (charts : HSerreCharts.Natural M q X Y U R.ι S.ι)
    (signed : SignedMap R.model S.model b c J α)
    (filtered : ∀ n, Set.MapsTo G (pathProj X.s ⁻¹' skeletonLT X.B n)
      (pathProj Y.s ⁻¹' skeletonLT Y.B n))
    (f : ∀ i p n, (spectral M X).E i p n →+ (spectral M Y).E i p n)
    (hf : ∀ i p n (x : (spectral M X).Z i p n), f i p n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ((induced M X Y (TopCat.ofHom G) filtered).onZ i p n x)) :
    ∀ (p : ℕ) x, S.second p (f 2 p ((p : ℤ)+q) x) =
      homologyMap (cov r (baseMap (B := X.B) (Y := Y.B) b) α) p (R.second p x) := by
  obtain ⟨t,ht,square⟩ := R.map_square S e b w c J G h hG F hF α hα charts signed
  apply R.second_natural S b α (induced M X Y (TopCat.ofHom G) filtered) f hf t ht
  intro p z
  let L := onLayer X.s Y.s c.map p G h ⟨c.skeletal p,c.skeletal (p+1)⟩
  change (S.compare p).hom (firstTensor M Y p (deg q p) _) =
    t.f p ((R.compare p).hom (firstTensor M X p (deg q p) _))
  rw [firstTensor_natural M X Y p (deg q p) (TopCat.ofHom G) filtered L rfl z]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (square p)) _

end Row

/-! ### Uniqueness and functoriality from page two -/

namespace PageMap

abbrev Family (A B : FilteredChain.{u}) := ∀ i p n, A.E i p n →+ B.E i p n

variable {A B C : FilteredChain.{u}}

def Induced (f : Family A B) : Prop :=
  ∃ g : A.FilteredMap B, ∀ r p n (z : A.Z r p n), f r p n (QuotientAddGroup.mk z) =
    QuotientAddGroup.mk (g.onZ r p n z)

lemma induced_id (A : FilteredChain.{u}) :
    Induced (A := A) (B := A) (fun _ _ _ => AddMonoidHom.id _) :=
  ⟨⟨fun _ => AddMonoidHom.id _,fun _ _ _ _ => rfl,fun _ _ _ hx => hx⟩,fun _ _ _ _ => rfl⟩

lemma Induced.comp {f : Family A B} {g : Family B C} (hg : Induced g) (hf : Induced f) :
    Induced (A := A) (B := C) (fun i p n => (g i p n).comp (f i p n)) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨⟨fun n => (t.f n).comp (s.f n),?_,?_⟩,?_⟩
  · intro n m h x
    simp only [AddMonoidHom.comp_apply,s.comm,t.comm]
  · exact fun p n _ hx => t.filtered p n (s.filtered p n hx)
  intro i p n z
  rw [AddMonoidHom.comp_apply,hs,ht]
  rfl

/-- Under the page recursion, equal cycles on one page represent the
same class on its successor. -/
lemma next_eq (r p n : ℤ) (hr : 1 ≤ r) (x y : B.Z (r+1) p n)
    (eq : (QuotientAddGroup.mk (B.forgetStep r p n x) : B.E r p n) =
      QuotientAddGroup.mk (B.forgetStep r p n y)) :
    (QuotientAddGroup.mk x : B.E (r+1) p n) = QuotientAddGroup.mk y := by
  obtain ⟨e,h⟩ := FilteredChain.page_step B r p n hr
  obtain ⟨c,hc,hc'⟩ := h x
  obtain ⟨d,hd,hd'⟩ := h y
  have cd : c = d := Subtype.ext (hc.trans (eq.trans hd.symm))
  apply e.injective
  rw [← hc',← hd',cd]

/-- The representative rule in Natural makes page two determine all
subsequent maps, even if the filtered chain maps differ. -/
theorem determined {f g : Family A B} (hf : Induced f) (hg : Induced g)
    (p n : ℤ) (eq : ∀ x, f 2 p n x = g 2 p n x) (r : ℤ) (hr : 2 ≤ r) :
    ∀ x, f r p n x = g r p n x := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, r = 2 + (k : ℤ) := ⟨(r-2).toNat,by omega⟩
  clear hr
  induction k with
  | zero => exact eq
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc]
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hs,ht]
    apply next_eq _ _ _ (by omega)
    specialize ih (QuotientAddGroup.mk (A.forgetStep (2+k) p n z))
    rw [hs,ht] at ih
    exact ih

variable {M : Type v} [AddCommGroup M] {r : Rules.{u,v}}
    {T : ∀ X : Base.{u}, Moves X.s} {act : ∀ (X : Base.{u}) q, HA X.s (T X) M q}
    (j : ∀ X, Second M X r (bounds M X) (T X) (act X))
    {X Y Z : Base.{u}} {e : C(X.E,Y.E)} {b : C(X.B,Y.B)} {w : ∀ x, Y.s (e x) = b (X.s x)}

/-- The page-two clause of Natural, keeping the same identifications
for every square. -/
def Over (e : C(X.E,Y.E)) (b : C(X.B,Y.B)) (w : ∀ x, Y.s (e x) = b (X.s x))
    (f : Family (spectral M X) (spectral M Y)) : Prop :=
  ∀ q : ℕ, ∃ (F : ∀ x, C(hofib X.s x,hofib Y.s (b x)))
    (α : system (act X q) ⟶ pullback (TopCat.ofHom b) (system (act Y q))),
    (∀ x y, F x y = image X.s Y.s e b w y) ∧
    (∀ x, α.app ⟨x⟩ = (H M q).map (TopCat.ofHom (F x))) ∧
    ∀ (p : ℕ) z, j Y p q (f 2 p ((p : ℤ)+q) z) =
      homologyMap (cov r (baseMap (B := X.B) (Y := Y.B) b) α) p (j X p q z)

variable {j}

/-- In particular, changing the cellular approximation has no effect from E² on. -/
lemma unique {f g : Family (spectral M X) (spectral M Y)} (hf : Induced f) (hg : Induced g)
    (cf : Over j e b w f) (cg : Over j e b w g) (i p n : ℤ) (hi : 2 ≤ i) :
    ∀ x, f i p n x = g i p n x := by
  refine determined hf hg p n ?_ i hi
  by_cases he : p < 0 ∨ n < p
  · exact fun _ => (valid_of_cells M Y C4_3.cellPairs HLayer.generators).2 2 p n (by decide) he
      |>.elim _ _
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, n = (p : ℤ) + q := ⟨(n-p).toNat,by omega⟩
  obtain ⟨F,α,hF,hα,fa⟩ := cf q
  obtain ⟨G,β,hG,hβ,gb⟩ := cg q
  have h : F = G := funext fun x => ContinuousMap.ext fun y => (hF x y).trans (hG x y).symm
  subst G
  have hab : α = β := by
    apply NatTrans.ext
    funext x
    exact (hα x.as).trans (hβ x.as).symm
  subst β
  exact fun x => (j Y p q).injective ((fa p x).trans (gb p x).symm)

lemma over_id (j : ∀ X, Second M X r (bounds M X) (T X) (act X)) (X : Base.{u}) :
    Over (X := X) (Y := X) j (ContinuousMap.id _) (ContinuousMap.id _) (fun _ => rfl)
      (fun _ _ _ => AddMonoidHom.id _) := by
  intro q
  let L := system (act X q)
  let F := fun x => ContinuousMap.id (hofib X.s x)
  refine ⟨F,(Compare.unitIso L).hom,fun x y => rfl,?_,?_⟩
  · intro x
    exact ((H M q).map_id _).symm
  · have eq : cov r (𝟙 (emptyPair X.B)) (L := L) (K := L) (Compare.unitIso L).hom = 𝟙 _ := by
      ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext (r (emptyPair X.B) L n).1.2.2.2.2.1)
    intro p z
    change j X p q z = homologyMap (cov r (𝟙 (emptyPair X.B)) (L := L) (K := L)
      (Compare.unitIso L).hom) p (j X p q z)
    rw [eq,homologyMap_id]
    rfl

lemma Over.comp {d : C(Y.E,Z.E)} {c : C(Y.B,Z.B)} {h : ∀ y, Z.s (d y) = c (Y.s y)}
    {f : Family (spectral M X) (spectral M Y)} {g : Family (spectral M Y) (spectral M Z)}
    (cg : Over j d c h g) (cf : Over j e b w f) :
    Over (X := X) (Y := Z) j (d.comp e) (c.comp b) (fun x => (h _).trans (congrArg c (w x)))
      (fun i p n => (g i p n).comp (f i p n)) := by
  intro q
  obtain ⟨F,α,hF,hα,fa⟩ := cf q
  obtain ⟨G,β,hG,hβ,gb⟩ := cg q
  let L := system (act X q)
  let L' := system (act Y q)
  let N := system (act Z q)
  let u := baseMap (B := X.B) (Y := Y.B) b
  let v := baseMap (B := Y.B) (Y := Z.B) c
  let δ := α ≫ Functor.whiskerLeft (FundamentalGroupoid.map b) β ≫ (Compare.compIso u.map v.map N).hom
  refine ⟨fun x => (G (b x)).comp (F x),δ,?_,?_,?_⟩
  · intro x y
    change G (b x) (F x y) = _
    rw [hG,hF]
    rfl
  · intro x
    change α.app ⟨x⟩ ≫ β.app ⟨b x⟩ ≫ 𝟙 _ = _
    rw [Category.comp_id,hα,hβ,← Functor.map_comp]
    rfl
  · have eq : cov r u α ≫ cov r v β = cov r (u ≫ v) (L := L) (K := N) δ := by
      ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext ((((r (emptyPair X.B) L n).2 (Q := emptyPair Y.B) (B := L') u).1 α).2
        (D := emptyPair Z.B) (E := N) v β))
    intro p z
    rw [AddMonoidHom.comp_apply,gb,fa]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((homologyMap_comp (cov r u α) (cov r v β) p).symm.trans
        (congrArg (fun k => homologyMap k p) eq))) (j X p q z)

/-- For any witnesses of Natural the identity acts as the identity from E². -/
theorem identity {f : Family (spectral M X) (spectral M X)} (hf : Induced f)
    (cf : Over j (ContinuousMap.id _) (ContinuousMap.id _) (fun _ => rfl) f)
    (i p n : ℤ) (hi : 2 ≤ i) (x : (spectral M X).E i p n) : f i p n x = x :=
  unique hf (induced_id _) cf (over_id j X) i p n hi x

/-- The witnesses for three squares need not use compatible approximations. -/
theorem composition {d : C(Y.E,Z.E)} {c : C(Y.B,Z.B)} {h : ∀ y, Z.s (d y) = c (Y.s y)}
    {f : Family (spectral M X) (spectral M Y)} {g : Family (spectral M Y) (spectral M Z)}
    {k : Family (spectral M X) (spectral M Z)} (hf : Induced f) (hg : Induced g) (hk : Induced k)
    (cf : Over j e b w f) (cg : Over j d c h g)
    (ck : Over j (d.comp e) (c.comp b) (fun x => (h _).trans (congrArg c (w x))) k)
    (i p n : ℤ) (hi : 2 ≤ i) (x : (spectral M X).E i p n) :
    k i p n x = g i p n (f i p n x) :=
  unique hk (hg.comp hf) ck (cg.comp cf) i p n hi x

end PageMap

/-! ### Simultaneous choices and assembly -/

section
variable (r : Rules.{u,v}) (η : ChainsByDim) (M : Type v) [AddCommGroup M]
    (T : ∀ X : Base.{u}, Moves X.s) (act : ∀ (X : Base.{u}) q, HA X.s (T X) M q)
    (R : ∀ X q, Row M r η q X (T X) (act X q))

def CompatibleRows : Prop :=
  ∀ (X Y : Base.{u}) (q : ℕ),
    HSerreCharts.Natural M q X Y (T Y) (R X q).ι (R Y q).ι ∧
    ∀ (b : C(X.B,Y.B)) (c : CellularMap X.B Y.B) (J : b.Homotopy c.map)
      (α : system (act X q) ⟶ pullback (TopCat.ofHom b) (system (act Y q))),
      SignedMap (R X q).model (R Y q).model b c J α

lemma simultaneous (models : HSerreComponents.Spec.allModels.{u,v})
    (hη : ∀ p, HLayer.Fundamental p (η p))
    (hT : ∀ X, Correct X.s (T X)) :
    ∃ R : ∀ X q, Row M r η q X (T X) (act X q), CompatibleRows r η M T act R := by
  obtain ⟨D,hD⟩ := models r η hη
  choose ι hi hd hn using fun q =>
    HSerreCharts.simultaneousCharts η hη M q T hT (fun X => act X q)
  choose C hm hc using fun X q => Row.exists_row (a := act X q)
    (D X.B (system (act X q))) (ι q X) (hi q X) (hd q X)
  refine ⟨C,fun X Y q => ⟨?_,?_⟩⟩
  · rw [hc,hc]
    exact hn q X Y
  · intro b c J α
    rw [hm,hm]
    exact hD X.B Y.B (system (act X q)) (system (act Y q)) b c J α

def identify (X : Base.{u}) : Second M X r (bounds M X) (T X) (act X) :=
  fun p q => (R X q).second p

lemma natural_of_rows (hR : CompatibleRows r η M T act R)
    (hT : ∀ X, Correct X.s (T X)) (dual : ∀ (X : Base.{u}) q, DA X.s (T X) M q)
    (X Y : Base.{u}) (e : C(X.E,Y.E)) (b : C(X.B,Y.B)) (w : ∀ x, Y.s (e x) = b (X.s x)) :
    Natural r (bounds M) (abutment M) T act (identify r η M T act R) X Y e b w := by
  obtain ⟨⟨c,⟨J⟩⟩,map⟩ := HFilteredNatural.filtered X.s Y.s e b w
  obtain ⟨_,G,_,h,_,filtered,formula⟩ := map c J
  have hG := fun x y => (formula x y).2
  let g := induced M X Y (TopCat.ofHom G) filtered
  obtain ⟨f,hf,comm⟩ := FilteredChain.bounded_filtrations.2.1 _ _ g
  refine ⟨TopCat.ofHom G,g,f,fun _ _ => rfl,hf,comm,?_,?_⟩
  · exact abutment_natural M X Y (TopCat.ofHom e) (TopCat.ofHom G) filtered
      (shorten_comm X Y e b w c.map J (TopCat.ofHom G) hG)
  change PageMap.Over (identify r η M T act R) e b w f
  intro q
  obtain ⟨F,α,_,hF,hα⟩ := HFilteredNatural.fiber X.s Y.s e b c.map w J
    (T X) (T Y) (hT X) (hT Y) M q (act X q) (act Y q) (dual X q) (dual Y q)
  have coeff := fun x => (hα x).1
  refine ⟨F,α,hF,coeff,?_⟩
  obtain ⟨chart,signed⟩ := hR X Y q
  exact (R X q).natural (R Y q) e b w c J G h hG F hF α coeff chart
    (signed b c J α) filtered f hf

end

/-- Conditional assembly of the nonedge assertions of Theorem 4.4.
The all-components statement includes the simultaneous choice for every
base and every coefficient system, including disconnected and empty bases. -/
theorem serreHomology_conditional (models : HSerreComponents.Spec.allModels.{u,v}) :
    result.{u,v} := by
  let r : Rules.{u,v} := Compare.pairs.{0,max u v,u}
  choose η hη using HLayer.generators
  refine ⟨FilteredChain.bounded_filtrations,r,?_⟩
  intro M _
  choose T hT acts using fun X : Base.{u} => HFiberSystem.systems.{u,v} X.s
  let act : ∀ (X : Base.{u}) q, HA X.s (T X) M q := fun X q => (acts X M q).1.1
  let dual : ∀ (X : Base.{u}) q, DA X.s (T X) M q := fun X q => (acts X M q).2.1
  obtain ⟨R,hR⟩ := simultaneous r η M T act models hη hT
  exact ⟨bounds M,abutment M,T,act,identify r η M T act R,
    fun X => ⟨valid_of_cells M X C4_3.cellPairs HLayer.generators,hT X⟩,
    natural_of_rows r η M T act R hR hT dual⟩

end JointTopology.Homotopy.HSerreH

universe v8_closure_92e0ed82fd66e776_u0 v8_closure_92e0ed82fd66e776_u1
theorem _root_.«JointTopology».«Homotopy».«HSerreH».«serreHomology» : _root_.«JointTopology».«Homotopy».«HSerreH».«result».{v8_closure_92e0ed82fd66e776_u0, v8_closure_92e0ed82fd66e776_u1} :=
  @_root_.«JointTopology».«Homotopy».«HSerreH».«serreHomology_conditional».{v8_closure_92e0ed82fd66e776_u0, v8_closure_92e0ed82fd66e776_u1} (@_root_.«JointTopology».«Homotopy».«HSerreComponents».«allModels».{v8_closure_92e0ed82fd66e776_u0, v8_closure_92e0ed82fd66e776_u1})
