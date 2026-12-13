import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSumSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLimitAcyclic

open CategoryTheory Limits AlgebraicGeometry Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaSumSections
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
open scoped Classical

variable {R : Type u} [Field R] {ι : Type u}

/-- The elements eventually fixed by the endomorphisms form a submodule.
It contains each summand and hence is the whole coproduct. -/
lemma finiteSupport {D : Discrete ι ⥤ ModuleCat.{u} R} {c : Cocone D}
    (hc : IsColimit c) (e : Finset ι → (c.pt ⟶ c.pt))
    (he : ∀ i : Discrete ι, ∀ s : Finset ι, i.as ∈ s → c.ι.app i ≫ e s = c.ι.app i)
    (x : c.pt) : ∃ s : Finset ι, ∀ t, s ⊆ t → e t x = x := by
  let M : Submodule R c.pt :=
    { carrier := {y | ∃ s : Finset ι, ∀ t, s ⊆ t → e t y = y}
      zero_mem' := ⟨∅,fun _ _ => map_zero _⟩
      add_mem' := by
        rintro a b ⟨s,hs⟩ ⟨t,ht⟩
        exact ⟨s ∪ t, fun r hr => by rw [map_add,hs r (Finset.union_subset_iff.mp hr).1,
          ht r (Finset.union_subset_iff.mp hr).2]⟩
      smul_mem' := by
        rintro a b ⟨s,hs⟩
        exact ⟨s,fun t ht => by rw [map_smul,hs t ht]⟩ }
  let m : ModuleCat.of R M ⟶ c.pt := ModuleCat.ofHom M.subtype
  let f (i : Discrete ι) : D.obj i ⟶ ModuleCat.of R M :=
    ModuleCat.ofHom ((c.ι.app i).hom.codRestrict M fun y =>
      ⟨{i.as},fun t ht => ConcreteCategory.congr_hom (he i t (ht (by simp))) y⟩)
  let b : Cocone D := { pt := ModuleCat.of R M, ι := Discrete.natTrans f }
  have h : hc.desc b ≫ m = 𝟙 _ := by
    apply hc.hom_ext
    intro i
    rw [← Category.assoc,hc.fac,Category.comp_id]
    rfl
  have hx : m (hc.desc b x) = x := ConcreteCategory.congr_hom h x
  exact hx ▸ (show m (hc.desc b x) ∈ M from (hc.desc b x).property)

section
variable {C : Type*} [Category* C] [Preadditive C] {J : C}
    {c : Cofan (fun _ : ι => J)} (hc : IsColimit c)

/-- Keep the summands indexed by the given finite set. -/
def cut (s : Finset ι) : c.pt ⟶ c.pt :=
  Cofan.IsColimit.desc hc (fun i => if i ∈ s then c.inj i else 0)

lemma inj_cut (i : ι) (s : Finset ι) :
    c.inj i ≫ cut hc s = if i ∈ s then c.inj i else 0 :=
  Cofan.IsColimit.fac hc _ _

lemma cut_le {s t : Finset ι} (h : s ⊆ t) : cut hc s ≫ cut hc t = cut hc s := by
  apply hc.hom_ext
  intro i
  change c.inj i.as ≫ _ = c.inj i.as ≫ _
  rw [← Category.assoc,inj_cut]
  split_ifs with hi
  · rw [inj_cut,ite_eq_left (h hi)]
  · simp
end

section
variable {C : Type*} [Category* C] [Preadditive C] {J : C}
    {c : Cofan (fun _ : ι => J)} (hc : IsColimit c)
    (F : C ⥤ ModuleCat.{u} R) [F.Additive]

lemma map_inj_cut (i : ι) (s : Finset ι) :
    F.map (c.inj i) ≫ F.map (cut hc s) = if i ∈ s then F.map (c.inj i) else 0 := by
  rw [← F.map_comp,inj_cut]
  split <;> simp

lemma fixed_of_preserves [PreservesColimit (Discrete.functor (fun _ : ι => J)) F]
    (x : F.obj c.pt) : ∃ s, F.map (cut hc s) x = x := by
  obtain ⟨s,hs⟩ := finiteSupport (isColimitOfPreserves F hc) (fun s => F.map (cut hc s))
    (fun i s hi => (map_inj_cut hc F i.as s).trans (by rw [ite_eq_left hi]; rfl)) x
  exact ⟨s,hs s (by rfl)⟩

def proj (i : ι) : c.pt ⟶ J :=
  Cofan.IsColimit.desc hc fun j => if j = i then 𝟙 J else 0

lemma inj_proj (j i : ι) : c.inj j ≫ proj hc i = if j = i then 𝟙 J else 0 :=
  Cofan.IsColimit.fac hc _ _

lemma cut_sum (s : Finset ι) :
    cut hc s = ∑ i ∈ s, proj hc i ≫ c.inj i := by
  apply hc.hom_ext
  rintro ⟨j⟩
  change c.inj j ≫ _ = c.inj j ≫ _
  rw [inj_cut,Preadditive.comp_sum]
  simp only [← Category.assoc,inj_proj,ite_comp,Category.id_comp,zero_comp]
  simp

/-- Finite projections give partial inverses to the comparison from the
coproduct of values. Eventual fixedness gives injectivity on its source,
and the fixedness hypothesis gives surjectivity on its target. -/
def evaluated (h : ∀ x : F.obj c.pt, ∃ s, F.map (cut hc s) x = x) :
    IsColimit (F.mapCocone c) := by
  let D := Discrete.functor (fun _ : ι => J) ⋙ F
  let a := colimit.cocone D
  let ha : IsColimit a := colimit.isColimit D
  let g := ha.desc (F.mapCocone c)
  have hg (i : ι) : a.ι.app ⟨i⟩ ≫ g = F.map (c.inj i) := ha.fac _ _
  let b (s : Finset ι) : F.obj c.pt ⟶ a.pt :=
    ∑ i ∈ s, F.map (proj hc i) ≫ a.ι.app ⟨i⟩
  have hb (s : Finset ι) : b s ≫ g = F.map (cut hc s) := by
    simp only [b,Preadditive.sum_comp,Category.assoc,hg,cut_sum,F.map_sum,F.map_comp]
  have hgb (j : Discrete ι) (s : Finset ι) (hj : j.as ∈ s) :
      a.ι.app j ≫ (g ≫ b s) = a.ι.app j := by
    obtain ⟨j⟩ := j
    change j ∈ s at hj
    rw [← Category.assoc,hg]
    simp only [b,Preadditive.comp_sum,← Category.assoc,← F.map_comp,inj_proj]
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp; exact Category.id_comp _
    · intro i _ hi
      simp [Ne.symm hi]
  have hgiso : IsIso g := by
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro x y e
      obtain ⟨s,hs⟩ := finiteSupport ha (fun t => g ≫ b t) hgb x
      obtain ⟨t,ht⟩ := finiteSupport ha (fun t => g ≫ b t) hgb y
      exact (hs (s ∪ t) Finset.subset_union_left).symm.trans
        ((congrArg (fun z => b (s ∪ t) z) e).trans (ht _ Finset.subset_union_right))
    · intro x
      obtain ⟨s,hs⟩ := h x
      exact ⟨b s x,(ConcreteCategory.congr_hom (hb s) x).trans hs⟩
  exact ha.ofPointIso
end

open GeoVolumeTwo.Etale.Slice
variable {X : Scheme.{u}} {J : ModSheaf X R} {c : Cofan (fun _ : ι => J)} (hc : IsColimit c)

lemma germ_fixed {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Point X Ω)
    (U : X.Etale) (u : (Scheme.pointSmallEtale a).fiber.obj U)
    (x : c.pt.obj.obj (op U)) :
    ∃ s, (Scheme.pointSmallEtale a).toPresheafFiber U u c.pt.obj
        ((cut hc s).hom.app (op U) x) =
      (Scheme.pointSmallEtale a).toPresheafFiber U u c.pt.obj x := by
  let Φ := Scheme.pointSmallEtale a
  have h := (EtaStalk.fiberMod.{u,u} X R Ω a).2
  have := h.1
  have := h.2
  have := EtaDerived.additiveLex (stalkMod a R)
  obtain ⟨s,hs⟩ := fixed_of_preserves hc (stalkMod a R) (Φ.toPresheafFiber U u c.pt.obj x)
  exact ⟨s,(ConcreteCategory.congr_hom (Φ.toPresheafFiber_naturality (cut hc s).hom U u) x).symm.trans hs⟩

lemma restrict_fixed {U V : X.Etale} (f : V ⟶ U) (x : c.pt.obj.obj (op U))
    {s t : Finset ι} (h : s ⊆ t)
    (e : c.pt.obj.map f.op ((cut hc s).hom.app (op U) x) = c.pt.obj.map f.op x) :
    c.pt.obj.map f.op ((cut hc t).hom.app (op U) x) = c.pt.obj.map f.op x := by
  have nat := ConcreteCategory.congr_hom ((cut hc t).hom.naturality f.op)
  have eq := congrArg (fun m => m.hom.app (op U) x) (cut_le hc h)
  exact (nat x).symm.trans ((congrArg (fun y => (cut hc t).hom.app (op V) y) e.symm).trans
    ((nat _).trans ((congrArg (fun y => c.pt.obj.map f.op y) eq).trans e)))

abbrev ev (R : Type u) [Field R] {X : Scheme.{u}} (U : X.Etale) :=
  inclusion (ModuleCat.{u} R) X ⋙ atObject (ModuleCat.{u} R) U

open EtaFiniteSite

/-- A section over a compact object is fixed by a single finite projection.
The loci of agreement with finite projections are open and directed. -/
lemma section_fixed (U : X.Etale) (hu : qcqs X U) (x : c.pt.obj.obj (op U)) :
    ∃ s, (cut hc s).hom.app (op U) x = x := by
  have := hu.1
  let W (s : Finset ι) := agreement c.pt (U := U) ((cut hc s).hom.app (op U) x) x
  have mono : Monotone W := by
    intro s t h p hp
    obtain ⟨V,f,hp,e⟩ := (show p ∈ agreement c.pt (U := U)
      ((cut hc s).hom.app (op U) x) x from hp)
    exact ⟨V,f,hp,restrict_fixed hc f x h e⟩
  have cov : Set.univ ⊆ ⋃ s, (W s : Set U.left) := by
    intro p _
    obtain ⟨Ω,_,_,a,u,ha⟩ := pt_cover U p
    obtain ⟨s,hs⟩ := germ_fixed hc a U u x
    exact Set.mem_iUnion.mpr ⟨s,ha ▸ germ_agree c.pt a U u _ _ hs⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_directed_cover (fun s => (W s : Set U.left))
    (fun s => (W s).isOpen) cov (fun s t => ⟨s ∪ t,mono Finset.subset_union_left,
      mono Finset.subset_union_right⟩)
  exact ⟨s,eq_of_agreement c.pt (U := U) _ _ (top_unique hs)⟩

def objectColimit (U : X.Etale) (hu : qcqs X U) :
    IsColimit ((ev R U).mapCocone c) :=
  evaluated hc (ev R U) (section_fixed hc U hu)

theorem sectionsCopies : Specs.GeoVolumeTwo.EtaSumSections.sectionsCopies.{u} := by
  intro X _ _ R _ _ J _ ι
  constructor
  intro c hc
  exact ⟨objectColimit hc (identityObject X) ⟨inferInstanceAs (CompactSpace X),
    inferInstanceAs (QuasiSeparatedSpace X)⟩⟩

/-- On the qcqs basis use finite covers. In each Čech degree evaluation
preserves the coproduct on every intersection, so exactness of module
coproducts passes the injective rows to the sum. -/
theorem acyclicCopies : Specs.GeoVolumeTwo.EtaSumSections.acyclicCopies.{u} := by
  rintro X _ _ R _ _ _ J _ ι c ⟨hc⟩ n hn
  have hz : IsZero (((classes (ModuleCat R) X n).obj c.pt).obj (op (identityObject X))) := by
    apply EtaCech.acyclicMod R X c.pt (qcqs X) true (EtaCech.finiteBasis X) _
      (identityObject X) ⟨inferInstanceAs (CompactSpace X),inferInstanceAs (QuasiSeparatedSpace X)⟩ n hn
    intro U _ α V cov fin _ hint q hq
    have := fin rfl
    exact EtaLimitAcyclic.exact_rows V c (fun m a => objectColimit hc _ (hint m a)) q
      (fun _ => EtaCech.rowsMod R X J V cov q hq)
  exact hz.of_iso ((EtaSlice.higherPost (inclusion (ModuleCat R) X)
    (atObject (ModuleCat R) (identityObject X)) n).app c.pt)

end GeoVolumeTwo.EtaSumSections
