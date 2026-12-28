import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreCoComponents
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_3
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFilteredNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPathFib
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_1
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCo
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.RelativeCupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularDegreeZero

noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open JointTopology.HPages
universe u v
namespace JointTopology.Homotopy.HSerreCo
open HReplacements.Spec HLayer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable (M : Type v) [AddCommGroup M] {U V W : TopCat.{u}}

lemma pull_comp (f : U ⟶ V) (g : V ⟶ W) (i : ℤ) (z : Co M W i) :
    pull M (f ≫ g) i z = pull M f i (pull M g i z) := by
  ext x
  change z ((((ordinaryFunctor ℤ ℤ).map (f ≫ g)).f (-i)) x) = _
  rw [Functor.map_comp]
  rfl

lemma pull_id (i : ℤ) (z : Co M U i) : pull M (𝟙 U) i z = z := by
  ext x
  change z ((((ordinaryFunctor ℤ ℤ).map (𝟙 U)).f (-i)) x) = _
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma pull_delta (f : U ⟶ V) (i j : ℤ) (z : Co M V i) :
    pull M f j (delta M V i j z) = delta M U i j (pull M f i z) := by
  ext x
  exact congrArg z (congrArg (fun a => ModuleCat.Hom.hom a x)
    (((ordinaryFunctor ℤ ℤ).map f).comm (-j) (-i)))

lemma delta_delta (i j k : ℤ) (z : Co M U i) :
    delta M U j k (delta M U i j z) = 0 := by
  ext x
  change z ((absC U).d (-j) (-i) ((absC U).d (-k) (-j) x)) = 0
  rw [← ModuleCat.comp_apply, d_comp_d]
  exact map_zero z

lemma stage_mono (X : BaseMap.{u}) {p q : ℤ} (h : p ≤ q) :
    skeletonLT X.B p.toNat ⊆ skeletonLT X.B q.toNat := by
  intro x hx
  simp only [skeletonLT, Set.mem_iUnion] at hx ⊢
  obtain ⟨n,hn,c,hc⟩ := hx
  exact ⟨n,by omega,c,hc⟩

theorem bounds (X : BaseMap.{u}) : Bounds X M where
  dd i j k _ _ z := delta_delta M i j k z
  mono := by
    intro p q h i z hz
    let f : stage X (-q) ⟶ stage X (-p) := TopCat.ofHom
      ⟨fun x => ⟨x.val,stage_mono X (neg_le_neg h) x.property⟩, continuous_subtype_val.subtype_mk _⟩
    change pull M (inclStage X (-p)) i z = 0 at hz
    change pull M (f ≫ inclStage X (-p)) i z = 0
    rw [pull_comp,hz,map_zero]
  preserves := by
    intro p i j _ z hz
    change pull M (inclStage X (-p)) i z = 0 at hz
    change pull M (inclStage X (-p)) j (delta M (P X) i j z) = 0
    rw [pull_delta,hz,map_zero]
  below := by
    intro p h i
    apply eq_bot_iff.mpr
    intro z hz
    have all (x : X.B) : x ∈ skeletonLT X.B (-p).toNat := by
      apply stage_mono X (p := (X.dim : ℤ)+1) (by omega)
      rw [show ((X.dim : ℤ)+1).toNat = X.dim+1 by omega, X.full]
      trivial
    let f : P X ⟶ stage X (-p) := TopCat.ofHom
      ⟨fun x => ⟨x,all _⟩, continuous_id.subtype_mk _⟩
    have e : f ≫ inclStage X (-p) = 𝟙 (P X) := rfl
    change pull M (inclStage X (-p)) i z = 0 at hz
    change z = 0
    rw [← pull_id M i z, ← e, pull_comp,hz,map_zero]
  above := by
    intro p h i
    have : IsEmpty (stage X (-p)) := by
      constructor
      intro x
      have hx := x.property
      simp [show (-p).toNat = 0 by omega,skeletonLT] at hx
    have : Subsingleton ((absC (stage X (-p))).X (-i)) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (P202.SingularDegreeZero.emptyOrdinaryX ℤ ℤ (stage X (-p)) (-i))
    apply eq_top_iff.mpr
    intro z _
    change pull M (inclStage X (-p)) i z = 0
    ext x
    rw [Subsingleton.elim x 0,map_zero,map_zero]

theorem extendCochain (A : Pair.{u}) (i : ℤ) :
    Function.Surjective (pull M A.inclusion i) := by
  let K := ordinaryFunctor.{0,0,u} ℤ ℤ
  let S := (sequence K A).map (eval _ _ (-i))
  have hs : S.ShortExact := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ A (-i)
  have : Projective S.X₃ := P202.RelativeCupProduct.ordinary_relative_projective ℤ A (-i)
  let l := hs.splittingOfProjective
  intro z
  refine ⟨z.comp l.r.hom, ?_⟩
  ext x
  change z (l.r (S.f x)) = z x
  rw [← ModuleCat.comp_apply, l.f_r]
  rfl

variable {M} {X : BaseMap.{u}}

/-- Exactness at absolute cohomology. Subtract the coboundary of any
extension of a primitive on the smaller space. -/
theorem kernel_iff (h : Bounds X M) (p i : ℤ) (z : (complex h).cycles i) :
    QuotientAddGroup.mk z ∈ (complex h).imageFiltration (-p) i ↔
      pull M (inclStage X p) i z.val ∈ (delta M (stage X p) (i+1) i).range := by
  constructor
  · rintro ⟨y,hy,he⟩
    change pull M (inclStage X (- -p)) i y.val = 0 at hy
    rw [neg_neg] at hy
    change QuotientAddGroup.mk y = (QuotientAddGroup.mk z : (complex h).homology i) at he
    obtain ⟨b,hb⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he.symm
    change delta M (P X) (i+1) i b = z.val - y.val at hb
    refine ⟨pull M (inclStage X p) (i+1) b, ?_⟩
    rw [← pull_delta,hb,map_sub,hy,sub_zero]
  · rintro ⟨b,hb⟩
    let A : Pair := ⟨P X,{x | pathProj X.s x ∈ skeletonLT X.B p.toNat}⟩
    obtain ⟨c,hc⟩ := extendCochain M A (i+1) b
    change pull M (inclStage X p) (i+1) c = b at hc
    let d : (complex h).cycles i := ⟨delta M (P X) (i+1) i c,
      delta_delta M _ _ _ c⟩
    refine ⟨z-d, ?_, ?_⟩
    · let zz : Co M (P X) i := z.val
      change pull M (inclStage X (- -p)) i
        (zz - delta M (P X) (i+1) i c) = 0
      rw [neg_neg,map_sub,pull_delta,hc,hb]
      exact sub_self _
    · change QuotientAddGroup.mk (z-d) = (QuotientAddGroup.mk z : (complex h).homology i)
      symm
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [sub_sub_cancel]
      exact ⟨c,rfl⟩

variable (M)

def onCycles (f : U ⟶ V) (i : ℤ) : cocycles M V i →+ cocycles M U i :=
  ((pull M f i).comp (cocycles M V i).subtype).codRestrict _ fun z => by
    change delta M U i (i-1) (pull M f i z.val) = 0
    rw [← pull_delta,show delta M V i (i-1) z.val = 0 from z.property,map_zero]

def onCoh (f : U ⟶ V) (i : ℤ) : Coh M V i →+ Coh M U i :=
  QuotientAddGroup.map _ _ (onCycles M f i) (by
    rintro z ⟨b,hb⟩
    change delta M V (i+1) i b = z.val at hb
    refine ⟨pull M f (i+1) b, ?_⟩
    change delta M U (i+1) i (pull M f (i+1) b) = pull M f i z.val
    rw [← pull_delta,hb])

lemma onCoh_comp (f : U ⟶ V) (g : V ⟶ W) (i : ℤ) (x : Coh M W i) :
    onCoh M f i (onCoh M g i x) = onCoh M (f ≫ g) i x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact congrArg (QuotientAddGroup.mk' (coboundaries M U i))
    (show onCycles M f i (onCycles M g i z) = onCycles M (f ≫ g) i z from
      Subtype.ext (pull_comp M f g i z.val).symm)

lemma onCoh_id (i : ℤ) (x : Coh M U i) : onCoh M (𝟙 U) i x = x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact congrArg (QuotientAddGroup.mk' (coboundaries M U i))
    (show onCycles M (𝟙 U) i z = z from Subtype.ext (pull_id M i z.val))

lemma onCoh_homotopy {f g : U ⟶ V} (H : TopCat.Homotopy f g) (i : ℤ) (x : Coh M V i) :
    onCoh M g i x = onCoh M f i x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  change QuotientAddGroup.mk (onCycles M g i z) =
    (QuotientAddGroup.mk (onCycles M f i z) : Coh M U i)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  let L := P202.PrismHomotopy.ordinaryPrism ℤ ℤ H
  have h := L.comm (-i)
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (-i) (-(i+1)) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (-(i-1)) (-i) by simp; omega)] at h
  refine ⟨z.val.comp (L.hom (-(i+1)) (-i)).hom, ?_⟩
  ext y
  let K := ordinaryFunctor.{0,0,u} ℤ ℤ
  change z.val (L.hom _ _ ((K.obj U).d (-i) (-(i+1)) y)) =
    z.val (((ordinaryFunctor ℤ ℤ).map g).f (-i) y) - z.val ((K.map f).f (-i) y)
  have hz : z.val ((K.obj V).d (-(i-1)) (-i) (L.hom (-i) (-(i-1)) y)) = 0 :=
    DFunLike.congr_fun (show delta M V i (i-1) z.val = 0 from z.property) _
  rw [h]
  let a := L.hom (-(i+1)) (-i) ((K.obj U).d (-i) (-(i+1)) y)
  let b := (K.obj V).d (-(i-1)) (-i) (L.hom (-i) (-(i-1)) y)
  let c := (K.map f).f (-i) y
  change z.val a = z.val (a + b + c) - z.val c
  rw [map_add,map_add,show z.val b = 0 from hz,add_zero,add_sub_cancel_right]

variable (X)
def sourceMap : P X ⟶ X.E := TopCat.ofHom ⟨pathSource X.s,(HPathFib.shrink X.s).2.1⟩
def sectionMap : X.E ⟶ P X := TopCat.ofHom ⟨constantPath X.s,(HPathFib.shrink X.s).1⟩

theorem contraction : Nonempty (TopCat.Homotopy (sourceMap X ≫ sectionMap X) (𝟙 (P X))) := by
  obtain ⟨_,_,_,H,h0,h1,_⟩ := HPathFib.shrink X.s
  let := HCGMaps.generatedProduct (mappingPath X.s) unitInterval
  exact ⟨{ toFun := fun p => H (HCG.forgetK.symm (p.2,p.1))
           continuous_toFun := H.continuous.comp ((HCGMaps.liftContinuous (continuous_id (X := mappingPath X.s × unitInterval))).comp continuous_swap)
           map_zero_left := h0
           map_one_left := h1 }⟩

def totalIso (i : ℤ) : Coh M X.E i ≃+ Coh M (P X) i where
  toFun := onCoh M (sourceMap X) i
  invFun := onCoh M (sectionMap X) i
  left_inv z := by
    rw [onCoh_comp]
    exact onCoh_id M i z
  right_inv z := by
    obtain ⟨H⟩ := contraction X
    rw [onCoh_comp, ← onCoh_homotopy M H, onCoh_id]
  map_add' := map_add _

theorem total_kernel (h : Bounds X M) (p i : ℤ) (z : cocycles M X.E i) :
    totalIso M X i (QuotientAddGroup.mk z) ∈ (complex h).imageFiltration (-p) i ↔
    pull M (inclStage X p ≫ sourceMap X) i z.val ∈ (delta M (stage X p) (i+1) i).range := by
  rw [pull_comp]
  exact kernel_iff h p i (onCycles M (sourceMap X) i z)

/-- The domain is the inverse image of the (p-1)-skeleton. -/
def nextStage (p : ℤ) : stage X p ⟶ stage X (p+1) :=
  TopCat.ofHom ⟨fun x => ⟨x.val,stage_mono X (show p ≤ p+1 by omega) x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

abbrev relativeCo (p i : ℤ) := (pull M (nextStage X p) i).ker

lemma lower_iff (h : Bounds X M) (p i : ℤ) (z : (complex h).F (-p) i) :
    z ∈ (complex h).lower (-p) i ↔ pull M (inclStage X (p+1)) i z.val = 0 := by
  change pull M (inclStage X (-(-p-1))) i z.val = 0 ↔ _
  rw [show -(-p-1) = p+1 by omega]

def layerRestriction (h : Bounds X M) (p i : ℤ) :
    (complex h).layer (-p) i →+ relativeCo M X p i :=
  let f : (complex h).F (-p) i →+ relativeCo M X p i :=
    ((pull M (inclStage X (p+1)) i).comp ((complex h).F (-p) i).subtype).codRestrict _
      fun z => by
        change pull M (nextStage X p) i (pull M (inclStage X (p+1)) i z.val) = 0
        rw [← pull_comp]
        have hz := z.property
        change pull M (inclStage X (- -p)) i z.val = 0 at hz
        rw [neg_neg] at hz
        exact hz
  QuotientAddGroup.lift _ f fun z hz => Subtype.ext ((lower_iff M X h p i z).mp hz)

theorem layer_bijective (h : Bounds X M) (p i : ℤ) :
    Function.Bijective (layerRestriction M X h p i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    apply (lower_iff M X h p i z).mpr
    exact congrArg Subtype.val hx
  · intro z
    let A : Pair := ⟨P X,{x | pathProj X.s x ∈ skeletonLT X.B (p+1).toNat}⟩
    obtain ⟨b,hb⟩ := extendCochain M A i z.val
    change pull M (inclStage X (p+1)) i b = z.val at hb
    have hmem : b ∈ (complex h).F (-p) i := by
      change pull M (inclStage X (- -p)) i b = 0
      rw [neg_neg]
      change pull M (nextStage X p ≫ inclStage X (p+1)) i b = 0
      rw [pull_comp,hb]
      exact z.property
    exact ⟨QuotientAddGroup.mk (⟨b,hmem⟩ : (complex h).F (-p) i), Subtype.ext hb⟩

def layerEquiv (h : Bounds X M) (p i : ℤ) :
    (complex h).layer (-p) i ≃+ relativeCo M X p i :=
  AddEquiv.ofBijective _ (layer_bijective M X h p i)

lemma layer_comm (h : Bounds X M) (p i j : ℤ) (e : j = i-1)
    (z : (complex h).layer (-p) i) :
    (layerEquiv M X h p j ((complex h).layerD (-p) i j e z)).val =
      delta M (stage X (p+1)) i j (layerEquiv M X h p i z).val := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  exact pull_delta M (inclStage X (p+1)) i j x.val

theorem convergence (h : Bounds X M) (r p n : ℤ) (hr : (X.dim : ℤ)+1 < r) :
    Nonempty ((complex h).E r (-p) (-n) ≃+ (complex h).graded (-p) (-n)) := by
  have := Int.natCast_nonneg X.dim
  exact ⟨(FilteredChain.stable_page (complex h) r (-p) (-n) (by omega)
    (by change 0 - -(X.dim : ℤ) + 1 < r; omega)).choose⟩

open CategoryTheory.Limits
abbrev K := ordinaryFunctor.{0,0,u} ℤ ℤ

lemma descend (A : Pair.{u}) (i : ℤ) (z : Co M A.space i)
    (hz : pull M A.inclusion i z = 0) :
    ∃ a : (relC A).X (-i) →ₗ[ℤ] M, ∀ x, a ((projection K A).f (-i) x) = z x := by
  let S := (sequence K A).map (eval _ _ (-i))
  have hs : S.ShortExact := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ A (-i)
  have : Projective S.X₃ := P202.RelativeCupProduct.ordinary_relative_projective ℤ A (-i)
  let l := hs.splittingOfProjective
  refine ⟨z.comp l.s.hom, fun x => ?_⟩
  have h : S.f (l.r x) + l.s (S.g x) = x := CategoryTheory.congr_fun l.id x
  have h0 : z (S.f (l.r x)) = 0 := DFunLike.congr_fun hz (l.r x)
  have e := congrArg z h
  rw [map_add,h0,zero_add] at e
  exact e

lemma low_primitive (A : Pair.{u}) (i : ℤ) (z : Co M A.space i)
    (hz : pull M A.inclusion i z = 0) (hd : delta M A.space i (i-1) z = 0)
    (D : Cplx.{u}) (e : HomotopyEquiv D (relC A)) (h : IsZero (D.X (-i))) :
    ∃ b : Co M A.space (i+1), pull M A.inclusion (i+1) b = 0 ∧
      delta M A.space (i+1) i b = z := by
  obtain ⟨a,ha⟩ := descend M A i z hz
  let π := projection K A
  have closed (x : (relC A).X (-(i-1))) : a ((relC A).d (-(i-1)) (-i) x) = 0 := by
    have hs := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ A (-(i-1))
    have : Epi (π.f (-(i-1))) := hs.epi_g
    obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp this x
    change a ((relativeComplex K A).d _ _ (π.f _ y)) = 0
    rw [← ModuleCat.comp_apply,π.comm,ModuleCat.comp_apply]
    exact (ha _).trans (DFunLike.congr_fun hd y)
  let L := e.homotopyInvHomId.symm
  let j := -(i+1)
  let b := a.comp (L.hom j (-i)).hom
  refine ⟨b.comp (π.f j).hom, ?_, ?_⟩
  · ext x
    change b ((π.f j) ((inclusion K A).f j x)) = 0
    have hh : (inclusion K A).f j ≫ π.f j = 0 :=
      congrArg (fun t => t.f j) (show inclusion K A ≫ π = 0 by simp [π])
    rw [← ModuleCat.comp_apply,hh]
    exact map_zero b
  · have H := L.comm (-i)
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (-i) j by simp [j]),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel (-(i-1)) (-i) by simp; omega),
        comp_f, h.eq_of_tgt (e.inv.f (-i)) 0, zero_comp, add_zero] at H
    ext x
    change b (π.f j ((K.obj A.space).d (-i) j x)) = z x
    rw [← ModuleCat.comp_apply,← π.comm,ModuleCat.comp_apply]
    let y := π.f (-i) x
    have r : y = L.hom j (-i) ((relC A).d (-i) j y) +
        (relC A).d (-(i-1)) (-i) (L.hom (-i) (-(i-1)) y) :=
      CategoryTheory.congr_fun H y
    have s := congrArg a r
    rw [map_add,closed,add_zero] at s
    exact s.symm.trans (ha x)

lemma stage_primitive (p : ℕ) (i : ℤ) (hi : -i < (p : ℤ))
    (z : relativeCo M X p i) (hd : delta M (stage X (p+1)) i (i-1) z.val = 0) :
    ∃ b : relativeCo M X p (i+1), delta M (stage X (p+1)) (i+1) i b.val = z.val := by
  let A := layer X.s p
  let F := fun a => shifted p (fiber X.s p a)
  obtain ⟨η,hη⟩ := HLayer.generators p
  obtain ⟨_,_,_,e,_⟩ := HLayer.comparison X.s p (fun _ => η) (fun _ => hη)
  have h : IsZero ((∐ F).X (-i)) := by
    refine IsZero.of_iso ?_ (PreservesCoproduct.iso (eval (ModuleCat.{u} ℤ) (.down ℤ) (-i)) F)
    rw [IsZero.iff_id_eq_zero]
    apply Sigma.hom_ext
    intro a
    exact (P202.SingularChains.ordinary_negative_chains ℤ ℤ (fiber X.s p a)
      (-i-p) (by omega)).eq_of_src _ _
  let j : A.sub ⟶ stage X p := TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let k : stage X p ⟶ A.sub := TopCat.ofHom ⟨fun x => ⟨nextStage X p x,x.property⟩,
    (nextStage X p).hom.continuous.subtype_mk _⟩
  have hz : pull M A.inclusion i z.val = 0 := by
    change pull M (j ≫ nextStage X p) i z.val = 0
    rw [pull_comp,show pull M (nextStage X p) i z.val = 0 from z.property,map_zero]
  obtain ⟨b,hb,hbz⟩ := low_primitive M A i z.val hz hd (∐ F) e h
  refine ⟨⟨b,?_⟩,hbz⟩
  change pull M (k ≫ A.inclusion) (i+1) b = 0
  rw [pull_comp,hb,map_zero]

theorem layer_vanish (h : Bounds X M) (p : ℕ) (i : ℤ) (hi : -i < (p : ℤ)) :
    Subsingleton ((complex h).layerH (-p) i) := by
  let L := complex h
  have zero (x : L.layerH (-p) i) : x = 0 := by
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    have hz : L.layerD (-p) i (i-1) rfl z.val = 0 := z.property
    have hd := (layer_comm M X h p i (i-1) rfl z.val).symm
    rw [hz,map_zero] at hd
    obtain ⟨b,hb⟩ := stage_primitive M X p i hi (layerEquiv M X h p i z.val) hd
    obtain ⟨y,rfl⟩ := (layerEquiv M X h p (i+1)).surjective b
    refine ⟨y,(layerEquiv M X h p i).injective (Subtype.ext ?_)⟩
    exact (layer_comm M X h p (i+1) i (by omega) y).trans hb
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

theorem first_quadrant (h : Bounds X M) (r p n : ℤ) (hr : 1 ≤ r) (hn : n < p) :
    Subsingleton ((complex h).E r (-p) (-n)) := by
  let L := complex h
  induction r using Int.inductionOn'  _ 1 with
  | zero =>
    by_cases hp : 0 ≤ p
    · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hp
      obtain ⟨e,_⟩ := FilteredChain.first_page L
      have := layer_vanish M X h k (-n) (by omega)
      exact (e (-k) (-n)).injective.subsingleton
    · exact FilteredChain.page_outside L 1 (-p) (-n) (Or.inr (show 0 < -p by omega))
  | pred r he ih => omega
  | succ r he ih =>
    have := ih he
    obtain ⟨e,_⟩ := FilteredChain.page_step L r (-p) (-n) he
    constructor
    intro x y
    apply e.injective
    obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective (e x)
    obtain ⟨v,hv⟩ := QuotientAddGroup.mk_surjective (e y)
    rw [← hu,← hv,show u = v from Subtype.ext (this.elim u.val v.val)]

open JointTopology.Compare HFiberSystem.Spec HFilteredNatural
variable {a : pairsType.{0,max u v,u}} {X M} {Y : BaseMap.{u}}

theorem abuts (S : Sequence X M a) (hs : S.src = sourceMap X) : Abuts S := by
  refine ⟨first_quadrant M X S.h, ?_, totalIso M X, ?_, ?_⟩
  · rw [hs]
    exact fun _ => rfl
  · rw [hs]
    exact fun i z => ⟨onCycles M (sourceMap X) i z,rfl,rfl⟩
  · rw [hs]
    exact total_kernel M X S.h

def filteredPull (h : Bounds X M) (k : Bounds Y M) (G : P X ⟶ P Y)
    (m : ∀ n, Set.MapsTo G (pathProj X.s ⁻¹' skeletonLT X.B n)
      (pathProj Y.s ⁻¹' skeletonLT Y.B n)) :
    (complex k).FilteredMap (complex h) where
  f := pull M G
  comm i j _ z := pull_delta M G i j z
  filtered := by
    intro p i z hz
    let f : stage X (-p) ⟶ stage Y (-p) := TopCat.ofHom
      ⟨fun x => ⟨G x.val,m _ x.property⟩,
       (G.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
    change pull M (inclStage Y (-p)) i z = 0 at hz
    change pull M (inclStage X (-p)) i (pull M G i z) = 0
    rw [← pull_comp,show inclStage X (-p) ≫ G = f ≫ inclStage Y (-p) from rfl,
      pull_comp,hz,map_zero]


section PageLaws
variable {C D E : FilteredChain.{u}}

def Represents (g : C.FilteredMap D) (t : ∀ r p i, C.E r p i →+ D.E r p i) : Prop :=
  ∀ r p i (z : C.Z r p i),
    t r p i (QuotientAddGroup.mk z) = QuotientAddGroup.mk (g.onZ r p i z)

lemma page_ext {g k : C.FilteredMap D} {t w : ∀ r p i, C.E r p i →+ D.E r p i}
    (ht : Represents g t) (hw : Represents k w) (p i : ℤ)
    (h : ∀ z, t 2 p i z = w 2 p i z) (r : ℤ) (hr : 2 ≤ r) :
    ∀ z, t r p i z = w r p i z := by
  induction r using Int.inductionOn' _ 2 with
  | zero => exact h
  | pred r he _ => omega
  | succ r he ih =>
    intro z
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [ht,hw]
    obtain ⟨e,heq⟩ := FilteredChain.page_step D r p i (by omega)
    obtain ⟨y,hy,ey⟩ := heq (g.onZ (r+1) p i x)
    obtain ⟨z,hz,ez⟩ := heq (k.onZ (r+1) p i x)
    apply e.injective
    rw [← ey,← ez]
    have a := ih he (QuotientAddGroup.mk (C.forgetStep r p i x))
    rw [ht,hw] at a
    have b : y = z := Subtype.ext (hy.trans (a.trans hz.symm))
    rw [b]

def idMap (C : FilteredChain.{u}) : C.FilteredMap C where
  f _ := AddMonoidHom.id _
  comm _ _ _ _ := rfl
  filtered _ _ := le_rfl

def thenMap (g : C.FilteredMap D) (k : D.FilteredMap E) : C.FilteredMap E where
  f i := (k.f i).comp (g.f i)
  comm i j h z := by simp only [AddMonoidHom.comp_apply,g.comm,k.comm]
  filtered p i _ hz := k.filtered p i (g.filtered p i hz)

lemma Represents.comp {g : C.FilteredMap D} {k : D.FilteredMap E}
    {t : ∀ r p i, C.E r p i →+ D.E r p i} {w : ∀ r p i, D.E r p i →+ E.E r p i}
    (ht : Represents g t) (hw : Represents k w) :
    Represents (thenMap g k) (fun r p i => (w r p i).comp (t r p i)) := by
  intro r p i x
  rw [AddMonoidHom.comp_apply,ht,hw]
  rfl

end PageLaws

section Triple
open C4_3 HAttachBoundary
open Incidence.Splitting (proj)
variable (X : BaseMap.{u}) (q : ℤ) (p : ℕ)
/-- Evaluating the dual triple on a lift of a relative chain gives the
coboundary of an extension, up to the coboundary coming from the section
one degree lower. The latter is essential for nonclosed chain lifts. -/
theorem triple_value (d : row X.s q (p+1) ⟶ row X.s q p) (hd : Triple X.s q p d)
    (z : (row X.s q p).X₂ →ₗ[ℤ] M)
    (u : (row X.s q (p+1)).X₂ →ₗ[ℤ] M)
    (v : (K.obj (layer X.s (p+1)).space).X (deg q p) →ₗ[ℤ] M)
    (hz : ∀ x, z (proj (layer X.s p) (deg q p) x) =
      v ((K.map (inclusionStage X.s p)).f (deg q p) x))
    (hu : ∀ x, u (proj (layer X.s (p+1)) (deg q p + 1) x) =
      v ((K.obj (layer X.s (p+1)).space).d (deg q p + 1) (deg q p) x)) :
    ∃ b : (relC (layer X.s (p+1))).X (deg q p) →ₗ[ℤ] M,
      ∀ x, u x = z (d.τ₂ x) + b ((relC (layer X.s (p+1))).d (deg q p+1) (deg q p) x) := by
  obtain ⟨l,k,c,hl,_,hc,hd⟩ := hd
  refine ⟨v.comp k.hom,fun x => ?_⟩
  let j := deg q p
  let Q := layer X.s (p+1)
  have h : (K.obj Q.space).d (j+1) j (l x) - k ((relC Q).d (j+1) j x) =
      (K.map (inclusionStage X.s p)).f j (c x) := CategoryTheory.congr_fun hc x
  have e := congrArg v h
  rw [map_sub,← hz,← hu,← ModuleCat.comp_apply,hl,ModuleCat.id_apply] at e
  rw [hd,ModuleCat.comp_apply]
  exact sub_eq_iff_eq_add.mp e
end Triple

section Relative
variable (X : BaseMap.{u}) (M : Type v) [AddCommGroup M] (p : ℕ)
def subStage : (layer X.s p).sub ⟶ stage X p :=
  TopCat.ofHom ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def enterStage : stage X p ⟶ (layer X.s p).sub :=
  TopCat.ofHom ⟨fun x => ⟨nextStage X p x,x.property⟩,
    (nextStage X p).hom.continuous.subtype_mk _⟩

abbrev dualLayer (i : ℤ) := (relC (layer X.s p)).X (-i) →ₗ[ℤ] M

def evaluateRelative (i : ℤ) : dualLayer X M p i →+ relativeCo M X p i :=
  let A := layer X.s p
  let π := projection K A
  let f : dualLayer X M p i →+ Co M A.space i :=
    { toFun := fun b => b.comp (π.f (-i)).hom
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  f.codRestrict _ fun b => by
    change pull M (enterStage X p ≫ A.inclusion) i (f b) = 0
    rw [pull_comp]
    suffices pull M A.inclusion i (f b) = 0 by rw [this,map_zero]
    ext x
    change b (π.f (-i) ((inclusion K A).f (-i) x)) = 0
    have h : (inclusion K A).f (-i) ≫ π.f (-i) = 0 :=
      congrArg (fun t => t.f (-i)) (show inclusion K A ≫ π = 0 by simp [π])
    rw [← ModuleCat.comp_apply,h]
    exact map_zero b

lemma eval_bijective (i : ℤ) : Function.Bijective (evaluateRelative X M p i) := by
  let A := layer X.s p
  constructor
  · intro b c h
    ext z
    have hs := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ A (-i)
    have : Epi ((projection K A).f (-i)) := hs.epi_g
    obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp this z
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  · intro z
    have hz : pull M A.inclusion i z.val = 0 := by
      change pull M (subStage X p ≫ nextStage X p) i z.val = 0
      rw [pull_comp,show pull M (nextStage X p) i z.val = 0 from z.property,map_zero]
    obtain ⟨b,hb⟩ := descend M A i z.val hz
    exact ⟨b,Subtype.ext (LinearMap.ext hb)⟩

def layerDualIso (h : Bounds X M) (i : ℤ) :
    (complex h).layer (-p) i ≃+ dualLayer X M p i :=
  (layerEquiv M X h p i).trans (AddEquiv.ofBijective _ (eval_bijective X M p i)).symm

lemma layerDual_eval (h : Bounds X M) (i : ℤ) (z : (complex h).layer (-p) i)
    (x : (absC (layer X.s p).space).X (-i)) :
    layerDualIso X M p h i z ((projection K (layer X.s p)).f (-i) x) =
      (layerEquiv M X h p i z).val x := by
  let e := AddEquiv.ofBijective _ (eval_bijective X M p i)
  exact DFunLike.congr_fun (congrArg Subtype.val (e.apply_symm_apply (layerEquiv M X h p i z))) x

lemma layerDual_comm (h : Bounds X M) (i j : ℤ) (e : j = i-1)
    (z : (complex h).layer (-p) i) (x : (relC (layer X.s p)).X (-j)) :
    layerDualIso X M p h j ((complex h).layerD (-p) i j e z) x =
      layerDualIso X M p h i z ((relC (layer X.s p)).d (-j) (-i) x) := by
  let A := layer X.s p
  have hs := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ A (-j)
  have : Epi ((projection K A).f (-j)) := hs.epi_g
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp this x
  rw [layerDual_eval,layer_comm,← ModuleCat.comp_apply,(projection K A).comm,ModuleCat.comp_apply,
    layerDual_eval]
  rfl
end Relative

section Window
open private compareQuotients from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPageHomology
open FilteredChain
lemma layer_window {R : Type} [CommRing R] (L : FilteredChain.{u}) (p i : ℤ) (W : ShortComplex (ModuleCat.{u} R))
    (f : L.layer p (i+1) ≃+ W.X₁) (g : L.layer p i ≃+ W.X₂)
    (k : L.layer p (i-1) ≃+ W.X₃)
    (hf : ∀ z, g (L.layerD p (i+1) i (by omega) z) = W.f (f z))
    (hg : ∀ z, k (L.layerD p i (i-1) rfl z) = W.g (g z)) :
    ∃ e : L.layerH p i ≃+ W.homology,
      ∀ z : (L.layerD p i (i-1) rfl).ker,
        W.homologyι (e (QuotientAddGroup.mk z)) = W.pOpcycles (g z.val) := by
  let Z := (L.layerD p i (i-1) rfl).ker
  let B := (L.layerD p (i+1) i (by omega)).range.comap Z.subtype
  let l : Z →+ W.g.hom.ker := (g.toAddMonoidHom.comp Z.subtype).codRestrict _ fun z => by
    change W.g (g z.val) = 0
    rw [← hg,show L.layerD p i (i-1) rfl z.val = 0 from z.property,map_zero]
  have sur : Function.Surjective l := by
    intro z
    obtain ⟨x,hx⟩ := g.surjective z.val
    have hz : x ∈ Z := by
      apply AddMonoidHom.mem_ker.mpr
      apply k.injective
      rw [hg,hx,map_zero]
      exact z.property
    exact ⟨⟨x,hz⟩,Subtype.ext hx⟩
  have test (x : Z) : l x ∈ W.moduleCatToCycles.range.toAddSubgroup ↔ x ∈ B := by
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := f.surjective y
      refine ⟨z,g.injective ?_⟩
      rw [hf]
      exact congrArg Subtype.val hy
    · rintro ⟨z,hz⟩
      exact ⟨f z,Subtype.ext ((hf z).symm.trans (congrArg g hz))⟩
  obtain ⟨e,he⟩ := compareQuotients B _ l sur test
  refine ⟨e.trans W.moduleCatHomologyIso.symm.toLinearEquiv.toAddEquiv,fun z => ?_⟩
  rw [AddEquiv.trans_apply,← he]
  change W.homologyι (W.moduleCatHomologyIso.inv (W.moduleCatLeftHomologyData.π (l z))) = _
  have aux : W.moduleCatLeftHomologyData.π ≫ W.moduleCatHomologyIso.inv ≫ W.homologyι =
      W.moduleCatLeftHomologyData.i ≫ W.pOpcycles := by
    rw [← Category.assoc,← ShortComplex.moduleCatCyclesIso_inv_π,Category.assoc,
      ShortComplex.homology_π_ι,← Category.assoc,ShortComplex.moduleCatCyclesIso_inv_iCycles]
  exact CategoryTheory.congr_fun aux (l z)
end Window

section PageOne
open P202Specs.CohomologyPairs C4_3
variable (X : BaseMap.{u}) (M : Type v) [AddCommGroup M] (p : ℕ)
abbrev panel (i : ℤ) :=
  ((dualFunctor ℤ M).mapShortComplex).obj
    (((shortComplexFunctor' (ModuleCat.{u} ℤ) (.down ℤ) (-(i-1)) (-i) (-(i+1))).obj
      (relC (layer X.s p))).op)

lemma page_one (h : Bounds X M) (i : ℤ) :
    ∃ e : (complex h).E 1 (-p) i ≃+ (panel X M p i).homology,
      ∀ x : (complex h).Z 1 (-p) i,
        (panel X M p i).homologyι (e (QuotientAddGroup.mk x)) =
          (panel X M p i).pOpcycles (layerDualIso X M p h i ((complex h).layerRep (-p) i x)) := by
  obtain ⟨a,_,ha,_⟩ := FilteredChain.first_page (complex h)
  obtain ⟨b,hb⟩ := layer_window (complex h) (-p) i (panel X M p i)
    (layerDualIso X M p h (i+1)) (layerDualIso X M p h i) (layerDualIso X M p h (i-1))
    (fun z => LinearMap.ext (layerDual_comm X M p h (i+1) i (by omega) z))
    (fun z => LinearMap.ext (layerDual_comm X M p h i (i-1) rfl z))
  refine ⟨(a (-p) i).trans b,fun x => ?_⟩
  obtain ⟨z,hz,he⟩ := ha (-p) i x
  rw [AddEquiv.trans_apply,← he,hb,hz]
  rfl
end PageOne

section Align
open C4_3 HAttachBoundary P202Specs.CohomologyPairs
open Incidence.Splitting (proj)
variable (X : BaseMap.{u}) (M : Type v) [AddCommGroup M] (p : ℕ)

abbrev block (l j r : ℤ) :=
  ((dualFunctor ℤ M).mapShortComplex).obj
    (((shortComplexFunctor' (ModuleCat.{u} ℤ) (.down ℤ) l j r).obj
      (relC (layer X.s p))).op)

def atDegree {i j : ℤ} (e : j = -i) (z : Co M (P X) i) :
    (K.obj (P X)).X j →ₗ[ℤ] M := e.symm ▸ z

def intoP : (layer X.s p).space ⟶ P X := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

lemma read_page (h : Bounds X M) (i l j r : ℤ)
    (el : l = -(i-1)) (ej : j = -i) (er : r = -(i+1)) :
    ∃ e : (complex h).E 1 (-p) i ≃+ (block X M p l j r).homology,
      ∀ x : (complex h).Z 1 (-p) i,
        ∃ z : (relC (layer X.s p)).X j →ₗ[ℤ] M,
          (∀ y, z (proj (layer X.s p) j y) =
            atDegree X M ej x.val ((K.map (intoP X p)).f j y)) ∧
          (block X M p l j r).homologyι (e (QuotientAddGroup.mk x)) =
            (block X M p l j r).pOpcycles z := by
  subst l j r
  obtain ⟨e,he⟩ := page_one X M p h i
  refine ⟨e,fun x => ⟨layerDualIso X M p h i ((complex h).layerRep (-p) i x),?_,he x⟩⟩
  exact fun y => layerDual_eval X M p h i ((complex h).layerRep (-p) i x) y

lemma eval_delta {i k j l : ℤ} (ej : j = -i) (el : l = -k)
    (z : Co M (P X) i) (y : (absC (P X)).X l) :
    atDegree X M el (delta M (P X) i k z) y =
      atDegree X M ej z ((absC (P X)).d l j y) := by
  subst j l
  rfl

lemma pmap {R : Type} [CommRing R] {A B : ShortComplex (ModuleCat.{u} R)}
    (d : A ⟶ B) (x : A.homology) (z : A.X₂) (hz : A.homologyι x = A.pOpcycles z) :
    B.homologyι (ShortComplex.homologyMap d x) = B.pOpcycles (d.τ₂ z) := by
  rw [← ModuleCat.comp_apply,ShortComplex.homologyι_naturality,ModuleCat.comp_apply,hz,
    ← ModuleCat.comp_apply,ShortComplex.p_opcyclesMap,ModuleCat.comp_apply]

abbrev rowDual (q : ℤ) :=
  ((dualFunctor ℤ M).mapShortComplex).obj (row X.s q p).op

variable (h : Bounds X M) (q : ℤ)

abbrev one (p : ℕ) := (complex h).E 1 (-p) (-(deg q p))
def step (p : ℕ) : one X M h q p →+ one X M h q (p+1) :=
  (complex h).differential 1 (-p) (-(deg q p)) (-(p+1 : ℕ)) (-(deg q (p+1)))
    (by omega) (by rw [C4_3.deg]; omega)

abbrev ChartFamily := ∀ p, one X M h q p ≃+ (rowDual X M p q).homology

def Reads (e : ChartFamily X M h q) : Prop :=
  ∀ (p : ℕ) (x : (complex h).Z 1 (-p) (-(deg q p))),
    ∃ z : (relC (layer X.s p)).X (deg q p) →ₗ[ℤ] M,
      (∀ y, z (proj (layer X.s p) (deg q p) y) =
        atDegree X M (show deg q p = - -deg q p by omega) x.val
          ((K.map (intoP X p)).f (deg q p) y)) ∧
      (rowDual X M p q).homologyι (e p (QuotientAddGroup.mk x)) =
        (rowDual X M p q).pOpcycles z

theorem row_comparison :
    ∃ e : ∀ p, one X M h q p ≃+ (rowDual X M p q).homology,
      Reads X M h q e ∧ ∀ p (d : row X.s q (p+1) ⟶ row X.s q p), Triple X.s q p d →
        ∀ z, e (p+1) (step X M h q p z) = (cohCoeff M).map d.op (e p z) := by
  choose e he using fun p : ℕ => read_page X M p h (-(deg q p))
    (deg q p+1) (deg q p) (deg q p-1) (by omega) (by omega) (by omega)
  refine ⟨e,he,?_⟩
  intro p d hd z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  let j := deg q p
  let l := deg q (p+1)
  let y := (complex h).cycleD 1 (-p) (-j) (-(p+1 : ℕ)) (-l) (by omega)
    (by dsimp [l,j]; rw [C4_3.deg]; omega) x
  obtain ⟨u,hu,eu⟩ := he p x
  obtain ⟨w,hw,ew⟩ := he (p+1) y
  let V := atDegree X M (show j = - -j by omega) x.val
  let v := V.comp ((K.map (intoP X (p+1))).f j).hom
  have hv (a) : u (proj (layer X.s p) j a) =
      v ((K.map (inclusionStage X.s p)).f j a) := by
    rw [hu]
    change V ((K.map (intoP X p)).f j a) = V ((K.map (intoP X (p+1))).f j
      ((K.map (inclusionStage X.s p)).f j a))
    rw [← ModuleCat.comp_apply,← comp_f,← K.map_comp]
    rfl
  have hw' (a) : w (proj (layer X.s (p+1)) l a) =
      v ((K.obj (layer X.s (p+1)).space).d l j a) := by
    rw [hw]
    change atDegree X M (show l = - -l by omega) (delta M (P X) (-j) (-l) x.val)
      ((K.map (intoP X (p+1))).f l a) = V ((K.map (intoP X (p+1))).f j _)
    rw [eval_delta X M (show j = - -j by omega)]
    exact congrArg V (CategoryTheory.congr_fun ((K.map (intoP X (p+1))).comm l j) a)
  obtain ⟨b,hb⟩ := triple_value X q p d hd u w v hv hw'
  let A := rowDual X M p q
  let B := rowDual X M (p+1) q
  let D : A ⟶ B := (dualFunctor ℤ M).mapShortComplex.map (ShortComplex.opMap d)
  apply (ModuleCat.mono_iff_injective B.homologyι).mp inferInstance
  change B.homologyι (e (p+1) (QuotientAddGroup.mk y)) =
    B.homologyι (ShortComplex.homologyMap D (e p (QuotientAddGroup.mk x)))
  rw [ew,pmap D _ u eu]
  apply (B.moduleCat_pOpcycles_eq_iff w (D.τ₂ u)).mpr
  have lift (m : ℤ) (hm : m = j) :
      ∃ a : (relC (layer X.s (p+1))).X m →ₗ[ℤ] M,
        ∀ x, a ((relC (layer X.s (p+1))).d (j+1) m x) = w x - u (d.τ₂ x) := by
    subst m
    refine ⟨b,fun x => ?_⟩
    exact (sub_eq_iff_eq_add.mpr ((hb x).trans (add_comm _ _))).symm
  obtain ⟨a,ha⟩ := lift (j+1-1) (by omega)
  exact ⟨a,LinearMap.ext ha⟩
end Align

section RowMap
open C4_3 P202Specs.CohomologyPairs
open Incidence.Splitting (proj)

variable (X : BaseMap.{u}) (M : Type v) [AddCommGroup M] (h : Bounds X M) (q : ℤ)
variable {X M h q} {Y : BaseMap.{u}} {k : Bounds Y M}

lemma atDegree_pull (G : P X ⟶ P Y) {i j : ℤ} (ej : j = -i) (z : Co M (P Y) i)
    (y : (K.obj (P X)).X j) :
    atDegree X M ej (pull M G i z) y = atDegree Y M ej z ((K.map G).f j y) := by
  subst j
  rfl

theorem row_map {e : ChartFamily X M h q} {a : ChartFamily Y M k q}
    (he : Reads X M h q e) (ha : Reads Y M k q a)
    (G : P X ⟶ P Y) (g : (complex k).FilteredMap (complex h))
    (hg : ∀ i, g.f i = pull M G i)
    {m : ∀ r p i, (complex k).E r p i →+ (complex h).E r p i} (hm : Represents g m)
    (p : ℕ) (F : layer X.s p ⟶ layer Y.s p)
    (hf : F.map ≫ intoP Y p = intoP X p ≫ G) (x : one Y M k q p) :
    e p (m 1 (-p) (-(deg q p)) x) =
      (cohCoeff M).map ((win (deg q p)).map (relativeMap K F)).op (a p x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  let j := deg q p
  let f := (win j).map (relativeMap K F)
  let D := (dualFunctor ℤ M).mapShortComplex.map (ShortComplex.opMap f)
  let A := rowDual Y M p q
  let B := rowDual X M p q
  obtain ⟨v,hv,ev⟩ := ha p z
  obtain ⟨u,hu,eu⟩ := he p (g.onZ 1 (-p) (-j) z)
  rw [hm]
  apply (ModuleCat.mono_iff_injective B.homologyι).mp inferInstance
  rw [eu]
  refine Eq.trans ?_ (pmap D _ v ev).symm
  apply congrArg (fun w => B.pOpcycles w)
  apply LinearMap.ext
  intro y
  have hs := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ (layer X.s p) j
  have : Epi (proj (layer X.s p) j) := hs.epi_g
  obtain ⟨t,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp this y
  have r : (relativeMap K F).f j (proj (layer X.s p) j t) =
      proj (layer Y.s p) j ((K.map F.map).f j t) :=
    CategoryTheory.congr_fun (congrArg (fun l => l.f j) (projection_map K F)) t
  change u (proj (layer X.s p) j t) = v ((relativeMap K F).f j (proj (layer X.s p) j t))
  rw [r,hu,hv]
  change atDegree X M (show j = - -j by omega) (g.f (-j) z.val) _ = _
  rw [hg]
  refine Eq.trans (atDegree_pull G (show j = - -j by omega) z.val
    ((K.map (intoP X p)).f j t)) ?_
  apply congrArg (atDegree Y M (show j = - -j by omega) z.val)
  exact CategoryTheory.congr_fun (congrArg (fun l => l.f j)
    (show K.map (intoP X p) ≫ K.map G = K.map F.map ≫ K.map (intoP Y p) by
      rw [← K.map_comp,← K.map_comp,hf])) t
end RowMap

section SignedRows
open C4_3 HAttachBoundary CategoryTheory.Limits
variable (S : Sequence X M a)

/-- A single orientation in each dimension is used on both source and
target. The chart on the row intertwines d₁ with the dual triple map.
Under the product decomposition it has the signed transport formula. -/
theorem signed_rows (η : ∀ p, Ori p) (hη : ∀ p, Fundamental p (η p)) :
    ∃ L : Maps X.s, Good X.s (fun p _ => η p) L ∧
      ∀ q : ℤ, ∃ (e : ChartFamily X M S.h q)
        (d : ∀ p, row X.s q (p+1) ⟶ row X.s q p),
        Reads X M S.h q e ∧
        (∀ p, Decomposition M X.s q (chart X.s q L) p) ∧
        (∀ p z, e (p+1) (step X M S.h q p z) =
          (cohCoeff M).map (d p).op (e p z)) ∧
        ∀ p (c : Cell X.B (p+1)), ∃ (n : ℕ) (N : Normalization c n) (w : Fin n → ℤ),
          Signs N (η (p+1)) (fun _ => η p) w ∧ Lifts N ∧
            Formula M X.s q (chart X.s q L) d S.U N w := by
  obtain ⟨L,hL,hs⟩ := maps_exist X.s (fun p _ => η p) (fun p _ => hη p)
  refine ⟨L,hL,?_⟩
  intro q
  obtain ⟨d,hd,hf⟩ := differentials.{u,v} X.s (fun p _ => η p)
    (fun p _ => hη p) S.U S.correct q L hL
  obtain ⟨e,he,hc⟩ := row_comparison X M S.h q
  refine ⟨e,d,he,?_,fun p => hc p _ (hd p),?_⟩
  · intro p
    exact assemble M (C4_3.deg q p) (entry X.s q p) (fun c => shifted p (fiber X.s p c))
      (relC (layer X.s p)) (fun c => shiftIso (fiber X.s p c) q p) (L p) (hs p)
  · intro p c
    obtain ⟨n,N,w,sg,lt,formula⟩ := hf p c
    exact ⟨n,N,w,sg,lt,formula M⟩
end SignedRows

section FiberWindow
open CategoryTheory.Limits C4_3 P202Specs.CohomologyPairs Opposite
variable (U : TopCat.{u}) (q : ℕ)
abbrev natWindow := (shortComplexFunctor' (ModuleCat.{u} ℤ) (.down ℕ) (q+1) q (q-1)).obj
  (P202Specs.SingularChains.complex ℤ ℤ U)

lemma boundary_square :
    (absC U).d ((q : ℤ)+1) q ≫ (ordinaryNonnegativeIso ℤ ℤ U q).hom =
      (ordinaryNonnegativeIso ℤ ℤ U (q+1)).hom ≫
        (P202Specs.SingularChains.complex ℤ ℤ U).d (q+1) q := by
  rw [← P202.SingularChains.ordinary_boundary, Iso.hom_inv_id_assoc]
  rfl

def third : ((win (q : ℤ)).obj (absC U)).X₃ ⟶ (natWindow U q).X₃ :=
  match q with
  | 0 => 0
  | n+1 => ((absC U).XIsoOfEq (show ((n+1 : ℕ) : ℤ)-1 = n by omega)).hom ≫
        (ordinaryNonnegativeIso ℤ ℤ U n).hom

def toNatWindow : (win (q : ℤ)).obj (absC U) ⟶ natWindow U q where
  τ₁ := (ordinaryNonnegativeIso ℤ ℤ U (q+1)).hom
  τ₂ := (ordinaryNonnegativeIso ℤ ℤ U q).hom
  τ₃ := third U q
  comm₁₂ := (boundary_square U q).symm
  comm₂₃ := by
    cases q with
    | zero =>
      change _ ≫ (P202Specs.SingularChains.complex ℤ ℤ U).d 0 0 = _ ≫ 0
      rw [HomologicalComplex.shape _ _ _ (by simp),comp_zero,comp_zero]
    | succ n =>
      change _ ≫ (P202Specs.SingularChains.complex ℤ ℤ U).d (n+1) n =
        (absC U).d ((n+1 : ℕ) : ℤ) (((n+1 : ℕ) : ℤ)-1) ≫ _ ≫ _
      rw [← boundary_square,← Category.assoc, d_comp_XIsoOfEq_hom]
      rfl

variable (M : Type v) [AddCommGroup M]
abbrev coNat := ((dualFunctor ℤ M).mapShortComplex).obj (natWindow U q).op
abbrev coInt := ((dualFunctor ℤ M).mapShortComplex).obj ((win (q : ℤ)).obj (absC U)).op

lemma dual_iso :
    IsIso ((cohCoeff M).map (toNatWindow U q).op) := by
  let L := dualFunctor.{0,v,u} ℤ M
  let f : coNat U q M ⟶ coInt U q M := L.mapShortComplex.map (ShortComplex.opMap (toNatWindow U q))
  change IsIso (ShortComplex.homologyMap f)
  have : Epi f.τ₁ := by
    change Epi (L.map (third U q).op)
    cases q with
    | zero =>
      have hz := P202.SingularChains.ordinary_negative_chains ℤ ℤ U (-1) (by omega)
      have hz' : IsZero (L.obj (op ((absC U).X (-1)))) := L.map_isZero hz.op
      exact hz'.epi _
    | succ n =>
      let i := ((absC U).XIsoOfEq (show ((n+1 : ℕ) : ℤ)-1 = n by omega)) ≪≫
        ordinaryNonnegativeIso ℤ ℤ U n
      exact inferInstanceAs (Epi (L.mapIso i.op).hom)
  have : IsIso f.τ₂ := by
    exact (L.mapIso (ordinaryNonnegativeIso ℤ ℤ U q).op).isIso_hom
  have : Mono f.τ₃ := by
    exact inferInstanceAs (Mono (L.mapIso (ordinaryNonnegativeIso ℤ ℤ U (q+1)).op).hom)
  exact (ShortComplex.quasiIso_iff f).mp (ShortComplex.quasiIso_of_epi_of_isIso_of_mono f)

abbrev winNat := shortComplexFunctor' (ModuleCat.{u} ℤ) (.down ℕ) (q+1) q (q-1)

lemma nat_functor :
    (chainFunctor.{0,0,u} ℤ ℤ ⋙ winNat q).op ⋙ cohCoeff M = D M q := by
  unfold winNat
  have e : (ComplexShape.down ℕ).next q = q-1 := by cases q <;> simp
  have b : (ComplexShape.down ℕ).prev q = q+1 := by simp
  rw [← e,← b]
  rfl

lemma window_square {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (cohCoeff M).map ((toNatWindow Y q).op) ≫
      (cohCoeff M).map ((win q).map (K.map f)).op =
    (cohCoeff M).map ((winNat q).map ((chainFunctor ℤ ℤ).map f)).op ≫
      (cohCoeff M).map (toNatWindow X q).op := by
  rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp]
  apply C4_3.Equivalent.coh
  refine ⟨0,0,?_⟩
  rw [zero_comp,comp_zero,add_zero,sub_eq_zero]
  change (K.map f).f (q : ℤ) ≫ (ordinaryNonnegativeIso ℤ ℤ Y q).hom =
    (ordinaryNonnegativeIso ℤ ℤ X q).hom ≫ ((chainFunctor ℤ ℤ).map f).f q
  let m := (chainFunctor ℤ ℤ).map f
  change (extendMap m (degreeEmbedding 0)).f (q : ℤ) ≫ _ = _
  rw [extendMap_f m _ (show (degreeEmbedding 0).f q = (q : ℤ) by change (0 : ℤ)+q = q; omega)]
  simp only [ordinaryNonnegativeIso,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

/-- Natural in the fiber, including the degree-zero truncation. -/
def fiberWindowIso : D.{u,v} M q ≅ (K ⋙ win q).op ⋙ cohCoeff M := by
  rw [← nat_functor]
  exact NatIso.ofComponents
    (fun X => by
      have := dual_iso X.unop q M
      exact asIso ((cohCoeff M).map (toNatWindow X.unop q).op))
    (fun f => (window_square q M f.unop).symm)
end FiberWindow

section Coordinates
open CategoryTheory.Limits C4_3 Opposite
lemma productCoordinates {R : Type} [CommRing R] {I : Type u}
    (A : ModuleCat.{max u v} R) (B C : I → ModuleCat.{max u v} R)
    (f : ∀ c, A ⟶ B c) (i : ∀ c, B c ≅ C c) [IsIso (Pi.lift f)] :
    ∃ e : A ≃+ (∀ c, C c), ∀ x c, e x c = (i c).hom (f c x) := by
  let e := asIso (Pi.lift f) ≪≫ Pi.mapIso i ≪≫ ModuleCat.piIsoPi.{0,u,v} C
  refine ⟨e.toLinearEquiv.toAddEquiv,fun x c => ?_⟩
  have eq : e.hom ≫ ModuleCat.ofHom (LinearMap.proj c : (∀ c, C c) →ₗ[R] C c) =
      f c ≫ (i c).hom := by
    simp [e,ModuleCat.piIsoPi_hom_ker_subtype]
  exact CategoryTheory.congr_fun eq x

variable (X : BaseMap.{u}) (M : Type v) [AddCommGroup M] (q p : ℕ)
abbrev fiberGroup (c : Cell X.B p) := (D M q).obj (op (fiber X.s p c))

lemma cellCoordinates (F : Charts X.s q) (h : Decomposition M X.s q F p) :
    ∃ e : (cohCoeff M).obj (op (row X.s q p)) ≃+ (∀ c, fiberGroup X M q p c),
      ∀ x c, e x c = (fiberWindowIso q M).inv.app (op (fiber X.s p c))
        ((cohCoeff M).map (F p c).op x) := by
  let A := (cohCoeff M).obj (op (row X.s q p))
  let B := fun c => (cohCoeff M).obj (op (entry X.s q p c))
  let f : ∀ c, A ⟶ B c := fun c => (cohCoeff M).map (F p c).op
  let i : ∀ c, B c ≅ fiberGroup X M q p c :=
    fun c => (fiberWindowIso q M).symm.app (op (fiber X.s p c))
  have : IsIso (Pi.lift f) := h.2
  exact productCoordinates A B (fiberGroup X M q p) f i
end Coordinates

open JointTopology.LocalSystems JointTopology.LocalHomology
variable {Z : BaseMap.{u}}
abbrev coeffSystem (S : Sequence X M a) (q : ℕ) := localSystem (X := X) (S.act q)
abbrev Coeff (S : Sequence X M a) (T : Sequence Y M a) (f : Square X Y) (q : ℕ) :=
  pullback (baseArrow f).map (coeffSystem T q) ⟶ coeffSystem S q
def FiberPull {S : Sequence X M a} {T : Sequence Y M a} {f : Square X Y} {q : ℕ}
    (b : Coeff S T f q) : Prop :=
  ∀ x, ∃ F : C(hofib X.s x,hofib Y.s (f.b x)),
    (∀ y, F y = image X.s Y.s f.e f.b f.comm y) ∧
    b.app ⟨x⟩ = (D M q).map (TopCat.ofHom F).op

variable {S : Sequence X M a} {T : Sequence Y M a} {R : Sequence Z M a}
    {f : Square X Y} {g : Square Y Z} {q : ℕ}

lemma fiber_id (b : Coeff S S (ident X) q) (hb : FiberPull (S := S) (T := S) (f := ident X) b) :
    contra a (L := coeffSystem S q) (K := coeffSystem S q) (baseArrow (ident X)) b = 𝟙 _ := by
  have he : b = (unitIso (coeffSystem S q)).inv := by
    apply NatTrans.ext
    funext x
    obtain ⟨F,hF,hb'⟩ := hb x.as
    have hi : TopCat.ofHom F = 𝟙 (TopCat.of (hofib X.s x.as)) := by
      apply TopCat.ext
      intro y
      exact hF y
    rw [hb',hi]
    exact (D M q).map_id _
  rw [he]
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext (a (basePair X) (coeffSystem S q) n).1.2.2.2.2.2)

lemma contra_comp {P Q R : Pair.{u}} {L : integral.{v,u} P.space}
    {J : integral.{v,u} Q.space} {N : integral.{v,u} R.space}
    (r : pairsType.{0,v,u}) (f : P ⟶ Q) (g : Q ⟶ R)
    (b : pullback f.map J ⟶ L) (c : pullback g.map N ⟶ J) :
    contra r g c ≫ contra r f b = contra r (f ≫ g) (K := N)
      ((compIso f.map g.map N).inv ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom) c ≫ b) := by
  ext m : 1
  exact ModuleCat.hom_ext (LinearMap.ext ((((r P L m).2 (B := J) f).2 b).2 (E := N) g c))

lemma fiber_comp (b : Coeff S T f q) (c : Coeff T R g q) (d : Coeff S R (compose f g) q)
    (hb : FiberPull (S := S) (T := T) (f := f) b)
    (hc : FiberPull (S := T) (T := R) (f := g) c)
    (hd : FiberPull (S := S) (T := R) (f := compose f g) d) :
    contra a (L := coeffSystem S q) (K := coeffSystem R q) (baseArrow (compose f g)) d =
      contra a (L := coeffSystem T q) (K := coeffSystem R q) (baseArrow g) c ≫ contra a (L := coeffSystem S q) (K := coeffSystem T q) (baseArrow f) b := by
  let B := baseArrow f
  let C := baseArrow g
  let l := coeffSystem R q
  refine Eq.trans ?_ (contra_comp (L := coeffSystem S q) (J := coeffSystem T q)
    (N := coeffSystem R q) a B C b c).symm
  apply congrArg (contra a (L := coeffSystem S q) (K := coeffSystem R q) (B ≫ C))
  ·
    apply NatTrans.ext
    funext x
    obtain ⟨U,hU,hb'⟩ := hb x.as
    obtain ⟨V,hV,hc'⟩ := hc (f.b x.as)
    obtain ⟨W,hW,hd'⟩ := hd x.as
    have hw : TopCat.ofHom W = TopCat.ofHom U ≫ TopCat.ofHom V := by
      apply TopCat.ext
      intro y
      exact (hW y).trans ((congrArg V (hU y)).trans (hV _)).symm
    change d.app ⟨x.as⟩ = 𝟙 _ ≫ c.app ⟨f.b x.as⟩ ≫ b.app ⟨x.as⟩
    rw [Category.id_comp,hd',hb',hc']
    exact (congrArg (fun k => (D M q).map (Quiver.Hom.op k)) hw).trans
      ((D M q).map_comp _ _)


lemma ext_positive {s t : Pages S T}
    (h : ∀ p q : ℕ, ∀ z, s 2 (-p) (-(p+q : ℤ)) z = t 2 (-p) (-(p+q : ℤ)) z)
    (p i : ℤ) (z : (complex T.h).E 2 p i) : s 2 p i z = t 2 p i z := by
  by_cases hp : 0 < p
  · exact (FilteredChain.page_outside (complex S.h) 2 p i (Or.inr hp)).elim _ _
  by_cases hi : i ≤ p
  · have he : -(((-p).toNat : ℤ)+((p-i).toNat : ℤ)) = i := by omega
    have H := h (-p).toNat (p-i).toNat
    rw [he,show -((-p).toNat : ℤ) = p by omega] at H
    exact H z
  · have hs := first_quadrant M X S.h 2 (-p) (-i) (by omega) (by omega)
    rw [neg_neg,neg_neg] at hs
    exact hs.elim _ _

variable {s : Second a S.h S.act} {t : Second a T.h T.act} {w : Second a R.h R.act}

lemma natural_id {m : Pages S S} (h : Natural S S (ident X) s s m)
    (r p i : ℤ) (hr : 2 ≤ r) (z) : m r p i z = z := by
  obtain ⟨k,_,hk,hc⟩ := h
  let id : Pages S S := fun _ _ _ => AddMonoidHom.id _
  have hi : Represents (idMap (complex S.h)) id := fun _ _ _ _ => rfl
  refine page_ext (g := k) (t := m) hk hi p i
    (ext_positive (S := S) (T := S) (s := m) (t := id) ?_ p i) r hr z
  intro p q x
  apply (s p q).injective
  obtain ⟨b,hb,he⟩ := hc q
  have e := he p x
  rw [fiber_id (S := S) (q := q) b hb,homologyMap_id] at e
  exact e

lemma natural_comp {m : Pages S T} {l : Pages T R} {o : Pages S R}
    (hf : Natural S T f s t m) (hg : Natural T R g t w l)
    (hfg : Natural S R (compose f g) s w o)
    (r p i : ℤ) (hr : 2 ≤ r) (z) : o r p i z = m r p i (l r p i z) := by
  obtain ⟨j,_,hj,hb⟩ := hf
  obtain ⟨k,_,hk,hc⟩ := hg
  obtain ⟨u,_,hu,hd⟩ := hfg
  have h : Represents (thenMap k j) (fun r p i => (m r p i).comp (l r p i)) :=
    Represents.comp (g := k) (k := j) (t := l) (w := m) hk hj
  refine page_ext (g := u) (t := o) hu h p i
    (ext_positive (S := S) (T := R) (s := o) (t := fun r p i => (m r p i).comp (l r p i)) ?_ p i)
    r hr z
  intro p q x
  apply (s p q).injective
  obtain ⟨b,hb',eb⟩ := hb q
  obtain ⟨c,hc',ec⟩ := hc q
  obtain ⟨d,hd',ed⟩ := hd q
  rw [AddMonoidHom.comp_apply,ed,eb,ec,
    fiber_comp (S := S) (T := T) (R := R) (f := f) (g := g) (q := q) b c d hb' hc' hd',
    homologyMap_comp,ModuleCat.comp_apply]

theorem exists_sequence (a : pairsType.{0,max u v,u}) (M : Type v) [AddCommGroup M]
    (X : BaseMap.{u}) : ∃ S : Sequence X M a, S.src = sourceMap X ∧ Abuts S := by
  obtain ⟨U,hu,h⟩ := HFiberSystem.systems.{u,v} X.s
  let S : Sequence X M a := ⟨bounds M X,@U,hu,fun q => (h M q).2.1,sourceMap X⟩
  exact ⟨S,rfl,abuts S rfl⟩

theorem fiber_transform (S : Sequence X M a) (T : Sequence Y M a) (f : Square X Y) (q : ℕ) :
    ∃ b : Coeff S T f q, FiberPull (S := S) (T := T) (f := f) (q := q) b := by
  obtain ⟨F,_,hf,_,_,hn⟩ := HFiberSystem.natural.{u,v} X.s Y.s f.e f.b f.comm
  let b : Coeff S T f q :=
    { app := fun x => (D M q).map (TopCat.ofHom (F x.as)).op
      naturality := by
        rintro ⟨x⟩ ⟨y⟩ ⟨p⟩
        exact (hn S.U T.U S.correct T.correct M q p).2.symm }
  exact ⟨b,fun x => ⟨F x,hf x,rfl⟩⟩

open HCG C4_2.Spec
def Approximation (f : Square X Y) (G : P X ⟶ P Y) : Prop :=
  ∃ (c : C(X.B,Y.B)) (J : f.b.Homotopy c),
    (∀ n, Set.MapsTo c (skeletonLT X.B n) (skeletonLT Y.B n)) ∧
    HLayerMap.Over X.s Y.s c G.hom ∧
    ∀ x (y : hofib X.s x), G (forgetK y).val =
      (forgetK (move Y.s (J.evalAt x) (image X.s Y.s f.e f.b f.comm y))).val

lemma prepare_pages (hf : filteredType.{u}) (S : Sequence X M a) (T : Sequence Y M a)
    (f : Square X Y) :
    ∃ (G : P X ⟶ P Y) (k : (complex T.h).FilteredMap (complex S.h)) (m : Pages S T),
      Approximation f G ∧
      (∀ z, sourceMap Y (G z) = f.e (sourceMap X z)) ∧
      (∀ i, k.f i = pull M G i) ∧ Represents k m := by
  obtain ⟨⟨c,⟨J⟩⟩,h⟩ := hf X.s Y.s f.e f.b f.comm
  obtain ⟨_,G,_,hg,_,hG,hpt⟩ := h c J
  let k := filteredPull S.h T.h (TopCat.ofHom G) hG
  obtain ⟨m,hm,_⟩ := FilteredChain.differential_natural _ _ k
  refine ⟨TopCat.ofHom G,k,m,⟨c.map,J,c.skeletal,hg,fun x y => (hpt x y).2⟩,
    ?_,fun _ => rfl,hm⟩
  intro z
  let y : hofib X.s (pathProj X.s z) := forgetK.symm ⟨z,rfl⟩
  exact congrArg (pathSource Y.s) (hpt _ y).2

/-- Remaining comparison with the twisted cellular complex, including
the action of the lifted approximation on its cohomology. -/
def LocalComparison (a : pairsType.{0,max u v,u}) : Prop :=
  ∀ (M : Type v) [AddCommGroup M] (S : ∀ X : BaseMap.{u}, Sequence X M a),
    ∃ e : ∀ X, Second a (S X).h (S X).act,
      ∀ {X Y} (f : Square X Y) (G : P X ⟶ P Y)
        (k : (complex (S Y).h).FilteredMap (complex (S X).h)) (m : Pages (S X) (S Y)),
        Approximation f G → (∀ i, k.f i = pull M G i) → Represents k m →
        ∀ q (b : Coeff (S X) (S Y) f q),
          FiberPull (S := S X) (T := S Y) (f := f) (q := q) b →
          ∀ p : ℕ, ∀ z, e X p q (m 2 (-p) (-(p+q : ℤ)) z) =
            homologyMap (contra a (baseArrow f) b) p (e Y p q z)

theorem of_local_comparison (ha : LocalComparison.{u,v} a) :
    result.{u,v} := by
  refine ⟨FilteredChain.bounded_filtrations,a,?_⟩
  intro M inst
  choose S hS using exists_sequence a M
  obtain ⟨e,he⟩ := ha M S
  have ht {X Y} (f : Square X Y) :
      ∃ m, Natural (S X) (S Y) f (e X) (e Y) m := by
    obtain ⟨G,k,m,hg,hs,hk,hm⟩ := prepare_pages HFilteredNatural.filtered (S X) (S Y) f
    refine ⟨m,k,⟨G,?_,hk⟩,hm,?_⟩
    · rw [(hS X).1,(hS Y).1]
      exact hs
    · intro q
      obtain ⟨b,hb⟩ := fiber_transform (S X) (S Y) f q
      exact ⟨b,hb,he f G k m hg hk hm q b hb⟩
  refine ⟨S,e,fun f => (ht f).choose,fun X => (hS X).2,
    fun f => (ht f).choose_spec,?_,?_⟩
  · intro X
    exact natural_id (ht (ident X)).choose_spec
  · intro X Y Z f g
    exact natural_comp (ht f).choose_spec (ht g).choose_spec (ht (compose f g)).choose_spec

end JointTopology.Homotopy.HSerreCo

/-! Page two and the cohomology of a row in nonnegative degrees. -/
namespace JointTopology.Homotopy.HSerreCo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
section SecondPage
open private compareQuotients from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPageHomology
open FilteredChain

lemma second_window {R : Type} [CommRing R] (L : FilteredChain.{u}) (p i : ℤ)
    (W : ShortComplex (ModuleCat.{u} R)) (g : L.E 1 p i ≃+ W.X₂)
    (hz : ∀ z, L.differential 1 p i (p-1) (i-1) rfl rfl z = 0 ↔ W.g (g z) = 0)
    (hb : ∀ z, z ∈ (L.differential 1 (p+1) (i+1) p i (by omega) (by omega)).range ↔
      g z ∈ W.f.hom.range) :
    ∃ e : L.E 2 p i ≃+ W.homology,
      ∀ z : L.Z 2 p i,
        W.homologyι (e (QuotientAddGroup.mk z)) =
          W.pOpcycles (g (QuotientAddGroup.mk (L.forgetStep 1 p i z))) := by
  let Z := (L.differential 1 p i (p-1) (i-1) rfl rfl).ker
  let B := (L.differential 1 (p+1) (i+1) p i (by omega) (by omega)).range.comap Z.subtype
  let l : Z →+ W.g.hom.ker := (g.toAddMonoidHom.comp Z.subtype).codRestrict _ fun z =>
    (hz z.val).mp z.property
  have sur : Function.Surjective l := by
    intro z
    obtain ⟨x,hx⟩ := g.surjective z.val
    refine ⟨⟨x,(hz x).mpr ?_⟩,Subtype.ext hx⟩
    rw [hx]
    exact z.property
  have test (x : Z) : l x ∈ W.moduleCatToCycles.range.toAddSubgroup ↔ x ∈ B := by
    rw [show x ∈ B ↔ g x.val ∈ W.f.hom.range from hb x.val]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,congrArg Subtype.val hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,Subtype.ext hy⟩
  obtain ⟨e,he⟩ := compareQuotients B _ l sur test
  obtain ⟨d,hd⟩ := page_step L 1 p i le_rfl
  refine ⟨d.trans (e.trans W.moduleCatHomologyIso.symm.toLinearEquiv.toAddEquiv),fun z => ?_⟩
  obtain ⟨c,hc,ec⟩ := hd z
  erw [AddEquiv.trans_apply,← ec,AddEquiv.trans_apply,← he,← hc]
  change W.homologyι (W.moduleCatHomologyIso.inv (W.moduleCatLeftHomologyData.π (l c))) = _
  have aux : W.moduleCatLeftHomologyData.π ≫ W.moduleCatHomologyIso.inv ≫ W.homologyι =
      W.moduleCatLeftHomologyData.i ≫ W.pOpcycles := by
    rw [← Category.assoc,← ShortComplex.moduleCatCyclesIso_inv_π,Category.assoc,
      ShortComplex.homology_π_ι,← Category.assoc,ShortComplex.moduleCatCyclesIso_inv_iCycles]
  exact CategoryTheory.congr_fun aux (l c)

variable {L N : FilteredChain.{u}} {R : Type} [CommRing R]
    {A B : CochainComplex (ModuleCat.{u} R) ℕ} {p : ℕ} {i : ℤ}

lemma second_natural (k : L.FilteredMap N) (m : ∀ r p i, L.E r p i →+ N.E r p i)
    (hm : ∀ r p i (z : L.Z r p i),
      m r p i (QuotientAddGroup.mk z) = QuotientAddGroup.mk (k.onZ r p i z))
    (f : A ⟶ B) (g : L.E 1 (-p) i ≃+ A.X p) (h : N.E 1 (-p) i ≃+ B.X p)
    (e : L.E 2 (-p) i ≃+ A.homology p) (d : N.E 2 (-p) i ≃+ B.homology p)
    (he : ∀ z : L.Z 2 (-p) i, A.homologyι p (e (QuotientAddGroup.mk z)) =
      A.pOpcycles p (g (QuotientAddGroup.mk (L.forgetStep 1 (-p) i z))))
    (hd : ∀ z : N.Z 2 (-p) i, B.homologyι p (d (QuotientAddGroup.mk z)) =
      B.pOpcycles p (h (QuotientAddGroup.mk (N.forgetStep 1 (-p) i z))))
    (hf : ∀ z, h (m 1 (-p) i z) = f.f p (g z)) (z : L.E 2 (-p) i) :
    d (m 2 (-p) i z) = homologyMap f p (e z) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  apply (ModuleCat.mono_iff_injective (B.homologyι p)).mp inferInstance
  rw [hm,hd,← ModuleCat.comp_apply,homologyι_naturality,ModuleCat.comp_apply,he,
    ← ModuleCat.comp_apply,p_opcyclesMap,ModuleCat.comp_apply,← hf,hm]
  rfl

lemma out_test (L : FilteredChain.{u}) (p : ℤ) {s j : ℤ} (hs : s = p-1) (hj : j = i-1)
    (z : L.E 1 p i) :
    L.differential 1 p i (p-1) (i-1) rfl rfl z = 0 ↔ L.differential 1 p i s j hs hj z = 0 := by
  subst s j
  rfl

lemma in_test (L : FilteredChain.{u}) (p : ℤ) {s j : ℤ} (hs : p = s-1) (hj : i = j-1)
    (z : L.E 1 p i) :
    z ∈ (L.differential 1 (p+1) (i+1) p i (by omega) (by omega)).range ↔
      z ∈ (L.differential 1 s j p i hs hj).range := by
  obtain rfl : s = p+1 := by omega
  obtain rfl : j = i+1 := by omega
  rfl

lemma row_second (L : FilteredChain.{u}) (h : ∀ i, Subsingleton (L.E 1 1 i))
    (n : ℕ → ℤ) (hn : ∀ j, n (j+1) = n j - 1)
    (A : CochainComplex (ModuleCat.{u} R) ℕ) (g : ∀ j : ℕ, L.E 1 (-j) (n j) ≃+ A.X j)
    (hg : ∀ (j : ℕ) z, g (j+1)
      (L.differential 1 (-j) (n j) (-(j+1 : ℕ)) (n (j+1)) (by omega) (hn j) z) =
        A.d j (j+1) (g j z)) (p : ℕ) :
    ∃ e : L.E 2 (-p) (n p) ≃+ A.homology p,
      ∀ z : L.Z 2 (-p) (n p), A.homologyι p (e (QuotientAddGroup.mk z)) =
        A.pOpcycles p (g p (QuotientAddGroup.mk (L.forgetStep 1 (-p) (n p) z))) := by
  apply second_window L (-p) (n p) (A.sc p) (g p)
  · intro z
    change _ ↔ A.d p ((ComplexShape.up ℕ).next p) (g p z) = 0
    rw [(ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel p (p+1) by simp),
      ← hg,(g (p+1)).map_eq_zero_iff]
    exact out_test L _ _ _ _
  · intro z
    change _ ↔ g p z ∈ (A.d ((ComplexShape.up ℕ).prev p) p).hom.range
    cases p with
    | zero =>
      rw [A.shape _ 0 (by simp)]
      have hh : Subsingleton (L.E 1 (-(0 : ℕ) + 1) (n 0+1)) := by simpa using h (n 0+1)
      constructor
      · rintro ⟨y,rfl⟩
        rw [hh.elim y 0,map_zero,map_zero]
        exact ⟨0,rfl⟩
      · rintro ⟨y,hy⟩
        exact ⟨0,by rw [map_zero]; exact (g 0).injective ((map_zero _).trans hy)⟩
    | succ p =>
      rw [(ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel p (p+1) by simp),
        in_test L _ (s := -(p : ℤ)) (by omega) (hn p)]
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨g p y,(hg p y).symm⟩
      · rintro ⟨y,hy⟩
        obtain ⟨x,rfl⟩ := (g p).surjective y
        exact ⟨x,(g (p+1)).injective ((hg p x).trans hy)⟩

end SecondPage

end JointTopology.Homotopy.HSerreCo

/-! Evaluating cohomology classes in the cellular models. -/
namespace JointTopology.Homotopy.HSerreCo
open HReplacements.Spec HLayer HCG HFiberSystem.Spec C4_3 HAttachBoundary C4_2.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open HSerreCoConnected
open Opposite JointTopology.Compare JointTopology.LocalSystems JointTopology.LocalHomology

section Transport
variable {X Y : BaseMap.{u}} {a : pairsType.{0,max u v,u}} {M : Type v} [AddCommGroup M]
  (S : Sequence X M a) (T : Sequence Y M a) (q : ℕ)

lemma transport_reverse {x y : X.B} (r : Path x y) :
    reversePath (localSystem (X := X) (S.act q)) r =
      (D M q).map (TopCat.ofHom (S.U r)).op := by
  change (D M q).map (TopCat.ofHom (S.U r.symm.symm)).op = _
  rw [Path.symm_symm]

lemma along_homotopy {b c : C(X.B,Y.B)} (J : b.Homotopy c) (x : X.B) :
    (homotopyIso (f := TopCat.ofHom b) (g := TopCat.ofHom c) J
      (localSystem (X := Y) (T.act q))).inv.app ⟨x⟩ =
      (D M q).map (TopCat.ofHom (T.U (J.evalAt x))).op := by
  let i := homotopyIso (f := TopCat.ofHom b) (g := TopCat.ofHom c) J
    (localSystem (X := Y) (T.act q))
  apply (cancel_epi (i.hom.app ⟨x⟩)).mp
  rw [Iso.hom_inv_id_app]
  rw [← transport_reverse T q (J.evalAt x)]
  let p := FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (J.evalAt x))
  let L := coeffSystem T q
  change 𝟙 _ = L.map p ≫ L.map (Groupoid.inv p)
  rw [← Functor.map_comp,Groupoid.comp_inv,L.map_id]
end Transport

variable {X Y : BaseMap.{u}} {a : pairsType.{0,max u v,u}} {M : Type v} [AddCommGroup M]
  {S : Sequence X M a} {T : Sequence Y M a} {q p : ℕ} {η : ∀ p, Ori p}

lemma fiber_map_eval {f : Square X Y} {b : C(X.B,Y.B)} (J : f.b.Homotopy b)
    (β : Coeff S T f q) (hβ : FiberPull (S := S) (T := T) (f := f) (q := q) β)
    {x : X.B} {y : Y.B} (r : Path (b x) y)
    (w : TopCat.of (hofib X.s x) ⟶ TopCat.of (hofib Y.s y))
    (hw : ∀ z, w z = move Y.s r (move Y.s (J.evalAt x)
      (image X.s Y.s f.e f.b f.comm z))) :
    (D M q).map w.op = reversePath (coeffSystem T q) r ≫
      ((homotopyIso (f := (baseArrow f).map) (g := TopCat.ofHom b) J
        (coeffSystem T q)).inv ≫ β).app ⟨x⟩ := by
  obtain ⟨F,hF,hb⟩ := hβ x
  have e : w = TopCat.ofHom F ≫ TopCat.ofHom (T.U (J.evalAt x)) ≫
      TopCat.ofHom (T.U r) := by
    apply TopCat.ext
    intro z
    change w z = T.U r (T.U (J.evalAt x) (F z))
    rw [hw,T.correct,T.correct,hF]
  rw [e,op_comp,op_comp,Functor.map_comp,Functor.map_comp,NatTrans.comp_app,
    transport_reverse T q,Category.assoc,hb]
  exact congrArg (fun l => (D M q).map (TopCat.ofHom (T.U r)).op ≫
    l ≫ (D M q).map (TopCat.ofHom F).op) (along_homotopy (X := X) T q J x).symm

/-- Pullback along a map of fibers over the cellular approximation
factors through the map over the original square and its track. -/
lemma map_weighted {f : Square X Y} {G : P X ⟶ P Y} {b : C(X.B,Y.B)}
    (J : f.b.Homotopy b) (hG : HLayerMap.Over X.s Y.s b G.hom)
    (hpt : ∀ x (y : hofib X.s x), G (forgetK y).val =
      (forgetK (move Y.s (J.evalAt x) (image X.s Y.s f.e f.b f.comm y))).val)
    (β : Coeff S T f q) (hβ : FiberPull (S := S) (T := T) (f := f) (q := q) β)
    {c : Cell X.B p} (d : HLayerMap.Disks b p c)
    (w : ∀ i, fiber X.s p c ⟶ fiber Y.s p (d.c i))
    (hw : ∀ i x, w i x = move Y.s (HLayerMap.route d i)
      (forgetK.symm ⟨G (forgetK x).val, (hG _).trans (congrArg b (forgetK x).property)⟩))
    (z : HSerreCoBasis.Values (coeffSystem T q) p) :
    (∑ i, d.sign i • (D M q).map (w i).op (z (d.c i))) =
      ((homotopyIso (f := (baseArrow f).map) (g := TopCat.ofHom b) J
        (coeffSystem T q)).inv ≫ β).app ⟨HSerreCoBasis.center (X := X.B) p c⟩
          (∑ i, d.sign i • reversePath (coeffSystem T q) (HLayerMap.route d i) (z (d.c i))) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  have eq := fiber_map_eval (S := S) (T := T) (f := f) (q := q) J β hβ
    (x := HSerreCoBasis.center (X := X.B) p c) (HLayerMap.route d i) (w i) (by
      intro x
      refine (hw i x).trans ?_
      apply congrArg (move Y.s (HLayerMap.route d i))
      exact forgetK.symm_apply_eq.mpr (Subtype.ext (hpt _ x)))
  exact congrArg (d.sign i • ·) (CategoryTheory.congr_fun eq (z (d.c i)))

/-- A first-page row with its identification as cellular cochains. -/
structure RowEquiv (S : Sequence X M a) (q : ℕ) (A : Cellular a η X.B (coeffSystem S q)) where
  cell : ∀ p, one X M S.h q p ≃+ A.C.X p
  comm : ∀ p z, cell (p+1) (step X M S.h q p z) = A.C.d p (p+1) (cell p z)

variable {A : Cellular a η X.B (coeffSystem S q)}
    {B : Cellular a η Y.B (coeffSystem T q)}

def RowEquiv.compatible (g : RowEquiv S q A) (h : RowEquiv T q B)
    (f : Square X Y) (m : Pages S T) (β : Coeff S T f q) : Prop :=
  ∃ F : B.C ⟶ A.C,
    (∀ p z, A.iso p (homologyMap F p z) =
      homologyMap (contra a (L := coeffSystem S q) (K := coeffSystem T q)
        (baseArrow f) β) p (B.iso p z)) ∧
    ∀ p z, g.cell p (m 1 (-p) (-(C4_3.deg q p)) z) = F.f p (h.cell p z)

lemma RowEquiv.pageTwo (g : RowEquiv S q A) (p : ℕ) :
    ∃ e : (complex S.h).E 2 (-p) (-(C4_3.deg q p)) ≃+ A.C.homology p,
      ∀ z : (complex S.h).Z 2 (-p) (-(C4_3.deg q p)),
        A.C.homologyι p (e (QuotientAddGroup.mk z)) =
          A.C.pOpcycles p (g.cell p (QuotientAddGroup.mk
            ((complex S.h).forgetStep 1 (-p) (-(C4_3.deg q p)) z))) := by
  exact row_second (complex S.h)
    (fun i => FilteredChain.page_outside _ _ _ _ (Or.inr (show (0 : ℤ) < 1 by decide)))
    (fun j => -C4_3.deg q j) (fun j => by rw [C4_3.deg]; omega)
    A.C g.cell g.comm p

def RowEquiv.atIndex (g : RowEquiv S q A) (p : ℕ) (i : ℤ) (hi : i = -C4_3.deg q p) :
    (complex S.h).E 2 (-p) i ≃+ ↥(localH a X (coeffSystem S q) p) := by
  subst i
  exact (g.pageTwo p).choose.trans (A.iso p)

lemma RowEquiv.natural (g : RowEquiv S q A) (h : RowEquiv T q B)
    (f : Square X Y) (k : (complex T.h).FilteredMap (complex S.h))
    (m : Pages S T) (hm : Represents k m) (β : Coeff S T f q)
    (hf : g.compatible h f m β) (p : ℕ) (i : ℤ) (hi : i = -C4_3.deg q p)
    (z : (complex T.h).E 2 (-p) i) :
    g.atIndex p i hi (m 2 (-p) i z) =
      homologyMap (contra a (L := coeffSystem S q) (K := coeffSystem T q)
        (baseArrow f) β) p (h.atIndex p i hi z) := by
  subst i
  obtain ⟨F,e,u⟩ := hf
  have hc := second_natural (A := B.C) (B := A.C) (p := p) (i := -C4_3.deg q p) k m hm F (h.cell p) (g.cell p)
    (h.pageTwo p).choose (g.pageTwo p).choose
    (h.pageTwo p).choose_spec (g.pageTwo p).choose_spec (u p) z
  exact (congrArg (A.iso p) hc).trans (e p _)

lemma RowEquiv.compatible_of_disks (g : RowEquiv S q A) (h : RowEquiv T q B)
    (maps : A.maps B) (f : Square X Y) (m : Pages S T)
    {G : P X ⟶ P Y} {b : C(X.B,Y.B)} (J : f.b.Homotopy b)
    (hb : ∀ n, Set.MapsTo b (skeletonLT X.B n) (skeletonLT Y.B n))
    (hG : HLayerMap.Over X.s Y.s b G.hom)
    (hpt : ∀ x (y : hofib X.s x), G (forgetK y).val =
      (forgetK (move Y.s (J.evalAt x) (image X.s Y.s f.e f.b f.comm y))).val)
    (β : Coeff S T f q) (hβ : FiberPull (S := S) (T := T) (f := f) (q := q) β)
    (hw : ∀ (p : ℕ) (c : Cell X.B p), ∃ (d : HLayerMap.Disks b p c)
      (w : ∀ i, fiber X.s p c ⟶ fiber Y.s p (d.c i)),
      (∀ i x, w i x = move Y.s (HLayerMap.route d i)
        (forgetK.symm ⟨G (forgetK x).val, (hG _).trans (congrArg b (forgetK x).property)⟩)) ∧
      ∀ z, A.ev p (g.cell p (m 1 (-p) (-(C4_3.deg q p)) z)) c =
        ∑ i, d.sign i • (D M q).map (w i).op (B.ev p (h.cell p z) (d.c i))) :
    g.compatible h f m β := by
  obtain ⟨F,hF,eF⟩ := maps (TopCat.ofHom f.b) ⟨b,hb⟩ J β
  refine ⟨F,hF,?_⟩
  intro p z
  apply (A.ev p).injective
  funext c
  obtain ⟨d,w,hwi,he⟩ := hw p c
  exact (he z).trans ((map_weighted (S := S) (T := T) (G := G) (f := f) (q := q)
    J hG hpt β hβ d w hwi (B.ev p (h.cell p z))).trans (eF p c d (h.cell p z)).symm)

lemma weighted_eval {A B : ModuleCat.{u} ℤ} {n : ℕ} (w : Fin n → ℤ)
    (f : Fin n → (A ⟶ B)) (x : A) :
    (∑ i, w i • f i) x = ∑ i, w i • f i x := by
  let e : (A ⟶ B) →+ B := ⟨⟨fun g => g x,rfl⟩,fun _ _ => rfl⟩
  exact (map_sum e _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul e _ _)

lemma fiber_eval {U : TopCat.{u}} {n : ℕ} (q : ℕ) (w : Fin n → ℤ)
    (V : Fin n → TopCat.{u}) (f : ∀ i, U ⟶ V i) {A : Window.{u}}
    (g : ∀ i, (win q).obj (absC (V i)) ⟶ A)
    (x : (cohCoeff M).obj (op A)) :
    (fiberWindowIso q M).inv.app (op U)
      ((∑ i, w i • ((cohCoeff M).map (g i).op ≫
        (cohCoeff M).map ((win q).map (K.map (f i))).op)) x) =
    ∑ i, w i • (D M q).map (f i).op ((fiberWindowIso q M).inv.app (op (V i))
      ((cohCoeff M).map (g i).op x)) := by
  rw [weighted_eval,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,ModuleCat.comp_apply]
  exact congrArg (w i • ·) (CategoryTheory.congr_fun
    ((fiberWindowIso q M).inv.naturality (f i).op) ((cohCoeff M).map (g i).op x))

def value (F : Charts X.s q) (e : ChartFamily X M S.h q) (p : ℕ)
    (z : one X M S.h q p) (c : Cell X.B p) : fiberGroup X M q p c :=
  (fiberWindowIso q M).inv.app (op (fiber X.s p c))
    ((cohCoeff M).map (F p c).op (e p z))

lemma value_equiv (F : Charts X.s q) (e : ChartFamily X M S.h q)
    (hd : Decomposition M X.s q F p) :
    ∃ E : one X M S.h q p ≃+ (∀ c, fiberGroup X M q p c),
      ∀ z c, E z c = value (S := S) (q := q) F e p z c := by
  obtain ⟨b,h⟩ := cellCoordinates X M q p _ hd
  exact ⟨(e p).trans b,fun z => h (e p z)⟩

lemma value_step (F : Charts X.s q) (e : ChartFamily X M S.h q)
    (d : ∀ j, row X.s q (j+1) ⟶ row X.s q j)
    (hd : ∀ z, e (p+1) (step X M S.h q p z) = (cohCoeff M).map (d p).op (e p z))
    {c : Cell X.B (p+1)} {n : ℕ} (N : Normalization c n) (w : Fin n → ℤ)
    (hf : Formula M X.s q F d S.U N w) (z : one X M S.h q p) :
    value (S := S) (q := q) F e (p+1) (step X M S.h q p z) c =
      ∑ i, w i • (D M q).map (TopCat.ofHom (S.U (route N i))).op
        (value (S := S) (q := q) F e p z (N.c i)) := by
  unfold value
  rw [hd,← ModuleCat.comp_apply,hf.2]
  exact fiber_eval q w (fun i => fiber X.s p (N.c i))
    (fun i => TopCat.ofHom (S.U (route N i))) (fun i => F p (N.c i)) (e p z)

/-- The signed formula for the dual triple differential is precisely
the cellular coboundary for the system on the fiber cohomology. -/
lemma row_from_charts (A : Cellular a η X.B (coeffSystem S q))
    (F : Charts X.s q) (e : ChartFamily X M S.h q)
    (d : ∀ j, row X.s q (j+1) ⟶ row X.s q j)
    (hd : ∀ p, Decomposition M X.s q F p)
    (hs : ∀ p z, e (p+1) (step X M S.h q p z) = (cohCoeff M).map (d p).op (e p z))
    (hf : ∀ p (c : Cell X.B (p+1)), ∃ (n : ℕ) (N : Normalization c n) (w : Fin n → ℤ),
      Signs N (η (p+1)) (fun _ => η p) w ∧ Lifts N ∧ Formula M X.s q F d S.U N w) :
    ∃ g : RowEquiv S q A,
      ∀ p z c, A.ev p (g.cell p z) c = value (S := S) (q := q) F e p z c := by
  choose E hE using fun p => value_equiv (S := S) (q := q) F e (hd p)
  let cell := fun p => (E p).trans (A.ev p).symm
  have coord (p : ℕ) (z : one X M S.h q p) (c : Cell X.B p) :
      A.ev p (cell p z) c = value (S := S) (q := q) F e p z c := by
    rw [show cell p z = (A.ev p).symm (E p z) from rfl,AddEquiv.apply_symm_apply,hE]
  refine ⟨⟨cell,?_⟩,coord⟩
  intro p z
  apply (A.ev (p+1)).injective
  funext c
  obtain ⟨n,N,w,sg,lt,h⟩ := hf p c
  rw [coord,value_step (S := S) (q := q) F e d (hs p) N w h,
    A.incidence N w sg lt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coord,transport_reverse S q]
  rfl

lemma good_comparison {η : ∀ p, Ori p} (hη : Fundamental p (η p))
    {L : Maps X.s} (h : Good X.s (fun j _ => η j) L) :
    HLayerMap.Comparison X.s p (η p) (L p) := by
  intro c
  obtain ⟨f,hf⟩ := HLayer.products p (fiber X.s p c) (η p) hη
  have hd := diskLift_product X.s c (η p)
  have he := h p c _ hd
  obtain ⟨g,hg,ht⟩ := hd
  refine ⟨g,f.hom,hg,hf,?_⟩
  apply HLayerMap.gen_ext
  intro j z
  rw [← he,comp_f,ModuleCat.comp_apply,ModuleCat.comp_apply]
  unfold HLayerMap.gen
  erw [ht j z,hf j z]
  exact CategoryTheory.congr_fun (congrArg (fun k => k.f ((p+j : ℕ) : ℤ))
    (projection_map K g).symm) _

lemma shifted_cell_map {U V : TopCat.{u}} (p : ℕ) (q : ℤ) (t : U ⟶ V) :
    (shiftIso U q p).hom.τ₂ ≫ ((win (C4_3.deg q p)).map (HLayerMap.shiftMap p t)).τ₂ =
    ((win q).map (K.map t)).τ₂ ≫ (shiftIso V q p).hom.τ₂ := by
  have h : q = C4_3.deg q p - p := by rw [C4_3.deg_eq]; omega
  exact (XIsoOfEq_hom_naturality (K.map t) h).symm

lemma cell_map_equivalent {U : TopCat.{u}} {Z : Cplx.{u}} (p : ℕ) (q : ℤ)
    {n : ℕ} (w : Fin n → ℤ) (V : Fin n → TopCat.{u}) (t : ∀ i, U ⟶ V i)
    (g : ∀ i, shifted p (V i) ⟶ Z) (f : shifted p U ⟶ Z)
    (h : Homotopy f (∑ i, w i • (HLayerMap.shiftMap p (t i) ≫ g i))) :
    Equivalent ((shiftIso U q p).hom ≫ (win (C4_3.deg q p)).map f)
      (∑ i, w i • ((win q).map (K.map (t i)) ≫ (shiftIso (V i) q p).hom ≫
        (win (C4_3.deg q p)).map (g i))) := by
  let j := C4_3.deg q p
  let e := (shiftIso U q p).hom
  let : (win.{u} j).Additive := ⟨fun {_ _ _ _} => ShortComplex.hom_ext _ _ rfl rfl rfl⟩
  obtain ⟨a,b,he⟩ := win_homotopy h j
  rw [Functor.map_sum] at he
  simp only [Functor.map_zsmul,Functor.map_comp] at he
  refine ⟨e.τ₂ ≫ a,e.τ₃ ≫ b,?_⟩
  rw [middle_sum] at he ⊢
  have he' := congrArg (e.τ₂ ≫ ·) he
  rw [Preadditive.comp_sub,Preadditive.comp_sum,Preadditive.comp_add,
    ← Category.assoc _ _ b,e.comm₂₃] at he'
  simp only [Preadditive.comp_zsmul,ShortComplex.comp_τ₂,← Category.assoc,
    e,j,shifted_cell_map] at he' ⊢
  exact he'

lemma value_map {L : Maps X.s} {R : Maps Y.s} {η : ∀ j, Ori j}
    (hη : Fundamental p (η p)) (hL : Good X.s (fun j _ => η j) L)
    (hR : Good Y.s (fun j _ => η j) R)
    {e : ChartFamily X M S.h q} {r : ChartFamily Y M T.h q}
    (he : Reads X M S.h q e) (hr : Reads Y M T.h q r)
    (G : P X ⟶ P Y) (g : (complex T.h).FilteredMap (complex S.h))
    (hg : ∀ i, g.f i = pull M G i) {m : Pages S T} (hm : Represents g m)
    {b : C(X.B,Y.B)} (hb : HLayerMap.CellularAt b p)
    (hG : HLayerMap.Over X.s Y.s b G.hom)
    (c : Cell X.B p) (d : HLayerMap.Disks b p c) :
    ∃ f : ∀ i, fiber X.s p c ⟶ fiber Y.s p (d.c i),
      (∀ i x, f i x = move Y.s (HLayerMap.route d i)
        (forgetK.symm ⟨G (forgetK x).val, (hG _).trans (congrArg b (forgetK x).property)⟩)) ∧
      ∀ z : one Y M T.h q p,
      value (S := S) (q := q) (chart X.s q L) e p (m 1 (-p) (-(C4_3.deg q p)) z) c =
        ∑ i, d.sign i • (D M q).map (f i).op
          (value (S := T) (q := q) (chart Y.s q R) r p z (d.c i)) := by
  obtain ⟨f,hf,⟨h⟩⟩ := HLayerMap.formula X.s Y.s b p hb G.hom hG (η p) hη
    (L p) (R p) (good_comparison (X := X) (η := η) hη hL)
      (good_comparison (X := Y) (η := η) hη hR) c d
  refine ⟨f,hf,?_⟩
  intro z
  let F := HLayerMap.onLayer X.s Y.s b p G.hom hG hb
  have heq := cell_map_equivalent p q d.sign (fun i => fiber Y.s p (d.c i))
    f (fun i => R p (d.c i)) _ h
  have hco := (coeff_sum M d.sign _ _ heq).2
  rw [(win _).map_comp,← Category.assoc] at hco
  change (cohCoeff M).map (chart X.s q L p c ≫
    (win (C4_3.deg q p)).map (relativeMap K F)).op =
      ∑ i, d.sign i • (cohCoeff M).map
        ((win q).map (K.map (f i)) ≫ chart Y.s q R p (d.c i)).op at hco
  simp only [op_comp,Functor.map_comp] at hco
  unfold value
  rw [row_map he hr G g hg hm p F rfl z,← ModuleCat.comp_apply,hco]
  exact fiber_eval q d.sign (fun i => fiber Y.s p (d.c i)) f
    (fun i => chart Y.s q R p (d.c i)) (r p z)

/-- Retain the layer equivalence on representatives. This gives a common
description for the coboundary and for the action of a cellular map. -/
def RowEquiv.realized (g : RowEquiv S q A) : Prop :=
  ∃ (L : Maps X.s) (e : ChartFamily X M S.h q),
    Good X.s (fun j _ => η j) L ∧ Reads X M S.h q e ∧
    ∀ p z c, A.ev p (g.cell p z) c =
      value (S := S) (q := q) (chart X.s q L) e p z c

lemma rows_exist (S : Sequence X M a) (hη : ∀ p, Fundamental p (η p))
    (q : ℕ) (A : Cellular a η X.B (coeffSystem S q)) :
    ∃ g : RowEquiv S q A, g.realized := by
  obtain ⟨L,hL,hq⟩ := signed_rows S η hη
  obtain ⟨e,d,he,hd,hs,hf⟩ := hq q
  obtain ⟨g,hg⟩ := row_from_charts (S := S) (q := q) A (chart X.s q L) e d hd hs hf
  exact ⟨g,L,e,hL,he,hg⟩

lemma rows_natural (hη : ∀ p, Fundamental p (η p))
    {g : RowEquiv S q A} {h : RowEquiv T q B}
    (hg : g.realized) (hh : h.realized) (maps : A.maps B) (f : Square X Y)
    (G : P X ⟶ P Y) (k : (complex T.h).FilteredMap (complex S.h)) (m : Pages S T)
    (app : Approximation f G) (hk : ∀ i, k.f i = pull M G i) (hm : Represents k m)
    (β : Coeff S T f q) (hβ : FiberPull (S := S) (T := T) (f := f) (q := q) β) :
    g.compatible h f m β := by
  obtain ⟨b,J,hb,hG,hpt⟩ := app
  obtain ⟨L,e,hL,he,ec⟩ := hg
  obtain ⟨R,r,hR,hr,rc⟩ := hh
  refine g.compatible_of_disks h maps f m (G := G) J hb hG hpt β hβ ?_
  intro p c
  have hp : HLayerMap.CellularAt b p := ⟨hb p,hb (p+1)⟩
  obtain ⟨d⟩ := HLayerMap.incidences b p hp c
  obtain ⟨w,hw,ew⟩ := value_map (S := S) (T := T) (η := η) (q := q) (m := m)
    (hη p) hL hR he hr G k hk hm hp hG c d
  refine ⟨d,w,hw,fun z => (ec _ _ _).trans ((ew z).trans ?_)⟩
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun x => d.sign i • (D M q).map (w i).op x) (rc p z (d.c i)).symm

lemma index_eq (p q : ℕ) : -(p+q : ℤ) = -C4_3.deg q p := by
  rw [C4_3.deg_eq,add_comm]

/-- Identification in all bidegrees, using one choice of orientations
and one natural cellular model for every local coefficient system. -/
theorem local_comparison (a : pairsType.{0,max u v,u}) : LocalComparison.{u,v} a := by
  choose η hη using HLayer.generators
  obtain ⟨C,hC⟩ := HSerreCoComponents.components.{u,max u v} a η hη
  intro M inst S
  choose g hg using fun X q => rows_exist (S X) hη q (C X.B (coeffSystem (S X) q))
  refine ⟨fun X p q => (g X q).atIndex p _ (index_eq p q),?_⟩
  intro X Y f G k m app hk hm q β hβ p z
  have hf := rows_natural (S := S X) (T := S Y) (q := q) hη (hg X q) (hg Y q)
    (hC X.B Y.B (coeffSystem (S X) q) (coeffSystem (S Y) q)) f G k m app hk hm β hβ
  exact (g X q).natural (g Y q) f k m hm β hf p _ (index_eq p q) z

theorem serreCohomology : result.{u,v} :=
  of_local_comparison (local_comparison.{u,v} JointTopology.Compare.pairs.{0,max u v,u})

end JointTopology.Homotopy.HSerreCo
