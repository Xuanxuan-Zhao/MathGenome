import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GermAlgebra
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology
open TopCat.Presheaf
universe u
namespace FourVolumes.AN05.SpaceCharts
variable {X Y : TopCat.{u}} {n : ℕ}
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

theorem sectionExtension : Expected.sectionExtension.{u} := by
  intro X O n e x U hx s
  obtain ⟨⟨_,f,⟨V,o,h,F⟩,rfl⟩,hs⟩ := e.onto x (germ O.ring.obj U x.val hx s)
  obtain ⟨W,i,t,hw,ht⟩ := e.sections ⟨V,o⟩ f F x h
  obtain ⟨_,he⟩ := ht ⟨x.val,hw⟩
  obtain ⟨L,hl,j,k,hjk⟩ := germ_eq O.ring.obj _ hw hx t s (he.trans hs)
  refine ⟨⟨V,o⟩,f,F,L,le_trans (leOfHom j) i,leOfHom k,hl,fun y => ?_⟩
  obtain ⟨hy,ey⟩ := ht (j y)
  exact ⟨hy,(germ_ext O.ring.obj L y.property k j hjk.symm).trans ey⟩

lemma translate_cancel (a b : Cn n) (g : germRing a) :
    translateGerm b a (translateGerm a b g) = g := by
  rcases g with ⟨_,f,_,rfl⟩
  apply Subtype.ext
  exact Germ.coe_eq.mpr (show (fun z => f (z-a+b-b+a)) =ᶠ[𝓝 a] f from
    Eventually.of_forall fun z => by simp)

lemma translate_onto (a b : Cn n) : Function.Surjective (translateGerm a b) :=
  fun g => ⟨_,translate_cancel b a g⟩

lemma value_translate (a b : Cn n) (g : germRing a) :
    germValue b (translateGerm a b g) = germValue a g := by
  rcases g with ⟨_,f,_,rfl⟩
  change f (b-b+a) = f a
  simp

lemma quotientOfKernel {R : Type u} [Ring R] (p : Rn n →+* R) (hp : Function.Surjective p)
    (I : Ideal (Rn n)) (h : RingHom.ker p = I) :
    ∃ E : (Rn n ⧸ I) ≃+* R, ∀ g, E (Ideal.Quotient.mk I g) = p g := by
  subst I
  exact ⟨RingHom.quotientKerEquivOfSurjective hp,fun _ => rfl⟩

theorem chartAlgebra : Expected.chartAlgebra.{u} := by
  intro X O n e x a p I
  let q := e.proj x
  let F := fun i => ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) a (e.inside x)
  have K : RingHom.ker q = Ideal.span (Set.range F) := Ideal.ext (e.kernel x)
  have hp : Function.Surjective p := (e.onto x).comp (translate_onto 0 a)
  have ki : RingHom.ker p = I := by
    have H : Ideal.comap (translateGerm a 0) (RingHom.ker p) = RingHom.ker q := by
      ext g
      change e.proj x (translateGerm 0 a (translateGerm a 0 g)) = 0 ↔ e.proj x g = 0
      rw [translate_cancel]
    rw [← Ideal.map_comap_of_surjective _ (translate_onto a 0) (RingHom.ker p), H, K,
      Ideal.map_span, ← Set.range_comp]
    rfl
  constructor
  · exact quotientOfKernel p hp I ki
  have hk : RingHom.ker q ≤ RingHom.ker (germValue a) := by
    rw [K, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact ((show a ∈ {z | z ∈ e.ambient ∧ ∀ i, e.eqn i z = 0} from
      e.image ▸ Set.mem_range_self x).2 i)
  let v := RingHom.liftOfSurjective q (e.onto x) ⟨germValue a,hk⟩
  have hv (g) : v (e.proj x g) = germValue a g :=
    DFunLike.congr_fun (RingHom.liftOfSurjective_comp q (e.onto x) ⟨germValue a,hk⟩) g
  have hc (c : ℂ) : v (germ O.ring.obj e.domain x.val x.property (O.scalar e.domain c)) = c := by
    let g := ambientGerm (fun _ : Cn n => c) isOpen_univ
      ((holomorphicIff isOpen_univ).2 (differentiableOn_const _)) a (Set.mem_univ _)
    rw [← e.constants x c g rfl,hv]
    rfl
  have vp (g : Rn n) : v (p g) = germValue 0 g := (hv _).trans (value_translate _ _ _)
  refine ⟨v,fun c => ⟨_,hc c⟩,hv,hc,?_,?_⟩
  · intro t
    obtain ⟨g,rfl⟩ := hp t
    exact ⟨fun h u => (u.map v).ne_zero h, fun h => by
      rw [vp]
      exact by_contra fun hn => h (((germUnit g).mpr hn).map p)⟩
  · have L : Ideal.comap p (RingHom.ker v) = RingHom.ker (germValue (0 : Cn n)) :=
      Ideal.ext fun g => show v (p g) = 0 ↔ germValue 0 g = 0 by rw [vp]
    rw [← Ideal.map_comap_of_surjective _ hp (RingHom.ker v),L,germCoordinates,
      Ideal.map_span,← Set.range_comp]
    rfl

lemma compactCharts (B : ComplexSpace Y) : WeaklyLocallyCompactSpace Y := by
  constructor
  intro y
  obtain ⟨n,e,h⟩ := B.cover y
  have hc : IsClosed {z : e.ambient | ∀ i, e.eqn i z.val = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (powerDifferentiable (e.holo i)).continuousOn.domRestrict continuous_const
  have hl : IsLocallyClosed (Set.range e.coord) := by
    rw [e.image]
    obtain ⟨T,hT,eq⟩ := IsEmbedding.subtypeVal.isInducing.isClosed_iff.mp hc
    refine ⟨_,T,e.ambient.isOpen,hT,?_⟩
    ext z
    by_cases hz : z ∈ e.ambient
    · have hh := Set.ext_iff.mp eq ⟨z,hz⟩
      exact and_congr_right fun _ => hh.symm
    · simp [hz]
  let := e.embedding.isInducing.locallyCompactSpace hl
  obtain ⟨K,hK,hk⟩ := exists_compact_mem_nhds (⟨y,h⟩ : e.domain)
  refine ⟨Subtype.val '' K,hK.image continuous_subtype_val,?_⟩
  rw [← e.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y,h⟩]
  exact image_mem_map hk

theorem properClosed : Expected.properClosed.{u} := by
  intro X Y A B f hf
  let := B.hausdorff
  let := compactCharts B
  have hc : IsClosedMap f := (isProperMap_iff_isCompact_preimage.mpr
    ⟨f.hom.continuous,fun {K} => hf K⟩).isClosedMap
  refine ⟨hc,fun y U ho hu => ?_⟩
  have h : y ∉ f '' Uᶜ := by
    rintro ⟨x,hx,he⟩
    exact hx (hu he)
  filter_upwards [(hc _ ho.isClosed_compl).isOpen_compl.mem_nhds h] with z hz x hx
  exact by_contra fun hn => hz ⟨x,hn,hx⟩

/-- The canonical map on germs is bijective. Gluing on the empty cover also
handles points outside the image. -/
theorem finiteStalk : Expected.finiteStalk.{u} := by
  intro X Y A B f hf C cat FC CC fl cc col pc lim pl ri F y
  let := A.hausdorff
  let G := (directImage f.map F).presheaf
  let P := Opens.map f.map
  let S := {x : X // f.map x = y}
  have proj (x : X) (z : Y) (hx : f.map x = z) :
      ∃ b : ToType (G.stalk z) → ToType (F.presheaf.stalk x),
        ∀ (V : Opens Y) (h : z ∈ V) (s : ToType (F.obj.obj (op (P.obj V)))),
          b (G.germ V z h s) = F.presheaf.germ (P.obj V) x (show f.map x ∈ V from hx.symm ▸ h) s := by
    subst z
    refine ⟨stalkPushforward C f.map F.presheaf x,fun V h s => ?_⟩
    simpa only [ConcreteCategory.comp_apply] using! ConcreteCategory.congr_hom (stalkPushforward_germ C f.map F.presheaf V x h) s
  choose b hb using fun x : S => proj x.val y x.property
  let E := fun t (x : S) => b x t
  have shrink (U : Opens X) (h : ∀ x : S, x.val ∈ U) :
      ∃ V : Opens Y, y ∈ V ∧ P.obj V ≤ U := by
    obtain ⟨V,hV,o,m⟩ := mem_nhds_iff.mp
      ((properClosed A B f.map hf.1).2 y U U.isOpen fun x hx => h ⟨x,hx⟩)
    exact ⟨⟨V,o⟩,m,fun {x} hx => hV hx (show f.map x = f.map x from rfl)⟩
  have inj : Function.Injective E := by
    intro a d he
    obtain ⟨U,hu,s,rfl⟩ := G.exists_germ_eq a
    obtain ⟨V,hv,t,rfl⟩ := G.exists_germ_eq d
    have hh (x : S) := F.presheaf.germ_eq x.val
      (show f.map x.val ∈ U from x.property.symm ▸ hu)
      (show f.map x.val ∈ V from x.property.symm ▸ hv) s t
      ((hb x U hu s).symm.trans ((congrFun he x).trans (hb x V hv t)))
    choose W hw i j hij using hh
    obtain ⟨L,hl,hL⟩ := shrink (⨆ x, W x) fun x => Opens.mem_iSup.mpr ⟨x,hw x⟩
    let D := L ⊓ U ⊓ V
    let l : D ⟶ U := homOfLE (le_trans inf_le_left inf_le_right)
    let r : D ⟶ V := homOfLE inf_le_right
    apply G.germ_ext D ⟨⟨hl,hu⟩,hv⟩ l r
    apply TopCat.Presheaf.section_ext F (P.obj D) (F.obj.map (P.map l).op s)
      (F.obj.map (P.map r).op t)
    intro z hz
    obtain ⟨x,hx⟩ := Opens.mem_iSup.mp (hL hz.1.1)
    rw [germ_res_apply,germ_res_apply]
    exact F.presheaf.germ_ext (W x) hx (i x) (j x) (hij x)
  have surj : Function.Surjective E := by
    intro t
    obtain ⟨U,hu,hd⟩ := (hf.2 y).t2_separation
    let D : S → Opens X := fun x => ⟨U x.val,(hu x.val).2⟩
    choose W hw m s hs using fun x : S =>
      F.presheaf.exists_le_germ_eq (t x) (show x.val ∈ D x from (hu _).1)
    have hc : IsCompatible F.presheaf W s := by
      intro i j
      by_cases h : i = j
      · subst j
        rfl
      apply TopCat.Presheaf.section_ext F
      intro z hz
      exact (Set.disjoint_left.mp (hd i.property j.property (fun e => h (Subtype.ext e)))
        (hw i hz.1) (hw j hz.2)).elim
    obtain ⟨a,ha,_⟩ := F.existsUnique_gluing W s hc
    obtain ⟨L,hl,hL⟩ := shrink (⨆ x, W x) fun x => Opens.mem_iSup.mpr ⟨x,m x⟩
    refine ⟨G.germ L y hl (F.obj.map (homOfLE hL).op a),?_⟩
    funext x
    unfold E
    rw [hb,germ_res_apply,← hs x,← ha x,germ_res_apply]
  exact ⟨Equiv.ofBijective E ⟨inj,surj⟩,fun V h s x => hb x V h s⟩

/-- Compatible local evaluations identify the stalk when every value occurs
and equality of values forces local equality of representatives. -/
lemma stalkPresentation (O : Rings X) (x : X) {R : Type*} [Ring R]
    (v : ∀ U : Opens X, x ∈ U → Scalars O U →+* R)
    (res : ∀ {U V : Opens X} (i : U ⟶ V) (h : x ∈ U) (s : Scalars O V),
      v U h (O.obj.map i.op s) = v V (i.le h) s)
    (inj : ∀ (U : Opens X) (h : x ∈ U) (s t : Scalars O U), v U h s = v U h t →
      germ O.obj U x h s = germ O.obj U x h t)
    (sur : ∀ r, ∃ U h s, v U h s = r) :
    ∃ E : analyticStalk O x ≃+* R, ∀ U h s, E (germ O.obj U x h s) = v U h s := by
  choose D m a ha using fun t : analyticStalk O x => exists_germ_eq O.obj t
  let p := fun t => v (D t) (m t) (a t)
  have hp (U : Opens X) (h : x ∈ U) (s : Scalars O U) : p (germ O.obj U x h s) = v U h s := by
    obtain ⟨W,hw,i,j,eq⟩ := germ_eq O.obj x _ h _ s (ha (germ O.obj U x h s))
    exact (res i hw _).symm.trans ((congrArg (v W hw) eq).trans (res j hw s))
  have pair (b c : analyticStalk O x) : ∃ U h s t,
      germ O.obj U x h s = b ∧ germ O.obj U x h t = c := by
    exact ⟨D b ⊓ D c,⟨m b,m c⟩,_,_,
      (germ_res_apply O.obj (Opens.infLELeft _ _) _ _ _).trans (ha b),
      (germ_res_apply O.obj (Opens.infLERight _ _) _ _ _).trans (ha c)⟩
  let H : analyticStalk O x →+* R := {
    toFun := p
    map_zero' := by simpa using hp ⊤ trivial 0
    map_one' := by simpa using hp ⊤ trivial 1
    map_add' := by
      intro b c
      obtain ⟨U,h,s,t,rfl,rfl⟩ := pair b c
      rw [← map_add,hp,hp,hp,map_add]
    map_mul' := by
      intro b c
      obtain ⟨U,h,s,t,rfl,rfl⟩ := pair b c
      rw [← map_mul,hp,hp,hp,map_mul] }
  have bij : Function.Bijective p := by
    constructor
    · intro b c
      obtain ⟨U,h,s,t,rfl,rfl⟩ := pair b c
      rw [hp,hp]
      exact inj U h s t
    · intro r
      obtain ⟨U,h,s,rfl⟩ := sur r
      exact ⟨_,hp U h s⟩
  exact ⟨RingEquiv.ofBijective H bij,hp⟩

lemma discOpen (a : Cn n) (r : Polyradius n) : IsOpen (polydisc a r) := by
  simp only [polydisc, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

theorem manifoldStalk : Expected.manifoldStalk.{u} := by
  classical
  intro X M O n e he x hx
  let rep := fun (U : Opens X) (s : Scalars O.ring U) (z : Cn n) =>
    if h : e.symm z ∈ U then O.eval U s ⟨e.symm z,h⟩ else 0
  have te : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
  have calcRep (U : Opens X) (h : x ∈ U) (s : Scalars O.ring U) (g : Cn n → ℂ)
      (hg : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, O.eval U s ⟨y,hy⟩ = g (e y)) :
      (rep U s : Germ (𝓝 (e x)) ℂ) = g := by
    apply Germ.coe_eq.mpr
    filter_upwards [te (U.isOpen.mem_nhds h),te.eventually hg,
      e.eventually_right_inverse (e.map_source hx)] with z hz eq inv
    exact (dite_eq_left hz).trans ((eq hz).trans (congrArg g inv))
  have mem (U : Opens X) (h : x ∈ U) (s : Scalars O.ring U) :
      (rep U s : Germ (𝓝 (e x)) ℂ) ∈ germRing (e x) := by
    obtain ⟨g,⟨r,c,H⟩,V,hv,hg⟩ :=
      (O.image U _).mp ⟨s,rfl⟩ ⟨x,h⟩ n e he hx
    exact ⟨g,⟨_,discOpen _ r,fun j => by simpa using r.property j,powerReexpand H⟩,
      (calcRep U h s g ((V.isOpen.eventually_mem hv).mono fun y hy m => hg ⟨y,m⟩ hy)).symm⟩
  let v (U : Opens X) (h : x ∈ U) : Scalars O.ring U →+* germRing (e x) := {
    toFun := fun s => ⟨_,mem U h s⟩
    map_zero' := Subtype.ext (calcRep U h 0 (fun _ => 0) (Eventually.of_forall fun _ _ => by simp))
    map_one' := Subtype.ext (calcRep U h 1 (fun _ => 1) (Eventually.of_forall fun _ _ => by simp))
    map_add' := by
      intro s t
      apply Subtype.ext
      apply calcRep U h (s+t) (fun z => rep U s z + rep U t z)
      filter_upwards [e.eventually_left_inverse hx] with y hy m
      simp [rep,hy,m]
    map_mul' := by
      intro s t
      apply Subtype.ext
      apply calcRep U h (s*t) (fun z => rep U s z * rep U t z)
      filter_upwards [e.eventually_left_inverse hx] with y hy m
      simp [rep,hy,m] }
  suffices H : ∃ E : analyticStalk O.ring x ≃+* germRing (e x),
      ∀ U h s, E (germ O.ring.obj U x h s) = v U h s by
    obtain ⟨E,H⟩ := H
    refine ⟨E,fun U h s g hg => ?_⟩
    rw [H]
    exact calcRep U h s g hg
  apply stalkPresentation O.ring x v
  · intro U V i h s
    apply Subtype.ext
    apply calcRep U h _ (rep V s)
    filter_upwards [e.eventually_left_inverse hx] with y hy m
    rw [O.res]
    simp [rep,hy,i.le m]
  · intro U h s t eq
    have hh : rep U s =ᶠ[𝓝 (e x)] rep U t := Germ.coe_eq.mp (congrArg Subtype.val eq)
    obtain ⟨W,hw,ow,m⟩ := mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds h)
      (inter_mem (e.eventually_left_inverse hx) ((e.continuousAt hx).tendsto.eventually hh)))
    let i : (⟨W,ow⟩ : Opens X) ⟶ U := homOfLE fun _ hy => (hw hy).1
    apply germ_ext O.ring.obj ⟨W,ow⟩ m i i
    apply O.inj
    funext y
    rw [O.res,O.res]
    obtain ⟨hu,ey,heq⟩ := hw y.property
    change rep U s (e y.val) = rep U t (e y.val) at heq
    change e.symm (e y.val) = y.val at ey
    unfold rep at heq
    rw [ey,dite_eq_left (show y.val ∈ U from hu),dite_eq_left (show y.val ∈ U from hu)] at heq
    exact heq
  · rintro ⟨_,g,⟨V,o,h,F⟩,rfl⟩
    let U : Opens X := ⟨e.source ∩ e ⁻¹' V,e.isOpen_inter_preimage o⟩
    have H : (holomorphicPredicate M).pred (U := U) (fun y => g (e y.val)) := by
      intro y m d hd hy
      let p := e ∘ d.symm
      have D := M.change d e hd he
      have L := (holomorphicMapIff D.1).mp D
      have ho := L.continuousOn.isOpen_inter_preimage D.1 o
      have hm : d y.val ∈ (d.target ∩ d.symm ⁻¹' e.source) ∩ p ⁻¹' V :=
        ⟨⟨d.map_source hy,by simpa [d.left_inv hy] using y.property.1⟩,
          by simpa [p,d.left_inv hy] using y.property.2⟩
      obtain ⟨r,_,c,hc⟩ := (holomorphicIff ho).mpr
        ((powerDifferentiable F).comp (L.mono Set.inter_subset_left) (fun _ hz => hz.2)) _ hm
      exact ⟨g ∘ p,⟨r,c,hc⟩,⟨d.source,d.open_source⟩,hy,fun z hz => by simp [p,d.left_inv hz]⟩
    obtain ⟨s,hs⟩ := (O.image U _).mpr H
    exact ⟨U,⟨hx,h⟩,s,Subtype.ext (calcRep U ⟨hx,h⟩ s g
      (Eventually.of_forall fun y hy => congrFun hs ⟨y,hy⟩))⟩

namespace Model
variable {k : ℕ}
structure Data (n k : ℕ) where
  V : Opens (Cn n)
  f : Fin k → Cn n → ℂ
  H : ∀ i, HolomorphicOn (f i) V

variable (D : Data n k)
abbrev Z := TopCat.of {z : Cn n // z ∈ D.V ∧ ∀ i, D.f i z = 0}
def I (x : Z D) := Ideal.span (Set.range fun i =>
  ambientGerm (D.f i) D.V.isOpen (D.H i) x.val x.property.1)
abbrev Q (x : Z D) := ↥(germRing x.val) ⧸ I D x
abbrev q (x : Z D) := Ideal.Quotient.mk (I D x)

structure Rep (n : ℕ) where
  V : Opens (Cn n)
  f : Cn n → ℂ
  H : HolomorphicOn f V

def atPoint (a : Rep n) (x : Cn n) (h : x ∈ a.V) := ambientGerm a.f a.V.isOpen a.H x h
def plus (a b : Rep n) : Rep n := ⟨a.V ⊓ b.V,a.f + b.f,
  (holomorphicIff (a.V.isOpen.inter b.V.isOpen)).2
  (((powerDifferentiable a.H).mono Set.inter_subset_left).add
    ((powerDifferentiable b.H).mono Set.inter_subset_right))⟩
def times (a b : Rep n) : Rep n := ⟨a.V ⊓ b.V,a.f * b.f,
  (holomorphicIff (a.V.isOpen.inter b.V.isOpen)).2
  (((powerDifferentiable a.H).mono Set.inter_subset_left).mul
    ((powerDifferentiable b.H).mono Set.inter_subset_right))⟩
def minus (a : Rep n) : Rep n := ⟨a.V,-a.f,
  (holomorphicIff a.V.isOpen).2 (powerDifferentiable a.H).neg⟩
def constRep (c : ℂ) : Rep n := ⟨⊤,fun _ => c,
  (holomorphicIff isOpen_univ).2 (differentiableOn_const _)⟩
lemma repExists {z : Cn n} (g : germRing z) :
    ∃ (a : Rep n) (h : z ∈ a.V), atPoint a z h = g := by
  rcases g with ⟨_,f,⟨U,o,h,H⟩,rfl⟩
  exact ⟨⟨⟨U,o⟩,f,H⟩,h,rfl⟩

/-- Extend each ideal expression by extending its coefficients. The neighborhood
may depend on the expression. -/
lemma spreads (x : Z D) (g : germRing x.val) (hg : g ∈ I D x) :
    ∃ (a : Rep n) (h : x.val ∈ a.V), atPoint a x.val h = g ∧
      ∀ᶠ y in 𝓝 x, ∀ hy : y.val ∈ a.V, atPoint a y.val hy ∈ I D y := by
  unfold I at hg
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨⟨D.V,D.f i,D.H i⟩,x.property.1,rfl,Eventually.of_forall fun y _ =>
      Ideal.subset_span (Set.mem_range_self i)⟩
  | zero => exact ⟨constRep 0,trivial,rfl,Eventually.of_forall fun y _ => (I D y).zero_mem⟩
  | add g l _ _ ih il =>
    obtain ⟨a,h,rfl,ha⟩ := ih
    obtain ⟨b,m,rfl,hb⟩ := il
    refine ⟨plus a b,⟨h,m⟩,rfl,?_⟩
    filter_upwards [ha,hb] with y p r hy
    exact (I D y).add_mem (p hy.1) (r hy.2)
  | smul g l _ ih =>
    obtain ⟨a,h,rfl⟩ := repExists g
    obtain ⟨b,m,rfl,hb⟩ := ih
    refine ⟨times a b,⟨h,m⟩,rfl,?_⟩
    filter_upwards [hb] with y p hy
    exact (I D y).smul_mem (atPoint a y.val hy.1) (p hy.2)

lemma agree (x : Z D) (a b : Rep n) (h : x.val ∈ a.V) (m : x.val ∈ b.V)
    (eq : q D x (atPoint a x.val h) = q D x (atPoint b x.val m)) :
    ∀ᶠ y in 𝓝 x, ∀ (i : y.val ∈ a.V) (j : y.val ∈ b.V),
      q D y (atPoint a y.val i) = q D y (atPoint b y.val j) := by
  obtain ⟨c,l,ec,hc⟩ := spreads D x _ (Ideal.Quotient.eq.mp eq)
  have E : c.f =ᶠ[𝓝 x.val] a.f - b.f := Germ.coe_eq.mp (congrArg Subtype.val ec)
  have t := (continuous_subtype_val : Continuous (fun y : Z D => y.val)).tendsto x
  filter_upwards [hc,t (c.V.isOpen.mem_nhds l),t.eventually E.eventuallyEq_nhds] with y hy i ey p r
  apply Ideal.Quotient.eq.mpr
  have e : atPoint c y.val i = atPoint a y.val p - atPoint b y.val r :=
    Subtype.ext (Germ.coe_eq.mpr ey)
  exact e ▸ hy i

/-- Sections locally come from one ambient holomorphic function, with equality
measured in each quotient ring so that nilpotent sections are retained. -/
def localRep : TopCat.LocalPredicate (Q D) where
  pred {U} s := ∀ x : U, ∃ a : Rep n, ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ U,
    ∃ h : y.val ∈ a.V, s ⟨y,hy⟩ = q D y (atPoint a y.val h)
  res i s hs x := by
    obtain ⟨a,h⟩ := hs ⟨x.val,i.le x.property⟩
    exact ⟨a,h.mono fun y hy m => hy (i.le m)⟩
  locality s hs x := by
    obtain ⟨W,m,i,h⟩ := hs x
    obtain ⟨a,ha⟩ := h ⟨x.val,m⟩
    refine ⟨a,?_⟩
    filter_upwards [W.isOpen.mem_nhds m,ha] with y hy p _
    exact p hy

def scalarAt (x : Z D) : ℂ →+* Q D x where
  toFun c := q D x (atPoint (constRep c) x.val trivial)
  map_zero' := map_zero (q D x)
  map_one' := map_one (q D x)
  map_add' c d := map_add (q D x) (atPoint (constRep c) x.val trivial)
    (atPoint (constRep d) x.val trivial)
  map_mul' c d := map_mul (q D x) (atPoint (constRep c) x.val trivial)
    (atPoint (constRep d) x.val trivial)

lemma scalarLocal (U : Opens (Z D)) (c : ℂ) :
    (localRep D).pred (U := U) (fun x => scalarAt D x.val c) :=
  fun _ => ⟨constRep c,Eventually.of_forall fun _ _ => ⟨trivial,rfl⟩⟩

def sections (U : Opens (Z D)) : Subring (∀ x : U, Q D x.val) where
  carrier := {s | (localRep D).pred (U := U) s}
  zero_mem' := by simpa using! scalarLocal D U 0
  one_mem' := by simpa using! scalarLocal D U 1
  neg_mem' := by
    intro s hs x
    obtain ⟨a,ha⟩ := hs x
    refine ⟨minus a,?_⟩
    filter_upwards [ha] with y p hy
    obtain ⟨i,eq⟩ := p hy
    exact ⟨i,(congrArg Neg.neg eq).trans (map_neg (q D y) _).symm⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨a,ha⟩ := hs x
    obtain ⟨b,hb⟩ := ht x
    refine ⟨plus a b,?_⟩
    filter_upwards [ha,hb] with y p r hy
    obtain ⟨i,ei⟩ := p hy
    obtain ⟨j,ej⟩ := r hy
    exact ⟨⟨i,j⟩,(congrArg₂ (· + ·) ei ej).trans (map_add (q D y) _ _).symm⟩
  mul_mem' := by
    intro s t hs ht x
    obtain ⟨a,ha⟩ := hs x
    obtain ⟨b,hb⟩ := ht x
    refine ⟨times a b,?_⟩
    filter_upwards [ha,hb] with y p r hy
    obtain ⟨i,ei⟩ := p hy
    obtain ⟨j,ej⟩ := r hy
    exact ⟨⟨i,j⟩,(congrArg₂ (· * ·) ei ej).trans (map_mul (q D y) _ _).symm⟩

def familyPresheaf : (Z D).Presheaf RingCat where
  obj U := RingCat.of (sections D U.unop)
  map {U V} i := RingCat.ofHom ({
    toFun := fun s => ⟨fun x => s.val ⟨x.val,i.unop.le x.property⟩,(localRep D).res i.unop s.val s.property⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl } : sections D U.unop →+* sections D V.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf : Rings (Z D) :=
  ⟨familyPresheaf D,by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).mpr
    exact TopCat.subpresheafToTypes.isSheaf (localRep D)⟩

def ev (x : Z D) (U : Opens (Z D)) (h : x ∈ U) : Scalars (sheaf D) U →+* Q D x where
  toFun := fun (s : sections D U) => s.val ⟨x,h⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def region (a : Rep n) : Opens (Z D) :=
  ⟨Subtype.val ⁻¹' a.V,a.V.isOpen.preimage continuous_subtype_val⟩

def inducedSection (a : Rep n) : sections D (region D a) :=
  ⟨fun x => q D x.val (atPoint a x.val.val x.property),
    fun _ => ⟨a,Eventually.of_forall fun _ h => ⟨h,rfl⟩⟩⟩

lemma present (x : Z D) :
    ∃ E : analyticStalk (sheaf D) x ≃+* Q D x, ∀ U h s,
      E (germ (sheaf D).obj U x h s) = ev D x U h s := by
  apply stalkPresentation (sheaf D) x (ev D x)
  · intros; rfl
  · intro U h s t eq
    change sections D U at s t
    obtain ⟨a,ha⟩ := s.property ⟨x,h⟩
    obtain ⟨b,hb⟩ := t.property ⟨x,h⟩
    obtain ⟨i,ei⟩ := ha.self_of_nhds h
    obtain ⟨j,ej⟩ := hb.self_of_nhds h
    have H := agree D x a b i j (ei.symm.trans (eq.trans ej))
    obtain ⟨W,hw,ow,m⟩ := mem_nhds_iff.mp
      (inter_mem (U.isOpen.mem_nhds h) (inter_mem ha (inter_mem hb H)))
    let l : (⟨W,ow⟩ : Opens (Z D)) ⟶ U := homOfLE fun _ hy => (hw hy).1
    apply germ_ext (sheaf D).obj ⟨W,ow⟩ m l l
    apply Subtype.ext
    funext y
    obtain ⟨hu,p,r,k⟩ := hw y.property
    obtain ⟨u,e⟩ := p hu
    obtain ⟨v,d⟩ := r hu
    exact e.trans ((k u v).trans d.symm)
  · intro r
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨a,h,rfl⟩ := repExists g
    exact ⟨region D a,h,inducedSection D a,rfl⟩

def E (x : Z D) := (present D x).choose
def projection (x : Z D) := (E D x).symm.toRingHom.comp (q D x)
lemma onto (x : Z D) : Function.Surjective (projection D x) :=
  (E D x).symm.surjective.comp Ideal.Quotient.mk_surjective

lemma localStalk (x : Z D) : IsLocalRing (analyticStalk (sheaf D) x) := by
  have hk : I D x ≤ RingHom.ker (germValue x.val) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact x.property.2 i
  let v := Ideal.Quotient.lift (I D x) (germValue x.val) (fun _ h => hk h)
  let := (v.comp (E D x).toRingHom).domain_nontrivial
  exact IsLocalRing.of_surjective' ((projection D x).comp (translateGerm 0 x.val))
    ((onto D x).comp (translate_onto 0 x.val))

def scalars (U : Opens (Z D)) : ℂ →+* sections D U where
  toFun c := ⟨fun x => scalarAt D x.val c,scalarLocal D U c⟩
  map_zero' := Subtype.ext (funext fun x => map_zero (scalarAt D x.val))
  map_one' := Subtype.ext (funext fun x => map_one (scalarAt D x.val))
  map_add' c d := Subtype.ext (funext fun x => map_add (scalarAt D x.val) c d)
  map_mul' c d := Subtype.ext (funext fun x => map_mul (scalarAt D x.val) c d)

def structureSheaf : LocalComplexSheaf (Z D) where
  ring := sheaf D
  comm U := fun (a b : sections D U) => Subtype.ext (funext fun x => mul_comm (a.val x) (b.val x))
  scalar := scalars D
  natural _ _ := rfl
  localRing := localStalk D

def chart : AnalyticChart (structureSheaf D) n where
  domain := ⊤
  coord x := x.val.val
  embedding := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  ambient := D.V
  count := k
  eqn := D.f
  holo := D.H
  image := by
    ext z
    exact ⟨fun ⟨x,h⟩ => h ▸ x.val.property,fun h => ⟨⟨⟨z,h⟩,trivial⟩,rfl⟩⟩
  inside x := x.val.property.1
  proj x := projection D x.val
  onto x := onto D x.val
  kernel x g := by
    change (E D x.val).symm (q D x.val g) = 0 ↔ g ∈ I D x.val
    rw [map_eq_zero_iff _ (E D x.val).symm.injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  constants x c g hg := by
    change (E D x.val).symm (q D x.val g) = germ (sheaf D).obj ⊤ x.val x.property (scalars D ⊤ c)
    apply (E D x.val).symm_apply_eq.mpr
    refine Eq.trans ?_ ((present D x.val).choose_spec ⊤ x.property (scalars D ⊤ c)).symm
    exact congrArg (q D x.val) (show g = atPoint (constRep c) x.val.val trivial from Subtype.ext hg)
  sections V f hf x hx := by
    let a : Rep n := ⟨V,f,hf⟩
    refine ⟨region D a,le_top,inducedSection D a,hx,fun y => ⟨y.property,?_⟩⟩
    symm
    apply (E D y.val).symm_apply_eq.mpr
    exact ((present D y.val).choose_spec (region D a) y.property (inducedSection D a)).symm

def space : ComplexSpace (Z D) where
  toLocalComplexSheaf := structureSheaf D
  hausdorff := by infer_instance
  cover _ := ⟨n,chart D,trivial⟩
end Model

theorem finiteModel : Expected.finiteModel := by
  intro n k V f H Z
  let D : Model.Data n k := ⟨V,f,H⟩
  exact ⟨Model.space D,Model.chart D,rfl,fun _ => rfl,rfl,rfl,fun _ => rfl⟩

end FourVolumes.AN05.SpaceCharts
