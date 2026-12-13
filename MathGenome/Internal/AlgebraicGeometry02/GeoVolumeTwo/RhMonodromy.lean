import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Algebra.Homology.Factorizations.CM5a
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhMonodromy
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

noncomputable section
open CategoryTheory TopologicalSpace Opposite Topology Filter HomologicalComplex
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.Rh
namespace GeoVolumeTwo.RhMonodromy
set_option backward.isDefEq.respectTransparency false

variable {L M : LS}

theorem mapLift (f : L.val ⟶ M.val) {s} (hs : Lift L s) :
    Lift M (fun t => (stalk (loop t)).map f (s t)) := by
  intro t
  obtain ⟨U,a,h⟩ := hs t
  refine ⟨U,f.hom.app (op U) a,h.mono ?_⟩
  rintro u ⟨hu,he⟩
  refine ⟨hu, ?_⟩
  dsimp only
  rw [he]
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply U _ hu f.hom a

private theorem mapCast (f : L.val ⟶ M.val) {x y : torus} (h : x = y)
    (v : (stalk x).obj L.val) :
    (eqToHom (congrArg (fun z => (stalk z).obj M.val) h)) ((stalk x).map f v) =
      (stalk y).map f ((eqToHom (congrArg (fun z => (stalk z).obj L.val) h)) v) := by
  subst y
  rfl

theorem mapTransport (f : L.val ⟶ M.val) {v w} (h : Transport L v w) :
    Transport M ((stalk base).map f v) ((stalk base).map f w) := by
  obtain ⟨s,hs,rfl,rfl⟩ := h
  exact ⟨_,mapLift (L := L) (M := M) f hs, mapCast (L := L) (M := M) f start _,
    mapCast (L := L) (M := M) f finish _⟩

theorem intertwines : Specs.GeoVolumeTwo.RhMonodromy.intertwines := by
  intro L M T S h k f
  ext v
  exact ((k _ _).mp (mapTransport (M := M) f ((h v _).mpr rfl))).symm

theorem positive_unique {T S : Rh.fiber L ≅ Rh.fiber L} (h : Positive L T) (k : Positive L S) :
    T = S := by
  apply Iso.ext
  ext v
  exact (h v _).mp ((k v _).mpr rfl)

theorem cellularMap : Specs.GeoVolumeTwo.RhMonodromy.cellularMap := by
  intro V W T S f hf
  let i := doubleXIso₀ (S.hom - 𝟙 W) step
  let j₁ := doubleXIso₁ (S.hom - 𝟙 W) step (by decide)
  have comm : (f ≫ i.inv) ≫ (cell S).d (-1) 0 = (T.hom - 𝟙 V) ≫ (f ≫ j₁.inv) := by
    rw [double_d _ step (by decide)]
    simp [i, j₁, Preadditive.comp_sub, Preadditive.sub_comp, hf]
  have hz : ∀ k, (ComplexShape.up ℤ).Rel 0 k → (f ≫ j₁.inv) ≫ (cell S).d 0 k = 0 := by
    intro k _
    rw [double_d_eq_zero₀ _ step _ _ (by decide), Limits.comp_zero]
  let u : cell T ⟶ cell S := mkHomFromDouble step (by decide) _ _ comm hz
  have hu : OnCells f u := by simp [OnCells, u, i, j₁]
  refine ⟨u,hu,?_⟩
  intro v hv
  apply from_double_hom_ext
  · exact (cancel_mono i.hom).mp (hv.1.trans hu.1.symm)
  · exact (cancel_mono j₁.hom).mp (hv.2.trans hu.2.symm)


theorem resolution_exists (L : LS) : Nonempty (Rh.Resolution L) := by
  obtain ⟨I,i,hi,hI,hb⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (single.obj L.val) (-1)
  exact ⟨⟨I,CochainComplex.isKInjective_of_injective I (-1),i,hi⟩⟩

open DerivedCategory in
theorem lift_resolution (R : Rh.Resolution L) (P : Rh.Resolution M)
    (f : L.val ⟶ M.val) :
    ∃ g : R.I ⟶ P.I, Nonempty (Homotopy (R.aug ≫ g) (single.map f ≫ P.aug)) := by
  have := P.inj
  have := R.exact
  let q := HomotopyCategory.quotient (Sh torus) (ComplexShape.up ℤ)
  have hi : IsIso (Qh.map (q.map R.aug)) := by
    have he : Qh.map (q.map R.aug) =
        (quotientCompQhIso _).hom.app _ ≫ Q.map R.aug ≫ (quotientCompQhIso _).inv.app _ := by
      rw [quotientCompQhIso_inv_naturality]
      simp [q]
    rw [he]
    infer_instance
  obtain ⟨a,ha⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (q.obj R.I) P.I).surjective
    (inv (Qh.map (q.map R.aug)) ≫ Qh.map (q.map (single.map f ≫ P.aug)))
  obtain ⟨g,hg⟩ := q.map_surjective a
  refine ⟨g,⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ P.I).injective
  change Qh.map (q.map (R.aug ≫ g)) = _
  rw [q.map_comp, hg, Qh.map_comp, ha, IsIso.hom_inv_id_assoc]

open TopCat.Presheaf
set_option backward.defeqAttrib.useBackward true
private theorem constant_germ {X : TopCat.{0}} (V : Vec) (x : X) :
    IsIso (germ ((Functor.const (Opens X)ᵒᵖ).obj V) ⊤ x trivial) := by
  let F : X.Presheaf Vec := (Functor.const (Opens X)ᵒᵖ).obj V
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro s t h
    obtain ⟨W,_,i,k,e⟩ := germ_eq F (U := ⊤) (V := ⊤) x trivial trivial s t h
    exact e
  · intro s
    obtain ⟨W,hW,t,rfl⟩ := exists_germ_eq F s
    exact ⟨t, (germ_res_apply F (homOfLE (show W ≤ ⊤ from le_top)) x hW t).symm⟩

private theorem constant_frame {X : TopCat.{0}} (V : Vec) (F : Sh X)
    (e : (constantSheaf (Opens.grothendieckTopology X) Vec).obj V ≅ F) :
    ∃ a : V ⟶ F.obj.obj (op ⊤), ∀ x : X, IsIso (a ≫ germ F.obj ⊤ x trivial) := by
  let P : X.Presheaf Vec := (Functor.const (Opens X)ᵒᵖ).obj V
  let η := toSheafify (Opens.grothendieckTopology X) P
  let φ : P ⟶ F.obj := η ≫ (TopCat.Sheaf.forget Vec X).map e.hom
  refine ⟨φ.app (op ⊤), fun x => ?_⟩
  rw [← stalkFunctor_map_germ]
  have : IsIso (germ P ⊤ x trivial) := constant_germ V x
  have : IsIso ((stalkFunctor Vec x).map η) := stalkFunctor_map_unit_toSheafify_isIso x Vec P
  unfold φ
  rw [Functor.map_comp]
  infer_instance

open CategoryTheory.Limits in
private theorem transfer_frame {X Y : TopCat.{0}} {f : X ⟶ Y} (hf : IsOpenEmbedding f)
    (F : Sh Y) (V : Vec) (a : V ⟶ F.obj.obj (op (hf.functor.obj ⊤)))
    (ha : ∀ x : X, IsIso (a ≫ germ ((hf.sheafPullback Vec).obj F).obj ⊤ x trivial))
    (x : X) :
    IsIso (a ≫ germ F.obj (hf.functor.obj ⊤) (f x) ⟨x,trivial,rfl⟩) := by
  have := Functor.initial_of_adjunction (hf.adjunctionNhds x)
  let e := Functor.Final.colimitIso (hf.functorNhds x).op
    ((OpenNhds.inclusion (f x)).op ⋙ F.obj)
  have he : germ ((hf.sheafPullback Vec).obj F).obj ⊤ x trivial ≫ e.hom =
      germ F.obj (hf.functor.obj ⊤) (f x) ⟨x,trivial,rfl⟩ :=
    colimit.ι_pre ((OpenNhds.inclusion (f x)).op ⋙ F.obj) (hf.functorNhds x).op
      (op ⟨⊤, trivial⟩)
  rw [← he, ← Category.assoc]
  have := ha x
  infer_instance

theorem local_frame (L : LS) (x : torus) :
    ∃ U : Opens torus, x ∈ U ∧ ∃ (r : ℕ) (a : ModuleCat.of ℂ (Fin r → ℂ) ⟶ L.val.obj.obj (op U)),
      ∀ y (hy : y ∈ U), IsIso (a ≫ germ L.val.obj U y hy) := by
  obtain ⟨U,hx,r,⟨e⟩⟩ := L.property x
  let i : TopCat.of U ⟶ torus := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := U.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨a,ha⟩ := constant_frame _ _ (e.symm ≪≫ (hi.sheafPullbackIso Vec).app L.val)
  refine ⟨hi.functor.obj ⊤, ⟨⟨x,hx⟩,trivial,rfl⟩,r,a,?_⟩
  rintro _ ⟨y,_,rfl⟩
  exact transfer_frame hi L.val _ a ha y


theorem finite_fiber (L : LS) : FiniteDimensional ℂ (Rh.fiber L) := by
  obtain ⟨U,h,r,a,ha⟩ := local_frame L Rh.base
  have hs := (ConcreteCategory.isIso_iff_bijective _).mp (ha _ h)
  exact FiniteDimensional.of_surjective (a ≫ germ L.val.obj U Rh.base h).hom hs.2

private theorem bijective_frame (F : Sh torus) (U W : Opens torus) (hw : W ≤ U)
    [PreconnectedSpace W] (V : Vec) (a : V ⟶ F.obj.obj (op U))
    (ha : ∀ y (hy : y ∈ U), IsIso (a ≫ germ F.obj U y hy)) (x : torus) (hx : x ∈ W) :
    Function.Bijective (germ F.obj W x hx) := by
  have hb (y : W) : Function.Bijective (fun v : V =>
      germ F.obj U y.val (hw y.property) (a v)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp (ha _ _)
  have rep (s : Sec F W) : ∃ v : V, s = F.obj.map (homOfLE hw).op (a v) := by
    choose c hc using fun y : W => (hb y).2 (germ F.obj W y.val y.property s)
    have lc : IsLocallyConstant c := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro y
      obtain ⟨O,hy,i,k,e⟩ := germ_eq F.obj y.val (hw y.property) y.property (a (c y)) s (hc y)
      filter_upwards [O.isOpen.preimage (continuous_subtype_val (p := fun z => z ∈ W)) |>.mem_nhds hy]
        with z hz
      apply (hb z).1
      exact (hc z).trans ((germ_res_apply F.obj k z.val hz s).symm.trans
        ((congrArg (germ F.obj O z.val hz) e.symm).trans (germ_res_apply F.obj i z.val hz _)))
    refine ⟨c ⟨x,hx⟩,section_ext F W _ _ ?_⟩
    intro y hy
    rw [germ_res_apply, lc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩]
    exact (hc ⟨y,hy⟩).symm
  constructor
  · intro s t e
    obtain ⟨v,rfl⟩ := rep s
    obtain ⟨w,rfl⟩ := rep t
    rw [germ_res_apply, germ_res_apply] at e
    rw [(hb ⟨x,hx⟩).1 e]
  · intro s
    obtain ⟨v,hv⟩ := (hb ⟨x,hx⟩).2 s
    exact ⟨_,(germ_res_apply F.obj (homOfLE hw) x hx (a v)).trans hv⟩

theorem covering (L : LS) : IsCoveringMap (EtaleSpace.base (F := L.val.obj)) := by
  have : LocallyConnectedSpace torus :=
    (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.locallyConnectedSpace
  apply EtaleSpace.isCoveringMap_base
  intro x
  obtain ⟨U,hx,r,a,ha⟩ := local_frame L x
  obtain ⟨W,hw,ho,hxw,hc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    ‹LocallyConnectedSpace torus› x U (U.isOpen.mem_nhds hx)
  let O : Opens torus := ⟨W,ho⟩
  have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  exact ⟨O,hxw,bijective_frame L.val U O hw _ a ha⟩

theorem loop_continuous : Continuous loop := by
  unfold loop
  exact Continuous.subtype_mk (by fun_prop) _

abbrev Trace (L : LS) := ∀ t, (stalk (loop t)).obj L.val

def trail (L : LS) (s : Trace L) (t : unitInterval) : EtaleSpace L.val.obj :=
  ⟨loop t,s t⟩

theorem continuous_trail {s : Trace L} (hs : Lift L s) : Continuous (trail L s) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨U,a,h⟩ := hs t
  obtain ⟨ht,he⟩ := h.self_of_nhds
  simp only [ContinuousAt, nhds_generateFrom, tendsto_iInf, Set.mem_ofPred_eq, tendsto_principal]
  rintro _ ⟨hV,V,b,rfl⟩
  obtain ⟨hv,hb⟩ := hV
  obtain ⟨W,hw,i,k,e⟩ := germ_eq L.val.obj (loop t) ht hv a b (he.symm.trans hb)
  filter_upwards [h,loop_continuous.continuousAt (W.isOpen.mem_nhds hw)] with u hu huw
  obtain ⟨_,ha⟩ := hu
  exact ⟨k.le huw,ha.trans ((germ_res_apply _ i _ huw a).symm.trans
    ((congrArg (germ L.val.obj W (loop u) huw) e).trans (germ_res_apply _ k _ huw b)))⟩

private theorem trail_end (L : LS) (s : Trace L) (t : unitInterval) (h : loop t = Rh.base) :
    trail L s t = ⟨Rh.base,endValue L s t h⟩ := by
  suffices ∀ y : torus, ∀ e : loop t = y, trail L s t =
      ⟨y,(eqToHom (congrArg (fun z => (stalk z).obj L.val) e)) (s t)⟩ from this _ h
  rintro _ rfl
  rfl

private theorem same_germ {x : torus} {v w : (stalk x).obj L.val}
    (h : (⟨x,v⟩ : EtaleSpace L.val.obj) = ⟨x,w⟩) : v = w :=
  eq_of_heq (EtaleSpace.mk.inj h).2

theorem transport_exists (L : LS) (v : Rh.fiber L) : ∃ w, Transport L v w := by
  obtain ⟨g,hg,h0⟩ := (covering L).exists_path_lifts ⟨loop,loop_continuous⟩
    ⟨Rh.base,v⟩ start
  have aux (t : unitInterval) : ∃ w : (stalk (loop t)).obj L.val,
      g t = ⟨loop t,w⟩ := by
    have h : (g t).base = loop t := congrFun hg t
    generalize g t = z at *
    rw [← h]
    exact ⟨z.germ,rfl⟩
  choose s hs using aux
  have eq : g = trail L s := funext hs
  have hl : Lift L s := by
    intro t
    obtain ⟨U,_,a,h⟩ := EtaleSpace.exists_section_of_tendsto (g.continuous.continuousAt (x := t))
    rw [eq] at h
    exact ⟨U,a,h⟩
  refine ⟨_,s,hl,same_germ (L := L) ?_,rfl⟩
  rw [← trail_end,← eq]
  exact h0

theorem lift_unique {s r : Trace L} (hs : Lift L s) (hr : Lift L r)
    (t : unitInterval) (h : loop t = Rh.base)
    (he : endValue L s t h = endValue L r t h) : s = r := by
  have ht : trail L s t = trail L r t := by
    rw [trail_end L s t h,trail_end L r t h,he]
  have e := (covering L).eq_of_comp_eq (continuous_trail hs) (continuous_trail hr) rfl t ht
  exact funext fun u => same_germ (L := L) (congrFun e u)


theorem transport_functional {v w z} (h : Transport L v w) (k : Transport L v z) : w = z := by
  obtain ⟨s,hs,rfl,rfl⟩ := h
  obtain ⟨r,hr,he,rfl⟩ := k
  rw [lift_unique hr hs 0 start he]

theorem transport_injective {v w z} (h : Transport L v z) (k : Transport L w z) : v = w := by
  obtain ⟨s,hs,rfl,rfl⟩ := h
  obtain ⟨r,hr,rfl,he⟩ := k
  rw [lift_unique hr hs 1 finish he]

theorem transport_add {v w x y} (h : Transport L v w) (k : Transport L x y) :
    Transport L (v+x) (w+y) := by
  obtain ⟨s,hs,rfl,rfl⟩ := h
  obtain ⟨r,hr,rfl,rfl⟩ := k
  refine ⟨fun t => s t + r t,?_,?_,?_⟩
  · intro t
    obtain ⟨U,a,ha⟩ := hs t
    obtain ⟨V,b,hb⟩ := hr t
    let i := homOfLE (show U ⊓ V ≤ U from inf_le_left)
    let k := homOfLE (show U ⊓ V ≤ V from inf_le_right)
    refine ⟨U ⊓ V,L.val.obj.map i.op a + L.val.obj.map k.op b,?_⟩
    filter_upwards [ha,hb] with u hu hv
    obtain ⟨hu,ea⟩ := hu
    obtain ⟨hv,eb⟩ := hv
    refine ⟨⟨hu,hv⟩,?_⟩
    rw [ea,eb,map_add,germ_res_apply,germ_res_apply]
  · exact map_add _ _ _
  · exact map_add _ _ _

theorem transport_smul {v w} (h : Transport L v w) (c : ℂ) :
    Transport L (c • v) (c • w) := by
  obtain ⟨s,hs,rfl,rfl⟩ := h
  refine ⟨fun t => c • s t,?_,?_,?_⟩
  · intro t
    obtain ⟨U,a,ha⟩ := hs t
    refine ⟨U,c • a,ha.mono ?_⟩
    rintro u ⟨hu,e⟩
    refine ⟨hu,?_⟩
    dsimp only
    rw [e,map_smul]
  · exact map_smul _ _ _
  · exact map_smul _ _ _

theorem existsPositive : Specs.GeoVolumeTwo.RhMonodromy.existsPositive := by
  intro L
  have := finite_fiber L
  choose f hf using transport_exists L
  let A : Rh.fiber L →ₗ[ℂ] Rh.fiber L :=
    { toFun := f
      map_add' := fun x y => transport_functional (hf _) (transport_add (hf x) (hf y))
      map_smul' := fun c x => transport_functional (hf _) (transport_smul (hf x) c) }
  have hi : Function.Injective A := by
    intro v w h
    change f v = f w at h
    exact transport_injective (hf v) (h.symm ▸ hf w)
  let T : Rh.fiber L ⟶ Rh.fiber L := ModuleCat.ofHom A
  have : IsIso T := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨hi,LinearMap.surjective_of_injective hi⟩
  have hp : Positive L (asIso T) := by
    intro v w
    change Transport L v w ↔ f v = w
    exact ⟨transport_functional (hf v),fun h => h ▸ hf v⟩
  exact ⟨finite_fiber L,asIso T,hp,fun _ h => positive_unique h hp⟩

namespace LogCover

def p (z : ℂ) : torus := ⟨Complex.exp z, Complex.exp_ne_zero _⟩
def period : ℂ := 2 * Real.pi * Complex.I
theorem p0 : p 0 = Rh.base := Subtype.ext Complex.exp_zero
theorem periodic (z : ℂ) : p (z + period) = p z := by
  apply Subtype.ext
  simp [p,period,Complex.exp_add,Complex.exp_two_pi_mul_I]
theorem cp : Continuous p := Complex.isCoveringMap_exp.continuous
abbrev St (L : LS) (x : torus) := ↥((stalk x).obj L.val)
abbrev Family (L : LS) := ∀ z : ℂ, St L (p z)

def Regular (L : LS) (s : Family L) : Prop :=
  ∀ t, ∃ (U : Opens torus) (a : Sec L.val U),
    ∀ᶠ u in 𝓝 t, ∃ h : p u ∈ U, s u = germ L.val.obj U (p u) h a

def graph (L : LS) (s : Family L) (z : ℂ) : EtaleSpace L.val.obj := ⟨p z,s z⟩

theorem regular_iff (L : LS) (s : Family L) : Regular L s ↔ Continuous (graph L s) := by
  constructor
  · intro hs
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨U,a,h⟩ := hs t
    obtain ⟨ht,he⟩ := h.self_of_nhds
    simp only [ContinuousAt, nhds_generateFrom, tendsto_iInf, Set.mem_ofPred_eq, tendsto_principal]
    rintro _ ⟨hV,V,b,rfl⟩
    obtain ⟨hv,hb⟩ := hV
    obtain ⟨W,hw,i,k,e⟩ := germ_eq L.val.obj (p t) ht hv a b (he.symm.trans hb)
    filter_upwards [h,cp.continuousAt (W.isOpen.mem_nhds hw)] with u hu huw
    obtain ⟨_,ha⟩ := hu
    exact ⟨k.le huw,ha.trans ((germ_res_apply _ i _ huw a).symm.trans
      ((congrArg (germ L.val.obj W (p u) huw) e).trans (germ_res_apply _ k _ huw b)))⟩
  · intro hs t
    obtain ⟨U,_,a,h⟩ := EtaleSpace.exists_section_of_tendsto (hs.continuousAt (x := t))
    exact ⟨U,a,h⟩

def sheets (L : LS) : Submodule ℂ (Family L) where
  carrier := {s | Regular L s}
  zero_mem' := by
    intro t
    exact ⟨⊤,0,Eventually.of_forall fun u => ⟨trivial,(map_zero _).symm⟩⟩
  add_mem' := by
    intro s r hs hr t
    obtain ⟨U,a,ha⟩ := hs t
    obtain ⟨V,b,hb⟩ := hr t
    let i := homOfLE (show U ⊓ V ≤ U from inf_le_left)
    let k := homOfLE (show U ⊓ V ≤ V from inf_le_right)
    refine ⟨U ⊓ V,L.val.obj.map i.op a + L.val.obj.map k.op b,?_⟩
    filter_upwards [ha,hb] with u hu hv
    obtain ⟨hu,ea⟩ := hu
    obtain ⟨hv,eb⟩ := hv
    refine ⟨⟨hu,hv⟩,?_⟩
    change s u + r u = _
    rw [ea,eb,map_add,germ_res_apply,germ_res_apply]
  smul_mem' := by
    intro c s hs t
    obtain ⟨U,a,ha⟩ := hs t
    refine ⟨U,c • a,ha.mono ?_⟩
    rintro u ⟨hu,e⟩
    refine ⟨hu,?_⟩
    change c • s u = _
    rw [e,map_smul]

theorem sheet_cont (s : sheets L) : Continuous (graph L s.val) :=
  (regular_iff L _).mp s.property

theorem unpack (L : LS) (g : ℂ → EtaleSpace L.val.obj) (hc : Continuous g)
    (hg : ∀ z, (g z).base = p z) : ∃ s : sheets L, graph L s.val = g := by
  have aux (z : ℂ) : ∃ v : St L (p z), (⟨p z,v⟩ : EtaleSpace L.val.obj) = g z := by
    rw [← hg z]
    exact ⟨_,rfl⟩
  choose s hs using aux
  have he : graph L s = g := funext hs
  exact ⟨⟨s,(regular_iff L _).mpr (he.symm ▸ hc)⟩,he⟩

def eval (L : LS) (z : ℂ) {x : torus} (h : p z = x) : sheets L ≃ₗ[ℂ] St L x := by
  subst x
  let e : sheets L →ₗ[ℂ] St L (p z) := (LinearMap.proj z).comp (sheets L).subtype
  refine LinearEquiv.ofBijective e ⟨?_,?_⟩
  · intro s t h
    have he : graph L s.val z = graph L t.val z := congrArg
      (fun v : St L (p z) => (⟨p z,v⟩ : EtaleSpace L.val.obj)) h
    have hst := (covering L).eq_of_comp_eq (sheet_cont s) (sheet_cont t) rfl z he
    exact Subtype.ext (funext fun u => same_germ (L := L) (congrFun hst u))
  · intro v
    obtain ⟨g,⟨h0,hg⟩,_⟩ := (covering L).existsUnique_continuousMap_lifts
      ⟨p,cp⟩ z ⟨p z,v⟩ rfl
    obtain ⟨s,hs⟩ := unpack L g g.continuous (congrFun hg)
    exact ⟨s,same_germ (L := L) ((congrFun hs z).trans h0)⟩

theorem graph_eval (s : sheets L) (z : ℂ) {x : torus} (h : p z = x) :
    graph L s.val z = ⟨x,eval L z h s⟩ := by
  subst x
  rfl

def shiftSheet (s : sheets L) : sheets L :=
  (unpack L (fun z => graph L s.val (z + period))
    ((sheet_cont s).comp (continuous_id.add continuous_const)) periodic).choose

theorem shift_eval (s : sheets L) (z : ℂ) {x : torus} (h : p z = x) :
    eval L z h (shiftSheet s) = eval L (z+period) ((periodic z).trans h) s := by
  have e : graph L (shiftSheet s).val z = graph L s.val (z+period) :=
    congrFun (unpack L _ ((sheet_cont s).comp (continuous_id.add continuous_const)) periodic).choose_spec z
  rw [graph_eval _ _ h,graph_eval _ _ ((periodic z).trans h)] at e
  exact same_germ (L := L) e

theorem shift_monodromy {T : Rh.fiber L ≅ Rh.fiber L} (h : Positive L T) (s : sheets L) :
    T.hom (eval L 0 p0 s) = eval L 0 p0 (shiftSheet s) := by
  let a : unitInterval → ℂ := fun t => t.val * period
  let g := graph L s.val ∘ a
  have hc : Continuous g := (sheet_cont s).comp (by unfold a; fun_prop)
  have aux (t : unitInterval) : ∃ v : St L (loop t), (⟨loop t,v⟩ : EtaleSpace L.val.obj) = g t :=
    ⟨s.val (a t),rfl⟩
  choose r hr using aux
  have eq : trail L r = g := funext hr
  have hl : Lift L r := by
    intro t
    obtain ⟨U,_,b,hb⟩ := EtaleSpace.exists_section_of_tendsto (hc.continuousAt (x := t))
    rw [← eq] at hb
    exact ⟨U,b,hb⟩
  apply (h _ _).mp
  refine ⟨r,hl,same_germ (L := L) ?_,same_germ (L := L) ?_⟩
  · rw [← trail_end,← graph_eval,eq]
    change graph L s.val (a 0) = _
    simp [a]
  · rw [shift_eval,← trail_end,← graph_eval,eq]
    change graph L s.val (a 1) = _
    simp [a]

def up (u : Rh.fiber L ⟶ Rh.fiber M) : sheets L →ₗ[ℂ] sheets M :=
  (eval M 0 p0).symm.toLinearMap.comp (u.hom.comp (eval L 0 p0).toLinearMap)

theorem up_zero (u : Rh.fiber L ⟶ Rh.fiber M) (s : sheets L) :
    eval M 0 p0 (up u s) = u (eval L 0 p0 s) :=
  (eval M 0 p0).apply_symm_apply _

theorem commutes {T : Rh.fiber L ≅ Rh.fiber L} {S : Rh.fiber M ≅ Rh.fiber M}
    (h : Positive L T) (k : Positive M S) (u : Rh.fiber L ⟶ Rh.fiber M)
    (hu : T.hom ≫ u = u ≫ S.hom) (s : sheets L) :
    up u (shiftSheet s) = shiftSheet (up u s) := by
  apply (eval M 0 p0).injective
  rw [up_zero,← shift_monodromy h,← shift_monodromy k,up_zero]
  exact ConcreteCategory.congr_hom hu _

def down (u : Rh.fiber L ⟶ Rh.fiber M) (z : ℂ) {x : torus} (h : p z = x) :
    St L x →ₗ[ℂ] St M x :=
  (eval M z h).toLinearMap.comp ((up u).comp (eval L z h).symm.toLinearMap)

theorem down_eval (u : Rh.fiber L ⟶ Rh.fiber M) (z : ℂ) {x : torus} (h : p z = x)
    (s : sheets L) : down u z h (eval L z h s) = eval M z h (up u s) := by
  simp [down]

theorem down_shift (u : Rh.fiber L ⟶ Rh.fiber M)
    (hu : ∀ s, up u (shiftSheet s) = shiftSheet (up u s))
    (z : ℂ) {x : torus} (h : p z = x) :
    down u (z+period) ((periodic z).trans h) = down u z h := by
  ext v
  obtain ⟨s,rfl⟩ := (eval L (z+period) ((periodic z).trans h)).surjective v
  rw [down_eval,← shift_eval s z h,down_eval,hu,shift_eval]

theorem independent (u : Rh.fiber L ⟶ Rh.fiber M)
    (hu : ∀ s, up u (shiftSheet s) = shiftSheet (up u s))
    (z w : ℂ) {x : torus} (h : p z = x) (k : p w = x) : down u z h = down u w k := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Subtype.val (h.trans k.symm))
  change z = w + n * period at hn
  subst z
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    revert h
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc]
    intro h
    have e := (periodic _).symm.trans h
    exact (down_shift u hu _ e).trans (ih e)
  | pred i ih =>
    have he : w + ((↑(-↑i - 1 : ℤ) : ℂ)) * period + period = w + ((↑(-↑i : ℤ) : ℂ)) * period := by
      push_cast
      ring
    refine (down_shift u hu _ h).symm.trans ?_
    rw [← he] at ih
    exact ih _

theorem plog (x : torus) : p (Complex.log x.val) = x := Subtype.ext (Complex.exp_log x.property)
def descend (u : Rh.fiber L ⟶ Rh.fiber M) (x : torus) : St L x →ₗ[ℂ] St M x :=
  down u _ (plog x)

theorem descend_apply (u : Rh.fiber L ⟶ Rh.fiber M)
    (hu : ∀ s, up u (shiftSheet s) = shiftSheet (up u s))
    (z : ℂ) (s : sheets L) :
    descend u (p z) (s.val z) = (up u s).val z := by
  unfold descend
  rw [independent u hu _ z _ rfl]
  exact down_eval u z rfl s

theorem agrees (s : sheets L) (U : Opens torus) (a : Sec L.val U)
    (z : ℂ) (hz : p z ∈ U) (h : s.val z = germ L.val.obj U (p z) hz a) :
    ∀ᶠ w in 𝓝 z, ∃ hw : p w ∈ U, s.val w = germ L.val.obj U (p w) hw a :=
  (sheet_cont s).continuousAt.eventually ((graph L s.val z).eventually_nhds hz a h.symm)

theorem local_image (u : Rh.fiber L ⟶ Rh.fiber M)
    (hu : ∀ s, up u (shiftSheet s) = shiftSheet (up u s))
    (U : Opens torus) (a : Sec L.val U) (x : U) :
    ∃ (W : Opens torus) (_ : x.val ∈ W) (i : W ⟶ U) (b : Sec M.val W),
      ∀ y (hy : y ∈ W), germ M.val.obj W y hy b =
        descend u y (germ L.val.obj U y (i.le hy) a) := by
  obtain ⟨z,hz⟩ : ∃ z, p z = x.val := ⟨_,plog _⟩
  have hx : p z ∈ U := hz.symm ▸ x.property
  obtain ⟨s,hs⟩ := (eval L z rfl).surjective (germ L.val.obj U (p z) hx a)
  obtain ⟨V,b,hb⟩ := (show Regular M (up u s).val from (up u s).property) z
  obtain ⟨O,hO,ho,hzo⟩ := mem_nhds_iff.mp ((agrees s U a z hx hs).and hb)
  have opn : IsOpenMap p := Complex.isCoveringMap_exp.isOpenMap
  let W : Opens torus := ⟨p '' O,opn O ho⟩
  have i : W ≤ U := by
    rintro _ ⟨w,hw,rfl⟩
    exact (hO hw).1.choose
  have k : W ≤ V := by
    rintro _ ⟨w,hw,rfl⟩
    exact (hO hw).2.choose
  refine ⟨W,⟨z,hzo,hz⟩,homOfLE i,M.val.obj.map (homOfLE k).op b,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨⟨_,ha⟩,⟨_,he⟩⟩ := hO hw
  rw [germ_res_apply,← he,← ha,descend_apply u hu]

theorem image_section (u : Rh.fiber L ⟶ Rh.fiber M)
    (hu : ∀ s, up u (shiftSheet s) = shiftSheet (up u s))
    (U : Opens torus) (a : Sec L.val U) :
    ∃ b : Sec M.val U, ∀ x (hx : x ∈ U), germ M.val.obj U x hx b =
      descend u x (germ L.val.obj U x hx a) := by
  choose W hw i b hb using local_image u hu U a
  have hc : U ≤ iSup W := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hw _⟩
  have compat : TopCat.Presheaf.IsCompatible M.val.obj W b := by
    intro x y
    apply section_ext M.val
    intro z hz
    rw [germ_res_apply,germ_res_apply,hb,hb]
  obtain ⟨c,he,_⟩ := TopCat.Sheaf.existsUnique_gluing' M.val W U i hc b compat
  refine ⟨c,fun x hx => ?_⟩
  rw [← germ_res_apply M.val.obj (i ⟨x,hx⟩) x (hw ⟨x,hx⟩),he,hb]

theorem full (u : Rh.fiber L ⟶ Rh.fiber M)
    (hu : ∀ s, up u (shiftSheet s) = shiftSheet (up u s)) :
    ∃ f : L.val ⟶ M.val, (stalk Rh.base).map f = u := by
  choose b hb using image_section u hu
  let a (U : Opens torus) : Sec L.val U →ₗ[ℂ] Sec M.val U :=
    { toFun := b U
      map_add' := by
        intro s t
        apply section_ext M.val
        intro x hx
        rw [map_add,hb,hb,hb,map_add,map_add]
      map_smul' := by
        intro c s
        apply section_ext M.val
        intro x hx
        simp only [RingHom.id_apply,map_smul,hb] }
  let g : L.val.obj ⟶ M.val.obj :=
    { app := fun U => ModuleCat.ofHom (a U.unop)
      naturality := by
        rintro ⟨U⟩ ⟨V⟩ i
        ext s
        change b V (L.val.obj.map i s) = M.val.obj.map i (b U s)
        apply section_ext M.val
        intro x hx
        rw [hb,germ_res_apply',germ_res_apply',hb] }
  let f : L.val ⟶ M.val := ⟨g⟩
  refine ⟨f,?_⟩
  ext v
  obtain ⟨U,hx,s,rfl⟩ := exists_germ_eq L.val.obj (x := Rh.base) v
  change (stalkFunctor Vec Rh.base).map g _ = _
  rw [stalkFunctor_map_germ_apply]
  refine (hb U s _ hx).trans ?_
  unfold descend
  rw [independent u hu _ 0 _ p0]
  obtain ⟨t,ht⟩ := (eval L 0 p0).surjective (germ L.val.obj U Rh.base hx s)
  rw [← ht,down_eval,up_zero]

def mapSheet (f : L.val ⟶ M.val) (s : sheets L) : sheets M := by
  refine ⟨fun z => (stalk (p z)).map f (s.val z),?_⟩
  intro z
  obtain ⟨U,a,h⟩ := (show Regular L s.val from s.property) z
  refine ⟨U,f.hom.app (op U) a,h.mono ?_⟩
  rintro w ⟨hw,e⟩
  refine ⟨hw,?_⟩
  change (stalk (p w)).map f (s.val w) = _
  rw [e]
  exact stalkFunctor_map_germ_apply U _ hw f.hom a

theorem eval_map (f : L.val ⟶ M.val) (s : sheets L) (z : ℂ) {x} (h : p z = x) :
    eval M z h (mapSheet (L := L) (M := M) f s) = (stalk x).map f (eval L z h s) := by
  subst x
  rfl

theorem faithful (f g : L.val ⟶ M.val) (h : (stalk Rh.base).map f = (stalk Rh.base).map g) :
    f = g := by
  have e (s : sheets L) :
      mapSheet (M := M) f s = mapSheet (M := M) g s := by
    apply (eval M 0 p0).injective
    rw [eval_map,eval_map,h]
  have he (x : torus) (v : St L x) : (stalk x).map f v = (stalk x).map g v := by
    obtain ⟨s,rfl⟩ := (eval L _ (plog x)).surjective v
    rw [← eval_map (M := M),← eval_map (M := M),e]
  apply (TopCat.Sheaf.forget Vec torus).map_injective
  apply NatTrans.ext
  funext U
  obtain ⟨U⟩ := U
  ext s
  apply section_ext M.val U
  intro x hx
  exact (stalkFunctor_map_germ_apply U x hx f.hom s).symm.trans
    ((he x _).trans (stalkFunctor_map_germ_apply U x hx g.hom s))

end LogCover

theorem fullyFaithful : Specs.GeoVolumeTwo.RhMonodromy.fullyFaithful := by
  intro L M T S h k u hu
  obtain ⟨f,hf⟩ := LogCover.full u (LogCover.commutes h k u hu)
  exact ⟨f,hf,fun g hg => LogCover.faithful (L := L) (M := M) g f (hg.trans hf.symm)⟩


namespace Realize
open LogCover
private theorem of_frame {X : TopCat.{0}} (V : Vec) (F : Sh X)
    (a : V ⟶ F.obj.obj (op ⊤)) (ha : ∀ x : X, IsIso (a ≫ germ F.obj ⊤ x trivial)) :
    Nonempty (F ≅ (constantSheaf (Opens.grothendieckTopology X) Vec).obj V) := by
  let J := Opens.grothendieckTopology X
  let P : X.Presheaf Vec := (Functor.const (Opens X)ᵒᵖ).obj V
  let φ : P ⟶ F.obj :=
    { app := fun U => a ≫ F.obj.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op
      naturality := by
        intro U W i
        change 𝟙 V ≫ _ = _
        rw [Category.id_comp, Category.assoc, ← F.obj.map_comp]
        rfl }
  let ψ : (constantSheaf J Vec).obj V ⟶ F := ⟨sheafifyLift J φ F.property⟩
  have hi (x : X) : IsIso ((stalkFunctor Vec x).map ψ.hom) := by
    have hη := stalkFunctor_map_unit_toSheafify_isIso x Vec P
    have hg : IsIso (germ P ⊤ x trivial) := constant_germ V x
    have hh := ha x
    have eq : germ P ⊤ x trivial ≫ (stalkFunctor Vec x).map φ = a ≫ germ F.obj ⊤ x trivial := by
      rw [stalkFunctor_map_germ]
      change (a ≫ F.obj.map (homOfLE (show (⊤ : Opens X) ≤ ⊤ from le_top)).op) ≫ _ = _
      rw [Category.assoc,germ_res]
    have hφ : IsIso ((stalkFunctor Vec x).map φ) := IsIso.of_isIso_fac_left eq
    apply IsIso.of_isIso_fac_left (f := (stalkFunctor Vec x).map (toSheafify J P))
      (h := (stalkFunctor Vec x).map φ)
    rw [← Functor.map_comp]
    exact congrArg _ (toSheafify_sheafifyLift J φ F.property)
  have := isIso_of_stalkFunctor_map_iso ψ
  exact ⟨(asIso ψ).symm⟩

open CategoryTheory.Limits in
private theorem frame_restrict {X Y : TopCat.{0}} {f : X ⟶ Y} (hf : IsOpenEmbedding f)
    (F : Sh Y) (V : Vec) (a : V ⟶ F.obj.obj (op (hf.functor.obj ⊤)))
    (ha : ∀ y (hy : y ∈ hf.functor.obj ⊤), IsIso (a ≫ germ F.obj _ y hy))
    (x : X) : IsIso (a ≫ germ ((hf.sheafPullback Vec).obj F).obj ⊤ x trivial) := by
  have := Functor.initial_of_adjunction (hf.adjunctionNhds x)
  let e := Functor.Final.colimitIso (hf.functorNhds x).op
    ((OpenNhds.inclusion (f x)).op ⋙ F.obj)
  have he : germ ((hf.sheafPullback Vec).obj F).obj ⊤ x trivial ≫ e.hom =
      germ F.obj (hf.functor.obj ⊤) (f x) ⟨x,trivial,rfl⟩ :=
    colimit.ι_pre ((OpenNhds.inclusion (f x)).op ⋙ F.obj) (hf.functorNhds x).op
      (op ⟨⊤, trivial⟩)
  have := ha (f x) ⟨x,trivial,rfl⟩
  apply IsIso.of_isIso_fac_right (f := e.hom) (h := a ≫ germ F.obj (hf.functor.obj ⊤) (f x) ⟨x,trivial,rfl⟩)
  rw [Category.assoc,he]

theorem local_of_frame (F : Sh torus) (V : Vec) [FiniteDimensional ℂ V]
    (hf : ∀ x : torus, ∃ U : Opens torus, x ∈ U ∧ ∃ a : V ⟶ F.obj.obj (op U),
      ∀ y (hy : y ∈ U), IsIso (a ≫ germ F.obj U y hy)) : LocalSystem F := by
  intro x
  obtain ⟨U,hx,a,ha⟩ := hf x
  let i : TopCat.of U ⟶ torus := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := U.isOpen.isOpenEmbedding_subtypeVal
  have le : hi.functor.obj ⊤ ≤ U := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  let b := a ≫ F.obj.map (homOfLE le).op
  have hb (y) (hy : y ∈ hi.functor.obj ⊤) : IsIso (b ≫ germ F.obj _ y hy) := by
    unfold b
    rw [Category.assoc,germ_res]
    exact ha _ _
  obtain ⟨e⟩ := of_frame V ((hi.sheafPullback Vec).obj F) b (frame_restrict hi F V b hb)
  let l : V ≅ ModuleCat.of ℂ (Fin (Module.finrank ℂ V) → ℂ) :=
    (Module.finBasis ℂ V).equivFun.toModuleIso
  exact ⟨U,hx,Module.finrank ℂ V,⟨(hi.sheafPullbackIso Vec).app F ≪≫ e ≪≫
    (constantSheaf _ Vec).mapIso l⟩⟩


variable {V : Vec} (T : V ≅ V)

theorem index_exists (z : ℂ) : ∃ n : ℤ, z = Complex.log (Complex.exp z) + n * period :=
  Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero z)).symm

def index (z : ℂ) := (index_exists z).choose

theorem index_add (z : ℂ) (n : ℤ) : index (z + n * period) = index z + n := by
  have he : Complex.exp (z + n * period) = Complex.exp z :=
    Complex.exp_eq_exp_iff_exists_int.mpr ⟨n,rfl⟩
  have h₁ : z + n * period = Complex.log (Complex.exp (z+n*period)) +
      index (z+n*period) * period := (index_exists _).choose_spec
  have h₂ : z = Complex.log (Complex.exp z) + index z * period := (index_exists _).choose_spec
  rw [he] at h₁
  apply Int.cast_injective (α := ℂ)
  apply mul_right_cancel₀ (show period ≠ 0 by simp [period,Real.pi_ne_zero])
  rw [Int.cast_add,add_mul]
  exact add_left_cancel (a := Complex.log (Complex.exp z))
    (h₁.symm.trans (by rw [← add_assoc,← h₂]))

def weight (z : ℂ) : V ≃ₗ[ℂ] V := T.toLinearEquiv ^ index z

theorem weight_add (z : ℂ) (n : ℤ) (v : V) :
    weight T (z + n * period) v = weight T z ((T.toLinearEquiv ^ n) v) := by
  unfold weight
  rw [index_add,zpow_add]
  rfl

def sections (U : Opens torus) : Submodule ℂ (U → V) where
  carrier := {s | ∀ z, p z ∈ U → ∃ v : V, ∀ᶠ w in 𝓝 z, ∀ h : p w ∈ U,
    s ⟨p w,h⟩ = weight T w v}
  zero_mem' := fun _ _ => ⟨0,Eventually.of_forall fun _ _ => (map_zero _).symm⟩
  add_mem' := by
    intro s t hs ht z hz
    obtain ⟨v,hv⟩ := hs z hz
    obtain ⟨w,hw⟩ := ht z hz
    refine ⟨v+w,?_⟩
    filter_upwards [hv,hw] with y h k hy
    exact (congrArg₂ (· + ·) (h hy) (k hy)).trans (map_add _ _ _).symm
  smul_mem' := by
    intro c s hs z hz
    obtain ⟨v,hv⟩ := hs z hz
    refine ⟨c • v,?_⟩
    filter_upwards [hv] with y h hy
    exact (congrArg (c • ·) (h hy)).trans (map_smul _ _ _).symm

def res {U W : Opens torus} (h : W ≤ U) : sections T U →ₗ[ℂ] sections T W where
  toFun s := ⟨fun x => s.val ⟨x.val,h x.property⟩,by
    intro z hz
    obtain ⟨v,hv⟩ := s.property z (h hz)
    exact ⟨v,hv.mono fun _ e hy => e (h hy)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pre : torus.Presheaf Vec where
  obj U := ModuleCat.of ℂ (sections T U.unop)
  map i := ModuleCat.ofHom (res T i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem glue (ι : Type) (U : ι → Opens torus) (s : ∀ i, sections T (U i))
    (hs : IsCompatible (pre T) U s) :
    ∃! a : sections T (iSup U), IsGluing (pre T) U s a := by
  have pick (x : ↥(iSup U)) : ∃ i, x.val ∈ U i := Opens.mem_iSup.mp x.property
  choose i hi using pick
  let a (x : ↥(iSup U)) := (s (i x)).val ⟨x.val,hi x⟩
  have eq (x : ↥(iSup U)) (j : ι) (h : x.val ∈ U j) : a x = (s j).val ⟨x.val,h⟩ :=
    congrArg (fun t : sections T (U (i x) ⊓ U j) => t.val ⟨x.val,hi x,h⟩) (hs (i x) j)
  have ha : a ∈ sections T (iSup U) := by
    intro z hz
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hz
    obtain ⟨v,hv⟩ := (s j).property z hj
    refine ⟨v,?_⟩
    filter_upwards [hv,cp.continuousAt ((U j).isOpen.mem_nhds hj)] with w hw h k
    exact (eq ⟨p w,k⟩ j h).trans (hw h)
  refine ⟨⟨a,ha⟩,fun j => Subtype.ext (funext fun x => eq _ j x.property),?_⟩
  intro b hb
  apply Subtype.ext
  funext x
  exact congrArg (fun t : sections T (U (i x)) => t.val ⟨x.val,hi x⟩) (hb (i x))

def sheaf : Sh torus := ⟨pre T,(isSheaf_iff_isSheafUniqueGluing _).mpr (fun {ι} => glue T ι)⟩

theorem germ_iff {U W : Opens torus} (x : torus) (hx : x ∈ U) (hy : x ∈ W)
    (s : sections T U) (t : sections T W) :
    germ (pre T) U x hx s = germ (pre T) W x hy t ↔ s.val ⟨x,hx⟩ = t.val ⟨x,hy⟩ := by
  constructor
  · intro he
    obtain ⟨O,ho,i,j,h⟩ := germ_eq (pre T) x hx hy s t he
    exact congrArg (fun b : sections T O => b.val ⟨x,ho⟩) h
  · obtain ⟨z,rfl⟩ : ∃ z, p z = x := ⟨_,plog _⟩
    intro he
    obtain ⟨v,hv⟩ := s.property z hx
    obtain ⟨w,hw⟩ := t.property z hy
    have e := (weight T z).injective (((hv.self_of_nhds hx).symm.trans he).trans (hw.self_of_nhds hy))
    subst w
    obtain ⟨O,hO,ho,hzo⟩ := mem_nhds_iff.mp ((hv.and hw).and
      (cp.continuousAt ((U ⊓ W).isOpen.mem_nhds (show p z ∈ U ⊓ W from ⟨hx,hy⟩))))
    let A : Opens torus := ⟨p '' O,Complex.isCoveringMap_exp.isOpenMap O ho⟩
    have le : A ≤ U ⊓ W := by
      rintro _ ⟨y,h,rfl⟩
      exact (hO h).2
    apply germ_ext (pre T) A ⟨z,hzo,rfl⟩ (homOfLE (le.trans inf_le_left))
      (homOfLE (le.trans inf_le_right))
    apply Subtype.ext
    funext y
    obtain ⟨_,w,hw,rfl⟩ := y
    exact ((hO hw).1.1 _).trans ((hO hw).1.2 _).symm

structure Chart where
  O : Set ℂ
  ho : IsOpen O
  inj : Set.InjOn p O

def chart (z : ℂ) : {c : Chart // z ∈ c.O} := by
  have h := Complex.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective z
  exact ⟨⟨h.choose,h.choose_spec.1,h.choose_spec.2.2⟩,h.choose_spec.2.1⟩

def Chart.U (c : Chart) : Opens torus :=
  ⟨p '' c.O,Complex.isCoveringMap_exp.isOpenMap c.O c.ho⟩
def Chart.branch (c : Chart) (x : c.U) : ℂ :=
  (show ∃ z ∈ c.O, p z = x.val from x.property).choose

theorem Chart.branch_spec (c : Chart) (x : c.U) :
    c.branch x ∈ c.O ∧ p (c.branch x) = x.val :=
  (show ∃ z ∈ c.O, p z = x.val from x.property).choose_spec

theorem Chart.branch_eq (c : Chart) (z : ℂ) (hz : z ∈ c.O) (h : p z ∈ c.U) :
    c.branch ⟨p z,h⟩ = z := c.inj (c.branch_spec _).1 hz (c.branch_spec _).2

def frame (c : Chart) : V →ₗ[ℂ] sections T c.U where
  toFun v := ⟨fun x => weight T (c.branch x) v,by
    intro z hz
    obtain ⟨w,hw,he⟩ := hz
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Subtype.val he)
    change w = z + n * period at hn
    subst w
    refine ⟨(T.toLinearEquiv ^ n) v,?_⟩
    have hc : Continuous (fun y : ℂ => y + n * period) := by fun_prop
    filter_upwards [hc.continuousAt (c.ho.mem_nhds hw)] with y hy h
    have ep : p (y + n * period) = p y :=
      Subtype.ext (Complex.exp_eq_exp_iff_exists_int.mpr ⟨n,rfl⟩)
    have eb : c.branch ⟨p y,h⟩ = y + n * period :=
      c.inj (c.branch_spec _).1 hy ((c.branch_spec _).2.trans ep.symm)
    simp only [eb,weight_add]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

def frameHom (c : Chart) : V ⟶ (sheaf T).obj.obj (op c.U) := ModuleCat.ofHom (frame T c)

theorem frame_iso (c : Chart) (x : torus) (hx : x ∈ c.U) :
    IsIso (frameHom T c ≫ germ (pre T) c.U x hx) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro v w e
    exact (weight T (c.branch ⟨x,hx⟩)).injective
      ((germ_iff T x hx hx (frame T c v) (frame T c w)).mp e)
  · intro v
    obtain ⟨U,hu,s,rfl⟩ := exists_germ_eq (pre T) v
    let t : sections T U := s
    obtain ⟨w,hw⟩ := (weight T (c.branch ⟨x,hx⟩)).surjective (t.val ⟨x,hu⟩)
    exact ⟨w,(germ_iff T x hx hu (frame T c w) t).mpr hw⟩

def system [FiniteDimensional ℂ V] : LS :=
  ⟨sheaf T,local_of_frame _ V (by
    intro x
    obtain ⟨z,rfl⟩ : ∃ z, p z = x := ⟨_,plog _⟩
    obtain ⟨c,hc⟩ := chart z
    exact ⟨c.U,⟨z,hc,rfl⟩,frameHom T c,frame_iso T c⟩)⟩

variable [FiniteDimensional ℂ V]

def q (z : ℂ) {x : torus} (h : p z = x) : V ≅ (AnalyticD.stalk x).obj (system T).val :=
  let c := (chart z).val
  have hx : x ∈ c.U := ⟨z,(chart z).property,h⟩
  have := frame_iso T c x hx
  asIso (frameHom T c ≫ germ (pre T) c.U x hx)

theorem q_value (z : ℂ) {x : torus} (h : p z = x) (v : V)
    (U : Opens torus) (hx : x ∈ U) (s : sections T U) :
    (q T z h).hom v = germ (pre T) U x hx s ↔ weight T z v = s.val ⟨x,hx⟩ := by
  subst x
  let c := (chart z).val
  have hz : p z ∈ c.U := ⟨z,(chart z).property,rfl⟩
  change germ (pre T) c.U (p z) hz (frame T c v) = _ ↔ _
  rw [germ_iff]
  change weight T (c.branch ⟨p z,hz⟩) v = _ ↔ _
  rw [c.branch_eq z (chart z).property]

theorem q_period (v : V) (h : p (0+period) = Rh.base) :
    (q T (0+period) h).hom v = (q T 0 p0).hom (T.hom v) := by
  obtain ⟨U,hx,s,hs⟩ := exists_germ_eq (pre T) (x := Rh.base) ((q T 0 p0).hom (T.hom v))
  rw [← hs,(q_value T _ h v U hx s)]
  have he := (q_value T 0 p0 (T.hom v) U hx s).mp hs.symm
  have hr := weight_add T 0 1 v
  rw [Int.cast_one,one_mul,zpow_one] at hr
  exact hr.trans he

def vector (v : V) : sheets (system T) := by
  refine ⟨fun z => (q T z rfl).hom v,?_⟩
  intro z
  obtain ⟨c,hc⟩ := chart z
  refine ⟨c.U,frame T c v,?_⟩
  filter_upwards [c.ho.mem_nhds hc] with w hw
  have h : p w ∈ c.U := ⟨w,hw,rfl⟩
  refine ⟨h,(q_value T w rfl v c.U h (frame T c v)).mpr ?_⟩
  change weight T w v = weight T (c.branch ⟨p w,h⟩) v
  rw [c.branch_eq w hw]

theorem vector_eval (v : V) (z : ℂ) {x} (h : p z = x) :
    eval (system T) z h (vector T v) = (q T z h).hom v := by
  subst x
  rfl

theorem equivariant {S : Rh.fiber (system T) ≅ Rh.fiber (system T)}
    (h : Positive (system T) S) :
    (q T 0 p0).hom ≫ S.hom = T.hom ≫ (q T 0 p0).hom := by
  ext v
  have e := shift_monodromy h (vector T v)
  rw [shift_eval,vector_eval,vector_eval,q_period] at e
  exact e

end Realize

theorem realizes : Specs.GeoVolumeTwo.RhMonodromy.realizes := by
  intro V h T
  obtain ⟨S,hS,_⟩ := (existsPositive (Realize.system T)).2
  refine ⟨Realize.system T,S,(Realize.q T 0 LogCover.p0).symm,hS,?_⟩
  apply (cancel_epi (Realize.q T 0 LogCover.p0).hom).mp
  simp [← Category.assoc,Realize.equivariant T hS]
  simp

namespace Boundary
open DerivedCategory

abbrev obj (R : Rh.Resolution L) := Q.obj (B.obj R.I)
abbrev lift (R : Rh.Resolution L) (P : Rh.Resolution M) (f : L.val ⟶ M.val) :=
  (lift_resolution R P f).choose

def induced (R : Rh.Resolution L) (P : Rh.Resolution M) (f : L.val ⟶ M.val) :
    obj R ⟶ obj P := Q.map (B.map (lift R P f))

theorem aux {K I : CochainComplex (Sh torus) ℤ} [I.IsKInjective] (g g' : K ⟶ I)
    (he : Q.map g = Q.map g') : Q.map (B.map g) = Q.map (B.map g') := by
  apply Q_map_eq_of_homotopy
  apply boundary.mapHomotopy
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKInjective.Qh_map_bijective _ I).injective
  rw [← cancel_mono ((quotientCompQhIso (Sh torus)).hom.app I),
    quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality,he]

theorem lift_fac (R : Rh.Resolution L) (P : Rh.Resolution M) (f : L.val ⟶ M.val) :
    Q.map R.aug ≫ Q.map (lift R P f) = Q.map (Rh.single.map f) ≫ Q.map P.aug := by
  rw [← Q.map_comp, ← Q.map_comp]
  exact Q_map_eq_of_homotopy _ (lift_resolution R P f).choose_spec.some

theorem induced_eq (R : Rh.Resolution L) (P : Rh.Resolution M) (f : L.val ⟶ M.val)
    (g : R.I ⟶ P.I) (h : Q.map R.aug ≫ Q.map g = Q.map (Rh.single.map f) ≫ Q.map P.aug) :
    induced R P f = Q.map (B.map g) := by
  have := P.inj
  have := R.exact
  exact aux _ _ ((cancel_epi (Q.map R.aug)).mp ((lift_fac R P f).trans h.symm))

theorem induced_comp {N : LS} (R : Rh.Resolution L) (P : Rh.Resolution M) (A : Rh.Resolution N)
    (f : L.val ⟶ M.val) (g : M.val ⟶ N.val) :
    induced R P f ≫ induced P A g = induced R A (f ≫ g) := by
  unfold induced
  rw [← Q.map_comp,← B.map_comp]
  symm
  apply induced_eq
  rw [Q.map_comp,← Category.assoc,lift_fac,Category.assoc,lift_fac,
    Rh.single.map_comp,Q.map_comp,Category.assoc]

theorem induced_id (R : Rh.Resolution L) : induced R R (𝟙 L.val) = 𝟙 _ := by
  rw [induced_eq R R _ (𝟙 R.I) (by simp),B.map_id,Q.map_id]

def changeResolution (R P : Rh.Resolution L) : obj R ≅ obj P where
  hom := induced R P (𝟙 L.val)
  inv := induced P R (𝟙 L.val)
  hom_inv_id := by rw [induced_comp, Category.id_comp,induced_id]
  inv_hom_id := by rw [induced_comp, Category.id_comp,induced_id]

/-- It suffices to compute using one resolution per sheaf and one lift per morphism. -/
theorem comparison_of_choice (R : ∀ L : LS, Rh.Resolution L)
    (e : ∀ (L : LS) (T : Rh.fiber L ≅ Rh.fiber L), Positive L T →
      (obj (R L) ≅ Q.obj (cell T)))
    (he : ∀ (L M : LS) (T : Rh.fiber L ≅ Rh.fiber L) (S : Rh.fiber M ≅ Rh.fiber M)
      (h : Positive L T) (k : Positive M S) (f : L.val ⟶ M.val)
      (u : cell T ⟶ cell S), OnCells (action (L := L) (M := M) f) u →
        induced (R L) (R M) f ≫ (e M S k).hom = (e L T h).hom ≫ Q.map u) :
    Specs.GeoVolumeTwo.RhMonodromy.comparison := by
  refine ⟨resolution_exists,fun L T h P => changeResolution P (R L) ≪≫ e L T h,?_⟩
  intro L M T S h k P A f
  refine ⟨lift_resolution P A f,?_⟩
  rintro g ⟨hg⟩ u hu
  have eq : induced P A f = Q.map (B.map g) := induced_eq P A f g (by
    rw [← Q.map_comp,← Q.map_comp]
    exact Q_map_eq_of_homotopy _ hg)
  simp only [← eq,Iso.trans_hom,changeResolution,Category.assoc]
  rw [← he L M T S h k f u hu, ← Category.assoc, ← Category.assoc,
    induced_comp, induced_comp, Category.comp_id, Category.id_comp]

end Boundary

namespace Circle
open DerivedCategory
variable {V W : Vec}
abbrev pair (V : Vec) := ModuleCat.of ℂ (V × V)
def δ (T : V ≅ V) : pair V ⟶ pair V :=
  ModuleCat.ofHom (show (V × V) →ₗ[ℂ] (V × V) from
    ((LinearMap.snd ℂ V V - LinearMap.fst ℂ V V).prod
      (T.hom.hom.comp (LinearMap.fst ℂ V V) - LinearMap.snd ℂ V V)))

abbrev two (d : V ⟶ V) := double d step
abbrev left (d : V ⟶ V) := doubleXIso₀ d step
abbrev right (d : V ⟶ V) := doubleXIso₁ d step (by decide)

def square (d : V ⟶ V) (e : W ⟶ W) (a b : V ⟶ W) (h : a ≫ e = d ≫ b) :
    two d ⟶ two e :=
  mkHomFromDouble step (by decide) (a ≫ (left e).inv) (b ≫ (right e).inv)
    (by rw [double_d _ step (by decide)]; simp [left,right,reassoc_of% h])
    (by intro j _; rw [double_d_eq_zero₀ _ step _ _ (by decide), Limits.comp_zero])

def fst (V : Vec) : pair V ⟶ V := ModuleCat.ofHom (LinearMap.fst ℂ V V)
def sum (V : Vec) : pair V ⟶ V := ModuleCat.ofHom (LinearMap.fst ℂ V V + LinearMap.snd ℂ V V)
def diag (V : Vec) : V ⟶ pair V := ModuleCat.ofHom (LinearMap.id.prod LinearMap.id)
def incl (V : Vec) : V ⟶ pair V := ModuleCat.ofHom ((0 : Module.End ℂ V).prod LinearMap.id)

def proj (T : V ≅ V) : two (δ T) ⟶ cell T :=
  square _ _ (fst V) (sum V) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change T.hom x.1 - x.1 = x.2 - x.1 + (T.hom x.1 - x.2)
    abel)

def embed (T : V ≅ V) : cell T ⟶ two (δ T) :=
  square _ _ (diag V) (incl V) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x-x,T.hom x-x) = (0,T.hom x-x)
    rw [sub_self])

theorem embed_proj (T : V ≅ V) : embed T ≫ proj T = 𝟙 _ := by
  have h₁ : diag V ≫ fst V = 𝟙 V := rfl
  have h₂ : incl V ≫ sum V = 𝟙 V := by
    ext x
    exact zero_add x
  apply from_double_hom_ext
  · simp [embed,proj,square,left,right,reassoc_of% h₁]
  · simp [embed,proj,square,left,right,reassoc_of% h₂]

def contract (V : Vec) := fst V ≫ incl V

theorem cancel_left (T : V ≅ V) :
    𝟙 (pair V) = δ T ≫ contract V + fst V ≫ diag V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x = ((0 : V) + x.1,(x.2 - x.1) + x.1)
  simp

theorem cancel_right (T : V ≅ V) :
    𝟙 (pair V) = contract V ≫ δ T + sum V ≫ incl V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x = (x.1 - 0 + 0,T.hom 0 - x.1 + (x.1 + x.2))
  simp


def contraction (T : V ≅ V) (i j : ℤ) : (two (δ T)).X i ⟶ (two (δ T)).X j :=
  if h : i = 0 ∧ j = -1 then
    eqToHom (congrArg (two (δ T)).X h.1) ≫ (right (δ T)).hom ≫ contract V ≫
      (left (δ T)).inv ≫ eqToHom (congrArg (two (δ T)).X h.2.symm)
  else 0

def retract (T : V ≅ V) : Homotopy (𝟙 (two (δ T))) (proj T ≫ embed T) where
  hom := contraction T
  zero := by
    intro i j h
    apply dite_eq_right
    rintro ⟨rfl,rfl⟩
    exact h step
  comm := by
    intro i
    by_cases hi : i = -1
    · subst i
      rw [dNext_eq _ step,prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by decide)]
      have e := congrArg (fun f => (left (δ T)).hom ≫ f ≫ (left (δ T)).inv) (cancel_left T)
      simpa [left,right,Preadditive.add_comp,Preadditive.comp_add,proj,embed,square,
        contraction,double_d _ step (by decide)] using e
    by_cases hj : i = 0
    · subst i
      rw [prevD_eq _ step,dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide)]
      have e := congrArg (fun f => (right (δ T)).hom ≫ f ≫ (right (δ T)).inv) (cancel_right T)
      simpa [left,right,Preadditive.add_comp,Preadditive.comp_add,proj,embed,square,
        contraction,double_d _ step (by decide)] using e
    exact (isZero_double_X (δ T) step i hi hj).eq_of_src _ _

def reduction (T : V ≅ V) : Q.obj (two (δ T)) ≅ Q.obj (cell T) where
  hom := Q.map (proj T)
  inv := Q.map (embed T)
  hom_inv_id := by rw [← Q.map_comp,← Q_map_eq_of_homotopy _ (retract T),Q.map_id]
  inv_hom_id := by rw [← Q.map_comp,embed_proj,Q.map_id]

def twice (f : V ⟶ W) : pair V ⟶ pair W := ModuleCat.ofHom (f.hom.prodMap f.hom)

def onCover {T : V ≅ V} {S : W ≅ W} (f : V ⟶ W) (hf : T.hom ≫ f = f ≫ S.hom) :
    two (δ T) ⟶ two (δ S) :=
  square _ _ (twice f) (twice f) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (f x.2 - f x.1, S.hom (f x.1) - f x.2) = (f (x.2-x.1),f (T.hom x.1 - x.2))
    have e : f (T.hom x.1) = S.hom (f x.1) := ConcreteCategory.congr_hom hf _
    rw [map_sub,map_sub,e])

theorem natural {T : V ≅ V} {S : W ≅ W} (f : V ⟶ W) (hf : T.hom ≫ f = f ≫ S.hom)
    (u : cell T ⟶ cell S) (hu : OnCells f u) :
    onCover f hf ≫ proj S = proj T ≫ u := by
  have e : twice f ≫ fst W = fst V ≫ f := rfl
  have k : twice f ≫ sum W = sum V ≫ f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (map_add f.hom x.1 x.2).symm
  apply from_double_hom_ext
  · apply (cancel_mono (left (S.hom - 𝟙 W)).hom).mp
    simp [onCover,proj,square,left,right,hu.1,e]
  · apply (cancel_mono (right (S.hom - 𝟙 W)).hom).mp
    simp [onCover,proj,square,left,right,hu.2,k]

theorem comparison_of_cover (R : ∀ L : LS, Rh.Resolution L)
    (e : ∀ (L : LS) (T : Rh.fiber L ≅ Rh.fiber L), Positive L T →
      (Boundary.obj (R L) ≅ Q.obj (two (δ T))))
    (he : ∀ (L M : LS) (T : Rh.fiber L ≅ Rh.fiber L) (S : Rh.fiber M ≅ Rh.fiber M)
      (h : Positive L T) (k : Positive M S) (f : L.val ⟶ M.val),
        Boundary.induced (R L) (R M) f ≫ (e M S k).hom =
        (e L T h).hom ≫ Q.map (onCover _ (intertwines L M T S h k f))) :
    Specs.GeoVolumeTwo.RhMonodromy.comparison := by
  apply Boundary.comparison_of_choice R (fun L T h => e L T h ≪≫ reduction T)
  intro L M T S h k f u hu
  simp only [Iso.trans_hom,reduction]
  rw [← Category.assoc,he,Category.assoc,← Q.map_comp,natural _ _ u hu,Q.map_comp,Category.assoc]

end Circle

namespace LogCover

theorem on_connected (O : Set ℂ) (hc : IsPreconnected O) (U : Opens torus)
    (h : ∀ z ∈ O, p z ∈ U) (a : Sec L.val U) (z : ℂ) (hz : z ∈ O)
    (s : sheets L) (hs : s.val z = germ L.val.obj U (p z) (h z hz) a) :
    ∀ w (hw : w ∈ O), s.val w = germ L.val.obj U (p w) (h w hw) a := by
  have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp hc
  let c (y : O) : sheets L := (eval L y.val rfl).symm (germ L.val.obj U _ (h _ y.property) a)
  have e (y : O) : (c y).val y.val = germ L.val.obj U _ (h _ y.property) a :=
    (eval L y.val rfl).apply_symm_apply _
  have lc : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (agrees (c y) U a y.val (h _ y.property) (e y))] with u hu
    exact (eval L u.val rfl).injective ((e u).trans hu.choose_spec.symm)
  have es : s = c ⟨z,hz⟩ := (eval L z rfl).injective (hs.trans (e ⟨z,hz⟩).symm)
  intro w hw
  rw [es,lc.apply_eq_of_preconnectedSpace ⟨z,hz⟩ ⟨w,hw⟩]
  exact e ⟨w,hw⟩

theorem realize_on (O : Set ℂ) (ho : IsOpen O) (U : Opens torus) (h : p '' O = U)
    (s : sheets L) (hs : ∀ z ∈ O, ∀ w ∈ O, p z = p w → graph L s.val z = graph L s.val w) :
    ∃ a : Sec L.val U, ∀ z ∈ O, ∀ hz : p z ∈ U, s.val z = germ L.val.obj U (p z) hz a := by
  have pick (x : U) : ∃ z ∈ O, p z = x.val := by
    change x.val ∈ p '' O
    rw [h]
    exact x.property
  choose z hz he using pick
  let v (x : U) := eval L (z x) (he x) s
  have ev (w : ℂ) (hw : w ∈ O) (hU : p w ∈ U) : s.val w = v ⟨p w,hU⟩ := by
    let x : U := ⟨p w,hU⟩
    have eq := hs w hw (z x) (hz x) (he x).symm
    rw [graph_eval s _ (he x)] at eq
    exact same_germ (L := L) eq
  have loc (x : U) : ∃ (W : Opens torus) (_ : x.val ∈ W) (i : W ⟶ U) (b : Sec L.val W),
      ∀ y (hy : y ∈ W), germ L.val.obj W y hy b = v ⟨y,i.le hy⟩ := by
    obtain ⟨V,b,hb⟩ := (show Regular L s.val from s.property) (z x)
    obtain ⟨A,hA,ha,hx⟩ := mem_nhds_iff.mp (hb.and (ho.mem_nhds (hz x)))
    let W : Opens torus := ⟨p '' A,Complex.isCoveringMap_exp.isOpenMap A ha⟩
    have i : W ≤ U := by
      rintro _ ⟨y,hy,rfl⟩
      exact (show p y ∈ (U : Set torus) by rw [← h]; exact ⟨y,(hA hy).2,rfl⟩)
    have k : W ≤ V := by
      rintro _ ⟨y,hy,rfl⟩
      exact (hA hy).1.choose
    refine ⟨W,⟨z x,hx,he x⟩,homOfLE i,L.val.obj.map (homOfLE k).op b,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    rw [germ_res_apply,← (hA hy).1.choose_spec]
    exact ev _ (hA hy).2 _
  choose W hw i b hb using loc
  have hc : U ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,hw _⟩
  have compat : IsCompatible L.val.obj W b := by
    intro x y
    apply section_ext L.val
    intro u hu
    rw [germ_res_apply,germ_res_apply,hb,hb]
  obtain ⟨a,ea,_⟩ := TopCat.Sheaf.existsUnique_gluing' L.val W U i hc b compat
  refine ⟨a,fun w hw' hU => ?_⟩
  rw [← germ_res_apply L.val.obj (i ⟨p w,hU⟩) (p w) (hw ⟨p w,hU⟩),ea,hb]
  exact ev w hw' hU

theorem periodic_graph (s : sheets L) (h : shiftSheet s = s) (z w : ℂ) (e : p z = p w) :
    graph L s.val z = graph L s.val w := by
  have step' (y : ℂ) : graph L s.val y = graph L s.val (y+period) := by
    have eq := congrFun (unpack L _ ((sheet_cont s).comp
      (continuous_id.add continuous_const)) periodic).choose_spec y
    exact (congrArg (fun t : sheets L => graph L t.val y) h.symm).trans eq
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Subtype.val e)
  change z = w + n * period at hn
  subst z
  clear e
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,← step']
    exact ih
  | pred i ih =>
    rw [step',show w + ((↑(-↑i - 1 : ℤ) : ℂ)) * period + period =
      w + ((↑(-↑i : ℤ) : ℂ)) * period by push_cast; ring]
    exact ih

theorem global_section (s : sheets L) (h : shiftSheet s = s) :
    ∃ a : Sec L.val ⊤, ∀ z, s.val z = germ L.val.obj ⊤ (p z) trivial a := by
  have im : p '' Set.univ = ((⊤ : Opens torus) : Set torus) :=
    Set.Subset.antisymm (fun _ _ => trivial) (fun x _ => ⟨_,trivial,plog x⟩)
  obtain ⟨a,ha⟩ := realize_on _ isOpen_univ _ im s (fun z _ w _ => periodic_graph s h z w)
  exact ⟨a,fun z => ha z trivial trivial⟩

theorem global_eq (a : Sec L.val ⊤) (s : sheets L) (z : ℂ)
    (h : s.val z = germ L.val.obj ⊤ (p z) trivial a) {x} (w : ℂ) (hw : p w = x) :
    eval L w hw s = germ L.val.obj ⊤ x trivial a := by
  subst x
  exact on_connected _ isPreconnected_univ ⊤ (fun _ _ => trivial) a z trivial s h w trivial

theorem global_inj (L : LS) (x : torus) :
    Function.Injective (germ L.val.obj ⊤ x trivial) := by
  obtain ⟨z,rfl⟩ : ∃ z, p z = x := ⟨_,plog _⟩
  intro a b h
  obtain ⟨s,hs⟩ := (eval L z rfl).surjective (germ L.val.obj ⊤ (p z) trivial a)
  apply section_ext L.val
  intro y hy
  exact (global_eq a s z hs _ (plog y)).symm.trans (global_eq b s z (hs.trans h) _ (plog y))

theorem global_range {T : Rh.fiber L ≅ Rh.fiber L} (h : Positive L T) (v : Rh.fiber L) :
    v ∈ Set.range (germ L.val.obj ⊤ Rh.base trivial) ↔ T.hom v = v := by
  obtain ⟨s,rfl⟩ := (eval L 0 p0).surjective v
  rw [shift_monodromy h,(eval L 0 p0).injective.eq_iff]
  constructor
  · rintro ⟨a,ha⟩
    have hs : ∀ (x : torus) (e : p 0 = x),
        germ L.val.obj ⊤ x trivial a = eval L 0 e s →
        s.val 0 = germ L.val.obj ⊤ (p 0) trivial a := by
      rintro _ rfl h'
      exact h'.symm
    apply (eval L 0 p0).injective
    rw [shift_eval,global_eq a s 0 (hs _ p0 ha),ha]
  · intro e
    obtain ⟨a,ha⟩ := global_section s e
    exact ⟨a,(global_eq a s 0 (ha 0) _ p0).symm⟩

theorem extend (L : LS) (U : Opens torus) (hc : IsConnected (p ⁻¹' (U : Set torus))) :
    Function.Bijective (L.val.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op) := by
  obtain ⟨z,hz⟩ := hc.nonempty
  change p z ∈ U at hz
  let i := homOfLE (show U ≤ ⊤ from le_top)
  constructor
  · intro a b h
    apply global_inj L (p z)
    rw [← germ_res_apply L.val.obj i _ hz,← germ_res_apply L.val.obj i _ hz b,h]
  · intro a
    obtain ⟨s,hs⟩ := (eval L z rfl).surjective (germ L.val.obj U (p z) hz a)
    have e := on_connected _ hc.isPreconnected U (fun _ h => h) a z hz s hs
    have shift : shiftSheet s = s := by
      apply (eval L z rfl).injective
      rw [shift_eval]
      have aux (y : ℂ) (h : p y = p z) : eval L y h s = germ L.val.obj U (p z) hz a := by
        clear hs
        generalize p z = x at hz h ⊢
        subst x
        exact e y hz
      exact (aux _ _).trans hs.symm
    obtain ⟨b,hb⟩ := global_section s shift
    refine ⟨b,section_ext L.val U _ _ ?_⟩
    intro x hx
    obtain ⟨w,rfl⟩ : ∃ w, p w = x := ⟨_,plog _⟩
    rw [germ_res_apply,← hb]
    exact e w hx

end LogCover

namespace Boundary
open LogCover

abbrev imagePre (L : LS) : line.Presheaf Vec :=
  (TopCat.Presheaf.pushforward Vec Rh.j).obj L.val.obj
abbrev around (U : Opens line) := (Opens.map Rh.j).obj U
abbrev point : line := (0 : ℂ)
abbrev restriction (L : LS) (U : Opens line) :=
  (imagePre L).map (homOfLE (show U ≤ ⊤ from le_top)).op

theorem disk_basis (U : Opens line) (hu : point ∈ U) :
    ∃ W : Opens line, point ∈ W ∧ W ≤ U ∧ IsConnected (p ⁻¹' (around W : Set torus)) := by
  obtain ⟨r,hr,hle⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds hu)
  let W : Opens line := ⟨Metric.ball (0 : ℂ) r,Metric.isOpen_ball⟩
  refine ⟨W,Metric.mem_ball_self hr,hle,?_⟩
  have e : p ⁻¹' (around W : Set torus) = {z : ℂ | z.re < Real.log r} := by
    ext z
    change dist (Complex.exp z) 0 < r ↔ _
    rw [dist_zero_right,Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hr).symm
  rw [e]
  exact ⟨⟨(↑(Real.log r - 1) : ℂ),by simp⟩,(convex_halfSpace_re_lt _).isPreconnected⟩

theorem boundary_iso (L : LS) : IsIso (Γgerm (imagePre L) point) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b h
    obtain ⟨U,hu,i,k,e⟩ := germ_eq (imagePre L) (U := ⊤) (V := ⊤) point trivial trivial a b h
    obtain ⟨W,hw,le,hc⟩ := disk_basis U hu
    apply (LogCover.extend L _ hc).1
    have eq := congrArg ((imagePre L).map (homOfLE le).op) e
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
        ← Functor.map_comp,← Functor.map_comp] at eq
    exact eq
  · intro v
    obtain ⟨U,hu,a,rfl⟩ := exists_germ_eq (imagePre L) (x := point) v
    obtain ⟨W,hw,le,hc⟩ := disk_basis U hu
    obtain ⟨b,hb⟩ := (LogCover.extend L _ hc).2 ((imagePre L).map (homOfLE le).op a)
    refine ⟨b,?_⟩
    exact germ_ext (imagePre L) W hw (homOfLE le_top) (homOfLE le) hb

def toGlobal (L : LS) : boundary.obj L.val ≅ L.val.obj.obj (op ⊤) :=
  have := boundary_iso L
  (asIso (Γgerm (imagePre L) point)).symm

def toFiber (L : LS) : boundary.obj L.val ⟶ Rh.fiber L :=
  (toGlobal L).hom ≫ germ L.val.obj ⊤ Rh.base trivial

theorem injective (L : LS) : Function.Injective (toFiber L) :=
  (global_inj L Rh.base).comp ((ConcreteCategory.isIso_iff_bijective (toGlobal L).hom).mp
    inferInstance).1

theorem range {T : Rh.fiber L ≅ Rh.fiber L} (h : Positive L T) (v : Rh.fiber L) :
    v ∈ Set.range (toFiber L) ↔ T.hom v = v := by
  rw [← global_range h]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(toGlobal L).hom x,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (toGlobal L).hom).mp inferInstance).2 a
    exact ⟨b,rfl⟩

theorem natural (f : L.val ⟶ M.val) :
    boundary.map f ≫ toFiber M = toFiber L ≫ (AnalyticD.stalk Rh.base).map f := by
  have he : (toGlobal L).inv ≫ boundary.map f = f.hom.app (op ⊤) ≫ (toGlobal M).inv :=
    stalkFunctor_map_germ ⊤ point trivial ((TopCat.Presheaf.pushforward Vec Rh.j).map f.hom)
  apply (cancel_epi (toGlobal L).inv).mp
  unfold toFiber
  rw [← Category.assoc,he]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  exact (stalkFunctor_map_germ ⊤ Rh.base trivial f.hom).symm

end Boundary

namespace Sector
open LogCover Real
open scoped Real

structure Arc where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  width : hi ≤ lo + 2 * π

def A : Arc := ⟨0,2*π,by positivity,by simp⟩
def B' : Arc := ⟨-π,π,by linarith [Real.pi_pos],by linarith⟩
def upper : Arc := ⟨0,π,Real.pi_pos,by linarith [Real.pi_pos]⟩
def lower : Arc := ⟨-π,0,by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

variable (c : Arc) (r : ℝ)
def strip : Set ℂ := {z | z.re < r ∧ c.lo < z.im ∧ z.im < c.hi}

theorem open_strip : IsOpen (strip c r) :=
  (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

theorem convex_strip : Convex ℝ (strip c r) :=
  (convex_halfSpace_re_lt r).inter ((convex_halfSpace_im_gt c.lo).inter
    (convex_halfSpace_im_lt c.hi))

def center : ℂ := ⟨r-1,(c.lo+c.hi)/2⟩
theorem center_mem : center c r ∈ strip c r := by
  simp only [center,strip,Set.mem_ofPred_eq]
  constructor
  · linarith
  constructor <;> linarith [c.lt]

theorem inj : Set.InjOn p (strip c r) := by
  intro z hz w hw e
  let a : ℂ := ⟨0,c.lo+π⟩
  have b (y : ℂ) (hy : y ∈ strip c r) : -π < (y-a).im ∧ (y-a).im ≤ π := by
    simp only [Complex.sub_im,a]
    constructor <;> linarith [hy.2.1,hy.2.2,c.width]
  apply sub_left_injective (b := a)
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi (b _ hz).1 (b _ hz).2 (b _ hw).1 (b _ hw).2
  rw [Complex.exp_sub,Complex.exp_sub,show Complex.exp z = Complex.exp w from congrArg Subtype.val e]

def patch : Opens torus := ⟨p '' strip c r,Complex.isCoveringMap_exp.isOpenMap _ (open_strip c r)⟩

def disk : Opens line :=
  ⟨Metric.ball (0 : ℂ) (Real.exp r),Metric.isOpen_ball⟩

theorem in_disk (z : ℂ) : p z ∈ Boundary.around (disk r) ↔ z.re < r := by
  change dist (Complex.exp z) 0 < Real.exp r ↔ _
  rw [dist_zero_right,Complex.norm_exp,Real.exp_lt_exp]

theorem cover : patch A r ⊔ patch B' r = Boundary.around (disk r) := by
  apply le_antisymm
  · suffices ∀ d, patch d r ≤ Boundary.around (disk r) from sup_le (this A) (this B')
    rintro d _ ⟨z,hz,rfl⟩
    exact (in_disk r z).mpr hz.1
  intro x hx
  have e := plog x
  have h := (in_disk r _).mp (e.symm ▸ hx : p (Complex.log x.val) ∈ Boundary.around (disk r))
  rcases (Complex.log_im_le_pi x.val).lt_or_eq with hlt|heq
  · exact Or.inr ⟨_,⟨h,Complex.neg_pi_lt_log_im _,hlt⟩,e⟩
  · exact Or.inl ⟨_,⟨h,by change 0 < _; linarith [Real.pi_pos],
      by change _ < 2*π; linarith [Real.pi_pos]⟩,e⟩

theorem lower_shift {z : ℂ} (hz : z ∈ strip lower r) : z+period ∈ strip A r := by
  simp only [strip,lower,Set.mem_ofPred_eq] at hz
  simp [strip,A,period]
  constructor <;> first | linarith | constructor <;> linarith

theorem a_positive {z : ℂ} (hz : z ∈ strip A r) : 0 < z.im := hz.2.1

theorem overlap : patch A r ⊓ patch B' r = patch upper r ⊔ patch lower r := by
  apply le_antisymm
  · rintro x ⟨⟨z,hz,ez⟩,⟨w,hw,ew⟩⟩
    rcases lt_trichotomy 0 w.im with h|h|h
    · exact Or.inl ⟨w,⟨hw.1,h,hw.2.2⟩,ew⟩
    · exfalso
      have eq : z - (π : ℂ) * Complex.I = w + (π : ℂ) * Complex.I := by
        have b : 0 < z.im ∧ z.im < 2 * π := hz.2
        apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
        · simp; linarith
        · simp; linarith
        · simp; linarith [Real.pi_pos]
        · simp; linarith
        · rw [Complex.exp_sub,Complex.exp_add,Complex.exp_pi_mul_I,
            show Complex.exp z = Complex.exp w from congrArg Subtype.val (ez.trans ew.symm)]
          simp [div_eq_mul_inv]
      have q := congrArg Complex.im eq
      simp at q
      have b : z.im < 2 * π := hz.2.2
      linarith
    · exact Or.inr ⟨w,⟨hw.1,hw.2.1,h⟩,ew⟩
  · rintro _ (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
    · have b : 0 < z.im ∧ z.im < π := hz.2
      exact ⟨⟨z,⟨hz.1,b.1,by change _ < 2*π; linarith⟩,rfl⟩,
        ⟨z,⟨hz.1,by change -π < _; linarith,b.2⟩,rfl⟩⟩
    · have b : -π < z.im ∧ z.im < 0 := hz.2
      exact ⟨⟨_,lower_shift r hz,periodic z⟩,⟨z,⟨hz.1,b.1,by change _ < π; linarith⟩,rfl⟩⟩

theorem disjoint : Disjoint (patch upper r) (patch lower r) := by
  apply disjoint_iff.mpr
  apply le_bot_iff.mp
  rintro x ⟨⟨z,hz,ez⟩,⟨w,hw,ew⟩⟩
  have b : 0 < z.im ∧ z.im < π := hz.2
  have d : -π < w.im ∧ w.im < 0 := hw.2
  have e := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith : -π < z.im) b.2.le
    d.1 (by linarith : w.im ≤ π) (congrArg Subtype.val (ez.trans ew.symm))
  subst w
  linarith

theorem mem_patch {z} (hz : z ∈ strip c r) : p z ∈ patch c r := ⟨z,hz,rfl⟩

def coord (L : LS) : Sec L.val (patch c r) →ₗ[ℂ] sheets L :=
  (eval L (center c r) rfl).symm.toLinearMap.comp
    (germ L.val.obj _ _ (mem_patch c r (center_mem c r))).hom

theorem coord_spec (a : Sec L.val (patch c r)) (z : ℂ) (hz : z ∈ strip c r) :
    (coord c r L a).val z = germ L.val.obj (patch c r) (p z) (mem_patch c r hz) a :=
  on_connected _ (convex_strip c r).isPreconnected (patch c r) (fun _ => mem_patch c r) a _ (center_mem c r)
    _ ((eval L (center c r) rfl).apply_symm_apply _) z hz

theorem coord_bijective (L : LS) : Function.Bijective (coord c r L) := by
  constructor
  · intro a b e
    apply section_ext L.val
    rintro _ ⟨w,hw,rfl⟩
    rw [← coord_spec c r (L := L) a w hw,← coord_spec c r (L := L) b w hw,e]
  · intro s
    have h (z) (hz : z ∈ strip c r) (w) (hw : w ∈ strip c r) (e : p z = p w) :
        graph L s.val z = graph L s.val w := by rw [inj c r hz hw e]
    obtain ⟨a,ha⟩ := realize_on _ (open_strip c r) (patch c r) rfl s h
    refine ⟨a,(eval L (center c r) rfl).injective ?_⟩
    exact (coord_spec c r (L := L) a _ (center_mem c r)).trans
      (ha _ (center_mem c r) _).symm

def trivialize (L : LS) : Sec L.val (patch c r) ≃ₗ[ℂ] Rh.fiber L :=
  (LinearEquiv.ofBijective _ (coord_bijective c r L)).trans (eval L 0 p0)

theorem res_coord {d : Arc} {t : ℝ} (i : patch d t ≤ patch c r)
    (a : Sec L.val (patch c r)) (z : ℂ) (hz : z ∈ strip d t) (h : z ∈ strip c r) :
    coord d t L (restrict L.val i a) = coord c r L a := by
  apply (eval L z rfl).injective
  change (coord d t L _).val z = (coord c r L _).val z
  rw [coord_spec d t (L := L) _ z hz,coord_spec c r (L := L) _ z h,germ_res_apply]

theorem shifted_coord (i : patch lower r ≤ patch A r)
    (a : Sec L.val (patch A r)) :
    coord lower r L (restrict L.val i a) = shiftSheet (coord A r L a) := by
  let z := center lower r
  have hz := center_mem lower r
  have h := lower_shift r hz
  have aux (y : ℂ) (hy : y ∈ strip A r) {x} (e : p y = x) :
      eval L y e (coord A r L a) = germ L.val.obj (patch A r) x
        (show x ∈ patch A r from ⟨y,hy,e⟩) a := by
    subst x
    exact coord_spec A r (L := L) a y hy
  apply (eval L z rfl).injective
  rw [shift_eval,aux _ h]
  refine (coord_spec lower r (L := L) _ _ hz).trans ?_
  exact germ_res_apply L.val.obj (homOfLE i) _ _ a

theorem natural (f : L.val ⟶ M.val) (a : Sec L.val (patch c r)) :
    trivialize c r M (f.hom.app (op (patch c r)) a) =
      (AnalyticD.stalk Rh.base).map f (trivialize c r L a) := by
  have e : coord c r M (f.hom.app (op (patch c r)) a) =
      mapSheet (M := M) f (coord c r L a) := by
    let z := center c r
    have h := center_mem c r
    apply (eval M z rfl).injective
    rw [LogCover.eval_map]
    change (coord c r M _).val z = (AnalyticD.stalk (p z)).map f ((coord c r L a).val z)
    rw [coord_spec c r (L := M) _ _ h,coord_spec c r (L := L) _ _ h]
    exact (stalkFunctor_map_germ_apply _ _ _ f.hom a).symm
  change eval M 0 p0 (coord c r M _) = _
  rw [e,LogCover.eval_map]
  rfl

theorem smaller {t : ℝ} (ht : t ≤ r) : patch c t ≤ patch c r := by
  rintro _ ⟨z,hz,rfl⟩
  exact mem_patch c r ⟨hz.1.trans_le ht,hz.2⟩

theorem radial {t : ℝ} (ht : t ≤ r) (a : Sec L.val (patch c r)) :
    trivialize c t L (restrict L.val (smaller c r ht) a) = trivialize c r L a := by
  have hz := center_mem c t
  exact congrArg (eval L 0 p0) (res_coord c r (L := L) _ a _ hz ⟨hz.1.trans_le ht,hz.2⟩)

theorem upperA : patch upper r ≤ patch A r :=
  (le_sup_left.trans (overlap r).ge).trans inf_le_left
theorem upperB : patch upper r ≤ patch B' r :=
  (le_sup_left.trans (overlap r).ge).trans inf_le_right
theorem lowerA : patch lower r ≤ patch A r :=
  (le_sup_right.trans (overlap r).ge).trans inf_le_left
theorem lowerB : patch lower r ≤ patch B' r :=
  (le_sup_right.trans (overlap r).ge).trans inf_le_right

/-- Orient the upper overlap from A to B and the lower one from B to A. -/
theorem differential {T : Rh.fiber L ≅ Rh.fiber L} (h : Positive L T)
    (a : Sec L.val (patch A r)) (b : Sec L.val (patch B' r)) :
    (trivialize upper r L (restrict L.val (upperB r) b - restrict L.val (upperA r) a),
     trivialize lower r L (restrict L.val (lowerA r) a - restrict L.val (lowerB r) b)) =
      Circle.δ T (trivialize A r L a, trivialize B' r L b) := by
  have hz := center_mem upper r
  have hw := center_mem lower r
  have hu : 0 < (center upper r).im ∧ (center upper r).im < π := hz.2
  have hl : -π < (center lower r).im ∧ (center lower r).im < 0 := hw.2
  have h₁ := res_coord A r (L := L) (upperA r) a _ hz
    ⟨hz.1,hu.1,by change _ < 2*π; linarith⟩
  have h₂ := res_coord B' r (L := L) (upperB r) b _ hz
    ⟨hz.1,by change -π < _; linarith,hu.2⟩
  have h₃ := res_coord B' r (L := L) (lowerB r) b _ hw
    ⟨hw.1,hl.1,by change _ < π; linarith⟩
  rw [map_sub,map_sub]
  simp only [trivialize,LinearEquiv.trans_apply,LinearEquiv.ofBijective_apply,
    h₁,h₂,h₃,shifted_coord r (L := L),← shift_monodromy h]
  rfl

end Sector
end GeoVolumeTwo.RhMonodromy

noncomputable section
open CategoryTheory TopologicalSpace Opposite Topology Filter HomologicalComplex
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.Rh
namespace GeoVolumeTwo.RhMonodromy
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Acyclic
abbrev Space := Opens torus
variable {F G H : Sh torus} {U V W : Space}

open CategoryTheory.Limits CategoryTheory.Presheaf in
theorem flasque (F : Sh torus) [Injective F] (i : V ≤ U) :
    Function.Surjective (restrict F i) := by
  have hI : Injective F.obj :=
    (sheafificationAdjunction (Opens.grothendieckTopology torus) Vec).map_injective F inferInstance
  let M := F.obj.obj (op V)
  let P := freeYoneda U M
  let Q := freeYoneda V M
  let α : Q ⟶ P :=
    { app := fun X => Sigma.map' (fun f => f ≫ homOfLE i) (fun _ => 𝟙 M)
      naturality := by
        intro X Y f
        apply Sigma.hom_ext
        intro j
        simp [Q,P,freeYoneda] }
  have hα : Mono α := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro X
    classical
    by_cases h : Nonempty (X.unop ⟶ V)
    · let b : P.obj X ⟶ Q.obj X := Sigma.desc (fun _ => Sigma.ι (fun _ : (yoneda.obj V).obj X => M) h.some)
      have e : α.app X ≫ b = 𝟙 _ := by
        apply Sigma.hom_ext
        intro f
        simp [α,b]
        erw [Category.comp_id]
        exact congrArg (Sigma.ι (fun _ : (yoneda.obj V).obj X => M)) (Subsingleton.elim (α := X.unop ⟶ V) h.some f)
      exact mono_of_mono_fac e
    · have : IsEmpty ((yoneda.obj V).obj X) := ⟨fun f => h ⟨f⟩⟩
      have e : α.app X ≫ (0 : P.obj X ⟶ Q.obj X) = 𝟙 _ :=
        Sigma.hom_ext _ _ fun j => isEmptyElim j
      exact mono_of_mono_fac e
  let β : Q ⟶ F.obj := freeYonedaHomEquiv.symm (𝟙 M)
  let γ := Injective.factorThru β α
  have he : freeYonedaHomEquiv γ ≫ restrict F i = 𝟙 M := by
    have e := congrArg freeYonedaHomEquiv (Injective.comp_factorThru β α)
    rw [show freeYonedaHomEquiv β = 𝟙 M from Equiv.apply_symm_apply _ _] at e
    rw [← e]
    change (Sigma.ι _ (𝟙 U) ≫ γ.app (op U)) ≫ F.obj.map (homOfLE i).op =
      Sigma.ι _ (𝟙 V) ≫ α.app (op V) ≫ γ.app (op V)
    rw [Category.assoc, ← γ.naturality]
    simp [P,α,freeYoneda]
  exact fun s => ⟨_,ConcreteCategory.congr_hom he s⟩

/- Open sets in log coordinates described by products of intervals. -/
namespace Rect
open Set
def box (I J : Set ℝ) : Set ℂ := {z | z.re ∈ I ∧ z.im ∈ J}

def Good (I : Set ℝ) := IsOpen I ∧ _root_.IsPreconnected I

theorem Good.inter {I J : Set ℝ} (h : Good I) (k : Good J) : Good (I ∩ J) :=
  ⟨h.1.inter k.1,isPreconnected_iff_ordConnected.mpr
    ((isPreconnected_iff_ordConnected.mp h.2).inter (isPreconnected_iff_ordConnected.mp k.2))⟩

theorem Good.union {I J : Set ℝ} (h : Good I) (k : Good J) {x : ℝ} (a : x ∈ I) (b : x ∈ J) :
    Good (I ∪ J) := ⟨h.1.union k.1,h.2.union x a b k.2⟩

variable {X Y : Set ℝ} (P : Set ℝ → Set ℝ → Prop)

theorem across (hx : _root_.IsPreconnected X) (hy : _root_.IsPreconnected Y)
    (loc : ∀ x ∈ X, ∀ y ∈ Y, ∃ I J, Good I ∧ Good J ∧ x ∈ I ∧ y ∈ J ∧ P I J)
    (hor : ∀ I J K D, Good I → Good J → Good K → Good D →
      (I ∩ K).Nonempty → (J ∩ D).Nonempty → P I J → P K D → P (I ∪ K) (J ∩ D))
    (ver : ∀ I J K D, Good I → Good J → Good K → Good D →
      (I ∩ K).Nonempty → (J ∩ D).Nonempty → P I J → P K D → P (I ∩ K) (J ∪ D))
    {a b c d} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ Y) (hd : d ∈ Y) :
    ∃ I J, Good I ∧ Good J ∧ a ∈ I ∧ b ∈ I ∧ c ∈ J ∧ d ∈ J ∧ P I J := by
  have row (y) (h : y ∈ Y) : ∃ I J, Good I ∧ Good J ∧ a ∈ I ∧ b ∈ I ∧ y ∈ J ∧ P I J := by
    refine hx.induction₂' (fun u v => ∃ I J, Good I ∧ Good J ∧ u ∈ I ∧ v ∈ I ∧ y ∈ J ∧ P I J)
      ?_ ?_ ha hb
    · intro u hu
      obtain ⟨I,J,i,j,s,t,p⟩ := loc u hu y h
      filter_upwards [mem_nhdsWithin_of_mem_nhds (i.1.mem_nhds s)] with v hv
      exact ⟨⟨I,J,i,j,s,hv,t,p⟩,⟨I,J,i,j,hv,s,t,p⟩⟩
    · rintro u v w _ _ _ ⟨I,J,i,j,s,t,g,p⟩ ⟨K,D,k,l,t',m,g',q⟩
      exact ⟨_,_,i.union k t t',j.inter l,Or.inl s,Or.inr m,⟨g,g'⟩,
        hor _ _ _ _ i j k l ⟨v,t,t'⟩ ⟨y,g,g'⟩ p q⟩
  refine hy.induction₂' (fun u v => ∃ I J, Good I ∧ Good J ∧ a ∈ I ∧ b ∈ I ∧
      u ∈ J ∧ v ∈ J ∧ P I J) ?_ ?_ hc hd
  · intro u hu
    obtain ⟨I,J,i,j,s,t,g,p⟩ := row u hu
    filter_upwards [mem_nhdsWithin_of_mem_nhds (j.1.mem_nhds g)] with v hv
    exact ⟨⟨I,J,i,j,s,t,g,hv,p⟩,⟨I,J,i,j,s,t,hv,g,p⟩⟩
  · rintro u v w _ _ _ ⟨I,J,i,j,s,t,g,h,p⟩ ⟨K,D,k,l,s',t',h',m,q⟩
    exact ⟨_,_,i.inter k,j.union l h h',⟨s,s'⟩,⟨t,t'⟩,Or.inl g,Or.inr m,
      ver _ _ _ _ i j k l ⟨a,s,s'⟩ ⟨v,h,h'⟩ p q⟩

theorem exhaust (hx : Good X) (hne : X.Nonempty) :
    ∃ a b : ℕ → ℝ, Antitone a ∧ Monotone b ∧ (∀ n, a n ∈ X ∧ b n ∈ X) ∧
      ∀ x ∈ X, ∀ᶠ n in atTop, x ∈ Ioo (a n) (b n) := by
  have := hne.to_subtype
  have : X.OrdConnected := isPreconnected_iff_ordConnected.mp hx.2
  obtain ⟨u,hu,hU⟩ := exists_seq_monotone_tendsto_atTop_atTop X
  obtain ⟨v,hv,hV⟩ := exists_seq_antitone_tendsto_atTop_atBot X
  refine ⟨fun n => (v n).val,fun n => (u n).val,fun _ _ h => hv h,fun _ _ h => hu h,
    fun n => ⟨(v n).property,(u n).property⟩,?_⟩
  intro x h
  obtain ⟨a,b,⟨l,r⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hx.1.mem_nhds h)
  obtain ⟨c,hc,lc⟩ := exists_between l
  obtain ⟨d,ld,hd⟩ := exists_between r
  filter_upwards [hV.eventually (eventually_le_atBot (⟨c,s ⟨hc,lc.trans r⟩⟩ : X)),
    hU.eventually (eventually_ge_atTop (⟨d,s ⟨l.trans ld,hd⟩⟩ : X))] with n hn kn
  exact ⟨lt_of_le_of_lt hn lc,lt_of_lt_of_le ld kn⟩

theorem open_box (hx : Good X) (hy : Good Y) : IsOpen (box X Y) :=
  (hx.1.preimage Complex.continuous_re).inter (hy.1.preimage Complex.continuous_im)

theorem connected_box (hx : Good X) (hy : Good Y) : _root_.IsPreconnected (box X Y) := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have eq : box X Y = e.symm '' (X ×ˢ Y) := by
    rw [Homeomorph.image_symm]
    rfl
  rw [eq]
  exact (hx.2.prod hy.2).image _ e.symm.continuous.continuousOn

theorem local_box {z : ℂ} {O : Set ℂ} (h : O ∈ 𝓝 z) :
    ∃ I J, Good I ∧ Good J ∧ z.re ∈ I ∧ z.im ∈ J ∧ box I J ⊆ O := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have he : e.symm ⁻¹' O ∈ 𝓝 (z.re,z.im) := e.symm.continuous.continuousAt h
  obtain ⟨u,hu,v,hv,k⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨a,b,hx,l⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨c,d,hy,r⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  exact ⟨_,_,⟨isOpen_Ioo,isPreconnected_Ioo⟩,⟨isOpen_Ioo,isPreconnected_Ioo⟩,hx,hy,
    fun w hw => k (a := (w.re,w.im)) ⟨l hw.1,r hw.2⟩⟩

end Rect

abbrev app (f : F ⟶ G) (U : Space) := f.hom.app (op U)

theorem cut_cut (F : Sh torus) (i : V ≤ U) (j : W ≤ V) (a : Sec F U) :
    restrict F j (restrict F i a) = restrict F (j.trans i) a := by
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem cut_app (f : F ⟶ G) (i : V ≤ U) (a : Sec F U) :
    restrict G i (app f U a) = app f V (restrict F i a) := by
  rw [← ConcreteCategory.comp_apply,← f.hom.naturality,ConcreteCategory.comp_apply]

theorem cut_id (F : Sh torus) (a : Sec F U) : restrict F le_rfl a = a := by
  change F.obj.map (𝟙 _) a = _
  rw [F.obj.map_id]
  rfl

theorem cut_eq {s t : Sec F W} (i : U ≤ W) (j : V ≤ W) (h : W ≤ U ⊔ V)
    (hu : restrict F i s = restrict F i t) (hv : restrict F j s = restrict F j t) : s = t := by
  apply TopCat.Presheaf.section_ext F W
  intro x hx
  rcases h hx with k|k
  · rw [← TopCat.Presheaf.germ_res_apply F.obj (homOfLE i) x k,hu,
      TopCat.Presheaf.germ_res_apply]
  · rw [← TopCat.Presheaf.germ_res_apply F.obj (homOfLE j) x k,hv,
      TopCat.Presheaf.germ_res_apply]

theorem glue_pair (a : Sec F U) (b : Sec F V)
    (h : restrict F (show U ⊓ V ≤ U from inf_le_left) a = restrict F inf_le_right b) :
    ∃ s : Sec F (U ⊔ V), restrict F le_sup_left s = a ∧ restrict F le_sup_right s = b := by
  let C : Bool → Space := fun i => cond i U V
  let f : ∀ i, Sec F (C i) := fun i => Bool.rec b a i
  have incl (i : Bool) : C i ≤ U ⊔ V := by cases i; exact le_sup_right; exact le_sup_left
  have cover : U ⊔ V ≤ iSup C := sup_le (le_iSup C true) (le_iSup C false)
  have compat : TopCat.Presheaf.IsCompatible F.obj C f := by
    intro i j
    cases i <;> cases j
    · rfl
    · have k : V ⊓ U ≤ U ⊓ V := inf_comm V U |>.le
      have e := congrArg (restrict F k) h
      rw [cut_cut,cut_cut] at e
      exact e.symm
    · exact h
    · rfl
  obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing' F C _ (fun i => homOfLE (incl i))
    cover f compat
  exact ⟨s,hs true,hs false⟩

def Liftable (f : F ⟶ G) (a : Sec G U) (V : Space) :=
  ∃ (i : V ≤ U) (b : Sec F V), app f V b = restrict G i a

theorem Liftable.mono {f : F ⟶ G} {a : Sec G U} (h : Liftable f a V) (k : W ≤ V) :
    Liftable f a W := by
  obtain ⟨i,b,hb⟩ := h
  exact ⟨k.trans i, restrict F k b, by rw [← cut_app,hb,cut_cut]⟩

open Rect LogCover
def Tile (S : Set ℂ) (V : Space) : Prop :=
  ∃ X Y, Good X ∧ Good Y ∧ box X Y ⊆ S ∧ p '' box X Y = V

variable {S : Set ℂ}

theorem Tile.inter (hs : Set.InjOn p S) (h : Tile S U) (k : Tile S V) :
    Tile S (U ⊓ V) := by
  obtain ⟨X,Y,i,j,a,h⟩ := h
  obtain ⟨Z,D,l,m,b,k⟩ := k
  refine ⟨_,_,i.inter l,j.inter m,fun _ e => a ⟨e.1.1,e.2.1⟩,?_⟩
  change _ = (U : Set torus) ∩ (V : Set torus)
  rw [← h,← k]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,⟨hz.1.1,hz.2.1⟩,rfl⟩,⟨z,⟨hz.1.2,hz.2.2⟩,rfl⟩⟩
  · rintro ⟨⟨z,hz,rfl⟩,⟨w,hw,e⟩⟩
    obtain rfl := hs (b hw) (a hz) e
    exact ⟨_,⟨⟨hz.1,hw.1⟩,hz.2,hw.2⟩,rfl⟩

def Extends (f : F ⟶ G) (S : Set ℂ) :=
  ∀ {U V : Space}, Tile S U → Tile S V → ∀ i : V ≤ U, ∀ v : Sec F V, app f V v = 0 →
    ∃ u : Sec F U, app f U u = 0 ∧ restrict F i u = v

theorem adjust {f : F ⟶ G} (ex : Extends f S) (hu : Tile S U) (hv : Tile S V)
    (i : V ≤ U) (v : Sec F V) (u : Sec F U) (h : app f V v = restrict G i (app f U u)) :
    ∃ t : Sec F U, app f U t = app f U u ∧ restrict F i t = v := by
  obtain ⟨w,hw,e⟩ := ex hu hv i (v - restrict F i u) (by rw [map_sub,← cut_app,h,sub_self])
  exact ⟨w+u,by rw [map_add,hw,zero_add],by rw [map_add,e,sub_add_cancel]⟩

theorem merge {f : F ⟶ G} (ex : Extends f S) (hs : Set.InjOn p S) {a : Sec G W}
    (hu : Tile S U) (hv : Tile S V) (p : Liftable f a U) (q : Liftable f a V) :
    Liftable f a (U ⊔ V) := by
  obtain ⟨i,u,e⟩ := p
  obtain ⟨j,v,k⟩ := q
  obtain ⟨t,ht,eq⟩ := adjust ex hv (hu.inter hs hv) inf_le_right (restrict F inf_le_left u) v
    (by rw [← cut_app,e,k,cut_cut,cut_cut])
  obtain ⟨b,hb,hb'⟩ := glue_pair (F := F) u t eq.symm
  refine ⟨sup_le i j,b,cut_eq (F := G) le_sup_left le_sup_right le_rfl ?_ ?_⟩
  · rw [cut_app,hb,e,cut_cut]
  · rw [cut_app,hb',ht,k,cut_cut]


theorem chain {f : F ⟶ G} (ex : Extends f S) (a : Sec G U) (C : ℕ → Space)
    (hc : Monotone C) (ht : ∀ n, Tile S (C n)) (hl : ∀ n, Liftable f a (C n))
    (cover : U ≤ iSup C) : ∃ b : Sec F U, app f U b = a := by
  choose i b hb using hl
  let D (n : ℕ) := {v : Sec F (C n) // app f _ v = restrict G (i n) a}
  have ext (n : ℕ) (s : D n) : ∃ t : D (n+1), restrict F (hc n.le_succ) t.val = s.val := by
    obtain ⟨t,h,e⟩ := adjust ex (ht (n+1)) (ht n) (hc n.le_succ) s.val (b (n+1))
      (by rw [s.property,hb,cut_cut])
    exact ⟨⟨t,h.trans (hb _)⟩,e⟩
  let d : ∀ n, D n := Nat.rec ⟨b 0,hb 0⟩ fun n s => (ext n s).choose
  have co (m n : ℕ) (h : m ≤ n) : restrict F (hc h) (d n).val = (d m).val := by
    induction n,h using Nat.le_induction with
    | base => exact cut_id F _
    | succ n h ih =>
      have e : restrict F (hc n.le_succ) (d (n+1)).val = (d n).val := (ext n (d n)).choose_spec
      rw [← ih,← e,cut_cut]
  have compat : TopCat.Presheaf.IsCompatible F.obj C (fun n => (d n).val) := by
    intro m n
    rcases le_total m n with h|h
    · exact (congrArg (restrict F (show C m ⊓ C n ≤ C m from inf_le_left)) (co m n h).symm).trans
        (cut_cut F _ _ _)
    · exact ((congrArg (restrict F (show C m ⊓ C n ≤ C n from inf_le_right)) (co n m h).symm).trans
        (cut_cut F _ _ _)).symm
  obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing' F C U (fun n => homOfLE (i n)) cover
    (fun n => (d n).val) compat
  refine ⟨s,TopCat.Sheaf.eq_of_locally_eq' G C U (fun n => homOfLE (i n)) cover _ _ ?_⟩
  intro n
  rw [cut_app,hs]
  exact (d n).property

def Locally (f : F ⟶ G) (a : Sec G U) := ∀ x ∈ U, ∃ V : Space, x ∈ V ∧ Liftable f a V

def img {X Y : Set ℝ} (i : Good X) (j : Good Y) : Space :=
  ⟨p '' box X Y,Complex.isCoveringMap_exp.isOpenMap _ (open_box i j)⟩

theorem empty_lift (f : F ⟶ G) (a : Sec G U) (he : ∀ x : torus, x ∉ U) :
    ∃ b : Sec F U, app f U b = a :=
  ⟨0,TopCat.Presheaf.section_ext G U _ _ fun x h => (he x h).elim⟩

theorem tile_lift {f : F ⟶ G} (ex : Extends f S) (hs : Set.InjOn p S)
    (hu : Tile S U) (a : Sec G U) (loc : Locally f a) : ∃ b : Sec F U, app f U b = a := by
  obtain ⟨X,Y,hx,hy,sub,e⟩ := hu
  by_cases ne : ∃ x, x ∈ U
  swap
  · exact empty_lift f a (fun x h => ne ⟨x,h⟩)
  obtain ⟨x,hm⟩ := ne
  obtain ⟨z,hz,rfl⟩ := (show x ∈ p '' box X Y by rw [e]; exact hm)
  let P (I J : Set ℝ) := box I J ⊆ box X Y ∧ ∃ V : Space, p '' box I J = V ∧ Liftable f a V
  have localP : ∀ x ∈ X, ∀ y ∈ Y, ∃ I J, Good I ∧ Good J ∧ x ∈ I ∧ y ∈ J ∧ P I J := by
    intro x hx' y hy'
    let w : ℂ := ⟨x,y⟩
    have hw : w ∈ box X Y := ⟨hx',hy'⟩
    obtain ⟨V,hv,t⟩ := loc (p w) (show p w ∈ (U : Set torus) by rw [← e]; exact ⟨w,hw,rfl⟩)
    obtain ⟨I,J,i,j,hi,hj,h⟩ := local_box (z := w)
      (inter_mem ((open_box hx hy).mem_nhds hw) (cp.continuousAt (V.isOpen.mem_nhds hv)))
    refine ⟨I,J,i,j,hi,hj,fun _ k => (h k).1,img i j,rfl,t.mono ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (h hu).2
  have unionP {I J K D E H : Set ℝ} (i : Good I) (j : Good J) (k : Good K) (l : Good D)
      (m : Good E) (n : Good H) (p₁ : P I J) (p₂ : P K D)
      (le : box E H ⊆ box I J ∪ box K D) : P E H := by
    obtain ⟨b,V,hV,v⟩ := p₁
    obtain ⟨c,W,hW,w⟩ := p₂
    refine ⟨le.trans (Set.union_subset b c),img m n,rfl,
      (merge ex hs ⟨I,J,i,j,b.trans sub,hV⟩ ⟨K,D,k,l,c.trans sub,hW⟩ v w).mono ?_⟩
    rintro _ ⟨u,hu,rfl⟩
    change p u ∈ (V : Set torus) ∪ (W : Set torus)
    rw [← hV,← hW,← Set.image_union]
    exact ⟨_,le hu,rfl⟩
  have hor : ∀ I J K D, Good I → Good J → Good K → Good D →
      (I ∩ K).Nonempty → (J ∩ D).Nonempty → P I J → P K D → P (I ∪ K) (J ∩ D) := by
    rintro I J K D i j k l ⟨x,h,g⟩ _ v w
    apply unionP i j k l (i.union k h g) (j.inter l) v w
    rintro u ⟨h|h,s,t⟩
    · exact Or.inl ⟨h,s⟩
    · exact Or.inr ⟨h,t⟩
  have ver : ∀ I J K D, Good I → Good J → Good K → Good D →
      (I ∩ K).Nonempty → (J ∩ D).Nonempty → P I J → P K D → P (I ∩ K) (J ∪ D) := by
    rintro I J K D i j k l _ ⟨x,h,g⟩ v w
    apply unionP i j k l (i.inter k) (j.union l h g) v w
    rintro u ⟨⟨s,t⟩,h|h⟩
    · exact Or.inl ⟨s,h⟩
    · exact Or.inr ⟨t,h⟩
  obtain ⟨l,r,hl,hr,b,t⟩ := exhaust hx ⟨_,hz.1⟩
  obtain ⟨d,u,hd,hu,c,q⟩ := exhaust hy ⟨_,hz.2⟩
  have oo (a b : ℝ) : Good (Set.Ioo a b) := ⟨isOpen_Ioo,isPreconnected_Ioo⟩
  let C (n : ℕ) := img (oo (l n) (r n)) (oo (d n) (u n))
  have small {I : Set ℝ} (i : Good I) {x y : ℝ} (a : x ∈ I) (b : y ∈ I) :
      Set.Ioo x y ⊆ I := Set.Ioo_subset_Icc_self.trans
        ((isPreconnected_iff_ordConnected.mp i.2).out a b)
  refine chain ex a C ?_ ?_ ?_ ?_
  · intro m n h
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨w,⟨Set.Ioo_subset_Ioo (hl h) (hr h) hw.1,Set.Ioo_subset_Ioo (hd h) (hu h) hw.2⟩,rfl⟩
  · intro n
    exact ⟨_,_,oo (l n) (r n),oo (d n) (u n),fun w hw =>
      sub ⟨small hx (b n).1 (b n).2 hw.1,small hy (c n).1 (c n).2 hw.2⟩,rfl⟩
  · intro n
    obtain ⟨I,J,i,j,o,p',y,g,_,V,hV,h⟩ :=
      across P hx.2 hy.2 localP hor ver (b n).1 (b n).2 (c n).1 (c n).2
    apply h.mono
    rintro _ ⟨w,hw,rfl⟩
    change p w ∈ (V : Set torus)
    rw [← hV]
    exact ⟨w,⟨small i o p' hw.1,small j y g hw.2⟩,rfl⟩
  · intro x hx'
    obtain ⟨w,hw,rfl⟩ := (show x ∈ p '' box X Y by rw [e]; exact hx')
    obtain ⟨n,hn,kn⟩ := ((t _ hw.1).and (q _ hw.2)).exists
    exact Opens.mem_iSup.mpr ⟨n,w,⟨hn,kn⟩,rfl⟩

open TopCat.Presheaf in
theorem local_exact (f : F ⟶ G) (g : G ⟶ H) (z : f ≫ g = 0)
    (he : (ShortComplex.mk f g z).Exact) (a : Sec G U) (ha : app g U a = 0) :
    Locally f a := by
  intro x hx
  have ex := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp he x
  have h : (stalkFunctor Vec x).map g.hom (germ G.obj U x hx a) = 0 := by
    rw [stalkFunctor_map_germ_apply,ha,map_zero]
  obtain ⟨s,hs⟩ := (ShortComplex.moduleCat_exact_iff _).mp ex _ h
  obtain ⟨V,hv,b,rfl⟩ := exists_germ_eq F.obj (x := x) s
  change (stalkFunctor Vec x).map f.hom (germ F.obj V x hv b) = _ at hs
  rw [stalkFunctor_map_germ_apply] at hs
  obtain ⟨W,hw,i,j,e⟩ := germ_eq G.obj x hv hx _ _ hs
  exact ⟨W,hw,j.le,restrict F i.le b,(cut_app f i.le b).symm.trans e⟩

theorem extend_sections (L : LS) (hs : Set.InjOn p S) (u : Tile S U) (v : Tile S V)
    (i : V ≤ U) (a : Sec L.val V) : ∃ b : Sec L.val U, restrict L.val i b = a := by
  obtain ⟨X,Y,hx,hy,sub,e⟩ := u
  obtain ⟨I,J,hi,hj,sub',e'⟩ := v
  by_cases ne : (box I J).Nonempty
  swap
  · refine ⟨0,TopCat.Presheaf.section_ext L.val V _ _ ?_⟩
    intro x h
    obtain ⟨z,hz,_⟩ := (show x ∈ p '' box I J by rw [e']; exact h)
    exact (ne ⟨z,hz⟩).elim
  obtain ⟨z,hz⟩ := ne
  have inc (w : ℂ) (h : w ∈ box I J) : p w ∈ V := by
    change p w ∈ (V : Set torus)
    rw [← e']
    exact ⟨w,h,rfl⟩
  obtain ⟨s,h⟩ := (LogCover.eval L z rfl).surjective (TopCat.Presheaf.germ L.val.obj V _ (inc z hz) a)
  have eq := on_connected _ (connected_box hi hj) V inc a z hz s h
  obtain ⟨b,hb⟩ := realize_on _ (open_box hx hy) U e s
    (fun x h y k t => by rw [hs (sub h) (sub k) t])
  refine ⟨b,TopCat.Presheaf.section_ext L.val V _ _ ?_⟩
  intro x h
  obtain ⟨w,hw,rfl⟩ := (show x ∈ p '' box I J by rw [e']; exact h)
  obtain ⟨y,hy,ey⟩ := (show p w ∈ p '' box X Y by rw [e]; exact i h)
  obtain rfl := hs (sub hy) (sub' hw) ey
  rw [TopCat.Presheaf.germ_res_apply,← hb _ hy]
  exact eq _ hw

structure Res (L : LS) extends Rh.Resolution L where
  term : ∀ n, Injective (I.X n)
  bound : I.IsStrictlyGE (-1)

def chooseRes (L : LS) : Res L := by
  have R : Nonempty (Res L) := by
    obtain ⟨I,i,hi,hI,hb⟩ :=
      CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (Rh.single.obj L.val) (-1)
    exact ⟨⟨⟨I,CochainComplex.isKInjective_of_injective I (-1),i,hi⟩,hI,hb⟩⟩
  exact R.some

variable {L : LS} (R : Res L)

def aug : L.val ⟶ R.I.X (-1) :=
  (singleObjXSelf (ComplexShape.up ℤ) (-1) L.val).inv ≫ R.aug.f (-1)

open CategoryTheory.Limits
theorem aug_zero : aug R ≫ R.I.d (-1) 0 = 0 := by
  unfold aug
  rw [Category.assoc,R.aug.comm, single_obj_d,zero_comp,comp_zero]

abbrev bottom := ShortComplex.mk (aug R) _ (aug_zero R)

theorem bottom_exact : (bottom R).Exact ∧ Mono (aug R) := by
  have := R.exact
  have := R.bound
  let K := R.I.sc' (-2) (-1) 0
  have hz : R.I.d (-2) (-1) = 0 := (R.I.isZero_of_isStrictlyGE (-1) (-2)).eq_of_src _ _
  have hh := (quasiIsoAt_iff' R.aug (-2) (-1) 0 (by simp) (by simp)).mp inferInstance
  have hi := (ShortComplex.quasiIso_iff_isIso_liftCycles _ (single_obj_d (ComplexShape.up ℤ) _ _ _ _)
    (single_obj_d (ComplexShape.up ℤ) _ _ _ _) hz).mp hh
  let e : L.val ⟶ K.cycles := (singleObjXSelf (ComplexShape.up ℤ) (-1) L.val).inv ≫
    K.liftCycles (R.aug.f (-1)) (by change _ ≫ R.I.d _ _ = _; rw [R.aug.comm,single_obj_d,zero_comp])
  have he : IsIso e := by
    have he' : IsIso (K.liftCycles (R.aug.f (-1)) (by change _ ≫ R.I.d _ _ = _; rw [R.aug.comm,single_obj_d,zero_comp])) := hi
    unfold e
    infer_instance
  have fac : e ≫ K.iCycles = aug R := by simp [e,aug]
  have hm : Mono (aug R) := by rw [← fac]; infer_instance
  refine ⟨ShortComplex.exact_of_f_is_kernel _ ?_,hm⟩
  refine KernelFork.IsLimit.ofι _ _ (fun v h => K.liftCycles v h ≫ inv e) ?_ ?_
  · intro A v h
    change _ ≫ aug R = _
    rw [← fac,Category.assoc,IsIso.inv_hom_id_assoc,ShortComplex.liftCycles_i]
  · intro A v h m hm'
    apply (cancel_mono (aug R)).mp
    rw [hm',← fac,Category.assoc,IsIso.inv_hom_id_assoc,ShortComplex.liftCycles_i]

abbrev atOpen (U : Space) : Sh torus ⥤ Vec :=
  sheafToPresheaf (Opens.grothendieckTopology torus) Vec ⋙ (CategoryTheory.evaluation _ Vec).obj (op U)
instance (U : Space) : (atOpen U).PreservesZeroMorphisms := ⟨by intros; rfl⟩
instance (U : Space) : PreservesFiniteLimits (atOpen U) := by
  unfold atOpen
  exact comp_preservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology torus) Vec) ((evaluation (Opens torus)ᵒᵖ Vec).obj (op U))


theorem aug_inj (U : Space) : Function.Injective (app (aug R) U) := by
  have := (bottom_exact R).2
  exact (ModuleCat.mono_iff_injective ((atOpen U).map (aug R))).mp inferInstance

theorem aug_range (a : Sec (R.I.X (-1)) U) (h : app (R.I.d (-1) 0) U a = 0) :
    ∃ b : Sec L.val U, app (aug R) U b = a := by
  obtain ⟨he,hm⟩ := bottom_exact R
  have e := he.map_of_mono_of_preservesKernel (atOpen U) hm inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).mp e a h

theorem extension (hs : Set.InjOn p S) (n : ℕ) :
    Extends (R.I.d ((n : ℤ)-1) n) S ∧
    ∀ {U : Space}, Tile S U → ∀ a : Sec (R.I.X (n : ℤ)) U,
      app (R.I.d n (n+1)) U a = 0 → ∃ b, app (R.I.d ((n : ℤ)-1) n) U b = a := by
  have aux (n : ℕ) (h : Extends (R.I.d ((n : ℤ)-1) n) S) {U : Space} (t : Tile S U)
      (a : Sec (R.I.X (n : ℤ)) U) (ha : app (R.I.d n (n+1)) U a = 0) :
      ∃ b, app (R.I.d ((n : ℤ)-1) n) U b = a := by
    have := R.exact
    have he := (exactAt_iff_of_quasiIsoAt R.aug n).mp
      (exactAt_single_obj (ComplexShape.up ℤ) (-1) L.val n (by lia))
    have e := (R.I.exactAt_iff' ((n : ℤ)-1) n (n+1) (by simp) (by simp)).mp he
    exact tile_lift h hs t a (local_exact _ _ (R.I.d_comp_d _ _ _) e a ha)
  suffices h : Extends (R.I.d ((n : ℤ)-1) n) S from ⟨h,fun t => aux n h t⟩
  unfold Extends
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_sub]
    intro U V u v i a ha
    obtain ⟨b,rfl⟩ := aug_range R a ha
    obtain ⟨c,hc⟩ := extend_sections L hs u v i b
    refine ⟨app (aug R) U c,?_,by rw [cut_app,hc]⟩
    exact ConcreteCategory.congr_hom (show app (aug R) U ≫ app (R.I.d (-1) 0) U = 0 by
      change (atOpen U).map (aug R) ≫ (atOpen U).map (R.I.d (-1) 0) = _
      rw [← CategoryTheory.Functor.map_comp,aug_zero,CategoryTheory.Functor.map_zero]) c
  | succ n ih =>
    rw [Nat.cast_succ,add_sub_cancel_right]
    intro U V u v i a ha
    obtain ⟨b,rfl⟩ := aux n ih v a ha
    have := R.term ((n : ℤ)-1)
    obtain ⟨c,hc⟩ := flasque _ i b
    refine ⟨app (R.I.d ((n : ℤ)-1) n) U c,?_,by rw [cut_app,hc]⟩
    exact ConcreteCategory.congr_hom (show app (R.I.d ((n : ℤ)-1) n) U ≫
        app (R.I.d n (n+1)) U = 0 by
      change (atOpen U).map (R.I.d ((n : ℤ)-1) n) ≫ (atOpen U).map (R.I.d n (n+1)) = _
      rw [← CategoryTheory.Functor.map_comp,d_comp_d,CategoryTheory.Functor.map_zero]) c

theorem sector_exact (c : Sector.Arc) (r : ℝ) (n : ℕ)
    (a : Sec (R.I.X (n : ℤ)) (Sector.patch c r))
    (ha : app (R.I.d n (n+1)) _ a = 0) :
    ∃ b, app (R.I.d ((n : ℤ)-1) n) (Sector.patch c r) b = a := by
  apply (extension R (Sector.inj c r) n).2 _ a ha
  exact ⟨Set.Iio r,Set.Ioo c.lo c.hi,⟨isOpen_Iio,isPreconnected_Iio⟩,
    ⟨isOpen_Ioo,isPreconnected_Ioo⟩,Set.Subset.rfl,rfl⟩
end Acyclic
end GeoVolumeTwo.RhMonodromy
noncomputable section
open CategoryTheory TopologicalSpace Opposite Topology Filter HomologicalComplex
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.Rh
namespace GeoVolumeTwo.RhMonodromy
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Acyclic Sector

namespace Cech
variable {F G H : Sh torus} {U V W : Space} {L M : LS}
abbrev diskU (r : ℝ) := Boundary.around (Sector.disk r)
abbrev P (r : ℝ) (F : Sh torus) := Sec F (patch A r) × Sec F (patch B' r)
abbrev E (r : ℝ) (F : Sh torus) := Sec F (patch upper r) × Sec F (patch lower r)
variable (r : ℝ)
theorem cutA : patch A r ≤ diskU r := le_sup_left.trans (cover r).le
theorem cutB : patch B' r ≤ diskU r := le_sup_right.trans (cover r).le

def ρ (F : Sh torus) : Sec F (diskU r) →ₗ[ℂ] P r F :=
  (restrict F (cutA r)).hom.prod (restrict F (cutB r)).hom

def δ (F : Sh torus) : P r F →ₗ[ℂ] E r F :=
  (((restrict F (upperB r)).hom.comp (LinearMap.snd ℂ _ _)) -
    ((restrict F (upperA r)).hom.comp (LinearMap.fst ℂ _ _))).prod
  (((restrict F (lowerA r)).hom.comp (LinearMap.fst ℂ _ _)) -
    ((restrict F (lowerB r)).hom.comp (LinearMap.snd ℂ _ _)))

def pm (f : F ⟶ G) : P r F →ₗ[ℂ] P r G :=
  (app f _).hom.prodMap (app f _).hom
def em (f : F ⟶ G) : E r F →ₗ[ℂ] E r G :=
  (app f _).hom.prodMap (app f _).hom

theorem ρ_inj (F : Sh torus) : Function.Injective (ρ r F) :=
  fun _ _ e => cut_eq (cutA r) (cutB r) (cover r).ge (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem δ_formula (x : P r F) : δ r F x =
    (restrict F (upperB r) x.2 - restrict F (upperA r) x.1,
     restrict F (lowerA r) x.1 - restrict F (lowerB r) x.2) := rfl

theorem δρ (x : Sec F (diskU r)) : δ r F (ρ r F x) = 0 := by
  rw [δ_formula]
  change (restrict F _ (restrict F _ x) - restrict F _ (restrict F _ x),
    restrict F _ (restrict F _ x) - restrict F _ (restrict F _ x)) = _
  rw [cut_cut,cut_cut,cut_cut,cut_cut,sub_self,sub_self]
  rfl

theorem ρ_app (f : F ⟶ G) (x : Sec F (diskU r)) :
    ρ r G (app f _ x) = pm r f (ρ r F x) :=
  Prod.ext (cut_app f _ _) (cut_app f _ _)

theorem δ_pm (f : F ⟶ G) (x : P r F) :
    δ r G (pm r f x) = em r f (δ r F x) := by
  rw [δ_formula,δ_formula]
  change (restrict G _ (app f _ x.2) - restrict G _ (app f _ x.1),
    restrict G _ (app f _ x.1) - restrict G _ (app f _ x.2)) =
      (app f _ (_ - _), app f _ (_ - _))
  rw [map_sub,map_sub,cut_app,cut_app,cut_app,cut_app]

theorem glue (v : P r F) (hv : δ r F v = 0) : ∃ b, ρ r F b = v := by
  rw [δ_formula] at hv
  have hu : patch upper r ≤ patch A r ⊓ patch B' r := le_sup_left.trans (overlap r).ge
  have hl : patch lower r ≤ patch A r ⊓ patch B' r := le_sup_right.trans (overlap r).ge
  have eq : restrict F (show patch A r ⊓ patch B' r ≤ patch A r from inf_le_left) v.1 =
      restrict F inf_le_right v.2 := by
    apply cut_eq hu hl (overlap r).le
    · rw [cut_cut,cut_cut]
      exact (sub_eq_zero.mp (congrArg Prod.fst hv)).symm
    · rw [cut_cut,cut_cut]
      exact sub_eq_zero.mp (congrArg Prod.snd hv)
  obtain ⟨b,h,k⟩ := glue_pair (F := F) _ _ eq
  exact ⟨restrict F (cover r).ge b,Prod.ext ((cut_cut F _ _ _).trans h)
    ((cut_cut F _ _ _).trans k)⟩

theorem δ_surj (F : Sh torus) [Injective F] : Function.Surjective (δ r F) := by
  rintro ⟨x,y⟩
  have h : restrict F (show patch upper r ⊓ patch lower r ≤ patch upper r from inf_le_left) (-x) =
      restrict F inf_le_right y := by
    apply TopCat.Presheaf.section_ext F
    intro z hz
    exact False.elim (show z ∈ (⊥ : Space) from (Sector.disjoint r).le_bot hz)
  obtain ⟨a,ha,hb⟩ := glue_pair (F := F) _ _ h
  obtain ⟨b,hb'⟩ := flasque F (sup_le (upperA r) (lowerA r)) a
  subst a
  rw [cut_cut] at ha hb
  refine ⟨(b,0),?_⟩
  rw [δ_formula]
  simp only [map_zero,zero_sub,sub_zero,ha,hb,neg_neg]


theorem linear_glue {D : Type} [AddCommGroup D] [Module ℂ D] (v : D →ₗ[ℂ] P r F)
    (h : ∀ x, δ r F (v x) = 0) : ∃ b : D →ₗ[ℂ] Sec F (diskU r), ∀ x, ρ r F (b x) = v x := by
  choose b hb using fun x => glue r (v x) (h x)
  exact ⟨{ toFun := b
           map_add' := fun x y => ρ_inj r F (by rw [map_add,hb,hb,hb,map_add])
           map_smul' := fun c x => ρ_inj r F (by simp only [RingHom.id_apply,map_smul,hb]) },hb⟩

abbrev DD (L : LS) := Circle.pair (Rh.fiber L)
def pc (L : LS) : P r L.val ≃ₗ[ℂ] DD L := (trivialize A r L).prodCongr (trivialize B' r L)
def ec (L : LS) : E r L.val ≃ₗ[ℂ] DD L := (trivialize upper r L).prodCongr (trivialize lower r L)

variable (R : Res L)
def pa : DD L →ₗ[ℂ] P r (R.I.X (-1)) := (pm r (aug R)).comp (pc r L).symm.toLinearMap
def ea : DD L →ₗ[ℂ] E r (R.I.X (-1)) := (em r (aug R)).comp (ec r L).symm.toLinearMap

theorem pa_inj : Function.Injective (pa r R) := by
  intro x y h
  apply (pc r L).symm.injective
  exact Prod.ext (aug_inj R _ (congrArg Prod.fst h)) (aug_inj R _ (congrArg Prod.snd h))

theorem ea_inj : Function.Injective (ea r R) := by
  intro x y h
  apply (ec r L).symm.injective
  exact Prod.ext (aug_inj R _ (congrArg Prod.fst h)) (aug_inj R _ (congrArg Prod.snd h))

theorem pa_range (w : P r (R.I.X (-1))) (h : pm r (R.I.d (-1) 0) w = 0) :
    ∃ x, pa r R x = w := by
  obtain ⟨a,ha⟩ := aug_range R w.1 (congrArg Prod.fst h)
  obtain ⟨b,hb⟩ := aug_range R w.2 (congrArg Prod.snd h)
  refine ⟨pc r L (a,b),?_⟩
  simp only [pa,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact Prod.ext ha hb

theorem ea_range (w : E r (R.I.X (-1))) (h : em r (R.I.d (-1) 0) w = 0) :
    ∃ x, ea r R x = w := by
  obtain ⟨a,ha⟩ := aug_range R w.1 (congrArg Prod.fst h)
  obtain ⟨b,hb⟩ := aug_range R w.2 (congrArg Prod.snd h)
  refine ⟨ec r L (a,b),?_⟩
  simp only [ea,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact Prod.ext ha hb

theorem app_comp (f : F ⟶ G) (g : G ⟶ H) (U : Space) (a : Sec F U) :
    app g U (app f U a) = app (f ≫ g) U a := rfl

theorem pm_comp (f : F ⟶ G) (g : G ⟶ H) (a : P r F) :
    pm r g (pm r f a) = pm r (f ≫ g) a := rfl

theorem em_comp (f : F ⟶ G) (g : G ⟶ H) (a : E r F) :
    em r g (em r f a) = em r (f ≫ g) a := rfl

@[simp] theorem app_zero (U : Space) (x : Sec F U) : app (0 : F ⟶ G) U x = 0 := rfl
@[simp] theorem pm_zero (x : P r F) : pm r (0 : F ⟶ G) x = 0 := rfl
@[simp] theorem em_zero (x : E r F) : em r (0 : F ⟶ G) x = 0 := rfl

@[simp] theorem dpa (x : DD L) : pm r (R.I.d (-1) 0) (pa r R x) = 0 := by
  change pm _ _ (pm _ _ _) = _
  rw [pm_comp,aug_zero,pm_zero]
@[simp] theorem dea (x : DD L) : em r (R.I.d (-1) 0) (ea r R x) = 0 := by
  change em _ _ (em _ _ _) = _
  rw [em_comp,aug_zero,em_zero]

variable {T : Rh.fiber L ≅ Rh.fiber L}
theorem δ_pa (h : Positive L T) (x : DD L) : δ r _ (pa r R x) = ea r R (Circle.δ T x) := by
  have e (w : P r L.val) : ec r L (δ r _ w) = Circle.δ T (pc r L w) :=
    Sector.differential r h w.1 w.2
  change δ r _ (pm r (aug R) ((pc r L).symm x)) = em r (aug R) ((ec r L).symm _)
  rw [δ_pm]
  congr 1
  apply (ec r L).injective
  rw [e,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

structure Data (R : Res L) (T : Rh.fiber L ≅ Rh.fiber L) where
  spl : DD L →ₗ[ℂ] P r (R.I.X (-1))
  lo : DD L →ₗ[ℂ] Sec (R.I.X (-1)) (diskU r)
  hi : DD L →ₗ[ℂ] Sec (R.I.X 0) (diskU r)
  split_eq : ∀ y, δ r _ (spl y) = ea r R y
  left_eq : ∀ x, ρ r _ (lo x) = pa r R x - spl (Circle.δ T x)
  right_eq : ∀ y, ρ r _ (hi y) = -pm r (R.I.d (-1) 0) (spl y)

theorem data_exists (h : Positive L T) : Nonempty (Data r R T) := by
  have := R.term (-1)
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr
    (δ_surj r (R.I.X (-1))))
  let l := s.comp (ea r R)
  have hl (x) : δ r _ (l x) = ea r R x := DFunLike.congr_fun hs (ea r R x)
  obtain ⟨u,hu⟩ := linear_glue r (pa r R - l.comp (Circle.δ T).hom)
    (fun x => by change δ r _ (pa r R x - l (Circle.δ T x)) = _; rw [map_sub,δ_pa r R h,hl,sub_self])
  obtain ⟨v,hv⟩ := linear_glue r (-(pm r (R.I.d (-1) 0)).comp l)
    (fun y => by change δ r _ (-pm r _ (l y)) = _; rw [map_neg,δ_pm,hl,dea,neg_zero])
  exact ⟨⟨l,u,v,hl,hu,hv⟩⟩

theorem pm_exact (n : ℕ) (v : P r (R.I.X n)) (h : pm r (R.I.d n (n+1)) v = 0) :
    ∃ w, pm r (R.I.d ((n : ℤ)-1) n) w = v := by
  obtain ⟨a,ha⟩ := sector_exact R A r n v.1 (congrArg Prod.fst h)
  obtain ⟨b,hb⟩ := sector_exact R B' r n v.2 (congrArg Prod.snd h)
  exact ⟨(a,b),Prod.ext ha hb⟩

theorem em_exact (n : ℕ) (v : E r (R.I.X n)) (h : em r (R.I.d n (n+1)) v = 0) :
    ∃ w, em r (R.I.d ((n : ℤ)-1) n) w = v := by
  obtain ⟨a,ha⟩ := sector_exact R upper r n v.1 (congrArg Prod.fst h)
  obtain ⟨b,hb⟩ := sector_exact R lower r n v.2 (congrArg Prod.snd h)
  exact ⟨(a,b),Prod.ext ha hb⟩

theorem disk_exact (i j k : ℤ) (hi : 0 < j) (hij : i+1 = j) (hjk : j+1 = k)
    (a : Sec (R.I.X j) (diskU r)) (h : app (R.I.d j k) _ a = 0) :
    ∃ b, app (R.I.d i j) (diskU r) b = a := by
  have aux (i j k : ℤ) (hi : 0 ≤ j) (hij : i+1 = j) (hjk : j+1 = k) :
      (∀ v : P r (R.I.X j), pm r (R.I.d j k) v = 0 → ∃ w, pm r (R.I.d i j) w = v) ∧
      (∀ v : E r (R.I.X j), em r (R.I.d j k) v = 0 → ∃ w, em r (R.I.d i j) w = v) := by
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [show i = (n : ℤ)-1 by lia,← hjk]
    exact ⟨pm_exact r R n,em_exact r R n⟩
  obtain ⟨v,hv⟩ := (aux i j k hi.le hij hjk).1 (ρ r _ a) (by rw [← ρ_app,h,map_zero])
  obtain ⟨w,hw⟩ := (aux (i-1) i j (by lia) (by lia) hij).2 (δ r _ v)
    (by rw [← δ_pm,hv,δρ])
  have := R.term (i-1)
  obtain ⟨t,ht⟩ := δ_surj r (R.I.X (i-1)) w
  obtain ⟨b,hb⟩ := glue r (v - pm r (R.I.d (i-1) i) t) (by rw [map_sub,δ_pm,ht,hw,sub_self])
  exact ⟨b,ρ_inj r _ (by rw [ρ_app,hb,map_sub,pm_comp,d_comp_d,pm_zero,sub_zero,hv])⟩

namespace Data
variable {r R} (D : Data r R T)
theorem comm (x : DD L) : app (R.I.d (-1) 0) (diskU r) (D.lo x) = D.hi (Circle.δ T x) := by
  apply ρ_inj r
  rw [ρ_app,D.left_eq,map_sub,dpa,zero_sub,D.right_eq]

theorem cycle (y : DD L) : app (R.I.d 0 1) (diskU r) (D.hi y) = 0 := by
  apply ρ_inj r
  rw [ρ_app,D.right_eq,map_neg,pm_comp,d_comp_d,pm_zero,neg_zero,map_zero]

theorem lo_inj (x : DD L) (h : Circle.δ T x = 0) (hx : D.lo x = 0) : x = 0 := by
  apply pa_inj r R
  have e := D.left_eq x
  rw [hx,map_zero,h,map_zero,sub_zero] at e
  exact e.symm.trans (map_zero _).symm

theorem lift (h : Positive L T) (y : DD L) (b : Sec (R.I.X (-1)) (diskU r))
    (hb : app (R.I.d (-1) 0) _ b = D.hi y) :
    ∃ x, Circle.δ T x = y ∧ D.lo x = b := by
  obtain ⟨x,hx⟩ := pa_range r R (ρ r _ b + D.spl y)
    (by rw [map_add,← ρ_app,hb,D.right_eq,neg_add_cancel])
  have e : Circle.δ T x = y := ea_inj r R (by rw [← δ_pa r R h,hx,map_add,δρ,zero_add,D.split_eq])
  exact ⟨x,e,ρ_inj r _ (by rw [D.left_eq,e,hx,add_sub_cancel_right])⟩

theorem surj (a : Sec (R.I.X 0) (diskU r)) (h : app (R.I.d 0 1) _ a = 0) :
    ∃ y b, a - D.hi y = app (R.I.d (-1) 0) (diskU r) b := by
  have ep : ∀ v : P r (R.I.X 0), pm r (R.I.d 0 1) v = 0 →
      ∃ w, pm r (R.I.d (-1) 0) w = v := pm_exact r R 0
  obtain ⟨v,hv⟩ := ep (ρ r _ a) (by rw [← ρ_app,h,map_zero])
  change pm r (R.I.d (-1) 0) v = _ at hv
  obtain ⟨y,hy⟩ := ea_range r R (-δ r _ v) (by rw [map_neg,← δ_pm,hv,δρ,neg_zero])
  obtain ⟨b,hb⟩ := glue r (v + D.spl y) (by rw [map_add,D.split_eq,hy,add_neg_cancel])
  exact ⟨y,b,ρ_inj r _ (by rw [map_sub,D.right_eq,sub_neg_eq_add,ρ_app,hb,map_add,hv])⟩
end Data

variable {r} {t : ℝ}
def pr (k : t ≤ r) (F : Sh torus) : P r F →ₗ[ℂ] P t F :=
  (restrict F (smaller A r k)).hom.prodMap (restrict F (smaller B' r k)).hom
def er (k : t ≤ r) (F : Sh torus) : E r F →ₗ[ℂ] E t F :=
  (restrict F (smaller upper r k)).hom.prodMap (restrict F (smaller lower r k)).hom

theorem shrink (k : t ≤ r) : diskU t ≤ diskU r := by
  rw [diskU,diskU,← cover,← cover]
  exact sup_le_sup (smaller _ r k) (smaller _ r k)

theorem ρ_res (k : t ≤ r) (a : Sec F (diskU r)) :
    ρ t F (restrict F (shrink k) a) = pr k F (ρ r F a) :=
  Prod.ext ((cut_cut F (shrink k) (cutA t) a).trans
    (cut_cut F (cutA r) (smaller A r k) a).symm)
    ((cut_cut F (shrink k) (cutB t) a).trans
    (cut_cut F (cutB r) (smaller B' r k) a).symm)

theorem δ_res (k : t ≤ r) (v : P r F) : δ t F (pr k F v) = er k F (δ r F v) := by
  rw [δ_formula,δ_formula]
  change (restrict F _ (restrict F _ v.2) - restrict F _ (restrict F _ v.1),
    restrict F _ (restrict F _ v.1) - restrict F _ (restrict F _ v.2)) =
      (restrict F _ (_ - _),restrict F _ (_ - _))
  rw [map_sub,map_sub,cut_cut,cut_cut,cut_cut,cut_cut,cut_cut,cut_cut,cut_cut,cut_cut]

theorem pm_res (k : t ≤ r) (f : F ⟶ G) (v : P r F) :
    pr k G (pm r f v) = pm t f (pr k F v) := Prod.ext (cut_app f _ _) (cut_app f _ _)

theorem pa_res (k : t ≤ r) (x : DD L) : pr k _ (pa r R x) = pa t R x := by
  have e (v : P r L.val) : pc t L (pr k L.val v) = pc r L v :=
    Prod.ext (radial A r (L := L) k _) (radial B' r (L := L) k _)
  change pr k _ (pm r (aug R) ((pc r L).symm x)) = pm t (aug R) ((pc t L).symm x)
  rw [pm_res]
  congr 1
  apply (pc t L).injective
  rw [e,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem ea_res (k : t ≤ r) (x : DD L) : er k _ (ea r R x) = ea t R x := by
  have e (v : E r L.val) : ec t L (er k L.val v) = ec r L v :=
    Prod.ext (radial upper r (L := L) k _) (radial lower r (L := L) k _)
  have n (v : E r L.val) : er k _ (em r (aug R) v) = em t (aug R) (er k _ v) :=
    Prod.ext (cut_app _ _ _) (cut_app _ _ _)
  change er k _ (em r (aug R) ((ec r L).symm x)) = em t (aug R) ((ec t L).symm x)
  rw [n]
  congr 1
  apply (ec t L).injective
  rw [e,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

variable {R} in
def Data.res (D : Data r R T) (k : t ≤ r) : Data t R T where
  spl := (pr k _).comp D.spl
  lo := (restrict _ (shrink k)).hom.comp D.lo
  hi := (restrict _ (shrink k)).hom.comp D.hi
  split_eq y := (δ_res k (D.spl y)).trans (by rw [D.split_eq,ea_res])
  left_eq x := (ρ_res k (D.lo x)).trans (by rw [D.left_eq,map_sub,pa_res]; rfl)
  right_eq y := (ρ_res k (D.hi y)).trans (by rw [D.right_eq,map_neg,pm_res]; rfl)

open TopCat.Presheaf Boundary
abbrev direct (F : Sh torus) := (pushforward Vec Rh.j).obj F.obj
theorem zeroDisk (r : ℝ) : point ∈ disk r := Metric.mem_ball_self (Real.exp_pos _)
abbrev germD (r : ℝ) (F : Sh torus) : (atOpen (diskU r)).obj F ⟶ boundary.obj F :=
  germ (direct F) (disk r) point (zeroDisk r)

theorem germ_app (f : F ⟶ G) (a : Sec F (diskU r)) :
    boundary.map f (germD r F a) = germD r G (app f _ a) :=
  stalkFunctor_map_germ_apply _ _ _ ((pushforward Vec Rh.j).map f.hom) _

theorem disk_le (k : t ≤ r) : disk t ≤ disk r :=
  Metric.ball_subset_ball (Real.exp_le_exp.mpr k)

theorem germ_cut (k : t ≤ r) (a : Sec F (diskU r)) :
    germD t F (restrict F (shrink k) a) = germD r F a :=
  germ_res_apply (direct F) (homOfLE (disk_le k)) point (zeroDisk t) a

theorem basis {U : Opens line} (h : point ∈ U) (r : ℝ) :
    ∃ t ≤ r, disk t ≤ U := by
  obtain ⟨ε,hε,hle⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds h)
  exact ⟨min r (Real.log ε),min_le_left _ _,fun x hx => hle
    (Metric.ball_subset_ball (show Real.exp (min r (Real.log ε)) ≤ ε by
      exact (Real.exp_le_exp.mpr (min_le_right _ _)).trans_eq (Real.exp_log hε)) hx)⟩

theorem represent (r : ℝ) (v : boundary.obj F) :
    ∃ t ≤ r, ∃ a : Sec F (diskU t), germD t F a = v := by
  obtain ⟨U,hu,a,rfl⟩ := exists_germ_eq (direct F) (x := point) v
  obtain ⟨t,k,h⟩ := basis hu r
  exact ⟨t,k,_,germ_res_apply (direct F) (homOfLE h) point (zeroDisk t) a⟩

theorem vanish (a : Sec F (diskU r)) (h : germD r F a = 0) :
    ∃ t, ∃ k : t ≤ r, restrict F (shrink k) a = 0 := by
  obtain ⟨U,hu,i,j,e⟩ := germ_eq (direct F) point (zeroDisk r) (zeroDisk r) a 0
    (h.trans (map_zero _).symm)
  obtain ⟨t,k,le⟩ := basis hu r
  rw [map_zero] at e
  have he := congrArg ((direct F).map (homOfLE le).op) e
  rw [map_zero,← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp] at he
  exact ⟨t,k,he⟩

theorem represent_cycle (r : ℝ) (f : F ⟶ G) (v : boundary.obj F) (h : boundary.map f v = 0) :
    ∃ t ≤ r, ∃ a : Sec F (diskU t), germD t F a = v ∧ app f _ a = 0 := by
  obtain ⟨s,k,a,rfl⟩ := represent (F := F) r v
  rw [germ_app] at h
  obtain ⟨t,l,e⟩ := vanish (F := G) _ h
  exact ⟨t,l.trans k,_,germ_cut l a,(cut_app f _ _).symm.trans e⟩

theorem higher (i j k : ℤ) (hj : 0 < j) (hij : i+1 = j) (hjk : j+1 = k)
    (v : boundary.obj (R.I.X j)) (h : boundary.map (R.I.d j k) v = 0) :
    ∃ w, boundary.map (R.I.d i j) w = v := by
  obtain ⟨t,_,a,rfl,ha⟩ := represent_cycle 0 _ v h
  obtain ⟨b,hb⟩ := disk_exact t R i j k hj hij hjk a ha
  exact ⟨germD t _ b,by rw [germ_app,hb]⟩

theorem qcrit {X Y : ShortComplex Vec} (φ : X ⟶ Y)
    (inj : ∀ x : X.X₂, X.g x = 0 → ∀ y : Y.X₁, Y.f y = φ.τ₂ x → ∃ a : X.X₁, X.f a = x)
    (surj : ∀ y : Y.X₂, Y.g y = 0 → ∃ (x : X.X₂) (b : Y.X₁),
      X.g x = 0 ∧ Y.f b = y - φ.τ₂ x) : ShortComplex.QuasiIso φ := by
  have cyc (S : ShortComplex Vec) (x : S.cycles) : S.g (S.iCycles x) = 0 :=
    ConcreteCategory.congr_hom S.iCycles_g x
  have ei (S : ShortComplex Vec) (x : S.cycles) :
      S.homologyι (S.homologyπ x) = S.pOpcycles (S.iCycles x) :=
    ConcreteCategory.congr_hom S.homology_π_ι x
  have ep (x : X.cycles) : Y.homologyι (ShortComplex.homologyMap φ (X.homologyπ x)) =
      Y.pOpcycles (φ.τ₂ (X.iCycles x)) :=
    ConcreteCategory.congr_hom (ShortComplex.π_homologyMap_ι φ) x
  constructor
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective X.homologyπ).mp inferInstance x
    obtain ⟨b,hb⟩ := (Y.moduleCat_pOpcycles_eq_zero_iff _).mp
      ((ep a).symm.trans (by rw [h,map_zero]))
    apply (ModuleCat.mono_iff_injective X.homologyι).mp inferInstance
    rw [ei,map_zero,X.moduleCat_pOpcycles_eq_zero_iff]
    exact inj _ (cyc X a) b hb
  · intro y
    obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective Y.homologyπ).mp inferInstance y
    obtain ⟨x,c,hx,hc⟩ := surj _ (cyc Y b)
    let a := X.moduleCatCyclesIso.inv ⟨x,hx⟩
    have ha : X.iCycles a = x := ConcreteCategory.congr_hom X.moduleCatCyclesIso_inv_iCycles ⟨x,hx⟩
    refine ⟨X.homologyπ a,?_⟩
    apply (ModuleCat.mono_iff_injective Y.homologyι).mp inferInstance
    rw [ep,ei,ha,eq_comm,Y.moduleCat_pOpcycles_eq_iff]
    exact ⟨c,hc⟩


open GeoVolumeTwo.RhMonodromy.Circle CategoryTheory.Limits

theorem two_qiso {X : Vec} (d : X ⟶ X) {K : CochainComplex Vec ℤ}
    (f : two d ⟶ K) (a : X ⟶ K.X (-1)) (b : X ⟶ K.X 0)
    (ha : f.f (-1) = (left d).hom ≫ a) (hb : f.f 0 = (right d).hom ≫ b)
    (hinj : ∀ x, d x = 0 → a x = 0 → x = 0)
    (hlift : ∀ y z, K.d (-1) 0 z = b y → ∃ x, d x = y ∧ a x = z)
    (hsurj : ∀ w, K.d 0 1 w = 0 → ∃ y z, w - b y = K.d (-1) 0 z)
    (neg : ∀ i, i < -1 → IsZero (K.X i))
    (pos : ∀ i, 0 < i → K.ExactAt i) : QuasiIso f := by
  have dd (x : (two d).X (-1)) :
      (two d).d (-1) 0 x = (right d).inv (d ((left d).hom x)) := by
    rw [double_d _ step (by decide)]
    rfl
  have ee (i : ℤ) (h : i ≠ -1) (k : i ≠ 0) := isZero_double_X d step i h k
  have sr {Y : Vec} (i : Y ≅ X) := (ModuleCat.epi_iff_surjective i.hom).mp inferInstance
  rw [quasiIso_iff]
  intro j
  by_cases hj : j = -1
  · subst j
    rw [quasiIsoAt_iff' f (-2) (-1) 0 (by simp) (by simp)]
    apply qcrit
    · intro x hx y hy
      change (two d).d (-1) 0 x = 0 at hx
      change K.d (-2) (-1) y = f.f (-1) x at hy
      have h0 : K.d (-2) (-1) = 0 := (neg _ (by decide)).eq_of_src _ _
      rw [h0,ha,ConcreteCategory.comp_apply] at hy
      rw [dd] at hx
      have h1 := hinj ((left d).hom x)
        ((ModuleCat.mono_iff_injective (right d).inv).mp inferInstance (hx.trans (map_zero _).symm)) hy.symm
      have hx' : x = 0 := (ModuleCat.mono_iff_injective (left d).hom).mp inferInstance
        (h1.trans (map_zero _).symm)
      exact ⟨0,(map_zero _).trans hx'.symm⟩
    · intro y hy
      change K.X (-1) at y
      obtain ⟨z,hz,h⟩ := hlift 0 y (hy.trans (map_zero b.hom).symm)
      obtain ⟨x,rfl⟩ := sr (left d) z
      refine ⟨x,0,?_,?_⟩
      · change (two d).d (-1) 0 x = 0
        rw [dd,hz,map_zero]
      · change K.d (-2) (-1) 0 = y - f.f (-1) x
        rw [map_zero,ha,ConcreteCategory.comp_apply,h,sub_self]
  by_cases hj' : j = 0
  · subst j
    rw [quasiIsoAt_iff' f (-1) 0 1 (by simp) (by simp)]
    apply qcrit
    · intro x _ y hy
      change K.d (-1) 0 y = f.f 0 x at hy
      rw [hb,ConcreteCategory.comp_apply] at hy
      obtain ⟨z,hz,_⟩ := hlift _ _ hy
      obtain ⟨w,rfl⟩ := sr (left d) z
      refine ⟨w,?_⟩
      change (two d).d (-1) 0 w = x
      rw [dd,hz,← ConcreteCategory.comp_apply,Iso.hom_inv_id]
      rfl
    · intro y hy
      change K.X 0 at y
      obtain ⟨z,v,hz⟩ := hsurj _ hy
      obtain ⟨w,rfl⟩ := sr (right d) z
      refine ⟨w,v,?_,?_⟩
      · change (two d).d 0 1 w = 0
        rw [(ee 1 (by decide) (by decide)).eq_of_tgt ((two d).d 0 1) 0]
        rfl
      · change K.d (-1) 0 v = y - f.f 0 w
        rw [hb,ConcreteCategory.comp_apply]
        exact hz.symm
  apply (quasiIsoAt_iff_exactAt f j (ExactAt.of_isZero (ee j hj hj'))).mpr
  by_cases h : 0 < j
  · exact pos j h
  · exact ExactAt.of_isZero (neg _ (by lia))

namespace Data
variable {R} (D : Data r R T)

def low : DD L ⟶ (B.obj R.I).X (-1) :=
  (ModuleCat.ofHom D.lo) ≫ germD r _
def high : DD L ⟶ (B.obj R.I).X 0 :=
  (ModuleCat.ofHom D.hi) ≫ germD r _

def comparisonMap : two (Circle.δ T) ⟶ B.obj R.I :=
  mkHomFromDouble step (by decide) D.low D.high
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change boundary.map (R.I.d (-1) 0) (germD r _ (D.lo x)) = germD r _ (D.hi (Circle.δ T x))
      rw [germ_app,D.comm])
    (by
      intro k hk
      have h : k = 1 := by change (0 : ℤ) + 1 = k at hk; lia
      subst k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change boundary.map (R.I.d 0 1) (germD r _ (D.hi x)) = 0
      rw [germ_app,D.cycle,map_zero])

theorem map_left : D.comparisonMap.f (-1) = (left (Circle.δ T)).hom ≫ D.low :=
  mkHomFromDouble_f₀ _ _ _ _ _ _
theorem map_right : D.comparisonMap.f 0 = (right (Circle.δ T)).hom ≫ D.high :=
  mkHomFromDouble_f₁ _ _ _ _ _ _

theorem comparison_quasi (h : Positive L T) : QuasiIso D.comparisonMap := by
  apply two_qiso _ _ D.low D.high D.map_left D.map_right
  · intro x hx he
    obtain ⟨t,k,e⟩ := vanish (D.lo x) he
    exact (D.res k).lo_inj x hx e
  · intro y v hv
    change boundary.map (R.I.d (-1) 0) v = germD r _ (D.hi y) at hv
    obtain ⟨s,k,b,rfl⟩ := represent (F := R.I.X (-1)) r v
    rw [germ_app,← germ_cut k (D.hi y)] at hv
    have e : germD s _ (app (R.I.d (-1) 0) _ b - restrict _ (shrink k) (D.hi y)) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.mpr hv)
    obtain ⟨t,l,he⟩ := vanish _ e
    rw [map_sub,cut_app,cut_cut,sub_eq_zero] at he
    obtain ⟨x,hx,hb⟩ := (D.res (l.trans k)).lift h y (restrict _ (shrink l) b) he
    refine ⟨x,hx,?_⟩
    change germD r _ (D.lo x) = germD s _ b
    change restrict _ (shrink (l.trans k)) (D.lo x) = _ at hb
    rw [← germ_cut (l.trans k) (D.lo x),hb,germ_cut l b]
  · intro w hw
    obtain ⟨t,k,a,rfl,ha⟩ := represent_cycle r (R.I.d 0 1) w hw
    obtain ⟨y,b,hb⟩ := (D.res k).surj a ha
    refine ⟨y,germD t _ b,?_⟩
    change germD t _ a - germD r _ (D.hi y) = boundary.map (R.I.d (-1) 0) (germD t _ b)
    rw [germ_app,← hb,map_sub]
    exact congrArg (germD t _ a - ·) (germ_cut k (D.hi y)).symm
  · intro i hi
    have := R.bound
    exact boundary.map_isZero (R.I.isZero_of_isStrictlyGE (-1) i hi)
  · intro j hj
    rw [exactAt_iff' _ (j-1) j (j+1) (by simp) (by simp),ShortComplex.moduleCat_exact_iff]
    exact higher R _ _ _ hj (by lia) rfl

end Data

variable {R} {Q : Res M} {S : Rh.fiber M ≅ Rh.fiber M}

abbrev liftMap (R : Res L) (Q : Res M) (f : L.val ⟶ M.val) :=
  Boundary.lift R.toResolution Q.toResolution f

theorem lift_aug (R : Res L) (Q : Res M) (f : L.val ⟶ M.val) :
    aug R ≫ (liftMap R Q f).f (-1) = f ≫ aug Q := by
  have := Q.bound
  obtain ⟨h⟩ := (lift_resolution R.toResolution Q.toResolution f).choose_spec
  have e := h.comm (-1)
  rw [dNext_eq _ step,prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by decide),
    single_obj_d,zero_comp,(Q.I.isZero_of_isStrictlyGE (-1) (-2)).eq_of_tgt (h.hom (-1) (-2)) 0,
    zero_comp,zero_add,zero_add] at e
  change R.aug.f (-1) ≫ (liftMap R Q f).f (-1) =
    (Rh.single.map f).f (-1) ≫ Q.aug.f (-1) at e
  unfold aug
  rw [Category.assoc,e,← Category.assoc]
  rw [show (Rh.single.map f).f (-1) = _ from single_map_f_self (ComplexShape.up ℤ) (-1) f]
  simp

abbrev twiceMap (L M : LS) (f : L.val ⟶ M.val) : DD L ⟶ DD M :=
  Circle.twice (action (L := L) (M := M) f)

theorem pa_nat (R : Res L) (Q : Res M) (f : L.val ⟶ M.val) (x : DD L) :
    pm r ((liftMap R Q f).f (-1)) (pa r R x) = pa r Q (twiceMap L M f x) := by
  have n (v : P r L.val) : pc r M (pm r f v) = twiceMap L M f (pc r L v) :=
    Prod.ext (Sector.natural _ _ (L := L) (M := M) f _) (Sector.natural _ _ (L := L) (M := M) f _)
  change pm r _ (pm r (aug R) ((pc r L).symm x)) = pm r (aug Q) ((pc r M).symm _)
  rw [pm_comp,lift_aug,← pm_comp]
  congr 1
  apply (pc r M).injective
  rw [n,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem ea_nat (R : Res L) (Q : Res M) (f : L.val ⟶ M.val) (x : DD L) :
    em r ((liftMap R Q f).f (-1)) (ea r R x) = ea r Q (twiceMap L M f x) := by
  have n (v : E r L.val) : ec r M (em r f v) = twiceMap L M f (ec r L v) :=
    Prod.ext (Sector.natural _ _ (L := L) (M := M) f _) (Sector.natural _ _ (L := L) (M := M) f _)
  change em r _ (em r (aug R) ((ec r L).symm x)) = em r (aug Q) ((ec r M).symm _)
  rw [em_comp,lift_aug,← em_comp]
  congr 1
  apply (ec r M).injective
  rw [n,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]


theorem homotopy {X : Vec} {d : X ⟶ X} {K : CochainComplex Vec ℤ}
    (f g : two d ⟶ K) (h : X ⟶ K.X (-1))
    (a : f.f (-1) = (left d).hom ≫ d ≫ h + g.f (-1))
    (b : f.f 0 = (right d).hom ≫ h ≫ K.d (-1) 0 + g.f 0) :
    Nonempty (Homotopy f g) := by
  let H (i j : ℤ) : (two d).X i ⟶ K.X j :=
    if e : i = 0 ∧ j = -1 then
      eqToHom (congrArg (two d).X e.1) ≫ (right d).hom ≫ h ≫ eqToHom (congrArg K.X e.2.symm)
    else 0
  refine ⟨⟨H,?_,?_⟩⟩
  · intro i j hij
    apply dite_eq_right
    rintro ⟨rfl,rfl⟩
    exact hij step
  · intro i
    by_cases hi : i = -1
    · subst i
      rw [dNext_eq _ step,prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by decide)]
      simpa [H,left,right,double_d _ step (by decide)] using a
    by_cases hj : i = 0
    · subst i
      rw [prevD_eq _ step,dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide)]
      simpa [H] using b
    exact (isZero_double_X d step i hi hj).eq_of_src _ _

theorem intertwine_δ (f : L.val ⟶ M.val)
    (h : T.hom ≫ action (L := L) (M := M) f = action (L := L) (M := M) f ≫ S.hom)
    (x : DD L) : Circle.δ S (twiceMap L M f x) = twiceMap L M f (Circle.δ T x) := by
  let a := action (L := L) (M := M) f
  have e : a (T.hom x.1) = S.hom (a x.1) := ConcreteCategory.congr_hom h _
  change (a x.2 - a x.1,S.hom (a x.1) - a x.2) = (a (x.2 - x.1),a (T.hom x.1 - x.2))
  rw [map_sub,map_sub,e]

theorem onCover_left (f : L.val ⟶ M.val)
    (h : T.hom ≫ action (L := L) (M := M) f = action (L := L) (M := M) f ≫ S.hom) :
    (onCover _ h).f (-1) ≫ (left (Circle.δ S)).hom =
      (left (Circle.δ T)).hom ≫ twiceMap L M f := by
  simp [onCover,square,left,twiceMap]

theorem onCover_right (f : L.val ⟶ M.val)
    (h : T.hom ≫ action (L := L) (M := M) f = action (L := L) (M := M) f ≫ S.hom) :
    (onCover _ h).f 0 ≫ (right (Circle.δ S)).hom =
      (right (Circle.δ T)).hom ≫ twiceMap L M f := by
  simp [onCover,square,right,twiceMap]

theorem natural_homotopy (D : Data r R T) (C : Data r Q S) (f : L.val ⟶ M.val)
    (h : T.hom ≫ action (L := L) (M := M) f = action (L := L) (M := M) f ≫ S.hom) :
    Nonempty (Homotopy (D.comparisonMap ≫ B.map (liftMap R Q f))
      (onCover _ h ≫ C.comparisonMap)) := by
  let g := liftMap R Q f
  let w := (C.spl.comp (twiceMap L M f).hom) - (pm r (g.f (-1))).comp D.spl
  have hw (x) : δ r _ (w x) = 0 := by
    change δ r _ (C.spl (twiceMap L M f x) - pm r ((liftMap R Q f).f (-1)) (D.spl x)) = 0
    rw [map_sub,C.split_eq,δ_pm,D.split_eq,ea_nat,sub_self]
  obtain ⟨m,hm⟩ := linear_glue r w hw
  have hm' (x) : ρ r _ (m x) = C.spl (twiceMap L M f x) - pm r (g.f (-1)) (D.spl x) := hm x
  have low (x : DD L) : app (g.f (-1)) _ (D.lo x) =
      m (Circle.δ T x) + C.lo (twiceMap L M f x) := by
    apply ρ_inj r
    rw [ρ_app,D.left_eq,map_sub,map_add,hm',C.left_eq,intertwine_δ f h]
    rw [show pm r (g.f (-1)) (pa r R x) = _ from pa_nat R Q f x]
    abel
  have high (x : DD L) : app (g.f 0) _ (D.hi x) =
      app (Q.I.d (-1) 0) _ (m x) + C.hi (twiceMap L M f x) := by
    apply ρ_inj r
    rw [ρ_app,D.right_eq,map_neg,map_add,ρ_app,hm',map_sub,pm_comp,pm_comp,
      g.comm,C.right_eq]
    abel
  apply homotopy (D.comparisonMap ≫ B.map (liftMap R Q f)) (onCover _ h ≫ C.comparisonMap) (ModuleCat.ofHom m ≫ germD r (Q.I.X (-1)))
  · rw [comp_f,comp_f,D.map_left,C.map_left,← Category.assoc ((onCover _ h).f (-1)),
      onCover_left f h,Category.assoc,Category.assoc,← Preadditive.comp_add]
    apply congrArg (fun u => (left (Circle.δ T)).hom ≫ u)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change boundary.map (g.f (-1)) (germD r _ (D.lo x)) =
      germD r _ (m (Circle.δ T x)) + germD r _ (C.lo (twiceMap L M f x))
    rw [germ_app,low,map_add]
  · rw [comp_f,comp_f,D.map_right,C.map_right,← Category.assoc ((onCover _ h).f 0),
      onCover_right f h,Category.assoc,Category.assoc,Category.assoc,← Preadditive.comp_add]
    apply congrArg (fun u => (right (Circle.δ T)).hom ≫ u)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change boundary.map (g.f 0) (germD r _ (D.hi x)) =
      boundary.map (Q.I.d (-1) 0) (germD r _ (m x)) + germD r _ (C.hi (twiceMap L M f x))
    rw [germ_app,germ_app,high,map_add]

def model (L : LS) (T : Rh.fiber L ≅ Rh.fiber L) (h : Positive L T) :
    Data 0 (chooseRes L) T := (data_exists 0 (chooseRes L) h).some

open DerivedCategory in
def iso (L : LS) (T : Rh.fiber L ≅ Rh.fiber L) (h : Positive L T) :
    DerivedCategory.Q.obj (two (Circle.δ T)) ≅ Boundary.obj (chooseRes L).toResolution :=
  have := (model L T h).comparison_quasi h
  asIso (DerivedCategory.Q.map (model L T h).comparisonMap)

end Cech

open DerivedCategory Cech in
theorem comparison : Specs.GeoVolumeTwo.RhMonodromy.comparison := by
  apply Circle.comparison_of_cover (fun L => (chooseRes L).toResolution)
    (fun L T h => (Cech.iso L T h).symm)
  intro L M T S h k f
  change Boundary.induced _ _ f ≫ (Cech.iso M S k).inv =
    (Cech.iso L T h).inv ≫ _
  rw [Iso.comp_inv_eq,Category.assoc,Iso.eq_inv_comp]
  have e := (natural_homotopy (model L T h) (model M S k) f (intertwines L M T S h k f)).some
  have he := DerivedCategory.Q_map_eq_of_homotopy _ e
  rw [Q.map_comp,Q.map_comp] at he
  exact he

end GeoVolumeTwo.RhMonodromy
