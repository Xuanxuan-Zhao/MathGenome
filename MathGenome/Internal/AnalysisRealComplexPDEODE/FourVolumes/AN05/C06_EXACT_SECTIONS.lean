import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_EXACT_SECTIONS
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CartanB
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.LongExact
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CartanB
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
universe v
namespace FourVolumes.AN05
open Godement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X : TopCat.{0}}

private lemma globalShort (T : ShortComplex (AbSheaf X)) (ht : stalkShort T)
    (van : IsZero ((H X 1).obj T.X₁)) : (T.map (globalSections X)).ShortExact := by
  obtain ⟨h,m,e⟩ := longExact T ht
  obtain ⟨i⟩ := zeroIso X
  have ep : Epi ((H X 0).map T.g) :=
    (ShortComplex.exact_iff_epi _ (van.eq_of_tgt _ _)).mp (h.homology_exact₃ 0 1 rfl)
  exact ShortComplex.shortExact_of_iso (T.mapNatIso i.symm)
    (ShortComplex.ShortExact.mk' (e 0).1 m ep)

theorem exactSections_conditional (B : Expected.cartanB) : Expected.exactSections := by
  intro X A h S h₁ _ _
  dsimp only
  intro hs
  exact globalShort _ hs (B A h S.X₁ h₁ 0)

namespace Cousin
variable {F G : AbSheaf X} {V W : Opens X}

private abbrev act (p : F ⟶ G) (V : Opens X) : Sec F V →+ Sec G V :=
  (p.hom.app (op V)).hom

private lemma natural (p : F ⟶ G) (h : W ≤ V) (s : Sec F V) :
    res G h (act p V s) = act p W (res F h s) :=
  ConcreteCategory.congr_hom (p.hom.naturality (homOfLE h).op).symm s

private lemma fromKernel (p : F ⟶ G) (hm : Mono p) (s : Sec G V)
    (hs : act (cokernel.π p) V s = 0) : ∃ t, act p V t = s := by
  have : PreservesFiniteLimits (onOpen V) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⋙
        (evaluation _ _).obj (op V)))
  have ex := (ShortComplex.exact_cokernel p).map_of_mono_of_preservesKernel
    (onOpen V) hm (by infer_instance)
  exact (ShortComplex.ab_exact_iff _).mp ex s hs

private lemma projectZero (p : F ⟶ G) (s : Sec F V) :
    act (cokernel.π p) V (act p V s) = 0 := by
  have e := (onOpen V).congr_map (cokernel.condition p)
  rw [Functor.map_comp, Functor.map_zero] at e
  exact ConcreteCategory.congr_hom e s

private lemma resRes (F : AbSheaf X) (h : W ≤ V) (s : Sec F ⊤) :
    res F h (res F le_top s) = res F le_top s := by
  exact ConcreteCategory.congr_hom (F.obj.map_comp (homOfLE (le_top : V ≤ ⊤)).op
    (homOfLE h).op).symm s

/-- Lift the glued quotient class and remove the common global assignment. -/
private lemma descend (p : F ⟶ G) (hm : Mono p)
    (inj : ∀ V, Function.Injective (act p V))
    (van : IsZero ((H X 1).obj F)) {ι : Type v} (U : ι → Opens X)
    (cov : ∀ x : X, ∃ i, x ∈ U i) (f : ∀ i j, Sec F (U i ⊓ U j))
    (b : ∀ i, Sec G (U i))
    (diff : ∀ i j, res G (V := U i ⊓ U j) inf_le_left (b i) -
      res G (V := U i ⊓ U j) inf_le_right (b j) = act p _ (f i j)) :
    ∃ g : ∀ i, Sec F (U i), ∀ i j,
      res F (V := U i ⊓ U j) inf_le_left (g i) -
      res F (V := U i ⊓ U j) inf_le_right (g j) = f i j := by
  let q := cokernel.π p
  let Q : AbSheaf X := cokernel p
  have compat : IsCompatible Q.obj U (fun i => act q _ (b i)) := by
    intro i j
    change res (cokernel p) (V := U i ⊓ U j) inf_le_left (act q _ (b i)) =
      res (cokernel p) (V := U i ⊓ U j) inf_le_right (act q _ (b j))
    rw [natural, natural, ← sub_eq_zero, ← map_sub, diff]
    exact projectZero p _
  have cover : (⊤ : Opens X) ≤ iSup U := by
    intro x _
    exact Opens.mem_iSup.mpr (cov x)
  obtain ⟨z,hz,_⟩ := Q.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) cover _ compat
  let T := ShortComplex.mk _ _ (cokernel.condition p)
  have sh : T.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) hm (by dsimp [T]; infer_instance)
  have e := globalShort T (fun x => sh.map (atPoint x)) van
  have sur : Function.Surjective (act q ⊤) := (AddCommGrpCat.epi_iff_surjective _).mp e.epi_g
  obtain ⟨a,ha⟩ := sur z
  have lift (i : ι) : ∃ t, act p (U i) t = b i - res G le_top a := by
    apply fromKernel p hm
    change act q _ _ = 0
    rw [map_sub, ← natural, ha]
    exact sub_eq_zero.mpr (hz i).symm
  choose g hg using lift
  refine ⟨g, fun i j => inj _ ?_⟩
  rw [map_sub, ← natural, ← natural, hg, hg, map_sub, map_sub, resRes, resRes,
    sub_sub_sub_cancel_right, diff]

private lemma germRes (F : AbSheaf X) (h : W ≤ V) (x : X) (hx : x ∈ W) (s : Sec F V) :
    germ F.obj W x hx (res F h s) = germ F.obj V x (h hx) s :=
  germ_res_apply F.obj (homOfLE h) x hx s

private lemma solve (F : AbSheaf X) (van : IsZero ((H X 1).obj F))
    {ι : Type v} (U : ι → Opens X) (cov : ∀ x : X, ∃ i, x ∈ U i)
    (f : ∀ i j, Sec F (U i ⊓ U j))
    (coc : ∀ i j k, let W := U i ⊓ U j ⊓ U k
                    res F (show W ≤ U i ⊓ U j from inf_le_left) (f i j) +
                      res F (show W ≤ U j ⊓ U k from inf_le_inf inf_le_right le_rfl) (f j k) =
                      res F (show W ≤ U i ⊓ U k from inf_le_inf inf_le_left le_rfl) (f i k)) :
    ∃ g : ∀ i, Sec F (U i), ∀ i j,
      res F (V := U i ⊓ U j) inf_le_left (g i) -
      res F (V := U i ⊓ U j) inf_le_right (g j) = f i j := by
  choose k hk using cov
  let b (i : ι) : Sec ((C X).obj F) (U i) :=
    fun x : U i => germ F.obj (U i ⊓ U (k x.val)) x.val ⟨x.property,hk x.val⟩ (f i (k x.val))
  refine descend ((germs X).app F) (germsMono F) (germs_injective F) van U (fun x => ⟨k x,hk x⟩) f b ?_
  intro i j
  funext x
  let W := U i ⊓ U j ⊓ U (k x.val)
  have hx : x.val ∈ W := ⟨x.property,hk x.val⟩
  have h := congrArg (germ F.obj W x.val hx).hom (coc i j (k x.val))
  dsimp only at h
  rw [map_add] at h
  change germ F.obj W x.val hx _ + germ F.obj W x.val hx _ = germ F.obj W x.val hx _ at h
  rw [germRes, germRes, germRes] at h
  exact sub_eq_of_eq_add h.symm

end Cousin

theorem firstCousin_conditional.{w} (B : Expected.cartanB) : Expected.firstCousin.{w} := by
  intro X A h
  dsimp only
  intro ι U cov f coc
  exact Cousin.solve _ (B A h _ (Oka.okaSpace A) 0) U cov f coc

end FourVolumes.AN05

universe v8_closure_5916bf7657905439_u0
theorem _root_.«FourVolumes».«AN05».«exactSections» : _root_.«FourVolumes».«AN05».«Expected».«exactSections» :=
  @_root_.«FourVolumes».«AN05».«exactSections_conditional» (@_root_.«FourVolumes».«AN05».«cartanB»)
theorem _root_.«FourVolumes».«AN05».«firstCousin» : _root_.«FourVolumes».«AN05».«Expected».«firstCousin».{v8_closure_5916bf7657905439_u0} :=
  @_root_.«FourVolumes».«AN05».«firstCousin_conditional».{v8_closure_5916bf7657905439_u0} (@_root_.«FourVolumes».«AN05».«cartanB»)
