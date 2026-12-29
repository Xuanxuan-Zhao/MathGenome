import Mathlib.Algebra.Category.Grp.Zero
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_BLOCK_AB
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_BLOCK_O
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OPERATIONS
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import Mathlib.Topology.Sheaves.Module

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BlockGenerators
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Topology
namespace FourVolumes.AN05.BlockAB
open BlockGenerators Godement Operations
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

lemma discs {m : ℕ} (a : Cn m) (r : Polyradius m) :
    ∃ d, ProductDim (closedPolydisc a r) d := by
  let Q : PlanarBlock m := fun j => ⟨Metric.closedBall (a j) (r.val j),
    isCompact_closedBall _ _, convex_closedBall _ _, 1, fun _ => Metric.closedBall (a j) (r.val j),
    fun _ => Or.inl ⟨_, _, (r.property j).le, rfl⟩, by ext z; exact ⟨fun h => mem_iInter.mpr fun _ => h, fun h => mem_iInter.mp h (0 : Fin 1)⟩⟩
  refine ⟨_, Or.inr ⟨Q, ?_, rfl⟩⟩
  ext z
  simp only [closedPolydisc, planarBlockSet, Q, mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]

variable {X Y Z : TopCat.{0}}
abbrev push (f : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f
abbrev pull (f : X ⟶ Y) := TopCat.Sheaf.pullback AddCommGrpCat.{0} f
abbrev adj (f : X ⟶ Y) := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} f

def compose (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull g ⋙ pull f ≅ pull (f ≫ g) :=
  Adjunction.leftAdjointUniq ((adj g).comp (adj f)) (adj (f ≫ g))

def equivalence (e : X ≅ Y) : AbSheaf X ≌ AbSheaf Y :=
  CategoryTheory.Equivalence.mk (push e.hom) (push e.inv)
    (show 𝟭 (AbSheaf X) ≅ push (e.hom ≫ e.inv) from by rw [e.hom_inv_id]; exact Iso.refl _)
    (show push (e.inv ≫ e.hom) ≅ 𝟭 (AbSheaf Y) from by rw [e.inv_hom_id]; exact Iso.refl _)

/-- Push the Godement resolution through the equivalence. Its terms stay flabby
    and its complex of global sections is unchanged. -/
def compare (e : X ≅ Y) (F : AbSheaf Y) (q : ℕ) :
    (H X q).obj ((pull e.hom).obj F) ≅ (H Y q).obj F := by
  let E := (equivalence e).symm
  let I := Adjunction.leftAdjointUniq (adj e.hom) E.toAdjunction
  let R := ExactResolution.godement F
  let G := E.functor
  let T : ExactResolution X :=
    { K := (G.mapHomologicalComplex _).obj R.K
      Z := fun n => G.obj (R.Z n)
      i := fun n => G.map (R.i n)
      p := fun n => G.map (R.p n)
      w := fun n => by rw [← Functor.map_comp, R.w, Functor.map_zero]
      short := fun n => by
        have := (R.short n).mono_f
        have := (R.short n).epi_g
        exact (R.short n).map G
      d := fun n => by change G.map _ = _; rw [R.d, Functor.map_comp] }
  have h : T.Good := by
    intro n
    apply flabbyAcyclic
    intro U V i
    exact flabby_C (R.Z n) ((Opens.map e.inv).monotone i)
  exact (H X q).mapIso (I.app F) ≪≫ (ExactResolution.resolutionRule X q).choose T h


def imageIso {f : X ⟶ Y} (hf : IsEmbedding f) (K : Set X) :
    TopCat.of K ≅ TopCat.of (f '' K) := TopCat.isoOfHomeo (hf.homeomorphImage K)

/-- Restriction to a subset commutes with changing the ambient open chart. -/
def changeSpace {f : X ⟶ Y} (hf : IsOpenEmbedding f) (K : Set X) (F : AbSheaf Y) (q : ℕ) :
    (H (TopCat.of K) q).obj (inverseImage K ((hf.sheafPullback AddCommGrpCat).obj F)) ≅
    (H (TopCat.of (f '' K)) q).obj (inverseImage (f '' K) F) := by
  let i := imageIso hf.isEmbedding K
  let h := H (TopCat.of K) q
  let j := inclusion (X := Y) (f '' K)
  have eq : inclusion K ≫ f = i.hom ≫ j := by ext; rfl
  exact h.mapIso (((TopCat.Sheaf.pullbackIso AddCommGrpCat (inclusion K)).app ((hf.sheafPullback AddCommGrpCat).obj F)).symm ≪≫
    (pull (inclusion K)).mapIso ((hf.sheafPullbackIso AddCommGrpCat).app F).symm ≪≫
    (compose (inclusion K) f).app F ≪≫
    (eqToIso (congrArg pull eq)).app F ≪≫
    ((compose i.hom j).app F).symm ≪≫
    (pull i.hom).mapIso ((TopCat.Sheaf.pullbackIso AddCommGrpCat j).app F)) ≪≫
    compare i _ q

open BlockHolomorphic
variable {m d : ℕ}

lemma bound {e : X → Cn m} (he : IsOpenEmbedding e) {K : Set X}
    (hk : ProductDim (e '' K) d) (F : AbSheaf (TopCat.of K)) (q : ℕ) (hq : d < q) :
    IsZero ((H (TopCat.of K) q).obj F) := by
  have h : ∀ A : AbSheaf (TopCat.of (e '' K)), IsZero ((H _ q).obj A) := by
    generalize e '' K = B at *
    rcases hk with ⟨Q,rfl,rfl⟩ | ⟨Q,rfl,rfl⟩
    · exact fun A => BlockO.rectangleBound Q A q hq
    · exact fun A => BlockO.planarBound Q A q hq
  let f : X ⟶ ambient m := TopCat.ofHom ⟨e, he.continuous⟩
  let i := imageIso (f := f) he.isEmbedding K
  let E := equivalence i
  let I := Adjunction.leftAdjointUniq (adj i.hom) E.symm.toAdjunction
  exact (h (E.functor.obj F)).of_iso
    ((H _ q).mapIso (E.unitIso.app F ≪≫ (I.app _).symm) ≪≫ compare i _ q)

variable {P : TopCat.LocalPredicate (fun _ : X => ℂ)}
def Analytic (e : X → Cn m) (_O : FunctionRingSheaf P) : Prop :=
  ∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
    ∃ g : Cn m → ℂ, HolomorphicOn g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x

open ManifoldForms
lemma scalarIso {e : X ⟶ ambient m} (he : IsOpenEmbedding e) (O : FunctionRingSheaf P)
    (ho : Analytic e O) {A : ComplexAtlas (ambient m)} (ha : BlockHolomorphic.coord m ∈ A.charts m)
    (D : Presentation A 0 0 true) :
    Nonempty ((he.sheafPullback AddCommGrpCat).obj D.sheaf ≅ underlying (reg O.ring)) := by
  classical
  let S := (he.sheafPullback AddCommGrpCat).obj D.sheaf
  let V := he.functor.obj
  let y (U : Opens X) (x : U) : V U := ⟨e x.val, x.val, x.property, rfl⟩
  let val (U : Opens X) (s : S.obj.obj (op U)) (x : U) :=
    D.ev (V U) s (y U x) m ⟨BlockHolomorphic.coord m,ha,trivial⟩ 0
  have onto (U : Opens X) (z : V U) : ∃ x : U, y U x = z := by
    obtain ⟨w,hw,h⟩ := z.property
    exact ⟨⟨w,hw⟩, Subtype.ext h⟩
  have inj (U : Opens X) : Function.Injective (val U) := by
    intro s t h
    apply D.inj
    funext z n c
    obtain ⟨x,rfl⟩ := onto U z
    obtain ⟨d,hd,hx⟩ := c
    have a := ((D.image (V U) _).mp ⟨s,rfl⟩) (y U x) n d hd hx
    have b := ((D.image (V U) _).mp ⟨t,rfl⟩) (y U x) n d hd hx
    rw [a.2.2.2 m _ ha trivial, b.2.2.2 m _ ha trivial]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have zero (w : Fin (0+0) → Cn m) : w = 0 := by funext i; exact Fin.elim0 i
    exact (congrArg (D.ev (V U) s (y U x) m ⟨BlockHolomorphic.coord m,ha,trivial⟩) (zero _)).trans
      ((congrFun h x).trans (congrArg (D.ev (V U) t (y U x) m ⟨BlockHolomorphic.coord m,ha,trivial⟩) (zero _)).symm)
  have matchVal (U : Opens X) (s : S.obj.obj (op U)) :
      ∃ t, O.eval U t = val U s := by
    apply (O.image _ _).mpr
    apply (ho _ _).mpr
    let g : Cn m → ℂ := fun z => if h : z ∈ V U then
      D.ev (V U) s ⟨z,h⟩ m ⟨BlockHolomorphic.coord m,ha,trivial⟩ 0 else 0
    have hv (z : V U) : D.ev (V U) s z m ⟨BlockHolomorphic.coord m,ha,trivial⟩ 0 = g z.val :=
      by unfold g; split <;> first | rfl | exact False.elim (by apply ‹_›; exact z.property)
    refine ⟨g,(scalarSections ha D (V U) g).mpr ⟨s,hv,?_⟩,fun x => (hv (y U x)).symm⟩
    intro t ht
    exact inj U (funext fun x => (ht (y U x)).trans (hv _).symm)
  choose b hb using matchVal
  let L (U : Opens X) : S.obj.obj (op U) →+ Scalars O.ring U :=
    { toFun := b U
      map_zero' := O.inj U (by rw [hb,map_zero]; unfold val; rw [map_zero]; rfl)
      map_add' := fun s t => O.inj U (by rw [hb,map_add,hb,hb]; unfold val; rw [map_add]; rfl) }
  have bij (U : Opens X) : Function.Bijective (L U) := by
    constructor
    · intro s t h
      apply inj U
      rw [← hb, ← hb, show b U s = b U t from h]
    intro t
    obtain ⟨g,hg,h⟩ := (ho U _).mp ((O.image U _).mp ⟨t,rfl⟩)
    obtain ⟨s,hs,_⟩ := (scalarSections ha D (V U) g).mp hg
    refine ⟨s,O.inj U ?_⟩
    exact (hb U s).trans (funext fun x => (hs (y U x)).trans (h x))
  refine ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun U => (AddEquiv.ofBijective (L U.unop) (bij _)).toAddCommGrpIso) ?_)⟩
  intro U W i
  apply AddCommGrpCat.ext
  intro s
  apply O.inj W.unop
  change O.eval _ (b W.unop (S.obj.map i s)) = O.eval _ (O.ring.obj.map i (b U.unop s))
  rw [hb]
  funext x
  erw [O.res i.unop, hb]
  unfold val
  erw [D.res (he.functor.map i.unop)]
  rfl

abbrev invF (K : Set X) := TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙
  TopCat.Presheaf.pullback AddCommGrpCat.{0} (inclusion K) ⋙ presheafToSheaf (Opens.grothendieckTopology (TopCat.of K)) AddCommGrpCat

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts
local instance invAdd (K : Set X) : (invF K).Additive := by
  have : (pull (inclusion K)).Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact Functor.additive_of_iso (TopCat.Sheaf.pullbackIso AddCommGrpCat (inclusion K))

variable {R : Rings X} {F : Modules R}
abbrev cohom (R : Rings X) (K : Set X) (q : ℕ) :=
  SheafOfModules.toSheaf.{0} R ⋙ invF K ⋙ H (TopCat.of K) q

lemma unitVanish {e : X → Cn m} (he : IsOpenEmbedding e) (O : FunctionRingSheaf P)
    (ho : Analytic e O) {K : Set X} (hk : ProductDim (e '' K) d) (q : ℕ) (hq : 0 < q) :
    IsZero ((cohom O.ring K q).obj (reg O.ring)) := by
  obtain ⟨A,ha,⟨C⟩⟩ := BlockO.presentation m
  let f : X ⟶ ambient m := TopCat.ofHom ⟨e,he.continuous⟩
  obtain ⟨i⟩ := scalarIso (e := f) he O ho ha C.omega
  have z : IsZero ((H (TopCat.of (e '' K)) q).obj
      (inverseImage (X := ambient m) (e '' K) C.omega.sheaf)) := by
    generalize e '' K = B at hk ⊢
    rcases hk with ⟨Q,rfl,rfl⟩ | ⟨Q,rfl,rfl⟩
    · exact BlockO.rectangleO A ha C Q q hq
    · exact BlockO.planarO A ha C Q q hq
  exact z.of_iso (((invF K ⋙ H _ q).mapIso i.symm) ≪≫ changeSpace (f := f) he K C.omega.sheaf q)

/-- Factor a row through a finite sum of copies of the unit. For the empty row
    one copy with the zero map suffices. -/
lemma finiteRow (h : coherent (reg R)) (T : Modules R ⥤ AddCommGrpCat.{0}) [T.Additive]
    (z : IsZero (T.obj (reg R))) {p : ℕ} (s : Fin p → (reg R ⟶ F)) :
    ∃ M : Modules R, coherent M ∧ IsZero (T.obj M) ∧
      ∃ f : M ⟶ F, ∀ i, ∃ g : reg R ⟶ M, g ≫ f = s i := by
  induction p with
  | zero => exact ⟨_,h,z,0,fun i => Fin.elim0 i⟩
  | succ p ih =>
    obtain ⟨M,c,w,f,l⟩ := ih (fun i => s i.succ)
    let b := ShortComplex.Splitting.ofHasBinaryBiproduct (reg R) M
    refine ⟨reg R ⊞ M, (coherentExact _ b.shortExact).2.2 h c, ?_,
      biprod.desc (s 0) f, ?_⟩
    · rw [IsZero.iff_id_eq_zero, ← T.map_id, ← biprod.total, T.map_add,
        T.map_comp,T.map_comp,z.eq_of_tgt (T.map biprod.fst) 0,
        w.eq_of_tgt (T.map biprod.snd) 0,zero_comp,zero_comp,zero_add]
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨biprod.inl, by simp⟩
      | succ i =>
        obtain ⟨g,hg⟩ := l i
        exact ⟨g ≫ biprod.inr, by simp [hg]⟩

def fromSection (t : Sections F ⊤) : reg R ⟶ F :=
  F.unitHomEquiv.symm (PresheafOfModules.sectionsMk (M := F.val)
    (fun U => restrict F (show U.unop ≤ ⊤ from le_top) t)
    (fun {_ _} i => rr le_top (leOfHom i.unop) t))

lemma from_apply (t : Sections F ⊤) (V : Opens X) (a : Scalars R V) :
    act (fromSection t) V a = a • restrict F le_top t := rfl

open private stalk_natural from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections

lemma longShift (S : ShortComplex (AbSheaf X)) (hs : stalkShort S) (q : ℕ)
    (z : IsZero ((H X q).obj S.X₂)) (w : IsZero ((H X (q+1)).obj S.X₁)) :
    IsZero ((H X q).obj S.X₃) := by
  obtain ⟨a,_,b⟩ := longExact S hs
  apply AddCommGrpCat.isZero_iff_subsingleton.mpr
  have hw := AddCommGrpCat.subsingleton_of_isZero w
  have hz := AddCommGrpCat.subsingleton_of_isZero z
  constructor
  intro x y
  obtain ⟨u,hu⟩ := ((b q).2.1 x).mp (hw.elim _ _)
  obtain ⟨v,hv⟩ := ((b q).2.1 y).mp (hw.elim _ _)
  exact hu.symm.trans ((congrArg ((H X q).map S.g) (hz.elim u v)).trans hv)

/-- Only the stalks over K need to see a surjection. The kernel is taken on
    the whole current neighborhood so that it remains available for induction. -/
lemma shift {M : Modules R} (f : M ⟶ F) (K : Set X)
    (sur : ∀ x : X, x ∈ K → Epi ((atPoint x).map ((SheafOfModules.toSheaf R).map f)))
    (q : ℕ) (z : IsZero ((cohom R K q).obj M))
    (w : IsZero ((cohom R K (q+1)).obj (kernel f))) :
    IsZero ((cohom R K q).obj F) := by
  let S := (ShortComplex.kernelSequence f).map (SheafOfModules.toSheaf R)
  have hs : S.Exact := (ShortComplex.kernelSequence_exact f).map_of_mono_of_preservesKernel
    (SheafOfModules.toSheaf R) inferInstance inferInstance
  have hm : Mono S.f := Functor.map_mono (SheafOfModules.toSheaf R) (kernel.ι f)
  have ha := invAdd K
  have hz : (invF K).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
  have h : stalkShort (S.map (invF K)) := by
    intro x
    have hx : (atPoint (X := X) x.val).PreservesZeroMorphisms := by unfold atPoint; infer_instance
    have hy : (invF K ⋙ atPoint x).PreservesZeroMorphisms := by
      constructor
      intro A B
      change (atPoint x).map ((invF K).map (0 : A ⟶ B)) = 0
      rw [Functor.map_zero, Functor.map_zero]
    let i : atPoint (X := X) x.val ≅ invF K ⋙ atPoint x :=
      NatIso.ofComponents (fun A => inverseImageStalk K A x) (fun g => stalk_natural K g x)
    have ex := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hs x.val
    exact ShortComplex.shortExact_of_iso (S.mapNatIso i)
      (ShortComplex.ShortExact.mk' ex (Functor.map_mono (atPoint (X := X) x.val) S.f) (sur x.val x.property))
  exact longShift _ h q z w

lemma chartModel {e : X → Cn m} (he : IsOpenEmbedding e) :
    ∃ A : ComplexAtlas X, ∀ (U : Opens X) (f : U → ℂ),
      (holomorphicPredicate A).pred (U := U) f ↔
      ∃ g : Cn m → ℂ, HolomorphicOn g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x := by
  classical
  let C (n : ℕ) (a : OpenPartialHomeomorph X (Cn n)) :=
    ∃ h : Nonempty X, n = m ∧ HEq a (@IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ e he h)
  let A : ComplexAtlas X :=
    { hausdorff := he.isEmbedding.t2Space
      charts := fun n => {a | C n a}
      cover := fun x => by
        let : Nonempty X := ⟨x⟩
        exact ⟨m,he.toOpenPartialHomeomorph e,⟨inferInstance,rfl,HEq.rfl⟩,trivial⟩
      change := by
        rintro i j a b ⟨h,rfl,ha⟩ ⟨_,rfl,hb⟩
        obtain rfl := eq_of_heq ha
        obtain rfl := eq_of_heq hb
        exact Fine.selfChange _ }
  refine ⟨A, fun U f => ?_⟩
  constructor
  · intro hf
    let g := Function.extend (fun x : U => e x.val) f (fun _ => 0)
    have h (x : U) : g (e x.val) = f x :=
      (he.injective.comp Subtype.val_injective).extend_apply _ _ x
    refine ⟨g,(holomorphicIff (he.isOpenMap _ U.isOpen)).mpr ?_,h⟩
    rintro _ ⟨x,hx,rfl⟩
    let : Nonempty X := ⟨x⟩
    obtain ⟨b,⟨r,c,hc⟩,V,hv,hb⟩ := hf ⟨x,hx⟩ m (he.toOpenPartialHomeomorph e)
      ⟨inferInstance,rfl,HEq.rfl⟩ trivial
    have hd := powerDifferentiable (powerReexpand hc)
    have hx' : e x ∈ polydisc (e x) r := fun i => by simpa using r.property i
    apply DifferentiableAt.differentiableWithinAt
    apply (hd.differentiableAt ((SpaceCharts.discOpen _ _).mem_nhds hx')).congr_of_eventuallyEq
    filter_upwards [(he.isOpenMap _ (U ⊓ V).isOpen).mem_nhds
      (show e x ∈ e '' ((U ⊓ V : Opens X) : Set X) from ⟨x,⟨hx,hv⟩,rfl⟩)]
    rintro _ ⟨y,hy,rfl⟩
    exact (h ⟨y,hy.1⟩).trans (hb _ hy.2)
  · rintro ⟨g,hg,h⟩ x n a ⟨hn,rfl,ha⟩ _
    obtain rfl := eq_of_heq ha
    obtain ⟨r,_,c,hc⟩ := hg (e x.val) ⟨_,x.property,rfl⟩
    exact ⟨g,⟨r,c,hc⟩,⊤,trivial,fun y _ => (h y).symm⟩

lemma unitCoherent {e : X → Cn m} (he : IsOpenEmbedding e) (O : FunctionRingSheaf P)
    (ho : Analytic e O) : coherent (reg O.ring) := by
  obtain ⟨A,hA⟩ := chartModel he
  exact Oka.okaManifold (M := A) ⟨O.ring,O.eval,O.inj,
    fun U f => (O.image U f).trans ((ho U f).trans (hA U f).symm), O.res⟩

section Restrict
variable {j : Y ⟶ X} (hj : IsOpenEmbedding j)
abbrev resRing (R : Rings X) : Rings Y := (hj.sheafPullback RingCat).obj R
abbrev resMod (F : Modules R) : Modules (resRing hj R) :=
  haveI := hj.functor_isContinuous
  (SheafOfModules.pushforward (F := hj.functor) (R := R) (S := resRing hj R) (𝟙 _)).obj F

lemma smallerOpen (V : Opens Y) (W : Opens X) (h : W ≤ hj.functor.obj V) :
    ∃ B : Opens Y, B ≤ V ∧ hj.functor.obj B = W := by
  refine ⟨(Opens.map j).obj W, ?_, Opens.ext (image_preimage_eq_of_subset ?_)⟩
  · intro x hx
    obtain ⟨y,hy,eq⟩ := h (show j x ∈ W from hx)
    exact hj.injective eq ▸ hy
  · intro x hx
    obtain ⟨y,_,eq⟩ := h hx
    exact ⟨y,eq⟩

lemma member (V : Opens Y) (x : Y) : j x ∈ hj.functor.obj V ↔ x ∈ V := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact hj.injective e ▸ hy
  · exact fun h => ⟨_,h,rfl⟩

lemma coherentRes (hc : coherent F) : coherent (resMod hj F) := by
  constructor
  · intro x
    obtain ⟨U,hx,n,s,g⟩ := hc.1 (j x)
    let V := (Opens.map j).obj U
    have h : hj.functor.obj V ≤ U := image_preimage_subset _ _
    refine ⟨V,hx,n,fun i => restrict F h (s i),?_⟩
    intro W k t y hy
    obtain ⟨D,l,hd,a,ha⟩ := smaller g h (hj.functor.obj W) (hj.functor.monotone k)
      t (j y) ((member hj W y).mpr hy)
    obtain ⟨B,b,rfl⟩ := smallerOpen hj W D l
    exact ⟨B,b,(member hj B y).mp hd,a,ha⟩
  · intro U n s x hx
    obtain ⟨V,h,hv,m,r,g⟩ := hc.2 (hj.functor.obj U) n s (j x) ((member hj U x).mpr hx)
    obtain ⟨B,b,rfl⟩ := smallerOpen hj U V h
    refine ⟨B,b,(member hj B x).mp hv,m,r,?_⟩
    intro W k a y hy
    obtain ⟨D,l,hd,c,hc⟩ := g (hj.functor.obj W) (hj.functor.monotone k) a (j y)
      ((member hj W y).mpr hy)
    obtain ⟨T,t,rfl⟩ := smallerOpen hj W D l
    exact ⟨T,t,(member hj T y).mp hd,c,hc⟩

lemma genRes {K : Set X} {U : Opens X} {p : ℕ} {s : Fin p → Sections F U}
    (g : Attaching.GeneratesOn F s K) (h : hj.functor.obj ⊤ ≤ U) :
    Attaching.GeneratesOn (resMod hj F)
      (U := ⊤) (fun i => restrict F h (s i)) (j ⁻¹' K) := by
  refine ⟨subset_univ _,?_⟩
  intro V k t x hx hv
  obtain ⟨W,l,hw,a,ha⟩ := g.2 (hj.functor.obj V) ((hj.functor.monotone k).trans h) t
    (j x) hx ((member hj V x).mpr hv)
  obtain ⟨B,b,rfl⟩ := smallerOpen hj V W l
  refine ⟨B,b,(member hj B x).mp hw,a,?_⟩
  exact (shrink s h ((hj.functor.monotone b).trans (hj.functor.monotone k)) a).trans ha

def Model (e : X → Cn m) (R : Rings X) : Prop :=
  ∃ (P : TopCat.LocalPredicate (fun _ : X => ℂ)) (O : FunctionRingSheaf P),
    O.ring = R ∧ Analytic e O

lemma modelRes {e : X → Cn m} (he : IsOpenEmbedding e) (O : FunctionRingSheaf P)
    (ho : Analytic e O) : Model (e ∘ j) (resRing hj O.ring) := by
  obtain ⟨A,hA⟩ := chartModel (he.comp hj)
  let y (U : Opens Y) (x : U) : hj.functor.obj U := ⟨j x.val, x.val,x.property,rfl⟩
  let b (U : Opens Y) : Scalars (resRing hj O.ring) U →+* (U → ℂ) :=
    ({ toFun := fun f => f ∘ y U, map_zero' := rfl, map_one' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl } : (hj.functor.obj U → ℂ) →+* (U → ℂ)).comp (O.eval (hj.functor.obj U))
  have hi (U : Opens Y) : Function.Injective (b U) := by
    intro a c h
    apply O.inj
    funext z
    obtain ⟨w,hw,eq⟩ := z.property
    obtain rfl : y U ⟨w,hw⟩ = z := Subtype.ext eq
    exact congrFun h ⟨w,hw⟩
  have im (U : Opens Y) (f : U → ℂ) :
      (∃ t, b U t = f) ↔ (holomorphicPredicate A).pred (U := U) f := by
    rw [hA, Function.comp_def, ← image_image e j]
    constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨g,hg,h⟩ := (ho (hj.functor.obj U) _).mp ((O.image _ _).mp ⟨t,rfl⟩)
      exact ⟨g,hg,fun x => h (y U x)⟩
    · rintro ⟨g,hg,h⟩
      obtain ⟨t,ht⟩ := (O.image (hj.functor.obj U) (fun x => g (e x.val))).mpr
        ((ho _ _).mpr ⟨g,hg,fun _ => rfl⟩)
      exact ⟨t,funext fun x => (congrFun ht (y U x)).trans (h x)⟩
  exact ⟨_,⟨resRing hj O.ring,b,hi,im,fun i s x => O.res (hj.functor.map i) s (y _ x)⟩,rfl,hA⟩
end Restrict

open TopCat.Presheaf in
lemma rowEpi {M : Modules R} (f : M ⟶ F) {K : Set X} {p : ℕ}
    (s : Fin p → Sections F ⊤) (g : Attaching.GeneratesOn F s K)
    (h : ∀ i, ∃ l : reg R ⟶ M, l ≫ f = fromSection (s i)) (x : X) (hx : x ∈ K) :
    Epi ((atPoint x).map ((SheafOfModules.toSheaf R).map f)) := by
  choose l hl using h
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro a
  obtain ⟨V,hv,t,rfl⟩ := exists_germ_eq (underlying F).obj a
  obtain ⟨W,k,hw,b,hb⟩ := g.2 V le_top t x hx hv
  let u := ∑ i, act (l i) W (b i)
  have hu : act f W u = restrict F k t := by
    rw [← hb]
    unfold u
    rw [map_sum]
    change _ = ∑ i, b i • restrict F (k.trans le_top) (s i)
    apply Finset.sum_congr rfl
    intro i _
    change act (l i ≫ f) W (b i) = _
    rw [hl,from_apply]
  let v := (SheafOfModules.toSheaf R).map f
  refine ⟨germ (underlying M).obj W x hw u,?_⟩
  change (stalkFunctor AddCommGrpCat x).map v.hom (germ (underlying M).obj W x hw u) = _
  erw [stalkFunctor_map_germ_apply]
  have ez : v.hom.app (op W) u = (underlying F).obj.map (homOfLE k).op t := hu
  erw [ez,germ_res_apply]
  rfl

def Vanish (d q : ℕ) : Prop :=
  ∀ {n : ℕ} {Y : TopCat.{0}} (e : Y → Cn n), IsOpenEmbedding e →
    ∀ {S : Rings Y}, Model e S → ∀ (G : Modules S), coherent G →
    ∀ L : Set Y, ProductDim (e '' L) d → IsZero ((cohom S L q).obj G)

lemma onOpen {e : X → Cn m} (he : IsOpenEmbedding e) (ho : Model e R)
    (hc : coherent F) {K : Set X} (hk : ProductDim (e '' K) d) {q : ℕ} (hq : 0 < q)
    (ih : Vanish d (q+1)) {p : ℕ} (s : Fin p → Sections F ⊤)
    (g : Attaching.GeneratesOn F s K) : IsZero ((cohom R K q).obj F) := by
  obtain ⟨P,O,rfl,h⟩ := ho
  have ha := invAdd K
  have hb : (cohom O.ring K q).Additive := by
    constructor
    intro A B f g
    change (H _ q).map ((invF K).map ((SheafOfModules.toSheaf O.ring).map (f+g))) = _
    rw [Functor.map_add, Functor.map_add, Functor.map_add]
    rfl
  obtain ⟨M,c,z,f,l⟩ := finiteRow (unitCoherent he O h) (cohom O.ring K q)
    (unitVanish he O h hk q hq) (fun i => fromSection (s i))
  exact shift f K (rowEpi f s g l) q z
    (ih e he ⟨_,O,rfl,h⟩ _ (coherentMorphism f c hc).1 K hk)

/-- Shrink to the common domain of the generating germs before taking the kernel. -/
lemma step (gen : CartanAt d false) {q : ℕ} (hq : 0 < q)
    (ih : Vanish d (q+1)) : Vanish d q := by
  intro n X e he R ho F hc K hk
  obtain ⟨P,O,rfl,h⟩ := ho
  obtain ⟨U,p,s,g⟩ := (gen e he O h F hc K hk).1
  let j := inclusion (X := X) (U : Set X)
  have hj : IsOpenEmbedding j := U.isOpenEmbedding'
  let L := j ⁻¹' K
  have eq : j '' L = K := image_preimage_eq_of_subset (fun x hx => ⟨⟨x,g.1 hx⟩,rfl⟩)
  have dim : ProductDim ((e ∘ j) '' L) d := by rw [Function.comp_def, ← image_image e j,eq]; exact hk
  have sub : hj.functor.obj ⊤ ≤ U := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have z := onOpen (he.comp hj) (modelRes hj he O h) (coherentRes hj hc)
    dim hq ih _ (genRes hj g sub)
  have target : IsZero ((cohom O.ring (j '' L) q).obj F) :=
    z.of_iso (changeSpace hj L (underlying F) q).symm
  rw [eq] at target
  exact target

lemma aboveDimension {q : ℕ} (above : d < q) : Vanish d q := by
  intro m X e he R _ F _ K hk
  exact bound (X := X) (m := m) (d := d) (e := e) (K := K) he hk (inverseImage K (underlying F)) q above

lemma allDegrees (gen : CartanAt d false) (q : ℕ) (hq : 0 < q) : Vanish d q := by
  suffices ∀ n r : ℕ, 0 < r → d < r + n → Vanish d r from @this (d+1) q hq (by omega)
  intro n
  induction n with
  | zero => exact fun _ _ h => aboveDimension h
  | succ n ih =>
    intro r hr h
    exact step gen hr (ih (r+1) (by omega) (by omega))

theorem cartan_conditional (generation : BlockGenerators.statement) : statement := by
  refine ⟨?_,fun a r => discs a r⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have gen : CartanAt d false := generation d ih
    intro m X e he P O ho F hc K hk
    refine ⟨(gen e he O ho F hc K hk).1, fun _ q hq => ?_⟩
    exact AddCommGrpCat.subsingleton_of_isZero
      (allDegrees gen q hq e he ⟨P,O,rfl,ho⟩ F hc K hk)

end FourVolumes.AN05.BlockAB

theorem _root_.«FourVolumes».«AN05».«BlockAB».«cartan» : _root_.«FourVolumes».«AN05».«BlockAB».«statement» :=
  @_root_.«FourVolumes».«AN05».«BlockAB».«cartan_conditional» (@_root_.«FourVolumes».«AN05».«BlockGenerators».«generation»)
