import Mathlib.Algebra.Category.Grp.Zero
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_CARTAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BlockGenerators
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CartanB
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
namespace FourVolumes.AN05
namespace Cartan
open Operations Godement
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{0}} {R : Rings X} {F : Modules R}
  {U V W : Opens X} {n m : ℕ} {x : X}

def Member (x : X) (t : Fin m → Sections F U) (s : Sections F V) : Prop :=
  x ∈ V → ∃ (W : Opens X) (h : W ≤ U) (k : W ≤ V), x ∈ W ∧
    ∃ a, familyMap F t h a = restrict F k s

lemma down {t : Fin m → Sections F U} {s : Sections F V}
    (hs : Member x t s) (k : W ≤ V) : Member x t (restrict F k s) := by
  intro hx
  obtain ⟨D,h,i,hd,a,e⟩ := hs (k hx)
  let j : D ⊓ W ≤ D := inf_le_left
  refine ⟨D ⊓ W,j.trans h,inf_le_right,⟨hd,hx⟩,restrictTuple R j a,?_⟩
  rw [← familyMap_restrict F t h j,e,rr,rr]

def subAt (hu : x ∈ U) (t : Fin m → Sections F U) (V : Opens X) :
    Submodule (Scalars R V) (Sections F V) where
  carrier := {s | Member x t s}
  zero_mem' := by
    intro hx
    exact ⟨U ⊓ V,inf_le_left,inf_le_right,⟨hu,hx⟩,0,(map_zero _).trans (rz _ _).symm⟩
  add_mem' := by
    intro s z hs hz hx
    obtain ⟨D,h,i,hd,a,e⟩ := hs hx
    obtain ⟨E,l,j,he,b,f⟩ := hz hx
    let p : D ⊓ E ≤ D := inf_le_left
    let q : D ⊓ E ≤ E := inf_le_right
    refine ⟨D ⊓ E,p.trans h,p.trans i,⟨hd,he⟩,restrictTuple R p a + restrictTuple R q b,?_⟩
    rw [map_add,← familyMap_restrict F t h p,show p.trans h = q.trans l from Subsingleton.elim _ _,
      ← familyMap_restrict F t l q,e,f,rr,rr]
    exact (map_add (F.val.restrictₛₗ _) s z).symm
  smul_mem' := by
    intro c s hs hx
    obtain ⟨D,h,i,hd,a,e⟩ := hs hx
    refine ⟨D,h,i,hd,R.obj.map (homOfLE i).op c • a,?_⟩
    rw [map_smul,e]
    exact (F.val.map_smul _ _ _).symm

def modification (hx : x ∈ U) (t : Fin m → Sections F U) : F.Submodule where
  obj V := subAt hx t V.unop
  map f _ hs := down hs f.unop.le
  isSheaf := by
    intro V s h hv
    obtain ⟨D,i,hi,hd⟩ := h x hv
    change Member x t (restrict F i.le s) at hi
    obtain ⟨E,l,k,he,a,e⟩ := hi hd
    exact ⟨E,l,k.trans i.le,he,a,e.trans (rr _ _ _)⟩

lemma basisEval (s : Fin n → Sections F U) (i : Fin n) (k : V ≤ U) :
    familyMap F s k (Pi.single i 1) = restrict F k (s i) := by
  change (∑ j, ((Pi.single i 1 : Fin n → Scalars R V) j) • restrict F k (s j)) = _
  simp [Pi.single_apply,ite_smul]

lemma coherentSub (N : F.Submodule) (hf : coherent F)
    (fg : locallyFG N.toSheafOfModules) : coherent N.toSheafOfModules := by
  refine ⟨fg,?_⟩
  intro D p s y hy
  obtain ⟨E,h,he,m,r,hr⟩ := hf.2 D p (fun i => act N.ι D (s i)) y hy
  have eq (W : Opens X) (k : W ≤ D) a :
      familyMap F (fun i => act N.ι D (s i)) k a = 0 ↔
        familyMap N.toSheafOfModules s k a = 0 := by
    rw [← amap,← map_zero (act N.ι W), (inj N.ι W).eq_iff]
  exact ⟨E,h,he,m,fun i => ⟨(r i).val,(eq _ _ _).mp (r i).property⟩,
    fun W k a => hr W k ⟨a.val,(eq _ _ _).mpr a.property⟩⟩

def Away (x : X) (t : Fin m → Sections F U) : Prop :=
  ∀ (V : Opens X) (k : V ≤ U) (s : Sections F V) (y : X), y ∈ V → y ≠ x →
    ∃ (W : Opens X) (l : W ≤ V), y ∈ W ∧ ∃ a, familyMap F t (l.trans k) a = restrict F l s

lemma coherentMod [T2Space X] (hx : x ∈ U) (t : Fin m → Sections F U)
    (hf : coherent F) (ht : Away x t) : coherent (modification hx t).toSheafOfModules := by
  let N := modification hx t
  apply coherentSub N hf
  intro y
  by_cases h : y = x
  · subst y
    let z : Fin m → Sections N.toSheafOfModules U := fun i =>
      ⟨t i,fun hy => ⟨U,le_rfl,le_rfl,hy,Pi.single i 1,basisEval t i le_rfl⟩⟩
    refine ⟨U,hx,m,z,?_⟩
    intro D k a y hy
    have e : ∃ (W : Opens X) (l : W ≤ D), y ∈ W ∧
        ∃ b, familyMap F t (l.trans k) b = restrict F l (act N.ι D a) := by
      by_cases he : y = x
      · subst y
        have ha : Member x t (act N.ι D a) := a.property
        obtain ⟨W,_,l,hw,b,hb⟩ := ha hy
        exact ⟨W,l,hw,b,hb⟩
      exact ht D k _ y hy he
    obtain ⟨W,l,hw,b,hb⟩ := e
    refine ⟨W,l,hw,b,inj N.ι W ?_⟩
    rw [amap,nat]
    exact hb
  · obtain ⟨V,hv,p,s,hs⟩ := hf.1 y
    let D := V ⊓ (⟨{x}ᶜ,isClosed_singleton.isOpen_compl⟩ : Opens X)
    let k : D ≤ V := inf_le_left
    have hd : x ∉ D := fun hx => hx.2 rfl
    let z : Fin p → Sections N.toSheafOfModules D := fun i =>
      ⟨restrict F k (s i),fun hx => (hd hx).elim⟩
    refine ⟨D,⟨hv,h⟩,p,z,?_⟩
    intro E i a w hw
    obtain ⟨W,l,hw',b,hb⟩ := smaller hs k E i (act N.ι E a) w hw
    refine ⟨W,l,hw',b,inj N.ι W ?_⟩
    rw [amap,nat]
    exact hb

lemma extendZero [T2Space X] (B : AbSheaf X) (hx : x ∈ U) (s : B.obj.obj (op U))
    (hs : ∀ (W : Opens X) (k : W ≤ U), x ∉ W → B.obj.map (homOfLE k).op s = 0) :
    ∃ t : B.obj.obj (op ⊤), B.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op t = s := by
  let D : Opens X := ⟨{x}ᶜ,isClosed_singleton.isOpen_compl⟩
  let O : Bool → Opens X := fun b => cond b U D
  let a : ∀ b, B.obj.obj (op (O b)) := fun b => match b with
    | true => s
    | false => 0
  have cov : (⊤ : Opens X) ≤ iSup O := by
    intro y _
    rw [Opens.mem_iSup]
    by_cases h : y = x
    · subst y
      exact ⟨true,hx⟩
    exact ⟨false,h⟩
  have com : IsCompatible B.obj O a := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact (map_zero (B.obj.map _).hom).trans (hs (D ⊓ U) inf_le_right (fun h => h.1 rfl)).symm
    · exact (hs (U ⊓ D) inf_le_left (fun h => h.2 rfl)).trans (map_zero (B.obj.map _).hom).symm
    · rfl
  obtain ⟨t,ht,_⟩ := TopCat.Sheaf.existsUnique_gluing' B O ⊤ (fun _ => homOfLE le_top) cov a com
  exact ⟨t,ht true⟩

lemma localInverse (a : Scalars R U) (hx : x ∈ U)
    (ha : IsUnit (germ R.obj U x hx a)) :
    ∃ (V : Opens X) (k : V ≤ U), x ∈ V ∧ ∃ b : Scalars R V,
      b * R.obj.map (homOfLE k).op a = 1 := by
  obtain ⟨b,hb⟩ := ha.exists_left_inv
  obtain ⟨D,k,hd,c,hc⟩ := exists_le_germ_eq R.obj b hx
  have e : germ R.obj D x hd (c * R.obj.map (homOfLE k).op a) =
      germ R.obj D x hd 1 := by
    rw [map_mul,hc,germ_res_apply,hb,map_one]
  obtain ⟨V,hv,i,j,h⟩ := germ_eq R.obj x hd hd _ _ e
  refine ⟨V,i.le.trans k,hv,R.obj.map i.op c,?_⟩
  rw [map_mul,map_one,← RingCat.comp_apply,← Functor.map_comp] at h
  exact h

lemma liftMod [T2Space X] (hx : x ∈ U) (t : Fin m → Sections F U)
    (hv : Acyclic (underlying (modification hx t).toSheafOfModules))
    (s : Sections F U) :
    ∃ g : Sections F ⊤, Member x t (s - restrict F le_top g) := by
  let N := modification hx t
  let i : underlying N.toSheafOfModules ⟶ underlying F := (SheafOfModules.toSheaf R).map N.ι
  have mi : Mono i := by
    apply (mono_iff_stalk_mono _).mpr
    intro y
    exact (AddCommGrpCat.mono_iff_injective _).mpr
      (stalkFunctor_map_injective_of_app_injective (f := i.hom) (fun D => inj N.ι D) y)
  let q := cokernel.π i
  let S := ShortComplex.mk i q (cokernel.condition i)
  have he : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) mi (by change Epi (cokernel.π i); infer_instance)
  have z (D : Opens X) (a : Sections N.toSheafOfModules D) :
      q.hom.app (op D) (i.hom.app (op D) a) = 0 :=
    congrArg (fun f : underlying N.toSheafOfModules ⟶ cokernel i => f.hom.app (op D) a)
      (cokernel.condition i)
  obtain ⟨u,hu⟩ := extendZero (cokernel i) hx (q.hom.app (op U) s) (by
    intro W k hw
    rw [← AddCommGrpCat.comp_apply,← q.hom.naturality,AddCommGrpCat.comp_apply]
    exact z W ⟨restrict F k s,fun h => (hw h).elim⟩)
  obtain ⟨g,hg⟩ := BlockGenerators.liftSections S (fun y => he.map (atPoint y))
    (AddCommGrpCat.subsingleton_of_isZero (hv 0)) u
  change q.hom.app (op ⊤) g = u at hg
  rw [← hg,← AddCommGrpCat.comp_apply,← q.hom.naturality,AddCommGrpCat.comp_apply] at hu
  have hz : q.hom.app (op U) (s - restrict F le_top g) = 0 := by
    exact (map_sub (q.hom.app (op U)).hom s (restrict F le_top g)).trans (sub_eq_zero.mpr hu.symm)
  have : PreservesFiniteLimits (onOpen U) :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf (Opens.grothendieckTopology X)
      AddCommGrpCat.{0} ⋙ (evaluation _ _).obj (op U)))
  obtain ⟨a,ha⟩ := (ShortComplex.ab_exact_iff _).mp
    (he.exact.map_of_mono_of_preservesKernel (onOpen U) he.mono_f inferInstance)
    (s - restrict F le_top g) hz
  refine ⟨g,?_⟩
  change act N.ι U a = s - restrict F le_top g at ha
  rw [← ha]
  exact a.property

lemma transfer (s : Fin n → Sections F U) (t : Fin m → Sections F U)
    (h : V ≤ U) (a : Vec R V n)
    (hs : ∀ i, restrict F h (s i) ∈ LinearMap.range (familyMap F t h)) :
    ∃ b, familyMap F t h b = familyMap F s h a := by
  change (∑ i, a i • restrict F h (s i)) ∈ LinearMap.range (familyMap F t h)
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs i)

def columns (d : Vec R U m) (n : ℕ) (j : Fin (m*n)) : Vec R U n :=
  let p := finProdFinEquiv.symm j
  d p.1 • (Pi.single p.2 1 : Vec R U n)

lemma awayColumns (s : Fin n → Sections F U) (hs : generates F s) (d : Vec R U m)
    (hd : ∀ y ∈ U, y ≠ x → ∃ j, ∀ h : y ∈ U, IsUnit (germ R.obj U y h (d j))) :
    Away x (fun j => familyMap F s le_rfl (columns d n j)) := by
  intro D k z y hy ne
  obtain ⟨E,l,he,a,ha⟩ := hs D k z y hy
  obtain ⟨j,hj⟩ := hd y (k hy) ne
  obtain ⟨W,i,hw,b,hb⟩ := localInverse (R.obj.map (homOfLE (l.trans k)).op (d j)) he
    (by rw [germ_res_apply]; exact hj _)
  let p := i.trans (l.trans k)
  let t := fun r => familyMap F s le_rfl (columns d n r)
  refine ⟨W,i.trans l,hw,?_⟩
  rw [← rr l i,← ha,familyMap_restrict]
  apply transfer
  intro r
  let u := finProdFinEquiv (j,r)
  refine ⟨b • (Pi.single u 1 : Vec R W (m*n)),?_⟩
  rw [map_smul,basisEval]
  have e : t u = d j • s r := by
    simp only [t,u,columns,Equiv.symm_apply_apply,map_smul,basisEval,rid]
  change b • restrict F p (t u) = restrict F p (s r)
  rw [e]
  rw [← RingCat.comp_apply] at hb
  change b • F.val.map (homOfLE p).op (d j • s r) = _
  rw [F.val.map_smul,← mul_smul]
  rw [← Functor.map_comp] at hb
  exact (congrArg (fun c : Scalars R W => c • restrict F p (s r)) hb).trans (one_smul _ _)

variable {A : ComplexSpace X} {G : Modules A.ring}

abbrev commScalars (A : ComplexSpace X) (U : Opens X) : CommRing (Scalars A.ring U) :=
  { (inferInstance : Ring (Scalars A.ring U)) with mul_comm := A.comm U }

lemma matrixGen (s : Fin n → Sections G U) (hs : generates G s)
    (M : Matrix (Fin n) (Fin n) (Scalars A.ring U)) (hx : x ∈ U)
    (v : analyticStalk A.ring x →+* ℂ) (hv : ∀ z, v z = 0 ↔ ¬ IsUnit z)
    (hm : ∀ i j, v (germ A.ring.obj U x hx (M i j)) = (1 : Matrix (Fin n) (Fin n) ℂ) i j) :
    ∃ (D : Opens X) (h : D ≤ U), x ∈ D ∧
      generates G (fun i => restrict G h (familyMap G s le_rfl (M i))) := by
  let := commScalars A U
  let e := v.comp (germ A.ring.obj U x hx).hom
  have eq : e.mapMatrix M = 1 := Matrix.ext hm
  have u : IsUnit (germ A.ring.obj U x hx M.det) := by
    by_contra hu
    have z : e M.det = 0 := (hv _).mpr hu
    rw [RingHom.map_det,eq,Matrix.det_one] at z
    exact one_ne_zero z
  obtain ⟨D,h,hd,b,hb⟩ := localInverse M.det hx u
  refine ⟨D,h,hd,?_⟩
  intro V k z y hy
  obtain ⟨W,l,hw,a,ha⟩ := hs V (k.trans h) z y hy
  let p := l.trans k
  let q := p.trans h
  let := commScalars A W
  let r := (A.ring.obj.map (homOfLE q).op).hom
  let N := r.mapMatrix M
  have hn : IsUnit N.det := by
    rw [show N = r.mapMatrix M from rfl,← RingHom.map_det]
    have ub : IsUnit (A.ring.obj.map (homOfLE h).op M.det) := by
      let := commScalars A D
      exact isUnit_iff_exists_inv'.mpr ⟨b,hb⟩
    have ur := ub.map (A.ring.obj.map (homOfLE p).op).hom
    change IsUnit (A.ring.obj.map (homOfLE p).op (A.ring.obj.map (homOfLE h).op M.det)) at ur
    rw [← RingCat.comp_apply,← Functor.map_comp] at ur
    exact ur
  refine ⟨W,l,hw,?_⟩
  rw [← ha]
  suffices ∃ b, familyMap G (fun i => familyMap G s le_rfl (M i)) q b = familyMap G s q a by
    obtain ⟨b,eb⟩ := this
    exact ⟨b,(shrink _ h p b).trans eb⟩
  apply transfer
  intro i
  refine ⟨N⁻¹ i,?_⟩
  rw [comb]
  have he : (∑ j, N⁻¹ i j • restrictTuple A.ring q (M j)) =
      (Pi.single i 1 : Vec A.ring W n) := by
    funext j
    rw [Finset.sum_apply]
    change (∑ l, N⁻¹ i l * N l j) = _
    rw [← Matrix.mul_apply,Matrix.nonsing_inv_mul _ hn]
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [he,basisEval]

lemma differences (e : AnalyticChart A.toLocalComplexSheaf m) (he : GlobalChartCoordinates A e)
    (h : U ≤ e.domain) (hx : x ∈ U) :
    ∃ d : Vec A.ring U m,
      (∀ j, ¬ IsUnit (germ A.ring.obj U x hx (d j))) ∧
      ∀ y ∈ U, y ≠ x → ∃ j, ∀ hy : y ∈ U, IsUnit (germ A.ring.obj U y hy (d j)) := by
  obtain ⟨f,hf⟩ := he
  let a := e.coord ⟨x,h hx⟩
  let d : Vec A.ring U m := fun j =>
    A.ring.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op (f j) - A.scalar U (a j)
  have eq (y : X) (hy : y ∈ U) (j : Fin m) :
      ¬ IsUnit (germ A.ring.obj U y hy (d j)) ↔ e.coord ⟨y,h hy⟩ j = a j := by
    obtain ⟨v,_,hv,hc,hu,_⟩ := (SpaceCharts.chartAlgebra e ⟨y,h hy⟩).2
    obtain ⟨g,hg,hp⟩ := hf ⟨y,h hy⟩ j
    have gv : germValue _ g = e.coord ⟨y,h hy⟩ j := by
      change Filter.Germ.value g.val = _
      rw [hg]
      rfl
    unfold globalGerm at hp
    dsimp only [d]
    rw [← hu,map_sub,germ_res_apply,← A.natural (homOfLE h),germ_res_apply,
      map_sub,← hp,hv,gv,hc,sub_eq_zero]
  refine ⟨d,fun j => (eq x hx j).mpr rfl,fun y hy ne => ?_⟩
  by_contra! bad
  apply ne
  have hh : e.coord ⟨y,h hy⟩ = a := by
    funext j
    obtain ⟨_,hj⟩ := bad j
    exact (eq y hy j).mp hj
  exact congrArg Subtype.val (e.embedding.injective hh)

lemma simultaneously (t : Fin m → Sections F U) (z : Fin n → Sections F U)
    (hx : x ∈ U) (hz : ∀ i, Member x t (z i)) :
    ∃ (V : Opens X) (k : V ≤ U), x ∈ V ∧ ∃ a : Fin n → Vec R V m,
      ∀ i, familyMap F t k (a i) = restrict F k (z i) := by
  apply common hx (fun V => Vec R V m)
    (fun i V k a => familyMap F t k a = restrict F k (z i))
  · intro i V h a e W k
    exact ⟨restrictTuple R k a,by rw [← familyMap_restrict F t h k,e,rr]⟩
  · intro i
    obtain ⟨V,k,_,hv,a,ha⟩ := hz i hx
    exact ⟨V,k,hv,a,ha⟩

lemma errorZero (d : Vec A.ring U m) (h : V ≤ U) (hx : x ∈ V)
    (hd : ∀ j, ¬ IsUnit (germ A.ring.obj U x (h hx) (d j)))
    (v : analyticStalk A.ring x →+* ℂ) (hv : ∀ z, v z = 0 ↔ ¬ IsUnit z)
    (a : Vec A.ring V (m*n)) (j : Fin n) :
    v (germ A.ring.obj V x hx (mix (columns d n) h a j)) = 0 := by
  change v (germ A.ring.obj V x hx
    ((∑ i, a i • restrictTuple A.ring h (columns d n i)) j)) = 0
  rw [Finset.sum_apply,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,restrictTuple,map_mul,germ_res_apply,
    columns, (hv _).mpr (hd _),zero_mul,mul_zero]

/-- The determinant argument for Nakayama, applied on a smaller open.
The error columns are multiples of the centered chart coordinates. -/
lemma liftedGenerators (hx : x ∈ U) (s : Fin n → Sections G U) (hs : generates G s)
    (d : Vec A.ring U m) (hd : ∀ j, ¬ IsUnit (germ A.ring.obj U x hx (d j)))
    (g : Fin n → Sections G ⊤)
    (hg : ∀ i, Member x (fun j => familyMap G s le_rfl (columns d n j))
      (s i - restrict G le_top (g i))) :
    ∃ (W : Opens X) (l : W ≤ ⊤), x ∈ W ∧ generates G (fun i => restrict G l (g i)) := by
  obtain ⟨V,k,hv,a,ha⟩ := simultaneously _ _ hx hg
  obtain ⟨_,e,he⟩ := A.cover x
  obtain ⟨v,_,_,_,hu,_⟩ := (SpaceCharts.chartAlgebra e ⟨x,he⟩).2
  let r := fun i => restrict G k (s i)
  let M : Matrix (Fin n) (Fin n) (Scalars A.ring V) := Matrix.of fun i =>
    (Pi.single i 1 : Vec A.ring V n) - mix (columns d n) k (a i)
  have hm (i j : Fin n) :
      v (germ A.ring.obj V x hv (M i j)) = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    simp only [M,Matrix.of_apply,Pi.sub_apply,map_sub,errorZero d k hv hd v hu,sub_zero]
    simp [Pi.single_apply,Matrix.one_apply,apply_ite,eq_comm]
  have row (i : Fin n) : familyMap G r le_rfl (M i) = restrict G le_top (g i) := by
    have eq := ha i
    rw [comb] at eq
    change familyMap G s k (mix (columns d n) k (a i)) =
      restrict G k (s i - restrict G le_top (g i)) at eq
    rw [show restrict G k (s i - restrict G le_top (g i)) =
      restrict G k (s i) - restrict G k (restrict G le_top (g i)) from
        map_sub (G.val.restrictₛₗ _) _ _,rr] at eq
    change familyMap G (fun i => restrict G k (s i)) le_rfl
      (Pi.single i 1 - mix (columns d n) k (a i)) = _
    rw [shrink,map_sub,basisEval,eq,sub_sub_cancel]
  obtain ⟨W,l,hw,gen⟩ := matrixGen r (smaller hs k) M hv v hu hm
  simp only [row,rr] at gen
  exact ⟨W,le_top,hw,gen⟩

end Cartan

open Cartan Operations

/-- Cartan B applied to the subsheaf generated at x by coordinate differences
times local generators allows lifting each generator modulo that subsheaf.
The quotient is supported at x, so its local sections extend by zero. -/
theorem cartan_conditional (B : Expected.cartanB) : Expected.cartan := by
  intro X A hA F hf
  refine ⟨?_,B A hA F hf⟩
  intro x
  let : T2Space X := A.hausdorff
  obtain ⟨m,e,he,hc⟩ := hA.2.2.2.2 x
  obtain ⟨V,hv,n,s,hs⟩ := hf.1 x
  let U := V ⊓ e.domain
  have hx : x ∈ U := ⟨hv,he⟩
  let r := fun i => restrict F (show U ≤ V from inf_le_left) (s i)
  have hr : generates F r := smaller hs inf_le_left
  obtain ⟨d,hd,hu⟩ := differences e hc inf_le_right hx
  let t := fun j => familyMap F r le_rfl (columns d n j)
  have ht : Away x t := awayColumns r hr d hu
  have ac := B A hA _ (coherentMod hx t hf ht)
  choose g hg using fun i => liftMod hx t ac (r i)
  exact ⟨n,g,liftedGenerators hx r hr d hd g hg⟩

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«cartan» : _root_.«FourVolumes».«AN05».«Expected».«cartan» :=
  @_root_.«FourVolumes».«AN05».«cartan_conditional» (@_root_.«FourVolumes».«AN05».«cartanB»)
