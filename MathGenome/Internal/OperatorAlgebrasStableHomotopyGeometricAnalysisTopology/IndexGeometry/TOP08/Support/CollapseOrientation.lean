import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreEvaluation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.AlexanderWhitney
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.HurewiczOne

noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs P202.Cellular
open P202Specs.SingularChains IndexGeometry.TOP05
namespace IndexGeometry.TOP08.CollapseOrientation
open ThomFamily FibreEvaluationSpec SectionModel CollapseDualitySpec CollapseOrientationSpec
universe u
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
abbrev Normalized : NormalizedType.{u} := @CollapseOrientationSpec.Normalized.{u}
variable {X A : TopCat.{u}} {n k : ℕ}

section Sign
open PDSpec
variable {L : LocalSpec.System.{u,u} X}

lemma supportNeg {c : Cn L n} : supported L ∅ (-c) ↔ supported L ∅ c := by
  unfold supported
  have e (s : Simplex X n) : (-c) s = -c s := rfl
  simp only [e,neg_eq_zero]

lemma boundsNeg {c : Cn L n} : bounds L ∅ (-c) ↔ bounds L ∅ c := by
  have f : ∀ a : Cn L n, bounds L ∅ a → bounds L ∅ (-a) := by
    rintro a ⟨b,h⟩
    exact ⟨-b,by rw [map_neg,← neg_sub_neg,neg_neg,neg_neg,← neg_sub]; exact supportNeg.mpr h⟩
  exact ⟨fun h => neg_neg c ▸ f _ h, f _⟩

lemma cycleNeg {c : Cn L n} : cycle L ∅ n (-c) ↔ cycle L ∅ n c := by
  cases n with
  | zero => exact Iff.rfl
  | succ n => simp only [cycle,map_neg,supportNeg]

lemma dualNeg {c : Chains ℤ X n} (h : capDuality L ∅ ∅ c) : capDuality L ∅ ∅ (-c) := by
  refine ⟨fun p q e => ⟨?_,?_⟩,h.2⟩
  · intro a ha
    rw [map_neg,cycleNeg,boundsNeg]
    exact (h.1 p q e).1 a ha
  · intro b hb
    obtain ⟨a,ha,he⟩ := (h.1 p q e).2 (-b) (cycleNeg.mpr hb)
    refine ⟨a,ha,?_⟩
    rw [map_neg]
    simpa [add_comm] using (boundsNeg.mpr he)

lemma orientedNeg {z : Absolute X n} (h : orientedSpace.{u,u} X n z) :
    orientedSpace.{u,u} X n (-z) := by
  intro c hc L
  have a := (h (-c) (by unfold PDSpec.cls at *; rw [map_neg,hc,neg_neg]) L).1
  have b := dualNeg a
  change capDuality L ∅ ∅ (- -c.val) at b
  rw [neg_neg] at b
  exact ⟨b,b⟩
end Sign

def spans {G : Type*} [AddCommGroup G] (x : G) := Function.Surjective (fun a : ℤ => a • x)

lemma signed {G : Type*} [AddCommGroup G] (x y : G)
    (hx : Function.Bijective (fun a : ℤ => a • x)) (hy : spans y) : y = x ∨ y = -x := by
  obtain ⟨a,rfl⟩ := hx.2 y
  obtain ⟨b,h⟩ := hy x
  have e : b*a = 1 := hx.1 (by simpa only [mul_smul,one_smul] using h)
  rcases Int.isUnit_iff.mp (show IsUnit a from ⟨⟨a,b,mul_comm a b |>.trans e,e⟩,rfl⟩) with h|h <;> simp [h]

lemma spans_map {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (x : G) (hx : spans x) : spans (f x) ↔ Function.Surjective f := by
  constructor
  · intro h y
    obtain ⟨r,e⟩ := h y
    exact ⟨r • x, by rw [map_zsmul]; exact e⟩
  · intro h y
    obtain ⟨a,rfl⟩ := h y
    obtain ⟨r,rfl⟩ := hx a
    exact ⟨r,(map_zsmul f r x).symm⟩

lemma spans_iso {G H : ModuleCat.{u} ℤ} (f : G ≅ H) (x : G) :
    spans (f.hom.hom x) ↔ spans x := by
  have e : (fun r : ℤ => r • f.hom.hom x) = f.toLinearEquiv ∘ (fun r : ℤ => r • x) :=
    funext fun r => (map_zsmul f.hom.hom r x).symm
  unfold spans
  rw [e]
  exact EquivLike.comp_surjective _ f.toLinearEquiv

lemma spans_eqv {G H : Type u} [AddCommGroup G] [AddCommGroup H] (f : G ≃+ H) (x : G) :
    spans (f x) ↔ spans x := by
  unfold spans
  rw [show (fun r : ℤ => r • f x) = f ∘ (fun r : ℤ => r • x) from
    funext fun r => (map_zsmul f r x).symm]
  exact EquivLike.comp_surjective _ f

def Preserves : Prop := ∀ {U V : BasedSpace.{u}} (f : Frame U V) (i : ℤ),
  IsIso (push f.map i) ∧ IsIso (push f.back i)

lemma generator_spans (h : Preserves.{u}) (s : Source.{u}) (d m : ℕ) :
    spans (s.generator d m) := by
  unfold Source.generator
  have := (h ((s.stable d).frame m) ((d : ℤ)+m)).1
  apply (spans_iso (asIso (push ((s.stable d).frame m).map ((d : ℤ)+m))) _).mpr
  apply (spans_iso (shift (s.stable d).step d m).symm _).mpr
  apply (spans_iso (eqToIso (congrArg (R (iter zeroSphere d)) (zero_add (d : ℤ)))) _).mpr
  exact (spans_iso (shift s.tower.step 0 d).symm _).mpr s.generates.2

variable {P : Oriented.{u} k}
lemma spans_image (h : Preserves.{u}) (C : Data P n) (l m : ℕ) (v : RepMap P n l m) :
    spans (CollapseOrientationSpec.image C l m v) ↔
      Function.Surjective (push (underlying v) (((n+k+l : ℕ) : ℤ)+m)).hom := by
  let d := n+k+l
  let f := (C.tgt.stable l).frame m
  have := (h f ((d : ℤ)+m)).2
  unfold CollapseOrientationSpec.image
  refine (spans_eqv C.integral.e.symm _).trans ?_
  refine (spans_iso (C.thom.T P n) _).trans ?_
  refine (spans_iso (shift C.tgt.step (n+k : ℤ) l) _).trans ?_
  refine (spans_iso (eqToIso (congrArg (R (iter (space P.proj) l))
    (show (d : ℤ) = (n : ℤ)+k+l by dsimp [d]))) _).trans ?_
  refine (spans_iso (shift (C.tgt.stable l).step d m) _).trans ?_
  refine (spans_iso (asIso (push f.back ((d : ℤ)+m))) _).trans ?_
  exact spans_map (push (underlying v) ((d : ℤ)+m)).hom.toAddMonoidHom _
    (generator_spans h C.src d m)

theorem signComparison (h : Preserves.{u}) (C : Data P n) (z : PDSpec.Absolute P.base n)
    (hz : PDSpec.orientedSpace.{u,u} P.base n z)
    (hg : Function.Bijective (fun a : ℤ => a • z))
    (l : ℕ) (a : Collapse P n l) :
    (CollapseOrientationSpec.Normalized C l a z →
      topOnto (family P.proj l) (n+k+l) a) ∧
    (topOnto (family P.proj l) (n+k+l) a →
      ∃ w : PDSpec.cycles (X := P.base) ∅ n,
        (PDSpec.cls w = z ∨ PDSpec.cls w = -z) ∧
        PDSpec.orientedSpace.{u,u} P.base n (PDSpec.cls w) ∧
        CollapseOrientationSpec.Normalized C l a (PDSpec.cls w)) := by
  constructor
  · rintro ⟨m,v,rfl,hv⟩
    refine ⟨m,v,rfl,(spans_image h C l m v).mp ?_⟩
    rw [hv]
    exact hg.2
  · rintro ⟨m,v,rfl,hv⟩
    have sg := signed z _ hg ((spans_image h C l m v).mpr hv)
    obtain ⟨w,hw⟩ := (PDSpec.nullCycles (X := P.base) ∅ n).mkQ_surjective
      (CollapseOrientationSpec.image C l m v)
    change PDSpec.cls w = _ at hw
    refine ⟨w,hw.symm ▸ sg,?_,m,v,rfl,hw.symm⟩
    rw [hw]
    rcases sg with e|e
    · rw [e]; exact hz
    · rw [e]; exact orientedNeg hz

section Top
open PDSpec LocalSpec P202Specs.RelativeSingularChains P202Specs.HurewiczOne
open scoped Classical

lemma injectπ (X : TopCat.{u}) (n : ℕ) : Function.Injective (Singular.π X ∅ n) := by
  obtain ⟨e,h⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨X,∅⟩ n
  intro c d a
  have b := (h c).symm.trans ((congrArg e a).trans (h d))
  ext s
  exact DFunLike.congr_fun b ⟨s,fun hs => hs (.single 0)⟩

lemma null_iff (c : cycles (X := X) ∅ n) :
    PDSpec.cls c = 0 ↔ ∃ b, boundary ℤ ℤ X n b = c.val := by
  change (Submodule.Quotient.mk c : Absolute X n) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change (∃ t, Singular.diff X ∅ n t = Singular.π X ∅ n c.val) ↔ _
  have e (b : Chains ℤ X (n+1)) : Singular.diff X ∅ n (Singular.π X ∅ (n+1) b) =
      Singular.π X ∅ n (boundary ℤ ℤ X n b) :=
    congrArg (fun g => g b) ((projection (chainFunctor ℤ ℤ) ⟨X,∅⟩).comm (n+1) n)
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨f,h⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨X,∅⟩ (n+1)
    obtain ⟨b,hb⟩ := P202.RelativeSingularChains.outsideProjection_surjective ℤ ℤ ⟨X,∅⟩ (n+1) (f t)
    have he : Singular.π X ∅ (n+1) b = t := f.injective ((h b).trans hb)
    exact ⟨b,injectπ X n ((e b).symm.trans (by rw [he,ht]))⟩
  · rintro ⟨b,hb⟩
    exact ⟨_,(e b).trans (congrArg _ hb)⟩

abbrev Z (X : TopCat.{u}) : System.{u,u} X where
  F _ := ULift.{u} ℤ
  ab _ := inferInstance
  transport _ := .refl _
  refl _ _ := rfl
  comp _ _ _ := rfl

abbrev unitCo (X : TopCat.{u}) (r : ℤ) : Co (Z X) 0 := fun _ => ULift.up r

lemma constantZero [CWStructure X] [ConnectedSpace X] (a : Co (Z X) 0)
    (h : cocycle (Z X) ∅ a) : ∃ r : ℤ, a = unitCo X r := by
  let f : X → ULift.{u} ℤ := fun x => a (pointSimplex x)
  have same {x y : X} (p : Path x y) : f x = f y := by
    have e := congrFun h.2 (pathSimplex p)
    change (∑ i : Fin 2, (-1 : ℤ)^i.val • a (face i (pathSimplex p))) = 0 at e
    simp [Fin.sum_univ_two,← sub_eq_add_neg,sub_eq_zero] at e
    exact (congrArg (fun s => (a s : ULift.{u} ℤ)) (P202.HurewiczOne.face_path_one p).symm).trans
      (e.symm.trans (congrArg (fun s => (a s : ULift.{u} ℤ)) (P202.HurewiczOne.face_path_zero p)))
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let S := {y | f y = f x}
  have all (T : Set X) (e : ∀ y z, f y = f z → (y ∈ T ↔ z ∈ T)) : IsClosed T := by
    apply (CWStructure.weak_topology _).mpr
    intro j i
    have : PathConnectedSpace (Disk j) :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin j)) 1).isPathConnected
        (Metric.nonempty_closedBall.mpr zero_le_one) |> isPathConnected_iff_pathConnectedSpace.mp
    by_cases ht : (characteristic X j i ⁻¹' T).Nonempty
    · obtain ⟨b,hb⟩ := ht
      rw [Set.eq_univ_of_forall (s := characteristic X j i ⁻¹' T) (fun z => (e _ _ (same
        ((PathConnectedSpace.somePath b z).map (characteristic X j i).continuous))).mp hb)]
      exact isClosed_univ
    · rw [Set.not_nonempty_iff_eq_empty.mp ht]; exact isClosed_empty
  have hc : IsClopen S := And.symm ⟨isClosed_compl_iff.mp (all Sᶜ (by
    intro y z e; change (¬f y = f x) ↔ ¬f z = f x; rw [e])),
    all S (by intro y z e; change f y = f x ↔ f z = f x; rw [e])⟩
  refine ⟨(f x).down,funext fun s => ?_⟩
  have he : pointSimplex (point s) = s := by
    apply (simplexEquiv X 0).injective
    rw [P202.HurewiczOne.simplexEquiv_point]
    ext z
    exact congrArg (simplexEquiv X 0 s) (Subsingleton.elim _ z)
  have hx : point s ∈ S := by rw [hc.eq_univ ⟨x,rfl⟩]; trivial
  exact (congrArg (fun s => (a s : ULift.{u} ℤ)) he.symm).trans hx

def enc (X : TopCat.{u}) (n : ℕ) : Chains ℤ X n →ₗ[ℤ] Cn (Z X) n :=
  Finsupp.lsum ℤ fun s =>
    (insertCoeff (Z X) (@point X n) s).comp ULift.moduleEquiv.symm.toLinearMap

def dec (X : TopCat.{u}) (n : ℕ) : Cn (Z X) n →ₗ[ℤ] Chains ℤ X n :=
  DirectSum.toModule ℤ _ _ fun s => (Finsupp.lsingle s).comp ULift.moduleEquiv.toLinearMap

lemma enc_single (s : Simplex X n) (r : ℤ) :
    enc X n (Finsupp.single s r) = insertCoeff (Z X) (@point X n) s (ULift.up r) := by
  rw [enc,Finsupp.lsum_single]; rfl

lemma dec_enc (c : Chains ℤ X n) : dec X n (enc X n c) = c := by
  suffices (dec X n).comp (enc X n) = LinearMap.id from DFunLike.congr_fun this c
  apply Finsupp.lhom_ext
  intro s r
  rw [LinearMap.comp_apply,enc_single,dec,insertCoeff,DirectSum.toModule_lof]
  rfl

lemma enc_dec (c : Cn (Z X) n) : enc X n (dec X n c) = c := by
  suffices (enc X n).comp (dec X n) = LinearMap.id from DFunLike.congr_fun this c
  apply DirectSum.linearMap_ext
  intro s
  apply LinearMap.ext
  intro r
  simp only [LinearMap.comp_apply,dec,DirectSum.toModule_lof,LinearMap.id_apply]
  exact enc_single s r.down

lemma diff_enc (c : Chains ℤ X (n+1)) :
    d (Z X) n (enc X (n+1) c) = enc X n (boundary ℤ ℤ X n c) := by
  suffices (d (Z X) n).comp (enc X (n+1)) = (enc X n).comp (boundary ℤ ℤ X n) from
    DFunLike.congr_fun this c
  apply Finsupp.lhom_ext
  intro s r
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  refine Eq.trans ?_ (congrArg (enc X n) (P202.SingularChains.boundary_single ℤ ℤ X n s r).symm)
  simp only [LinearMap.comp_apply,enc_single,PDSpec.d,insertCoeff,DirectSum.toModule_lof,
    map_sum,map_zsmul,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

lemma cap_zero (c : Chains ℤ X n) (r : ℤ) :
    cap (Z X) (zero_add n) (unitCo X r) c = enc X n (r • c) := by
  suffices cap (Z X) (zero_add n) (unitCo X r) = r • enc X n by
    rw [this,LinearMap.smul_apply,map_zsmul]
  apply Finsupp.lhom_ext
  intro s t
  rw [LinearMap.smul_apply,enc_single,cap,Finsupp.llift_apply,Finsupp.lift_apply,
    Finsupp.sum_single_index (by simp)]
  change t • insertCoeff (Z X) (@point X n)
    (P202Specs.AlexanderWhitney.interval s 0 n (by omega)) (ULift.up r) =
    r • insertCoeff (Z X) (@point X n) s (ULift.up t)
  rw [P202.AlexanderWhitney.interval_self,← map_zsmul,← map_zsmul]
  apply congrArg (insertCoeff (Z X) (@point X n) s)
  exact ULift.ext (mul_comm t r)

lemma emptySupport (c : Cn (Z X) n) : supported (Z X) ∅ c ↔ c = 0 := by
  constructor
  · intro h
    exact DFinsupp.ext (fun s => h s (fun a => a (.single 0)))
  · rintro rfl s _
    rfl

lemma bounds_iff (c : cycles (X := X) ∅ n) :
    PDSpec.bounds (Z X) ∅ (enc X n c.val) ↔ PDSpec.cls c = 0 := by
  rw [null_iff]
  constructor
  · rintro ⟨b,hb⟩
    have e := sub_eq_zero.mp ((emptySupport _).mp hb)
    refine ⟨dec X (n+1) b,?_⟩
    apply Function.LeftInverse.injective (show Function.LeftInverse (dec X n) (enc X n) from dec_enc)
    rw [← diff_enc,enc_dec,e]
  · rintro ⟨b,hb⟩
    exact ⟨enc X (n+1) b,(emptySupport _).mpr (by rw [diff_enc,hb,sub_self])⟩

lemma cycle_enc (c : cycles (X := X) ∅ n) : cycle (Z X) ∅ n (enc X n c.val) := by
  cases n with
  | zero => trivial
  | succ n =>
    have e : boundary ℤ ℤ X n c.val = 0 := injectπ X n (c.property.trans (map_zero _).symm)
    apply (emptySupport _).mpr
    rw [diff_enc,e,map_zero]

lemma unitCocycle (X : TopCat.{u}) (r : ℤ) : cocycle (Z X) ∅ (unitCo X r) := by
  refine ⟨fun s h => (h (.single 0)).elim,funext fun s => ?_⟩
  change (∑ i : Fin 2, (-1 : ℤ)^i.val • (ULift.up r : ULift.{u} ℤ)) = 0
  simp [Fin.sum_univ_two]

theorem fundamental [CWStructure X] [ConnectedSpace X] (z : Absolute X n)
    (h : orientedSpace.{u,u} X n z) : Function.Bijective (fun r : ℤ => r • z) := by
  obtain ⟨c,rfl⟩ := (nullCycles (X := X) ∅ n).mkQ_surjective z
  have D := ((h c rfl (Z X)).1.1 0 n (zero_add n))
  constructor
  · intro r s hrs
    have hz : PDSpec.cls ((r-s) • c) = 0 := by
      unfold PDSpec.cls
      rw [map_zsmul,sub_smul,sub_eq_zero]
      exact hrs
    have hb := (bounds_iff _).mpr hz
    have hc := (D.1 _ (unitCocycle X (r-s))).2.mp (by
      rw [cap_zero]; exact hb)
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact sub_eq_zero.mp (congrArg ULift.down (congrFun
      (show unitCo X (r-s) = 0 from hc) (pointSimplex x)))
  · intro y
    obtain ⟨b,rfl⟩ := (nullCycles (X := X) ∅ n).mkQ_surjective y
    obtain ⟨a,ha,hb⟩ := D.2 _ (cycle_enc b)
    obtain ⟨r,rfl⟩ := constantZero a ha
    rw [cap_zero,← map_sub] at hb
    have hh := (bounds_iff (b - r • c)).mp hb
    unfold PDSpec.cls at hh
    rw [map_sub,map_zsmul,sub_eq_zero] at hh
    exact ⟨r,hh.symm⟩
end Top

theorem frameIso : Preserves.{u} := by
  intro U V f i
  exact ⟨ThomSuspensionGroups.homeoIso f.e f.base i,
    ThomSuspensionGroups.homeoIso f.e.symm (f.e.symm_apply_eq.mpr f.base.symm) i⟩

section IntegralComparison
open PDSpec
abbrev K (X : TopCat.{u}) := complex ℤ ℤ X

lemma memCycle (x : Chains ℤ X n) : x ∈ cycles (X := X) ∅ n ↔
    ∀ j, ((K X).d n j).hom x = 0 := by
  cases n with
  | zero =>
    refine ⟨fun _ j => ?_,fun _ => Submodule.mem_top⟩
    rw [(K X).shape _ _ (by simp)]
    rfl
  | succ n =>
    change LocalSpec.Singular.π X ∅ n (boundary ℤ ℤ X n x) = 0 ↔ _
    constructor
    · intro h j
      by_cases he : n = j
      · subst j; exact injectπ X n (h.trans (map_zero _).symm)
      rw [(K X).shape _ _ (by simp [Ne.symm he])]
      rfl
    · intro h
      exact (congrArg (LocalSpec.Singular.π X ∅ n) (h n)).trans (map_zero _)

def incl (X : TopCat.{u}) (n : ℕ) : ModuleCat.of ℤ (cycles (X := X) ∅ n) ⟶ (K X).X n :=
  ModuleCat.ofHom (cycles (X := X) ∅ n).subtype

def lift (X : TopCat.{u}) (n : ℕ) : ModuleCat.of ℤ (cycles (X := X) ∅ n) ⟶ (K X).cycles n :=
  (K X).liftCycles (incl X n) _ rfl (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (memCycle x.val).mp x.property _)

lemma lift_val (c : cycles (X := X) ∅ n) :
    ((K X).iCycles n).hom ((lift X n).hom c) = c.val :=
  congrArg (fun f => f c) ((K X).liftCycles_i (incl X n) _ rfl _)

lemma lift_surj (X : TopCat.{u}) (n : ℕ) : Function.Surjective (lift X n).hom := by
  intro x
  have h : ((K X).iCycles n).hom x ∈ cycles (X := X) ∅ n :=
    (memCycle _).mpr fun j => congrArg (fun f => f x) ((K X).iCycles_d n j)
  refine ⟨⟨_,h⟩,(ModuleCat.mono_iff_injective ((K X).iCycles n)).mp inferInstance ?_⟩
  exact lift_val _

lemma homologyKernel {ι : Type} {cs : ComplexShape ι}
    (B : HomologicalComplex (ModuleCat.{u} ℤ) cs) (i j : ι) (e : cs.prev j = i)
    (x : B.cycles j) :
    (B.homologyπ j).hom x = 0 ↔ ∃ b, (B.d i j).hom b = (B.iCycles j).hom x := by
  subst i
  exact P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (B.sc j) x

def integral (X : TopCat.{u}) (n : ℕ) : Integral X n := by
  let f : cycles (X := X) ∅ n →ₗ[ℤ] (K X).homology n :=
    ((K X).homologyπ n).hom.comp (lift X n).hom
  have sur : Function.Surjective f :=
    ((ModuleCat.epi_iff_surjective ((K X).homologyπ n)).mp inferInstance).comp (lift_surj X n)
  have ker : nullCycles (X := X) ∅ n = f.ker := by
    ext c
    change c ∈ nullCycles (X := X) ∅ n ↔ ((K X).homologyπ n).hom ((lift X n).hom c) = 0
    rw [homologyKernel (K X) (n+1) n ((ComplexShape.down ℕ).prev_eq' (by simp)),lift_val]
    exact (Submodule.Quotient.mk_eq_zero _).symm.trans (null_iff c)
  have he : (degreeEmbedding 0).f n = (n : ℤ) := by change (0 : ℤ) + n = n; simp
  let g := (Submodule.quotEquivOfEq _ _ ker).trans (f.quotKerEquivOfSurjective sur)
  let h := (K X).extendHomologyIso (degreeEmbedding 0) he
  refine ⟨(g.trans h.symm.toLinearEquiv).toAddEquiv,fun c => ?_⟩
  let b := (lift X n).hom c
  let e := (K X).extendCyclesIso (degreeEmbedding 0) he
  refine ⟨e.inv.hom b,?_,?_⟩
  · have eq := congrArg (fun f => f (e.inv.hom b))
      ((K X).extendCyclesIso_hom_iCycles (degreeEmbedding 0) he)
    exact eq.symm.trans ((congrArg ((K X).iCycles n).hom (e.toLinearEquiv.apply_symm_apply b)).trans
      (lift_val c))
  · exact (congrArg (fun f => f b)
      ((K X).homologyπ_extendHomologyIso_inv (degreeEmbedding 0) he)).symm
end IntegralComparison

section Sphere
open CategoryTheory.Limits
open P202Specs.RelativeSingularChains P202Specs.HurewiczOne
abbrev pair0 : Pair.{u} := ⟨zeroSphere.space,{zeroSphere.point}⟩

lemma simplexConstant (s : Simplex pair0.{u}.space n) (x y) :
    simplexEquiv _ n s x = simplexEquiv _ n s y := by
  have : DiscreteTopology pair0.{u}.space :=
    inferInstanceAs (DiscreteTopology ((PUnit : Type u) ⊕ (PUnit : Type u)))
  exact PreconnectedSpace.constant inferInstance (simplexEquiv _ n s).continuous

lemma noBoundary : (ordinary ℤ ℤ pair0.{u}).d 1 0 = 0 := by
  have a : (complex ℤ ℤ pair0.{u}.space).d 1 0 = 0 := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro s r
    have h : face 0 s = face 1 s := by
      apply (simplexEquiv _ 0).injective
      rw [P202.SingularChains.simplexEquiv_face,P202.SingularChains.simplexEquiv_face]
      ext x
      exact simplexConstant s _ _
    refine (P202.SingularChains.boundary_single ℤ ℤ _ 0 s r).trans ?_
    rw [Fin.sum_univ_two]
    change (1 : ℤ) • Finsupp.single (face 0 s) r + (-1 : ℤ) • Finsupp.single (face 1 s) r = 0
    rw [h,one_smul,neg_smul,one_smul,add_neg_cancel]
  have b : (nonnegative ℤ ℤ pair0.{u}).d 1 0 = 0 := by
    let f := projection (chainFunctor ℤ ℤ) pair0.{u}
    have hf : Epi (f.f 1) := by unfold f P202Specs.RelativeSingularChains.projection; infer_instance
    apply (cancel_epi (f.f 1)).mp
    exact (f.comm 1 0).trans (by rw [a,zero_comp,comp_zero])
  apply (cancel_epi (ordinaryDegreeIso ℤ ℤ pair0.{u} 1).inv).mp
  apply (cancel_mono (ordinaryDegreeIso ℤ ℤ pair0.{u} 0).hom).mp
  rw [Category.assoc,comp_zero,zero_comp]
  exact (P202.RelativeSingularChains.ordinary_boundary ℤ ℤ pair0 0).trans b

theorem sphereGen : ∃ g : R zeroSphere.{u} 0, Function.Bijective (fun r : ℤ => r • g) := by
  let B := ordinary ℤ ℤ pair0.{u}
  have a : B.d 0 (-1) = 0 :=
    (P202.RelativeSingularChains.ordinary_negative ℤ ℤ pair0.{u} (-1) (by decide)).1.eq_of_tgt _ _
  let e := (B.isoHomologyπ 1 0 ((ComplexShape.down ℤ).prev_eq' (by simp)) noBoundary).symm ≪≫
    B.iCyclesIso 0 (-1) ((ComplexShape.down ℤ).next_eq' (by simp)) a ≪≫
    ordinaryDegreeIso ℤ ℤ pair0.{u} 0
  obtain ⟨f,_⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ pair0.{u} 0
  let x : pair0.{u}.space := Sum.inl .unit
  let s : Outside pair0.{u} 0 := ⟨pointSimplex x,by
    intro h
    have hh := h (.single 0)
    rw [P202.HurewiczOne.simplexEquiv_point] at hh
    change (Sum.inl PUnit.unit : (PUnit : Type u) ⊕ (PUnit : Type u)) = Sum.inr PUnit.unit at hh
    cases hh⟩
  have hs (y : Outside pair0.{u} 0) : y = s := by
    apply Subtype.ext
    apply (simplexEquiv _ 0).injective
    change simplexEquiv _ 0 y.val = simplexEquiv _ 0 (pointSimplex x)
    rw [P202.HurewiczOne.simplexEquiv_point]
    ext z
    change simplexEquiv _ 0 y.val z = x
    rcases h : (simplexEquiv _ 0 y.val z : (PUnit : Type u) ⊕ (PUnit : Type u)) with b|b
    · rfl
    · exact (y.property (fun w => (simplexConstant y.val w z).trans h)).elim
  let j : ℤ ≃ₗ[ℤ] (Outside pair0.{u} 0 →₀ ℤ) :=
    { Finsupp.lsingle s with
      invFun := fun c => c s
      left_inv := fun r => Finsupp.single_eq_same
      right_inv := fun c => by ext y; rw [hs y]; exact Finsupp.single_eq_same }
  let g := (j.trans f.symm).trans e.symm.toLinearEquiv
  refine ⟨g 1,?_⟩
  have he : (fun r : ℤ => r • g 1) = g := by ext r; rw [← map_zsmul]; simp
  rw [he]
  exact g.bijective
end Sphere

section Build
open ThomSuspensionGroups FibreEvaluation.ReductionMaps
variable {U V : BasedSpace.{u}} {D : Sectioned pt.{u}}

def goodIter (c : Good U) : ∀ j, Good (iter U j)
  | 0 => c
  | j+1 => suspGood (goodIter c j)

def steps (c : Good U) : Steps U where
  δ j i := desuspend (goodIter c j) i
  cone j i := by
    let f := BasedMap.id (iter U j)
    let q := quotientIso (goodIter c j) (i+1)
    refine ⟨TOP05.Cofiber.boundary f,Ordinary.coneProjection f,exactSeq _,
      Ordinary.coneBoundary f,Ordinary.coneProjection_eq f,q.isIso_hom,?_⟩
    exact q.hom_inv_id_assoc _

def models (m : PointModel U D) : ∀ j, PointModel (iter U j) (stage D j)
  | 0 => m
  | j+1 => suspendModel (models m j)

def tower (c : Good U) (m : PointModel U D) : Tower U D where
  step := steps c
  frame j := ⟨(models m j).e,(models m j).based⟩
  lat _ _ _ := rfl

def goodZero : Good zeroSphere.{u} where
  d := indicator pt
  flow := ⟨Prod.snd,continuous_snd⟩
  zero := by
    rintro (x|x)
    · change (1 : Set.Icc (0 : ℝ) 1) = 0 ↔ Sum.inl x = Sum.inr PUnit.unit
      simp
    · exact iff_of_true rfl rfl
  start _ := rfl
  fix _ _ h := h
  dec _ _ := le_rfl
  hit := by
    rintro (x|x) h
    · change (1 : ℝ) < 1/4 at h
      norm_num at h
    · rfl

def source (g : R zeroSphere.{u} 0) (h : Function.Bijective (fun r : ℤ => r • g)) :
    Source.{u} where
  gen := g
  generates := h
  tower := tower goodZero ⟨Homeomorph.refl _,rfl⟩
  start _ := rfl
  stable d := tower (goodIter goodZero d)
    (models (D := atPt zeroSphere) (U := zeroSphere) ⟨Homeomorph.refl _,rfl⟩ d)
  agree _ _ := rfl

open ThomFamilies.FibreModel
def coneFrame (p : C(A,X)) : ∀ j, Frame (iter (space p) j) (family p j).reduced
  | 0 => ⟨(coneEquiv p).symm,(coneEquiv p).symm_apply_eq.mpr rfl⟩
  | j+1 =>
    let r := coneFrame p j
    let s := suspEquiv (family p j)
    ⟨(suspendHomeo r.e r.base).trans s.symm,
      (congrArg s.symm (suspMap r.map).point_eq).trans (s.symm_apply_eq.mpr rfl)⟩

def target (p : C(A,X)) : Target p where
  step := steps (coneGood p)
  e := coneFrame p
  center _ := (coneEquiv p).symm_apply_eq.mpr rfl
  radial _ _ := (coneEquiv p).symm_apply_eq.mpr rfl
  lat j t z := by
    let r := coneFrame p j
    let s := suspEquiv (family p j)
    change s.symm (suspMk _ t (r.e (r.e.symm ((family p j).collapse z)))) = _
    apply s.symm_apply_eq.mpr
    exact congrArg (suspMk _ t) (r.e.apply_symm_apply _)
  stable l := tower (goodIter (coneGood p) l) ⟨(coneFrame p l).e,(coneFrame p l).base⟩
  agree _ _ := rfl

variable {E : Sectioned pt.{u}}

def coord (S : Tower U D) (T : Tower V E) (j : ℕ)
    (v : Maps (stage D j) (stage E j)) :=
  ((T.frame j).back.comp (underlying v)).comp (S.frame j).map

lemma coordRaise (S : Tower U D) (T : Tower V E) {j : ℕ}
    {v : Maps (stage D j) (stage E j)} {w : Maps (stage D (j+1)) (stage E (j+1))}
    (h : Raises v w) : coord S T (j+1) w = suspMap (coord S T j v) := by
  apply BasedMap.ext
  apply TOP05.Cofiber.susInd
  intro t z
  change (T.frame (j+1)).e.symm (w.map ((S.frame (j+1)).e (suspMk _ t z))) =
    suspMk _ t ((T.frame j).e.symm (v.map ((S.frame j).e z)))
  rw [S.lat,(T.frame (j+1)).e.symm_apply_eq,T.lat,Homeomorph.apply_symm_apply]
  exact h t _

lemma trackPush {v w : Maps D E} (h : Track v w) (i : ℤ) :
    push (underlying v) i = push (underlying w) i := by
  obtain ⟨H,h₀,h₁,_,hs,_⟩ := h
  apply ThomLocalComparison.pushHomotopic
  refine ⟨⟨⟨H,h₀,h₁⟩,?_⟩⟩
  rintro t x (rfl : x = (pointed D).point)
  exact (hs t .unit).trans (v.based .unit).symm

lemma compPush {W : BasedSpace.{u}} (g : BasedMap V W) (f : BasedMap U V) (i : ℤ) :
    push (g.comp f) i = push f i ≫ push g i := by
  unfold push
  rw [← Ordinary.push_comp,homologyMap_comp]

def calcMap (S : Tower U D) (T : Tower V E) (i : ℤ) (j : ℕ)
    (v : Maps (stage D j) (stage E j)) : R U i ⟶ R V i :=
  (shift S.step i j).inv ≫ push (coord S T j v) (i+j) ≫ (shift T.step i j).hom

lemma calcRaise (c : Good U) (d : Good V) (m : PointModel U D) (r : PointModel V E)
    (i : ℤ) {j : ℕ} {v : Maps (stage D j) (stage E j)}
    {w : Maps (stage D (j+1)) (stage E (j+1))} (h : Raises v w) :
    calcMap (tower c m) (tower d r) i j v =
    calcMap (tower c m) (tower d r) i (j+1) w := by
  unfold calcMap
  rw [coordRaise _ _ h]
  simp only [CollapseOrientationSpec.shift,CollapseOrientationSpec.iter]
  simp only [Iso.trans_hom,Iso.trans_inv,eqToIso.hom,eqToIso.inv,Category.assoc]
  rw [← Category.assoc (push _ _),castPush,Category.assoc (eqToHom _),eqToHom_trans_assoc]
  simp only [eqToHom_refl,Category.id_comp]
  let f := coord (tower c m) (tower d r) j v
  have e : push (suspMap f) (i+j+1) ≫ ((tower d r).step.δ j (i+j)).hom =
      ((tower c m).step.δ j (i+j)).hom ≫ push f (i+j) :=
    desuspend_natural (goodIter c j) (goodIter d j) f (i+j)
  rw [← Category.assoc (push (suspMap f) _),e,Category.assoc,Iso.inv_hom_id_assoc]
  omega

def stableMap (c : Good U) (d : Good V) (m : PointModel U D) (r : PointModel V E)
    (i : ℤ) : Stable D E ∅ → (R U i ⟶ R V i) := by
  refine Quot.lift (fun v => calcMap (tower c m) (tower d r) i v.1 v.2) ?_
  intro v w h
  cases h with
  | raise h => exact calcRaise c d m r i h
  | track h =>
    dsimp only [calcMap,coord]
    rw [compPush,compPush,trackPush h,compPush,compPush]

def data (P : Oriented.{u} k) (n : ℕ) (T : CollapseOrientationSpec.Thom.{u} k)
    (g : R zeroSphere.{u} 0) (hg : Function.Bijective (fun r : ℤ => r • g)) : Data P n :=
  ⟨integral P.base n,T,source g hg,target P.proj⟩

def initial (S : Source.{u}) (d : ℕ) : R (iter zeroSphere d) d :=
  (eqToIso (congrArg (R (iter zeroSphere d)) (zero_add (d : ℤ)))).hom.hom
    ((shift S.tower.step 0 d).inv.hom S.gen)

def finish (C : Data P n) (l : ℕ) (x : R (iter (space P.proj) l) ((n+k+l : ℕ) : ℤ)) :=
  let h : ((n+k+l : ℕ) : ℤ) = (n : ℤ)+k+l := by simp
  let w := (eqToIso (congrArg (R (iter (space P.proj) l)) h)).hom.hom x
  C.integral.e.symm ((C.thom.T P n).hom.hom ((shift C.tgt.step (n+k : ℤ) l).hom.hom w))

lemma imageCalc (C : Data P n) (l j : ℕ) (v : RepMap P n l j) :
    CollapseOrientationSpec.image C l j v =
      finish C l ((calcMap (C.src.stable (n+k+l)) (C.tgt.stable l) (n+k+l : ℕ) j v).hom
        (initial C.src (n+k+l))) := by
  unfold calcMap coord
  rw [compPush,compPush]
  rfl

lemma calc_congr (c : Good U) (d : Good V) (m : PointModel U D) (r : PointModel V E)
    (i : ℤ) {j a : ℕ} (v : Maps (stage D j) (stage E j)) (w : Maps (stage D a) (stage E a))
    (h : cls (D := D) (E := E) j v = cls (D := D) (E := E) a w) :
    calcMap (tower c m) (tower d r) i j v = calcMap (tower c m) (tower d r) i a w :=
  congrArg (stableMap c d m r i) h

theorem wellDefined (P : Oriented.{u} k) (n : ℕ) (T : CollapseOrientationSpec.Thom.{u} k)
    (g : R zeroSphere.{u} 0) (hg : Function.Bijective (fun r : ℤ => r • g)) :
    compatible (data P n T g hg) := by
  intro l j a v w h
  let d := n+k+l
  let m : PointModel (iter zeroSphere d) (sphere d) :=
    models (D := atPt zeroSphere) (U := zeroSphere) ⟨Homeomorph.refl _,rfl⟩ d
  let r : PointModel (iter (space P.proj) l) (FilteredPairing.R (family P.proj l)) :=
    ⟨(coneFrame P.proj l).e,(coneFrame P.proj l).base⟩
  let C := data P n T g hg
  rw [imageCalc,imageCalc]
  have e : calcMap (C.src.stable d) (C.tgt.stable l) d j v =
      calcMap (C.src.stable d) (C.tgt.stable l) d a w :=
    calc_congr (goodIter goodZero d) (goodIter (coneGood P.proj) l) m r d v w h
  rw [e]
end Build

theorem normalization : CollapseOrientationSpec.normalization.{u} := by
  intro X A _ _ n z h p k s o P
  constructor
  · obtain ⟨T,hf,hn⟩ := ThomFamilies.thom.{u} k
    obtain ⟨g,hg⟩ := sphereGen.{u}
    exact ⟨_,wellDefined P n ⟨T,hf,hn⟩ g hg⟩
  · intro C l a
    exact signComparison frameIso C z h.2 (fundamental z h.2) l a

end IndexGeometry.TOP08.CollapseOrientation
