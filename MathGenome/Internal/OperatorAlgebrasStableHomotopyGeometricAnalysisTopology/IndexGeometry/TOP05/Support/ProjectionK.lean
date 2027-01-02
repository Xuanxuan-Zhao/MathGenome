import Mathlib.LinearAlgebra.TensorProduct.Pi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProjectionK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result5_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Basics

noncomputable section
namespace IndexGeometry.TOP05.ProjectionK
open AN10 AN10.StableData.Spec AN10.Star.Spec AN10.StableOperations
open AN10.D01.Groups AN10.ProjectionNormal Swan BundleKSpec Algebra Projectives BundleGroup
open scoped Ring
universe u v
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

section
attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing
variable {A : Type*} [CStarAlgebra A]

lemma orthogonalize {e : A} (he : e * e = e) :
    ∃ p : A, star p = p ∧ p*p = p ∧ p*e = e ∧ e*p = p := by
  let t := e + star e - 1
  have hs : star e * star e = star e := by rw [← star_mul,he]
  have ht : star t = t := by simp [t,add_comm]
  have hu : IsUnit t := by
    apply isUnit_mul_self_iff.mp
    have eq : t*t = 1 + star (e-star e)*(e-star e) := by
      simp only [t,star_sub,star_star,sub_mul,mul_sub,add_mul,mul_add,he,hs]
      noncomm_ring
    rw [eq]
    exact CStarAlgebra.isUnit_of_le 1 (le_add_of_nonneg_right (star_mul_self_nonneg _))
  let p := e * t⁻¹ʳ
  have a : p*t = e := Ring.inverse_mul_cancel_right _ _ hu
  have b : t*p = star e := by
    apply hu.mul_right_cancel
    rw [mul_assoc,a]
    simp [t,sub_mul,add_mul,mul_sub,mul_add,hs,he]
  have c : star p = p := by
    apply hu.mul_left_cancel
    rw [b,← a,star_mul p t,ht]
  have d : e*p = p := by unfold p; rw [← mul_assoc,he]
  have f : p*e = e := by
    apply hu.mul_left_cancel
    rw [← mul_assoc,b]
    simp [t,sub_mul,add_mul,he]
  exact ⟨p,c,by calc p*p = p*(e*p) := by rw [d]
                   _ = p := by rw [← mul_assoc,f,d],f,d⟩

lemma polarCorners {a b p q : A} (hp : star p = p) (hq : star q = q)
    (ba : b*a = p) (ab : a*b = q) (ap : a*p = a) :
    ∃ w : A, star w * w = p ∧ w * star w = q := by
  let s := CFC.sqrt (b * star b)
  have ss : s*s = b * star b := CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg _)
  have sa : star s = s := (CFC.sqrt_nonneg _).isSelfAdjoint
  have qa : q*a = a := by rw [← ab,mul_assoc,ba,ap]
  have eq : b * star b * (star a * a) = p := by
    rw [mul_assoc,← mul_assoc (star b),← star_mul,ab,hq,qa,ba]
  have co : Commute (b*star b) (star a*a) := by
    show _ * _ = _ * _
    rw [eq,← hp,← eq]
    simp
  have cs : Commute s (star a*a) := by
    unfold s
    rw [CFC.sqrt_eq_real_sqrt _ (mul_star_self_nonneg b)]
    exact co.cfcₙ (by simpa using co) _
  refine ⟨a*s,?_,?_⟩
  · rw [star_mul,sa,mul_assoc,← mul_assoc (star a),← cs.eq,← mul_assoc,ss,eq]
  · rw [star_mul,sa,← mul_assoc,mul_assoc a s,ss,← mul_assoc,ab,
        mul_assoc,← star_mul,ab,hq,← ab,← mul_assoc, mul_assoc a b a,ba,ap]
end

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {m n : ℕ}

abbrev action (a : Mat C(X,ℂ) n) := (CStarMatrix.ofMatrix.symm a).mulVecLin
lemma actMul (a b : Mat C(X,ℂ) n) : action (a*b) = (action a).comp (action b) :=
  Matrix.mulVecLin_mul (CStarMatrix.ofMatrix.symm a) (CStarMatrix.ofMatrix.symm b)

lemma actInj : Function.Injective (action (X:=X) (n:=n)) := by
  intro a b h
  apply CStarMatrix.ofMatrix.symm.injective
  apply Matrix.toLin'.injective
  exact h

lemma actSurj (l : Columns X n →ₗ[C(X,ℂ)] Columns X n) :
    ∃ a : Mat C(X,ℂ) n, action a = l :=
  ⟨CStarMatrix.ofMatrix (LinearMap.toMatrix' l), Matrix.toLin'_toMatrix' l⟩

abbrev inc (p : Rep X) := (LinearMap.range (action p.2.val)).subtype
abbrev ret (p : Rep X) := (action p.2.val).rangeRestrict

lemma left (p : Rep X) (x : Image p) : ret p (inc p x) = x := by
  obtain ⟨_,y,rfl⟩ := x
  exact Subtype.ext (DFunLike.congr_fun ((actMul _ _).symm.trans
    (congrArg action p.2.property.2)) y)

lemma fp (p : Rep X) : Module.Finite C(X,ℂ) (Image p) ∧ Module.Projective C(X,ℂ) (Image p) :=
  ⟨Module.Finite.of_surjective (ret p) (fun x => ⟨_,left p x⟩),
    Module.Projective.of_split (inc p) (ret p) (LinearMap.ext (left p))⟩

lemma splitImage {D : Type*} [AddCommGroup D] [Module C(X,ℂ) D]
    (p : Rep X) (i : D →ₗ[C(X,ℂ)] Columns X p.1) (r : Columns X p.1 →ₗ[C(X,ℂ)] D)
    (hi : ∀ x, r (i x) = x) (h : LinearMap.range (action p.2.val) = LinearMap.range i) :
    Nonempty (D ≃ₗ[C(X,ℂ)] Image p) := by
  exact ⟨(LinearEquiv.ofInjective i (Function.LeftInverse.injective hi)).trans
    (LinearEquiv.ofEq _ _ h.symm)⟩

lemma sameRange {e p : Mat C(X,ℂ) n} (a : p*e = e) (b : e*p = p) :
    LinearMap.range (action p) = LinearMap.range (action e) := by
  have sub {x y : Mat C(X,ℂ) n} (h : x*y = y) :
      LinearMap.range (action y) ≤ LinearMap.range (action x) := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,DFunLike.congr_fun ((actMul x y).symm.trans (congrArg action h)) v⟩
  exact le_antisymm (sub b) (sub a)

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing
lemma orthoMat {D : Type*} [CStarAlgebra D] {e : Mat D n} (h : e*e=e) :
    ∃ p : Mat D n, star p = p ∧ p*p = p ∧ p*e = e ∧ e*p = p :=
  orthogonalize (A:=Mat D n) (e:=e) h

lemma polarMat {D : Type*} [CStarAlgebra D] {a b p q : Mat D n}
    (hp : star p = p) (hq : star q = q) (ba : b*a = p) (ab : a*b = q) (ap : a*p = a) :
    ∃ w : Mat D n, star w * w = p ∧ w * star w = q :=
  polarCorners (A:=Mat D n) (a:=a) (b:=b) (p:=p) (q:=q) hp hq ba ab ap
lemma present (D : Type v) [AddCommGroup D] [Module C(X,ℂ) D] :
    Module.Finite C(X,ℂ) D ∧ Module.Projective C(X,ℂ) D ↔
    ∃ p : Rep X, Nonempty (D ≃ₗ[C(X,ℂ)] Image p) := by
  constructor
  · intro h
    obtain ⟨n,A,i,r,_,hr,eq,ran⟩ := (presentation D).mp h
    let e := CStarMatrix.ofMatrix (entries A)
    have he : e*e = e := by
      apply actInj
      rw [actMul,show action e = i.comp r from eq.symm, LinearMap.comp_assoc,
        ← LinearMap.comp_assoc r,hr,LinearMap.id_comp]
    obtain ⟨p,s,t,a,b⟩ := orthoMat (e:=e) he
    exact ⟨⟨n,p,s,t⟩,splitImage ⟨n,p,s,t⟩ i r (fun x => DFunLike.congr_fun hr x)
      ((sameRange a b).trans ran.symm)⟩
  · rintro ⟨p,⟨e⟩⟩
    exact ⟨Module.Finite.of_surjective ((e.symm.toLinearMap).comp (ret p))
      (fun x => ⟨inc p (e x),by simp only [LinearMap.comp_apply,left,LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]⟩),
      Module.Projective.of_split ((inc p).comp e.toLinearMap)
        (e.symm.toLinearMap.comp (ret p)) (LinearMap.ext fun x => by
          simp only [LinearMap.comp_apply,left,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
            LinearMap.id_apply])⟩

abbrev plus (p q : Rep X) : Rep X := ⟨_,_,projB p.2.property q.2.property⟩
lemma plusImage (p q : Rep X) :
    Nonempty ((Image p × Image q) ≃ₗ[C(X,ℂ)] Image (plus p q)) := by
  let R := C(X,ℂ)
  let e : Columns X (p.1+q.1) ≃ₗ[R] Columns X p.1 × Columns X q.1 :=
    (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ R R)
  let i := e.symm.toLinearMap.comp ((inc p).prodMap (inc q))
  let r := ((ret p).prodMap (ret q)).comp e.toLinearMap
  have hi (x : Image p × Image q) : r (i x) = x := by
    simp only [r,i,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
      LinearMap.prodMap_apply,left]
  apply splitImage (plus p q) i r hi
  have eq : action (plus p q).2.val = i.comp r := by
    apply LinearMap.ext
    intro x
    let f := (finSumFinEquiv (m:=p.1) (n:=q.1)).symm
    change ((Matrix.fromBlocks (CStarMatrix.ofMatrix.symm p.2.val) 0 0
      (CStarMatrix.ofMatrix.symm q.2.val)).submatrix f f).mulVec x = _
    rw [Matrix.submatrix_mulVec_equiv,Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec,Matrix.zero_mulVec,add_zero,zero_add]
    rfl
  rw [eq,LinearMap.range_comp_of_range_eq_top i
    (LinearMap.range_eq_top.mpr (fun x => ⟨_,hi x⟩))]

lemma padded (p : Rep X) (h : p.1 ≤ n) :
    ∃ a : Projection C(X,ℂ) (zeroPad _ h p.2.val),
      Nonempty (Image p ≃ₗ[C(X,ℂ)] Image (X:=X) ⟨n,_,a⟩) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have eq : zeroPad _ h p.2.val = B p.2.val (0 : M C(X,ℂ) k) :=
    (projTheory C(X,ℂ)).pad_add p.2.val k
  rw [eq]
  let z : Rep X := ⟨k,0,pz⟩
  have hz (x : Image z) : x = 0 := by
    obtain ⟨_,a,rfl⟩ := x
    apply Subtype.ext
    change (0 : Matrix (Fin k) (Fin k) C(X,ℂ)).mulVec a = 0
    rw [Matrix.zero_mulVec]
  let : Unique (Image z) := ⟨⟨0⟩,hz⟩
  obtain ⟨e⟩ := plusImage p z
  exact ⟨projB p.2.property z.2.property,⟨LinearEquiv.prodUnique.symm.trans e⟩⟩

abbrev repOf {p : Mat C(X,ℂ) n} (h : Projection C(X,ℂ) p) : Rep X := ⟨n,p,h⟩
lemma corners {p q : Mat C(X,ℂ) n} (hp : Projection C(X,ℂ) p) (hq : Projection C(X,ℂ) q)
    (e : Image (repOf hp) ≃ₗ[C(X,ℂ)] Image (repOf hq)) :
    ∃ a b : Mat C(X,ℂ) n, b*a = p ∧ a*b = q ∧ a*p = a := by
  let P := repOf hp
  let Q := repOf hq
  obtain ⟨a,ha⟩ := actSurj ((inc Q).comp (e.toLinearMap.comp (ret P)))
  obtain ⟨b,hb⟩ := actSurj ((inc P).comp (e.symm.toLinearMap.comp (ret Q)))
  refine ⟨a,b,?_ ,?_,?_⟩
  · apply actInj
    rw [actMul,ha,hb]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [left Q,LinearEquiv.symm_apply_apply]
    rfl
  · apply actInj
    rw [actMul,ha,hb]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
    rw [left P,LinearEquiv.apply_symm_apply]
    rfl
  · apply actInj
    rw [actMul,ha]
    apply LinearMap.ext
    intro x
    change inc Q (e (ret P (inc P (ret P x)))) = inc Q (e (ret P x))
    rw [left]

lemma multAct (a b : Mat C(X,ℂ) n) (x : Columns X n) :
    action a (action b x) = action (a*b) x := DFunLike.congr_fun (actMul a b).symm x

lemma cornerLeft {p q a b : Mat C(X,ℂ) n} (hp : Projection C(X,ℂ) p)
    (hq : Projection C(X,ℂ) q) (ba : b*a = p) (ab : a*b = q) (x : Image (repOf hp)) :
    ret (repOf hp) (action b (inc (repOf hq) (ret (repOf hq)
      (action a (inc (repOf hp) x))))) = x := by
  have eq : b*q*a = p := by rw [← ab,← mul_assoc,mul_assoc (b*a),ba,hp.2]
  change ret (repOf hp) (action b (action q (action a (inc (repOf hp) x)))) = x
  rw [multAct,multAct,eq]
  exact (congrArg (ret (repOf hp) ∘ inc (repOf hp)) (left (repOf hp) x)).trans (left _ x)

lemma fixedSize {p q : Mat C(X,ℂ) n} (hp : Projection C(X,ℂ) p) (hq : Projection C(X,ℂ) q) :
    Nonempty (Image (repOf hp) ≃ₗ[C(X,ℂ)] Image (repOf hq)) ↔ Equivalent _ p q := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨a,b,ba,ab,ap⟩ := corners hp hq e
    obtain ⟨w,u,v⟩ := polarMat (a:=a) (b:=b) (p:=p) (q:=q) hp.1 hq.1 ba ab ap
    exact eqOf hp hq u v
  · rintro ⟨w,_,u,v⟩
    exact ⟨{ (ret (repOf hq)).comp ((action w).comp (inc (repOf hp))) with
      invFun := fun y => ret (repOf hp) (action (star w) (inc (repOf hq) y))
      left_inv := cornerLeft hp hq u v
      right_inv := cornerLeft hq hp v u }⟩

lemma classify (p q : Rep X) :
    Nonempty (Image p ≃ₗ[C(X,ℂ)] Image q) ↔ StableEquivalent _ p q := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨a,⟨i⟩⟩ := padded p (le_max_left _ q.1)
    obtain ⟨b,⟨j⟩⟩ := padded q (le_max_right p.1 _)
    exact ⟨_,_,_,(fixedSize a b).mp ⟨i.symm.trans (e.trans j)⟩⟩
  · rintro ⟨N,h,k,r⟩
    obtain ⟨a,⟨i⟩⟩ := padded p h
    obtain ⟨b,⟨j⟩⟩ := padded q k
    obtain ⟨e⟩ := (fixedSize a b).mpr r
    exact ⟨i.trans (e.trans j.symm)⟩

theorem modules : modulesType.{u,v} := by
  intro X _ _ _
  exact ⟨present,classify,fun p q => ⟨_,plusImage p q⟩⟩

variable {E F : PlaneBundle ℂ X} {p q : Rep X}

lemma sectionsIso (S : Sections E) (T : Sections F) :
    Nonempty (E.Iso F) ↔ Nonempty (Γ S ≃ₗ[C(X,ℂ)] Γ T) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨{ act S T e.hom with
      invFun := act T S e.inv
      left_inv := fun s => extS S fun x => e.left x _
      right_inv := fun t => extS T fun x => e.right x _ }⟩
  · rintro ⟨e⟩
    obtain ⟨a,ha⟩ := Swan.full S T
    obtain ⟨b,hb⟩ := Swan.full T S
    obtain ⟨f,hf⟩ := a.surjective e.toLinearMap
    obtain ⟨g,hg⟩ := b.surjective e.symm.toLinearMap
    obtain ⟨_,⟨r⟩⟩ := realization E
    obtain ⟨_,⟨s⟩⟩ := realization F
    refine ⟨⟨f,g,?_,?_⟩⟩
    · intro x v
      obtain ⟨u,hu⟩ := evalSurj S r x v
      change u.val x = v at hu
      rw [← hu,← ha,hf,← hb,hg,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
    · intro x v
      obtain ⟨u,hu⟩ := evalSurj T s x v
      change u.val x = v at hu
      rw [← hu,← hb,hg,← ha,hf,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]

lemma hasRep (E : PlaneBundle ℂ X) : ∃ p, Represents E p := by
  obtain ⟨⟨S⟩,hs⟩ := Swan.finite E
  obtain ⟨p,h⟩ := (present (Γ S)).mp (hs S)
  exact ⟨p,S,h⟩

lemma hasBundle (p : Rep X) : ∃ E, Represents E p := by
  obtain ⟨E,S,⟨e⟩⟩ := Swan.essential (Image p) (fp p).1 (fp p).2
  exact ⟨E,S,⟨e.symm⟩⟩

lemma isoIff (h : Represents E p) (k : Represents F q) :
    Nonempty (E.Iso F) ↔ StableEquivalent _ p q := by
  obtain ⟨S,⟨a⟩⟩ := h
  obtain ⟨T,⟨b⟩⟩ := k
  rw [sectionsIso S T,← classify]
  exact ⟨fun ⟨e⟩ => ⟨a.symm.trans (e.trans b)⟩,fun ⟨e⟩ => ⟨a.trans (e.trans b.symm)⟩⟩

lemma sumRep (h : Represents E p) (k : Represents F q) : Represents (E.sum F) (plus p q) := by
  obtain ⟨S,⟨a⟩⟩ := h
  obtain ⟨T,⟨b⟩⟩ := k
  obtain ⟨U⟩ := (Swan.finite (E.sum F)).1
  obtain ⟨e,_⟩ := Swan.sum S T U
  obtain ⟨d⟩ := plusImage p q
  exact ⟨U,⟨e.symm.trans ((a.prodCongr b).trans d)⟩⟩

theorem bundles : bundlesType.{u} := by
  intro X _ _ _
  exact ⟨hasRep,hasBundle,fun h k => ⟨isoIff h k,(isoIff h k).trans (D01.Frame.stableIff _ _),
    _,sumRep h k⟩⟩

open GrothendieckAddGroup
abbrev cls (p : Rep X) : V C(X,ℂ) := Quot.mk (StableEquivalent _) p
def bundleClass (E : PlaneBundle ℂ X) := cls (hasRep E).choose

lemma classOf (h : Represents E p) : bundleClass E = cls p :=
  Quot.sound ((isoIff (hasRep E).choose_spec h).mp ⟨isoRefl E⟩)

lemma classAdd (E F : PlaneBundle ℂ X) :
    bundleClass (E.sum F) = bundleClass E + bundleClass F := by
  obtain ⟨p,h⟩ := hasRep E
  obtain ⟨q,k⟩ := hasRep F
  rw [classOf (sumRep h k),classOf h,classOf k]
  exact vadd p.2.property q.2.property

lemma classIso (e : E.Iso F) : bundleClass E = bundleClass F :=
  Quot.sound ((isoIff (hasRep E).choose_spec (hasRep F).choose_spec).mp ⟨e⟩)

lemma classReflect (h : bundleClass E = bundleClass F) : Nonempty (E.Iso F) := by
  apply (isoIff (hasRep E).choose_spec (hasRep F).choose_spec).mpr
  exact Quotient.exact (s:=⟨StableEquivalent C(X,ℂ),(projTheory C(X,ℂ)).equiv⟩) h

lemma ontoClass (z : V C(X,ℂ)) : ∃ E : PlaneBundle ℂ X, bundleClass E = z := by
  obtain ⟨p,rfl⟩ := Quot.exists_rep z
  obtain ⟨E,h⟩ := hasBundle p
  exact ⟨E,classOf h⟩

lemma compare (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    ∃ e : BundleKSpec.K0 X ≃+ GV C(X,ℂ), ∀ E, e (ofBundle E) = of (bundleClass E) := by
  obtain ⟨e,he,_⟩ := (completion (X:=X)).2.2.2 (fun E => of (bundleClass E))
    (fun i => congrArg of (classIso i)) (fun E F => by rw [classAdd,map_add])
  have inj : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    intro x h
    obtain ⟨E,F,rfl⟩ := BundleK.exists_difference x
    rw [map_sub,he,he,sub_eq_zero] at h
    obtain ⟨z,hz⟩ := correct h
    obtain ⟨D,rfl⟩ := ontoClass z
    rw [← classAdd,← classAdd] at hz
    obtain ⟨i⟩ := classReflect hz
    have eq := BundleK.ofBundle_iso i
    rw [BundleK.ofBundle_sum,BundleK.ofBundle_sum] at eq
    exact sub_eq_zero.mpr (add_right_cancel eq)
  have surj : Function.Surjective e := by
    intro z
    obtain ⟨a,b,rfl⟩ := diffOf (D:=V C(X,ℂ)) z
    obtain ⟨E,rfl⟩ := ontoClass a
    obtain ⟨F,rfl⟩ := ontoClass b
    exact ⟨ofBundle E - ofBundle F,by rw [map_sub,he,he]⟩
  exact ⟨AddEquiv.ofBijective e ⟨inj,surj⟩,he⟩

theorem groups : groupsType.{u} := by
  refine ⟨projectionMonoid,scalarRank,?_⟩
  intro X _ _ _
  obtain ⟨e,he⟩ := compare X
  refine ⟨e,(D01.Basics.kernelEquiv C(X,ℂ)).symm,?_⟩
  intro E p h
  rw [he,classOf h]
  exact ⟨rfl,D01.Basics.ampP (inclusion C(X,ℂ)) p.2.property,
    D01.Basics.gv_of (inclusion C(X,ℂ)) p.2.property⟩

open TensorProduct

lemma scalarMatrix {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : Matrix (Fin n) (Fin n) R) :
    let e := piScalarRight R S S (Fin n)
    (A.map (algebraMap R S)).mulVecLin.comp e.toLinearMap =
      e.toLinearMap.comp (A.mulVecLin.baseChange S) := by
  intro e
  apply AlgebraTensorModule.ext
  intro a x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.baseChange_tmul,e,
    piScalarRight_apply,piScalarRightHom_tmul,Algebra.smul_def]
  let f := algebraMap R S
  change (A.map f).mulVecLin (fun i => f (x i) * a) = fun i => f (A.mulVec x i) * a
  have eq : (fun i => f (x i) * a) = a • (f ∘ x) := funext fun i => mul_comm _ _
  rw [eq,map_smul]
  funext i
  rw [Pi.smul_apply,smul_eq_mul,RingHom.map_mulVec,mul_comm]
  rfl

def pre (f : C(Y,X)) : C(X,ℂ) →⋆ₙₐ[ℂ] C(Y,ℂ) :=
  (show C(X,ℂ) →⋆ₐ[ℂ] C(Y,ℂ) from
    { ContinuousMap.compRightAlgHom ℂ ℂ f with map_star' := fun _ => rfl }).toNonUnitalStarAlgHom

abbrev preRep (f : C(Y,X)) (p : Rep X) : Rep Y :=
  repOf (show Projection C(Y,ℂ) (amplify (pre f) p.2.val) from
    ⟨by
      change star (CStarMatrix.mapₙₐ (pre f) p.2.val) = CStarMatrix.mapₙₐ (pre f) p.2.val
      rw [← map_star,p.2.property.1],by
      change CStarMatrix.mapₙₐ (pre f) p.2.val * CStarMatrix.mapₙₐ (pre f) p.2.val =
        CStarMatrix.mapₙₐ (pre f) p.2.val
      rw [← map_mul,p.2.property.2]⟩)

lemma pullImage (f : C(Y,X)) (p : Rep X) :
    letI := (ContinuousMap.compRightAlgHom ℂ ℂ f).toRingHom.toAlgebra
    Nonempty ((C(Y,ℂ) ⊗[C(X,ℂ)] Image p) ≃ₗ[C(Y,ℂ)] Image (preRep f p)) := by
  let := (ContinuousMap.compRightAlgHom ℂ ℂ f).toRingHom.toAlgebra
  let e := piScalarRight C(X,ℂ) C(Y,ℂ) C(Y,ℂ) (Fin p.1)
  let i := e.toLinearMap.comp ((inc p).baseChange C(Y,ℂ))
  let r := ((ret p).baseChange C(Y,ℂ)).comp e.symm.toLinearMap
  have h : (ret p).comp (inc p) = LinearMap.id := LinearMap.ext (left p)
  have hi (x) : r (i x) = x := by
    simp only [r,i,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,h,LinearMap.baseChange_id,
      LinearMap.id_apply]
  apply splitImage (preRep f p) i r hi
  have he : (action (preRep f p).2.val).comp e.toLinearMap =
      e.toLinearMap.comp ((action p.2.val).baseChange C(Y,ℂ)) :=
    scalarMatrix (S:=C(Y,ℂ)) (CStarMatrix.ofMatrix.symm p.2.val)
  have eq : action (preRep f p).2.val = i.comp r := by
    apply LinearMap.ext
    intro x
    have a := DFunLike.congr_fun he (e.symm x)
    rw [show action p.2.val = (inc p).comp (ret p) from rfl,LinearMap.baseChange_comp] at a
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply] at a
    exact a
  rw [eq,LinearMap.range_comp_of_range_eq_top i
    (LinearMap.range_eq_top.mpr (fun x => ⟨_,hi x⟩))]

theorem pull : pullType.{u,v} := by
  intro X _ _ _ Y _ _ _ f E p h
  obtain ⟨S,⟨e⟩⟩ := h
  obtain ⟨T⟩ := (Swan.finite (E.pullback f)).1
  let := (ContinuousMap.compRightAlgHom ℂ ℂ f).toRingHom.toAlgebra
  obtain ⟨a,_⟩ := Swan.pull f S T
  obtain ⟨b⟩ := pullImage f p
  exact ⟨(preRep f p).2.property,T,⟨a.symm.trans ((e.baseChange _ _ _ _).trans b)⟩⟩


/-- The comparison with the augmentation kernel, with its naturality square
for the AN-10 functor on each universe. -/
def operatorEquiv (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    BundleKSpec.K0 X ≃+ D01.Groups.K0 C(X,ℂ) :=
  (compare X).choose.trans (D01.Basics.kernelEquiv _).symm

open D01.Basics in
lemma operatorValue (h : Represents E p) :
    (operatorEquiv X (ofBundle E)).val =
      of (v (ampP (inclusion C(X,ℂ)) p.2.property)) := by
  change gvMap (inclusion C(X,ℂ)) ((compare X).choose (ofBundle E)) = _
  rw [(compare X).choose_spec,classOf h]
  exact gv_of _ _

open D01.Basics in
theorem natural {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (f : C(Z,X)) (g : BundleKSpec.K0 X →+ BundleKSpec.K0 Z) (hg : Pulls f g)
    (x : BundleKSpec.K0 X) :
    operatorEquiv Z (g x) = kZero (pre f) (operatorEquiv X x) := by
  have gen (D : PlaneBundle ℂ X) :
      operatorEquiv Z (g (ofBundle D)) = kZero (pre f) (operatorEquiv X (ofBundle D)) := by
    obtain ⟨a,ha⟩ := hasRep D
    obtain ⟨b,hb⟩ := pull f ha
    rw [hg D]
    apply Subtype.ext
    change _ = gvMap (unitMap (pre f)) (operatorEquiv X (ofBundle D)).val
    rw [operatorValue hb,operatorValue ha,gv_of]
    apply congrArg of
    apply vcongr
    apply CStarMatrix.ext_iff.mp
    intro i j
    exact (Unitization.starMap_inr (pre f) (a.2.val i j)).symm
  obtain ⟨D,F,rfl⟩ := BundleK.exists_difference x
  rw [map_sub,map_sub,map_sub,map_sub,gen,gen]

end IndexGeometry.TOP05.ProjectionK
