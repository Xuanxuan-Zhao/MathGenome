import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Toeplitz
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.ToeplitzExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.CircleGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.Compacts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.DefectIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.D01.SixTerm

noncomputable section
namespace IndexGeometry.AN10.D01.Toeplitz
open StableData.Spec StableOperations Groups Basics ProjectionNormal IndexMap
open InvertiblePicture (coord coord_apply up down du eu us um u1 split_ext dm ds d1 uc)
open Algebra GrothendieckAddGroup
open Star.Spec (inclusion)
open ToeplitzExtension.Spec (T S generator z)
open IndexGeometry.AN10.Compacts.Spec (K e11)
open Suspension.Spec (IsExtension)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

abbrev D := CircleGroups.Spec.B
abbrev A := ↥T

def embed : K →⋆ₙₐ[ℂ] A where
  toFun k := ⟨k.val, ToeplitzExtension.compacts_mem _
    ((IndexGeometry.AN10.Compacts.compact_iff _).mp k.property)⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

lemma symbol : ∃ π : A →⋆ₐ[ℂ] D, IsExtension (J:=K) (A:=A) (B:=D)
    embed π.toNonUnitalStarAlgHom ∧ π generator = z := by
  obtain ⟨_,_,_,_,π,s,k,g,_⟩ := ToeplitzExtension.extension
  refine ⟨π,⟨fun x y h => Subtype.ext (congrArg (fun a : A => a.val) h),?_,s⟩,g⟩
  ext a
  change (∃ b, embed b = a) ↔ π a = 0
  rw [k, ← IndexGeometry.AN10.Compacts.compact_iff]
  exact ⟨by rintro ⟨b,rfl⟩; exact b.property, fun h => ⟨⟨a.val,h⟩,rfl⟩⟩

section
variable {C E : Type} [CStarAlgebra C] [CStarAlgebra E]
abbrev single (a : C) : Mat C 1 := CStarMatrix.ofMatrix fun _ _ => a

lemma singleMul (a b : C) : single a * single b = single (a*b) := by
  apply CStarMatrix.ext
  intro i j
  change (∑ _ : Fin 1, a*b) = a*b
  simp

lemma singleOne : single (1 : C) = 1 := by
  apply CStarMatrix.ext
  intro i j
  rw [Subsingleton.elim i j,CStarMatrix.one_apply_eq]
  rfl

lemma downMap (f : C →⋆ₐ[ℂ] E) (x : AugMat C 1) :
    down (push f.toNonUnitalStarAlgHom x) = amplify f (down x) := by
  apply CStarMatrix.ext
  intro i j
  change (coord E (Unitization.starMap f.toNonUnitalStarAlgHom (x i j))).1 =
    f (coord C (x i j)).1
  rw [coord_apply,coord_apply]
  dsimp only
  have hf : (Unitization.starMap f.toNonUnitalStarAlgHom (x i j)).fst = (x i j).fst :=
    congrArg (fun a : Mat ℂ 1 => a i j) (epsAmp f.toNonUnitalStarAlgHom x)
  rw [Split.sndF,hf,map_add,map_smul,map_one]
  rfl

lemma isometryP {x : AugMat C 1} (e : star x * x = 1) : PartialIsometry (U C) x := by
  refine ⟨e.symm ▸ (po (C:=U C) (n:=1)),⟨by rw [star_mul,star_star],?_⟩⟩
  rw [mul_assoc,← mul_assoc (star x),e,one_mul]

variable {I : Type} [NonUnitalCStarAlgebra I] (j : I →⋆ₙₐ[ℂ] C)

lemma initial (a : C) (e : star a * a = 1) :
    star (up (single a)) * up (single a) = 1 := by
  rw [← us,← um,show star (single a) = single (star a) from rfl,
    singleMul,e,singleOne,u1]

lemma finalDefect (a : C) (b : I) (e : 1 - a * star a = j b) :
    1 - up (single a) * star (up (single a)) = push j (single (inclusion I b)) := by
  have inc : push j (single (inclusion I b)) = amp (inclusion C) (single (j b)) := by
    apply CStarMatrix.ext
    intro l m
    exact Unitization.starMap_inr j b
  rw [inc]
  apply split_ext
  · rw [downInc]
    change amp (firstMap C) (1 - up (single a) * star (up (single a))) = _
    rw [map_sub]
    change down (1 : AugMat C 1) - down (up (single a) * star (up (single a))) = _
    rw [d1,dm,ds,du,show star (single a) = single (star a) from rfl,
      singleMul,← singleOne,← e]
    rfl
  · rw [epsInc]
    change InvertiblePicture.ep C 1 (1 - up (single a) * star (up (single a))) = 0
    rw [map_sub,map_one]
    change 1 - eps (up (single a) * star (up (single a))) = 0
    rw [eps_mul,eps_star,eu,star_one,one_mul,sub_self]

lemma negative (π : C →⋆ₐ[ℂ] E) (h : IsExtension j π.toNonUnitalStarAlgHom)
    (a : C) (ea : star a * a = 1) (b : I) (eb : 1 - a * star a = j b)
    (hp : Projection (U I) (single (inclusion I b)))
    (x : AugMat E 1) (hx : Rel x) (hz : down x = single (π a)) :
    (index h (uc x hx)).val = -of (v hp) := by
  have lift : push π.toNonUnitalStarAlgHom (up (single a)) = x := by
    apply split_ext
    · rw [downMap,du,hz]
      rfl
    · rw [epsAmp,eu]
      exact hx.2.symm
  obtain ⟨k,c,hk,hc,_,_,ik,ic,f⟩ :=
    DefectIndex.defectFormula h hx _ (isometryP (initial a ea)) lift
  rw [initial a ea,sub_self] at ik
  rw [finalDefect j a b eb] at ic
  have zk : k = 0 := inj h (ik.trans (map_zero _).symm)
  have ec : c = single (inclusion I b) := inj h ic
  change value h hx = _
  rw [f, vcongr hk pz zk,vz,map_zero,zero_sub,vcongr hc hp ec]

end

lemma coordinate (x : AugMat D 1)
    (hz : ∀ w : Circle, (x 0 0).snd w + (x 0 0).fst = (w : ℂ)) :
    down x = single z := by
  apply CStarMatrix.ext
  intro i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  change (coord D (x 0 0)).1 = z
  rw [coord_apply]
  apply ContinuousMap.ext
  intro w
  change (x 0 0).snd w + (x 0 0).fst * 1 = (w : ℂ)
  rw [mul_one,hz]

lemma sign {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (d : X →+ Y)
    (b : ℤ ≃+ X) (k : ℤ ≃+ Y)
    (e : d (b 1) = - k 1) (m : ℤ) : d (b m) = k (-m) := by
  calc
    _ = d (b (m • (1 : ℤ))) := by simp
    _ = k (-(m • (1 : ℤ))) := by rw [map_zsmul,map_zsmul,e,map_neg,map_zsmul,smul_neg]
    _ = _ := by simp

lemma consequences {I X Y : Type} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra X]
    [NonUnitalCStarAlgebra Y] {j : I →⋆ₙₐ[ℂ] X} {f : X →⋆ₙₐ[ℂ] Y}
    (ex : IsExtension j f) [Subsingleton (K1 I)]
    (b : ℤ ≃+ K1 Y) (k : ℤ ≃+ K0 I) (e : ∀ m, index ex (b m) = k (-m)) :
    (¬ ∃ s : Y →⋆ₙₐ[ℂ] X, Function.RightInverse s f) ∧
    Subsingleton (K1 X) ∧ Function.Bijective (kZero f) := by
  have injD : Function.Injective (index ex) := by
    intro x y
    obtain ⟨a,rfl⟩ := b.surjective x
    obtain ⟨c,rfl⟩ := b.surjective y
    rw [e,e]
    exact fun h => congrArg b (neg_injective (k.injective h))
  have surD : Function.Surjective (index ex) := by
    intro x
    obtain ⟨a,rfl⟩ := k.surjective x
    exact ⟨b (-a),by rw [e,neg_neg]⟩
  have zero (a : K1 X) : a = 0 := by
    have u : kOne f a = 0 := injD (((IndexKernel.kernelIff ex _).mpr ⟨a,rfl⟩).trans
      (map_zero _).symm)
    obtain ⟨c,rfl⟩ := (IndexBoundary.exactOne ex a).mp u
    rw [Subsingleton.elim c 0,map_zero]
  refine ⟨?_,⟨fun x y => (zero x).trans (zero y).symm⟩,?_,?_⟩
  · rintro ⟨s,hs⟩
    have sec : ∀ z, kOne f (kOne s z) = z := by
      intro z
      obtain ⟨⟨n,x,hx⟩,rfl⟩ := Quot.exists_rep z
      exact ucCongr (ampU f (ampU s hx)) hx (Split.Fsec hs x)
    have bad := sec (b 1)
    rw [zero (kOne s (b 1)),map_zero,← map_zero b] at bad
    exact zero_ne_one (b.injective bad)
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨a,rfl⟩ := (IndexBoundary.exactZero ex _).mp hx
    exact (IndexRange.exactIndex ex a).mpr (surD a)
  · exact fun x => (SuspendedBoundary.exactQuotient ex x).mp (Subsingleton.elim _ _)

lemma unitGenerator {C E : Type} [CStarAlgebra C] [CStarAlgebra E]
    (f : C →⋆ₐ[ℂ] E) (bij : Function.Bijective (kZero f.toNonUnitalStarAlgHom))
    (e : ℤ ≃+ K0 E) (he : (e 1).val = of (v (ampP (inclusion E) (po (n:=1))))) :
    ∃ t : ℤ ≃+ K0 C, (t 1).val = of (v (ampP (inclusion C) (po (n:=1)))) := by
  let F := AddEquiv.ofBijective _ bij
  let c : K0 C := ⟨_,incRank (po (C:=C) (n:=1))⟩
  have eq : F c = e 1 := by
    apply Subtype.ext
    change gvMap (unitMap f.toNonUnitalStarAlgHom)
      (of (v (ampP (inclusion C) (po (n:=1))))) = _
    rw [he,gv_of]
    apply congrArg of
    apply vcongr
    apply CStarMatrix.ext
    intro i j
    rw [Subsingleton.elim i j]
    change Unitization.starMap f.toNonUnitalStarAlgHom (Unitization.inr ((1 : Mat C 1) j j)) =
      Unitization.inr ((1 : Mat E 1) j j)
    rw [Unitization.starMap_inr,CStarMatrix.one_apply_eq,CStarMatrix.one_apply_eq]
    exact congrArg Unitization.inr (map_one f)
  refine ⟨e.trans F.symm,?_⟩
  change (F.symm (e 1)).val = c.val
  rw [← eq,F.symm_apply_apply]

lemma compute {C E I : Type} [CStarAlgebra C] [CStarAlgebra E] [NonUnitalCStarAlgebra I]
    (j : I →⋆ₙₐ[ℂ] C) (π : C →⋆ₐ[ℂ] E) (h : IsExtension j π.toNonUnitalStarAlgHom)
    (a : C) (ea : star a * a = 1) (q : I) (eb : 1 - a * star a = j q)
    (hp : Projection (U I) (single (inclusion I q)))
    (x : AugMat E 1) (hx : Rel x) (hz : down x = single (π a))
    (b : ℤ ≃+ K1 E) (k : K0 I ≃+ ℤ) (e : ℤ ≃+ K0 E)
    (bx : b 1 = uc x hx) (ka : (k.symm 1).val = of (v hp))
    (he : (e 1).val = of (v (ampP (inclusion E) (po (n:=1)))))
    [Subsingleton (K1 I)] :
    (¬ ∃ s : E →⋆ₙₐ[ℂ] C, Function.RightInverse s π) ∧
    Subsingleton (K1 C) ∧
    (∃ t : ℤ ≃+ K0 C, (t 1).val = of (v (ampP (inclusion C) (po (n:=1))))) ∧
    ∃ d : K1 E →+ K0 I,
      (∀ {n} {y : AugMat E n} (hy : Rel y),
        (∃ w : AugMat C (n+n), Rel w ∧
          push π.toNonUnitalStarAlgHom w = blockSum y (star y)) ∧
        ∀ w : AugMat C (n+n), Rel w →
          push π.toNonUnitalStarAlgHom w = blockSum y (star y) →
          ∃ (u : AugMat I (n+n)) (hu : Projection (U I) u)
            (hq : Projection (U I) (Suspension.Spec.Q (U I) n)),
            push j u = w * Suspension.Spec.Q (U C) n * star w ∧
            (d (uc y hy)).val = of (v hu) - of (v hq)) ∧
      ∀ m : ℤ, d (b m) = k.symm (-m) := by
  have neg : index h (b 1) = - k.symm 1 := by
    rw [bx]
    apply Subtype.ext
    exact (negative j π h a ea q eb hp x hx hz).trans (congrArg Neg.neg ka.symm)
  have mult := sign (index h) b k.symm neg
  obtain ⟨ns,tr,bij⟩ := consequences h b k.symm mult
  refine ⟨ns,tr,unitGenerator π bij e he,index h,?_,mult⟩
  intro n y hy
  obtain ⟨l⟩ := liftExists h hy
  refine ⟨⟨l.w,l.rel,l.image⟩,?_⟩
  intro w hw ew
  let L : IndexMap.Lift π.toNonUnitalStarAlgHom y := ⟨w,hw,ew⟩
  rw [q_eq,q_eq]
  exact ⟨_,isProj h hy L,pq _ _,projImage h hy L,IndexMap.formula h hy L⟩

lemma unitProjection (C : Type) [CStarAlgebra C] :
    Projection (U C) (amplify (inclusion C) (1 : Mat C 1)) :=
  ampP (inclusion C) (po (n:=1))

theorem toeplitz : Spec.toeplitz := by
  obtain ⟨π,h,hg⟩ := symbol
  obtain ⟨_,_,triv,p,r,k,hk,_⟩ := Compacts.calculation
  obtain ⟨_,_,_,e,b,⟨he,eq⟩,x,hx,bx,hz⟩ := CircleGroups.circleGroups
  have : Subsingleton (K1 K) := triv
  obtain ⟨a,ha,hp,ka⟩ := hk
  have init : star generator * generator = 1 := Subtype.ext ToeplitzExtension.initial
  have fin : 1 - generator * star generator = embed a :=
    Subtype.ext (ToeplitzExtension.defect.trans ha.symm)
  have co : down x = single (π generator) := by rw [hg]; exact coordinate x hz
  obtain ⟨ns,tr,⟨t,ht⟩,d,hd,mult⟩ :=
    compute (C:=A) (E:=D) (I:=K) embed π h generator init a fin hp x hx co b k e bx ka eq
  exact ⟨embed,π,fun _ => rfl,h,hg,ns,tr,projectionMonoid,scalarRank,unitaryGroup,
    t,b,k.symm,d,⟨unitProjection A,ht⟩,⟨x,hx,bx,hz⟩,⟨a,ha,hp,ka⟩,hd,mult⟩

end IndexGeometry.AN10.D01.Toeplitz
