import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_TransgressiveSkeletalCochains
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LefschetzAbsoluteCohomology

noncomputable section

universe u

namespace JointGeometry.TransgressiveSkeletalCochains

open JointGeometry.TransgressiveBasis.Specs
open JointGeometry.TransgressiveSkeletalCochains.Specs (basepoint_mem_skeleton)
open JointGeometry.EMSpaces.Specs (F₂)

/-- The canonical pair of the base with the cells of dimension below `m`. -/
abbrev baseSkeletonPair := Specs.baseSkeletonPair

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section CochainCorrection

open CategoryTheory HomologicalComplex
open P202Specs.ChainLES (DegreewiseShortExact connecting)

/-- A prescribed cocycle representing the connecting class can be realized
as the differential of a corrected lift of the source cocycle. -/
private theorem lift_with_prescribed_coboundary
    (S : ShortComplex (CochainComplex (ModuleCat.{u} F₂) ℤ))
    (h : DegreewiseShortExact S) (n : ℤ)
    (z : S.X₃.cycles n) (a : S.X₁.cycles (n+1))
    (ha : connecting h n (n+1) (by simp) (S.X₃.homologyπ n z) =
      S.X₁.homologyπ (n+1) a) :
    ∃ c : S.X₂.X n, S.g.f n c = S.X₃.iCycles n z ∧
      S.X₂.d n (n+1) c = S.f.f (n+1) (S.X₁.iCycles (n+1) a) := by
  have hz : S.X₃.d n (n+1) (S.X₃.iCycles n z) = 0 :=
    congrArg (fun f => f z) (S.X₃.iCycles_d n (n+1))
  obtain ⟨c, hc, b, ⟨hb, hbc⟩, _⟩ :=
    P202.ChainLES.lifts_exist S h n (n+1) (by simp) _ hz
  let b' := S.X₁.cyclesMk b _ rfl (hbc _)
  have hbi : S.X₁.iCycles (n+1) b' = b := S.X₁.i_cyclesMk _ _ _ _
  change S.g.f n c = S.X₃.iCycles n z at hc
  change S.f.f (n+1) b = S.X₂.d n (n+1) c at hb
  have heq : S.X₁.homologyπ (n+1) b' = S.X₁.homologyπ (n+1) a :=
    (P202.LefschetzAbsoluteCohomology.connecting_rep F₂ S h n (n+1) (by simp)
      z c hc b' (by rw [hbi]; exact hb)).symm.trans ha
  let K := S.X₁
  have hq : K.pOpcycles (n+1) b = K.pOpcycles (n+1) (K.iCycles (n+1) a) := by
    rw [← hbi]
    change (K.iCycles (n+1) ≫ K.pOpcycles (n+1)) b' =
      (K.iCycles (n+1) ≫ K.pOpcycles (n+1)) a
    rw [← K.homology_π_ι]
    exact congrArg (fun t => K.homologyι (n+1) t) heq
  obtain ⟨w, hw⟩ := ((K.sc (n+1)).moduleCat_pOpcycles_eq_iff _ _).mp hq
  change K.X ((ComplexShape.up ℤ).prev (n+1)) at w
  change K.d ((ComplexShape.up ℤ).prev (n+1)) (n+1) w = b - K.iCycles (n+1) a at hw
  have hp : (ComplexShape.up ℤ).prev (n+1) = n :=
    (ComplexShape.up ℤ).prev_eq' (by simp)
  generalize hm : (ComplexShape.up ℤ).prev (n+1) = m at w hw
  have hmn : m = n := hm.symm.trans hp
  clear hm hp
  subst m
  have hg : S.g.f n (S.f.f n w) = 0 := by
    have hgn := congrArg (fun (f : S.X₁ ⟶ S.X₃) => f.f n) S.zero
    exact congrArg (fun f => f w) hgn
  have hcomm : S.X₂.d n (n+1) (S.f.f n w) =
      S.f.f (n+1) (K.d n (n+1) w) :=
    congrArg (fun f => f w) (S.f.comm n (n+1))
  refine ⟨c - S.f.f n w, ?_, ?_⟩
  · rw [map_sub, hc, hg, sub_zero]
  · rw [map_sub, ← hb, hcomm, hw, map_sub, sub_sub_cancel]

open Opposite
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs (cohomologyFunctor)
open JointGeometry.PathLayers.Specs (fiber endpoint)
open P202Specs.CohomologyPairs (cochainSequence cochainSequenceMap)

private theorem extendRelativeCocycle {B : BasedCW.{u}} {d : ℕ}
    (x : Cohomology (fiber B) d)
    (a : (cochainSequence F₂ F₂ (basePair B)).X₁.cycles ((d+1 : ℕ) : ℤ))
    (hδ :
      let A := cochainSequence F₂ F₂ (basePair B)
      let φ := cochainSequenceMap F₂ F₂ (endpointPair B)
      homologyMap φ.τ₁ ((d+1 : ℕ) : ℤ) (A.X₁.homologyπ _ a) =
        connecting (P202.CohomologyPairs.short_exact F₂ F₂ (pathPair B))
          (d : ℤ) ((d+1 : ℕ) : ℤ) (by simp)
          ((cohomologyFunctor F₂ (d : ℤ)).map (toLoop B).op x)) :
    let T := cochainSequence F₂ F₂ (pathPair B)
    let A := cochainSequence F₂ F₂ (basePair B)
    let φ := cochainSequenceMap F₂ F₂ (endpointPair B)
    ∃ (z : T.X₃.cycles (d : ℤ)) (c : T.X₂.X (d : ℤ)),
      T.X₃.homologyπ _ z = (cohomologyFunctor F₂ (d : ℤ)).map (toLoop B).op x ∧
      T.g.f _ c = T.X₃.iCycles _ z ∧
      T.X₂.d (d : ℤ) ((d+1 : ℕ) : ℤ) c =
        φ.τ₂.f _ (A.f.f _ (A.X₁.iCycles _ a)) := by
  dsimp only
  let T := cochainSequence F₂ F₂ (pathPair B)
  let A := cochainSequence F₂ F₂ (basePair B)
  let φ := cochainSequenceMap F₂ F₂ (endpointPair B)
  let j := ((d+1 : ℕ) : ℤ)
  let x' := (cohomologyFunctor F₂ (d : ℤ)).map (toLoop B).op x
  have ht := P202.CohomologyPairs.short_exact F₂ F₂ (pathPair B)
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (T.X₃.homologyπ (d : ℤ))).mp inferInstance x'
  let b := cyclesMap φ.τ₁ j a
  have hb : T.X₁.homologyπ j b = homologyMap φ.τ₁ j (A.X₁.homologyπ j a) :=
    (congrArg (fun f => f a) (homologyπ_naturality φ.τ₁ j)).symm
  have hδ' : connecting ht (d : ℤ) j (by simp [j]) (T.X₃.homologyπ _ z) =
      T.X₁.homologyπ j b := by
    rw [hz, hb]
    exact hδ.symm
  obtain ⟨c, hc, hdc⟩ := lift_with_prescribed_coboundary T ht (d : ℤ) z
    (show T.X₁.cycles ((d : ℤ)+1) from b) (by exact hδ')
  have hi : T.X₁.iCycles j b = φ.τ₁.f j (A.X₁.iCycles j a) :=
    congrArg (fun f => f a) (cyclesMap_i φ.τ₁ j)
  have hcφ : T.f.f j (φ.τ₁.f j (A.X₁.iCycles j a)) =
      φ.τ₂.f j (A.f.f j (A.X₁.iCycles j a)) := by
    have hφ := congrArg (fun f => f.f j) φ.comm₁₂
    exact congrArg (fun f => f (A.X₁.iCycles j a)) hφ
  exact ⟨z, c, hz, hc, hdc.trans ((congrArg (T.f.f j) hi).trans hcφ)⟩

end CochainCorrection

section SkeletalTransgression

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs (HC HCR H cochains chains kronecker relativeCochains
  relativeCohomologyFunctor)
open JointGeometry.PathLayers.Specs (stage stageToTotal skeletonBelow endpoint fiber)
open JointGeometry.PathSerre.Specs (Cochains cochainRestriction)
open P202Specs.CohomologyPairs (cochainSequence cochainSequenceMap relativeToAbsolute
  dualComplexFunctor)
open P202Specs.ChainLES (DegreewiseShortExact connecting)
open P202Specs.RelativeFundamentalClass.Triple (subspacePair tripleSequence
  tripleProjection)
open private skeletonLT_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private theorem baseSkeletalCohomology_zero (B : BasedCW.{u}) (m n : ℕ) (hm : m ≤ n) :
    IsZero (HC F₂ (TopCat.of (skeletonBelow B m)) (n : ℤ)) := by
  let := JointGeometry.SpaceCofibers.cwStructure B
  have he : P202.Cellular.skeletonLT B.toBasedSpace m = skeletonBelow B m :=
    skeletonLT_eq B m
  have hh : IsZero (H F₂ (TopCat.of (skeletonBelow B m)) (n : ℤ)) := by
    rw [← he]
    exact P202.Homology.CellularComparison.skeletalVanishing B.toBasedSpace F₂ F₂ m n hm
  let : Subsingleton (H F₂ (TopCat.of (skeletonBelow B m)) (n : ℤ)) :=
    ModuleCat.subsingleton_of_isZero hh
  have hι : Function.Injective (kronecker F₂ (TopCat.of (skeletonBelow B m)) (n : ℤ)) :=
    (P202.UniversalCoefficients.evaluation_bijective F₂ _ _).injective
  have := hι.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

private theorem pointCohomology_zero (X : TopCat.{u}) [Subsingleton X] (n : ℤ) (hn : n ≠ 0) :
    IsZero (HC F₂ X n) := by
  have : TotallyDisconnectedSpace X := inferInstance
  let : Subsingleton (H F₂ X n) := ModuleCat.subsingleton_of_isZero
    (P202.SingularDegreeZero.totallyDisconnectedHomology F₂ F₂ X n hn)
  have hi : Function.Injective (kronecker F₂ X n) :=
    (P202.UniversalCoefficients.evaluation_bijective F₂ _ _).injective
  have := hi.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

private def relativeTriple {X : TopCat.{u}} {A C : Set X} (h : A ⊆ C) :
    ShortComplex (CochainComplex (ModuleCat.{u} F₂) ℤ) :=
  let S := tripleSequence (chains F₂) h
  ShortComplex.mk ((dualComplexFunctor F₂ F₂ (.down ℤ)).map S.g.op)
    ((dualComplexFunctor F₂ F₂ (.down ℤ)).map S.f.op) (by
      ext1 k
      let U := P202Specs.CohomologyPairs.dualFunctor F₂ F₂
      change U.map (S.g.f k).op ≫ U.map (S.f.f k).op = 0
      have hzero : S.f.f k ≫ S.g.f k = 0 :=
        congrArg (fun f => f.f k) S.zero
      rw [← Functor.map_comp, ← op_comp, hzero, op_zero, Functor.map_zero])

private theorem relativeTriple_shortExact {X : TopCat.{u}} {A C : Set X}
    (h : A ⊆ C) : DegreewiseShortExact (relativeTriple h) := by
  intro q
  let S := (tripleSequence (chains F₂) h).map (eval _ _ q)
  have hS : S.ShortExact :=
    P202.RelativeFundamentalClass.Triple.ordinary_triple_degreewiseShortExact F₂ h q
  obtain ⟨g, hg⟩ := S.f.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hS.moduleCat_injective_f)
  exact P202.CohomologyPairs.dual_shortExact F₂ F₂ S hS
    ⟨ModuleCat.ofHom g, by ext x; exact LinearMap.congr_fun hg x⟩

private theorem baseRelativeStageCohomology_zero (B : BasedCW.{u}) (d : ℕ) (hd : 0 < d) :
    IsZero (HCR F₂ (subspacePair ({B.point} : Set B.space) (skeletonBelow B (d+1)))
      ((d+1 : ℕ) : ℤ)) := by
  let P := subspacePair ({B.point} : Set B.space) (skeletonBelow B (d+1))
  let S := cochainSequence F₂ F₂ P
  have hS := HomologicalComplex.shortExact_of_degreewise_shortExact S
    (P202.CohomologyPairs.short_exact F₂ F₂ P)
  have : Subsingleton P.sub := by
    refine ⟨fun x y => ?_⟩
    have hx : x.val.val = B.point := x.property
    have hy : y.val.val = B.point := y.property
    exact Subtype.ext (Subtype.ext (hx.trans hy.symm))
  exact (hS.homology_exact₁ (d : ℤ) ((d+1 : ℕ) : ℤ) (by simp)).isZero_of_both_isZero
    (pointCohomology_zero P.sub d (by exact_mod_cast hd.ne'))
    (baseSkeletalCohomology_zero B (d+1) (d+1) le_rfl)

/-- A relative class at the basepoint in degree d+1 admits a lift relative
to the actual d-skeleton. -/
theorem skeletalRelativeLift (B : BasedCW.{u}) (d : ℕ) (hd : 0 < d)
    (a : HCR F₂ (basePair B) ((d+1 : ℕ) : ℤ)) :
    ∃ b : HCR F₂ (baseSkeletonPair B (d+1)) ((d+1 : ℕ) : ℤ),
      (relativeCohomologyFunctor F₂ ((d+1 : ℕ) : ℤ)).map
        (tripleProjection (Set.singleton_subset_iff.mpr (basepoint_mem_skeleton B
          (m := d+1) (Nat.succ_pos d)))).op b = a := by
  have hsub : ({B.point} : Set B.space) ⊆ skeletonBelow B (d+1) :=
    Set.singleton_subset_iff.mpr (basepoint_mem_skeleton B (Nat.succ_pos d))
  let S := relativeTriple hsub
  have hS := HomologicalComplex.shortExact_of_degreewise_shortExact S
    (relativeTriple_shortExact hsub)
  let n := ((d+1 : ℕ) : ℤ)
  have hz : IsZero (S.X₃.homology n) := baseRelativeStageCohomology_zero B d hd
  have hg : homologyMap S.g n a = 0 := by
    let := ModuleCat.subsingleton_of_isZero hz
    exact Subsingleton.elim _ _
  exact (ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₂ n) a hg

private def endpointToSkeleton (B : BasedCW.{u}) (m : ℕ) :
    stage (endpoint B) m ⟶ (baseSkeletonPair B m).sub :=
  TopCat.ofHom ⟨fun x => ⟨endpoint B x.val, x.property⟩,
    ((endpoint B).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem endpointToSkeleton_comm (B : BasedCW.{u}) (m : ℕ) :
    endpointToSkeleton B m ≫ (baseSkeletonPair B m).inclusion =
      stageToTotal (endpoint B) m ≫ endpoint B := rfl

private theorem skeletonRelativeAbsolute_zero (B : BasedCW.{u}) (m : ℕ) :
    relativeToAbsolute F₂ F₂ (baseSkeletonPair B m) ≫
      (cochains F₂).map (endpoint B).op ≫ cochainRestriction (endpoint B) (m : ℤ) = 0 := by
  change relativeToAbsolute F₂ F₂ (baseSkeletonPair B m) ≫
    (cochains F₂).map (endpoint B).op ≫ (cochains F₂).map (stageToTotal (endpoint B) m).op = 0
  rw [← Functor.map_comp, ← op_comp, ← endpointToSkeleton_comm,
    op_comp, Functor.map_comp, ← Category.assoc]
  have h := (cochainSequence F₂ F₂ (baseSkeletonPair B m)).zero
  change relativeToAbsolute F₂ F₂ (baseSkeletonPair B m) ≫
    (cochains F₂).map (baseSkeletonPair B m).inclusion.op = 0 at h
  rw [h, zero_comp]

/-- A transgressing cocycle can be chosen with coboundary the pullback of the
specified base class represented relative to the d-skeleton. -/
theorem skeletalPairCochainRepresentative {B : BasedCW.{u}} {d : ℕ} (hd : 0 < d)
    {x : Cohomology (fiber B) d} {y : Cohomology B.space (d+1)}
    (h : PairTransgression B d x y) :
    let T := cochainSequence F₂ F₂ (pathPair B)
    let K := (relativeCochains F₂).obj (op (baseSkeletonPair B (d+1)))
    let n := ((d+1 : ℕ) : ℤ)
    let β := relativeToAbsolute F₂ F₂ (baseSkeletonPair B (d+1))
    ∃ (b : K.cycles n) (z : T.X₃.cycles (d : ℤ)) (c : T.X₂.X (d : ℤ)),
      homologyMap β n (K.homologyπ n b) = y ∧
      T.X₃.homologyπ _ z = (JointGeometry.Homology.Specs.cohomologyFunctor F₂ (d : ℤ)).map
        (toLoop B).op x ∧
      T.g.f _ c = T.X₃.iCycles _ z ∧
      T.X₂.d (d : ℤ) n c = (β ≫ (cochains F₂).map (endpoint B).op).f n (K.iCycles n b) ∧
      (cochainRestriction (endpoint B) n).f n (T.X₂.d (d : ℤ) n c) = 0 := by
  dsimp only
  let n := ((d+1 : ℕ) : ℤ)
  have hp : ({B.point} : Set B.space) ⊆ skeletonBelow B (d+1) :=
    Set.singleton_subset_iff.mpr (basepoint_mem_skeleton B (Nat.succ_pos d))
  let ψ := cochainSequenceMap F₂ F₂ (tripleProjection hp)
  let A := cochainSequence F₂ F₂ (basePair B)
  let U := cochainSequence F₂ F₂ (baseSkeletonPair B (d+1))
  let K : U.X₁ ⟶ A.X₁ := ψ.τ₁
  obtain ⟨ya, hya, hδ⟩ := h
  obtain ⟨yb, hby⟩ := skeletalRelativeLift B d hd ya
  obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (U.X₁.homologyπ n)).mp inferInstance yb
  let a := cyclesMap K n b
  have ha : A.X₁.homologyπ n a = ya :=
    ((congrArg (fun f => f b) (homologyπ_naturality K n)).symm.trans
      ((congrArg (fun t => homologyMap K n t) hb).trans hby))
  have hδ' : homologyMap (cochainSequenceMap F₂ F₂ (endpointPair B)).τ₁ n
      (A.X₁.homologyπ n a) = connecting (P202.CohomologyPairs.short_exact F₂ F₂ (pathPair B))
        (d : ℤ) n (by simp [n]) ((JointGeometry.Homology.Specs.cohomologyFunctor F₂ (d : ℤ)).map
          (toLoop B).op x) := by rw [ha]; exact hδ
  obtain ⟨z, c, hz, hc, hdc⟩ := extendRelativeCocycle x a hδ'
  have hψ : K ≫ A.f = relativeToAbsolute F₂ F₂ (baseSkeletonPair B (d+1)) := by
    have he : ψ.τ₂ = 𝟙 U.X₂ := (cochains F₂).map_id (op B.space)
    exact ψ.comm₁₂.trans ((congrArg (fun f => U.f ≫ f) he).trans (Category.comp_id _))
  have hay : homologyMap A.f n (A.X₁.homologyπ n a) = y := by rw [ha]; exact hya
  have hyb : homologyMap (relativeToAbsolute F₂ F₂ (baseSkeletonPair B (d+1))) n
      (U.X₁.homologyπ n b) = y := by
    have hm := congrArg (fun f : U.X₁ ⟶ A.X₂ => homologyMap f n (U.X₁.homologyπ n b)) hψ
    have hcomp := congrArg (fun f => f (U.X₁.homologyπ n b)) (homologyMap_comp K A.f n)
    exact hm.symm.trans (hcomp.trans
      ((congrArg (fun f => homologyMap A.f n (f b))
        (homologyπ_naturality K n)).trans hay))
  have hza : A.f.f n (A.X₁.iCycles n a) =
      (relativeToAbsolute F₂ F₂ (baseSkeletonPair B (d+1))).f n (U.X₁.iCycles n b) := by
    have h1 := congrArg (fun f => f b) (cyclesMap_i K n)
    exact (congrArg (fun s => A.f.f n s) h1).trans
      (congrArg (fun f => f.f n (U.X₁.iCycles n b)) hψ)
  rw [hza] at hdc
  refine ⟨b, z, c, hyb, hz, hc, hdc, ?_⟩
  rw [hdc]
  exact congrArg (fun f => f.f n (U.X₁.iCycles n b)) (skeletonRelativeAbsolute_zero B (d+1))

end SkeletalTransgression

end JointGeometry.TransgressiveSkeletalCochains
