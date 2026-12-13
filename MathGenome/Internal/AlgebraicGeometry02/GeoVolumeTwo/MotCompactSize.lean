import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactSize
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCompactTransport

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotCompactSize
open Mot Mot.MappingUniversal MotMappingCore Pointwise Comparison Mot.Kan SSet
open MotMappingPointwise MotMappingPointwise.Border MotFilteredCompactClosure
open MotFilteredCompactClosure.Slices MotFilteredCompactClosure.Localization
set_option maxHeartbeats 500000
variable {C J T : SSet.{u}} (x : Vertex C) (f : J ⟶ C) (c : Vertex (cocones f))

lemma atIndex (j : Vertex J) (a : T ⟶ total x f)
    (h : a ≫ base _ _ = SSet.const j) :
    ∃ b : T ⟶ mappingSpace x (f.app _ j), b ≫ enter x f j = a := by
  obtain ⟨s,t⟩ := endsOf a
  rw [comp_const] at s
  rw [h,const_comp] at t
  exact ⟨restrictTo _ s t,over_ext h.symm rfl⟩

lemma enterMono (j : Vertex J) : Mono (enter x f j) :=
  ⟨fun _ _ h => mapExt (congrArg (· ≫ leg (SSet.const x) f) h)⟩

abbrev stage (j : Vertex J) := mappingSpace (identityAt x) ((legs f c).app _ j)
abbrev incl (j : Vertex J) := enter (identityAt x) (legs f c) j
abbrev out (j : Vertex J) := incl x f c j ≫ image x f c

/-- Restrict the two trivial fibrations from squares through triangles to incoming
    arrows to the fiber of the index j. -/
lemma stageTrivial [C.Quasicategory] (j : Vertex J) :
    ∃ p : stage x f c j ⟶ mappingSpace x (f.app _ j), Trivial p := by
  let w := upper x f c ≫ incoming x f c
  obtain ⟨p,hp⟩ := atIndex x f j (incl x f c j ≫ w) rfl
  refine ⟨p,?_⟩
  intro U B i hi
  refine ⟨fun {a b} sq => ?_⟩
  have : HasLiftingProperty i (incoming x f c) := incomingTrivial x f c i hi
  have : HasLiftingProperty i (upper x f c) := upperTrivial x f c i hi
  have q : CommSq (a ≫ incl x f c j ≫ upper x f c) i (incoming x f c)
      (b ≫ enter x f j) := ⟨by
    change a ≫ incl x f c j ≫ w = _
    rw [← hp,← Category.assoc,sq.w,Category.assoc]⟩
  have r : CommSq (a ≫ incl x f c j) i (upper x f c) q.lift := ⟨q.fac_left.symm⟩
  have e : r.lift ≫ w = b ≫ enter x f j := by
    unfold w; rw [← Category.assoc,r.fac_right,q.fac_right]
  have d : r.lift ≫ pos x f c = SSet.const j :=
    (congrArg (· ≫ base _ _) e).trans (comp_const b j)
  obtain ⟨t,ht⟩ := atIndex _ _ j r.lift d
  have := enterMono x f j
  have := enterMono (identityAt x) (legs f c) j
  refine ⟨⟨t,?_,?_⟩⟩
  · apply (cancel_mono (incl x f c j)).mp
    rw [Category.assoc,ht,r.fac_left]
  · apply (cancel_mono (enter x f j)).mp
    rw [Category.assoc,hp,← Category.assoc,ht,e]

open MotCompactTransport in
lemma movable [C.Quasicategory] (j : Vertex J) : CanMove (out x f c j) := by
  have := targetInner C
  apply moveBy (tgt C) _ _ _ (forgetEndpoints x (apex f c)) rfl (fun _ _ => mapExt)
  · rw [← const_comp,identityEnd]
    exact (mem (𝟙 (mappingSpace x (apex f c)))).1
  · rw [← const_comp,← const_comp,Category.assoc,(legEnds f c).2,comp_const]
    exact (mem (𝟙 (mappingSpace x (apex f c)))).2

abbrev piece (R : J.Subcomplex) := R.preimage (pos x f c)

open MotCompactTransport in
/-- Transport the entire region to its cone vertex keeping the outgoing edge fixed. -/
lemma push [C.Quasicategory] (R : J.Subcomplex) (a : Vertex (cocones R.ι)) :
    ∃ d : (piece x f c R : SSet) ⟶ stage x f c (apex R.ι a),
      d ≫ out x f c (apex R.ι a) = (piece x f c R).ι ≫ image x f c := by
  let U := piece x f c R
  let y : (U : SSet) ⟶ (R : SSet) :=
    { app := fun n => ↾fun z => ⟨(pos x f c).app n z.val,z.property⟩
      naturality := by
        intro n m i
        ext z
        apply Subtype.ext
        exact NatTrans.naturality_apply (pos x f c) i z.val }
  let k : (U : SSet) ⟶ Param f c R := pairOver y (U.ι ≫ cell x f c)
    (by rw [Category.assoc U.ι,topEdge]; rfl)
  obtain ⟨H,_,hs,ht,hp⟩ := universal f c R a
  let z := k ≫ ι₁ ≫ H
  have s : z ≫ src _ = SSet.const (identityAt x) := by
    unfold z
    rw [Category.assoc,Category.assoc,hs,ι₁_fst_assoc]
    change U.ι ≫ cell x f c ≫ src _ = _
    rw [bottomEdge,comp_const]
  have t : z ≫ tgt _ = SSet.const ((legs f c).app _ (apex R.ι a)) := by
    unfold z
    rw [Category.assoc,Category.assoc,ht,ι₁_comp_assoc,← Category.assoc (ι₁),runOne,
      (legEnds R.ι a).2,const_comp,comp_const,comp_const]
  refine ⟨restrictTo z s t,mapExt ?_⟩
  change z ≫ act (tgt C) = _
  unfold z
  rw [Category.assoc,Category.assoc,hp,ι₁_fst_assoc]
  rfl

/-- Fix the transport once per finite region, independently of the sphere. -/
abbrev Regions (J : SSet.{u}) := {R : J.Subcomplex // R.toSSet.Finite}

lemma transports [C.Quasicategory] (fil : FilteredAt Cardinal.aleph0.{v} J) :
    ∃ (j : Regions J → Vertex J)
      (d : ∀ R : Regions J, (piece x f c R.val : SSet) ⟶ stage x f c (j R)),
      ∀ R, d R ≫ out x f c (j R) = (piece x f c R.val).ι ≫ image x f c := by
  have aux (R : Regions J) : ∃ j : Vertex J,
      ∃ d : (piece x f c R.val : SSet) ⟶ stage x f c j,
        d ≫ out x f c j = (piece x f c R.val).ι ≫ image x f c := by
    have := R.property
    obtain ⟨a⟩ := fil.2 R.val.toSSet (hasCardinalLT_of_finite _ _ le_rfl) R.val.ι
    exact ⟨_,push x f c _ a⟩
  choose j d e using aux
  exact ⟨j,d,e⟩

section
variable [C.Quasicategory] (w : Mot.WeakEquivalence (image x f c))
    (j : Regions J → Vertex J)
    (d : ∀ R : Regions J, (piece x f c R.val : SSet) ⟶ stage x f c (j R))
    (hd : ∀ R, d R ≫ out x f c (j R) = (piece x f c R.val).ι ≫ image x f c)
include w hd

lemma liftTest {n : ℕ} (a : (∂Δ[n] : SSet) ⟶ squares x f c)
    (b : Δ[n] ⟶ mappingSpace x (apex f c)) (e : a ≫ image x f c = ∂Δ[n].ι ≫ b) :
    ∃ (R : Regions J) (u : (∂Δ[n] : SSet) ⟶ (piece x f c R.val : SSet))
      (t : Δ[n] ⟶ stage x f c (j R)),
      u ≫ (piece x f c R.val).ι = a ∧ ∂Δ[n].ι ≫ t = u ≫ d R ∧
        t ≫ out x f c (j R) = b := by
  have := mappingKan x (apex f c)
  obtain ⟨R,h,u,hu,k⟩ := strictFinite (pos x f c) (image x f c) ∂Δ[n].ι a b w e
  let r : Regions J := ⟨R,h⟩
  obtain ⟨t,l,m⟩ := k ⟨_,mappingKan (identityAt x) ((legs f c).app _ (j r))⟩
    (d r) (out x f c (j r)) (movable x f c _) (hd r)
  exact ⟨r,u,t,hu,l,m⟩

lemma liftPoint (y : Vertex (mappingSpace x (apex f c))) :
    ∃ (R : Regions J) (z : Vertex (stage x f c (j R))), (out x f c (j R)).app _ z = y := by
  have h : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]; exact Subcomplex.isInitialBot
  obtain ⟨R,_,t,_,_,e⟩ := liftTest x f c w j d hd (h.to _) (SSet.const y) (h.hom_ext _ _)
  exact ⟨R,t.app _ (stdSimplex.obj₀Equiv.symm 0),
    by simpa [SSet.const] using ConcreteCategory.congr_hom (NatTrans.congr_app e _) (stdSimplex.obj₀Equiv.symm 0)⟩
end

lemma smallRegions {K : SSet.{u+1}} (h : Small.{u} K.N) : Small.{u} (Regions K) := by
  have : ∀ m, Small.{u} (K.obj m) := MotMappingExistence.smallLevels h
  have : Small.{u} K.Subcomplex := by
    apply small_of_injective (f := fun R : K.Subcomplex => R.obj)
    intro R S e
    exact Subfunctor.ext e
  unfold Regions
  infer_instance

section
variable {I : Type u} {A : I → SSet.{u}} {B : SSet.{u}} (g : ∀ i, A i ⟶ B)
    (z : ∀ i, Vertex (A i)) (y : Vertex B)

/-- Surjectivity on representatives at a family of specified basepoints. -/
lemma countSpheres [Small.{v} I] (n : ℕ)
    (small : ∀ i, Small.{v} (homotopyGroup n (z i)))
    (cover : ∀ b : sphereRep n y, ∃ (i : I) (t : sphereRep n (z i)), t.val ≫ g i = b.val)
    (eq : ∀ i, (g i).app _ (z i) = y) :
    Small.{v} (homotopyGroup n y) := by
  have step (i : I) : ∃ m : homotopyGroup n (z i) → homotopyGroup n y,
      ∀ (t : sphereRep n (z i)) (b : sphereRep n y),
        t.val ≫ g i = b.val → m (Quot.mk _ t) = Quot.mk _ b := by
    have h := eq i
    clear eq cover
    subst y
    refine ⟨onGroup (g i) n (z i),fun t b k => ?_⟩
    exact congrArg (Quot.mk _) (show onRep (g i) t = b from Subtype.ext k)
  choose m hm using step
  apply small_of_surjective (f := fun s : Σ i, homotopyGroup n (z i) => m s.1 s.2)
  intro b
  induction b using Quot.inductionOn with
  | _ b =>
    obtain ⟨i,t,k⟩ := cover b
    exact ⟨⟨i,Quot.mk _ t⟩,hm i t b k⟩
end

/-- A fixed lift of the basepoint has at most one lift to each region. -/
abbrev Based (p : Vertex (squares x f c)) :=
  Σ R : Regions J, {q : Vertex (piece x f c R.val : SSet) //
    (piece x f c R.val).ι.app _ q = p}

lemma smallBased [Small.{v} (Regions J)] (p : Vertex (squares x f c)) :
    Small.{v} (Based x f c p) := by
  apply small_of_injective (f := fun b : Based x f c p => b.1)
  rintro ⟨r,a⟩ ⟨s,b⟩ h
  change r = s at h
  subst s
  have : a = b := Subtype.ext (Subtype.ext (a.property.trans b.property.symm))
  rw [this]

/-- Lift the constant boundary at p. Its lift to a subcomplex is constant by
    monicity, so the stage basepoint depends only on the region. -/
lemma groups [C.Quasicategory] [Small.{v} (Regions J)]
    (w : Mot.WeakEquivalence (image x f c))
    (j : Regions J → Vertex J)
    (d : ∀ R : Regions J, (piece x f c R.val : SSet) ⟶ stage x f c (j R))
    (hd : ∀ R, d R ≫ out x f c (j R) = (piece x f c R.val).ι ≫ image x f c)
    (n : ℕ) (small : ∀ (r : Regions J) (q : Vertex (stage x f c (j r))),
      Small.{v} (homotopyGroup (n+1) q))
    (p : Vertex (squares x f c)) :
    Small.{v} (homotopyGroup (n+1) ((image x f c).app _ p)) := by
  have := smallBased.{u,v} x f c p
  let z : ∀ i : Based x f c p, Vertex (stage x f c (j i.1)) :=
    fun i => (d i.1).app _ i.2.val
  refine countSpheres (A := fun i : Based x f c p => stage x f c (j i.1))
    (fun i => out x f c (j i.1)) z _ _ (fun i => small _ _) ?_ ?_
  · intro b
    obtain ⟨r,u,t,hu,ht,k⟩ := liftTest x f c w j d hd (SSet.const p) b.val
      (by rw [const_comp,b.property])
    let o : Vertex (∂Δ[n+1] : SSet.{u}) :=
      (SSet.boundary.ι (0 : Fin (n+2))).app _ (stdSimplex.obj₀Equiv.symm 0)
    let q := u.app _ o
    have hq : (piece x f c r.val).ι.app _ q = p :=
      by simpa [SSet.const,q] using ConcreteCategory.congr_hom (NatTrans.congr_app hu _) o
    have he : u = SSet.const q := by
      apply (cancel_mono (piece x f c r.val).ι).mp
      rw [hu,const_comp,hq]
    refine ⟨⟨r,q,hq⟩,⟨t,?_⟩,k⟩
    rw [ht,he,const_comp]
  · intro i
    change ((d i.1 ≫ out x f c (j i.1)).app _) i.2.val = _
    rw [hd]
    exact congrArg ((image x f c).app _) i.2.property

theorem smallMapping : expected.{u} := by
  intro C J _ h fil x compact f c col small
  have w := (Slices.squareCriterion x f c).mp (compact J h fil f c col)
  have := smallRegions h
  obtain ⟨j,d,hd⟩ := transports x f c fil
  have lift := liftPoint x f c w j d hd
  constructor
  · have sm (r : Regions J) : Small.{u} (π₀ (stage x f c (j r))) := by
      obtain ⟨p,hp⟩ := stageTrivial x f c (j r)
      have := (small (j r)).1
      exact small_of_injective (MotKan.trivialIso p hp).1.1
    apply small_of_surjective (f := fun s : Σ r : Regions J, π₀ (stage x f c (j r)) =>
      mapπ₀ (out x f c (j s.1)) s.2)
    intro b
    obtain ⟨y,rfl⟩ := π₀.mk_surjective b
    obtain ⟨r,q,e⟩ := lift y
    exact ⟨⟨r,π₀.mk q⟩,congrArg π₀.mk e⟩
  · intro n y
    obtain ⟨r,q,e⟩ := lift y
    subst y
    refine groups x f c w j d hd n ?_ ((incl x f c (j r)).app _ q)
    intro s z
    obtain ⟨p,hp⟩ := stageTrivial x f c (j s)
    have := (small (j s)).2 n (p.app _ z)
    exact small_of_injective ((MotKan.trivialIso p hp).2 n z).1

end GeoVolumeTwo.MotCompactSize
