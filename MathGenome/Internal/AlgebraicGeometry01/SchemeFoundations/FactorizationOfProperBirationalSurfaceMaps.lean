import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps

open Specs.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints
open Specs.SchemeFoundations.BlowupOfIdeal (blowup)
open Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals (PointBlowupSequence)
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
  (isomorphismLocusValue regularSurface)
open SchemeFoundations.FactoringThroughTargetPointBlowup (factorsThroughPointBlowup)
open SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (exceptionalSet_finite)

open private blowup_isProper closedPoint_ne_generic surjective_of_proper_dominant
  pointBlowup_lift_proper_birational mem_exceptional_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
open private map_genericPoint isOpen_isomorphismLocus
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open private pointBlowup_localization isIso_stalkMap_localBlowup
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
open private parameters_exist from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints

private def contractedPoints {X Y : Scheme.{u}} (f : X ⟶ Y) : Set X :=
  {x | ¬ IsClosed ({x} : Set X) ∧ IsClosed ({f x} : Set Y)}

private theorem isClosed_image_singleton {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {x : X} (hx : IsClosed ({x} : Set X)) : IsClosed ({f x} : Set Y) := by
  simpa only [Set.image_singleton] using f.isClosedMap _ hx

private theorem closed_of_closed_image_of_mem_isomorphismLocus {X Y : Scheme.{u}}
    (f : X ⟶ Y) {x : X} (hx : IsClosed ({f x} : Set Y))
    (hf : f x ∈ isomorphismLocusValue f) : IsClosed ({x} : Set X) := by
  obtain ⟨U, hxU, hU⟩ := hf
  rw [← closure_subset_iff_isClosed]
  intro z hz
  have hzEq : f z = f x :=
    (specializes_iff_mem_closure.mpr hz |>.map f.continuous).mem_closed hx (Set.mem_singleton _)
  let x' : f ⁻¹ᵁ U := ⟨x, hxU⟩
  let z' : f ⁻¹ᵁ U := ⟨z, by
    change f z ∈ U
    rwa [hzEq]⟩
  have he : (f ∣_ U) z' = (f ∣_ U) x' := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe f U z').trans
      (hzEq.trans (morphismRestrict_base_coe f U x').symm)
  exact Set.mem_singleton_iff.mpr
    (congrArg Subtype.val ((f ∣_ U).homeomorph.injective he))

private theorem lt_of_specializes_ne {X : Scheme.{u}} {a b : X} (h : b ⤳ a)
    (hne : a ≠ b) : a < b :=
  lt_of_le_not_ge (Scheme.le_iff_specializes.mpr h) fun h' =>
    hne ((Scheme.le_iff_specializes.mp h').antisymm h).eq

/-- On an integral Noetherian surface the nonclosed points of a proper closed
subset are among the generic points of its finitely many irreducible components. -/
private theorem finite_nonclosed_points {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (hdim : topologicalKrullDim X = 2) {C : Set X} (hC : IsClosed C)
    (hgen : genericPoint X ∉ C) :
    {x ∈ C | ¬ IsClosed ({x} : Set X)}.Finite := by
  classical
  obtain ⟨S, hS, hclosed, hirred, hUnion⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hC
  let : Finite S := Set.finite_coe_iff.mpr hS
  let gen (D : S) : X := (QuasiSober.sober (hirred D D.2) (hclosed D D.2)).choose
  have hgenD (D : S) : IsGenericPoint (gen D) (D : Set X) :=
    (QuasiSober.sober (hirred D D.2) (hclosed D D.2)).choose_spec
  refine (Set.finite_range gen).subset ?_
  rintro x ⟨hxC, hx⟩
  rw [hUnion] at hxC
  obtain ⟨D, hDS, hxD⟩ := Set.mem_sUnion.mp hxC
  let d : X := gen ⟨D, hDS⟩
  refine ⟨⟨D, hDS⟩, ?_⟩
  by_contra hdx
  have hdC : d ∈ C := hUnion.symm ▸ Set.mem_sUnion_of_mem (hgenD ⟨D, hDS⟩).mem hDS
  have hdgen : d < genericPoint X := by
    refine lt_of_specializes_ne (genericPoint_specializes d) ?_
    intro h
    exact hgen (h ▸ hdC)
  have hxd : x < d :=
    lt_of_specializes_ne ((hgenD ⟨D, hDS⟩).specializes hxD) (Ne.symm hdx)
  rw [← closure_subset_iff_isClosed] at hx
  obtain ⟨w, hw, hwx⟩ := Set.not_subset.mp hx
  have hwx' : w < x := lt_of_specializes_ne (specializes_iff_mem_closure.mpr hw)
    (fun h => hwx (Set.mem_singleton_iff.mpr h))
  have hdim' : Order.krullDim X = 2 :=
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm.trans hdim
  have hbound : Order.coheight w ≤ (2 : ℕ∞) := by
    have hw := Order.coheight_le_krullDim w
    rw [hdim'] at hw
    exact WithBot.coe_le_coe.mp hw
  have hlong : (3 : ℕ∞) ≤ Order.coheight w := by
    calc
      (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
      _ ≤ Order.coheight (genericPoint X) + 1 + 1 + 1 := by gcongr; exact zero_le
      _ ≤ Order.coheight d + 1 + 1 := by gcongr; exact Order.coheight_add_one_le hdgen
      _ ≤ Order.coheight x + 1 := by gcongr; exact Order.coheight_add_one_le hxd
      _ ≤ Order.coheight w := Order.coheight_add_one_le hwx'
  exact (by norm_num : ¬ (3 : ℕ∞) ≤ 2) (hlong.trans hbound)

private theorem contractedPoints_finite {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint X))]
    (hX : regularSurface X) (hY : regularSurface Y) : (contractedPoints f).Finite := by
  let C := f ⁻¹' (isomorphismLocusValue f)ᶜ
  have hC : IsClosed C := (isOpen_isomorphismLocus f).isClosed_compl.preimage f.continuous
  have hgen : genericPoint X ∉ C := by
    intro h
    change f (genericPoint X) ∉ isomorphismLocusValue f at h
    rw [map_genericPoint f] at h
    have hc := (exceptionalSet_finite f hX hY).2 _ h
    exact closedPoint_ne_generic hY hc.1 rfl
  refine (finite_nonclosed_points hX.1 hC hgen).subset ?_
  rintro x ⟨hx, hy⟩
  exact ⟨fun hf => hx (closed_of_closed_image_of_mem_isomorphismLocus f hy hf), hx⟩

/-- A chart of the exceptional projective line supplies a nonclosed point
of the blowup above its center. -/
private theorem exists_nonclosed_point_over_center {Y : Scheme.{u}} {y : Y}
    (hy : IsClosed ({y} : Set Y)) (hreg : IsRegularLocalRing (Y.presheaf.stalk y))
    (hdim : ringKrullDim (Y.presheaf.stalk y) = 2) :
    ∃ z : (blowup Y (pointIdeal Y y)).left,
      (blowup Y (pointIdeal Y y)).hom z = y ∧
        ¬ IsClosed ({z} : Set (blowup Y (pointIdeal Y y)).left) := by
  let A := Y.presheaf.stalk y
  let : IsRegularLocalRing A := hreg
  obtain ⟨a, ha⟩ := parameters_exist hdim
  obtain ⟨C, -⟩ := SchemeFoundations.BlowingUpRegularSurfacePoints.pointCharts A hdim a ha
  obtain ⟨-, ⟨D⟩⟩ := SchemeFoundations.BlowingUpRegularSurfacePoints.exceptional A hdim a ha C
  obtain ⟨s, hs⟩ := pointBlowup_localization hy
  have : IsPreimmersion s := (isIso_stalkMap_localBlowup hs).1
  let h := D.immersion false ≫ eι A ≫ s
  let p : Spec (CommRingCat.of (Polynomial (k A))) :=
    ⟨⊥, inferInstance⟩
  let q : Spec (CommRingCat.of (Polynomial (k A))) :=
    ⟨RingHom.ker Polynomial.constantCoeff, RingHom.ker_isPrime _⟩
  have hpq : p ⤳ q := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  have hne : q ≠ p := by
    intro he
    have hm : (Polynomial.X : Polynomial (k A)) ∈ q.asIdeal := by
      change Polynomial.constantCoeff Polynomial.X = 0
      simp
    rw [he] at hm
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hm)
  refine ⟨h p, ?_, ?_⟩
  · let w := eι A (D.immersion false p)
    have hw : w ∈ (exceptionalIdeal A).support := by
      change w ∈ ((exceptionalIdeal A).support : Set (Z A))
      rw [← (exceptionalIdeal A).range_subschemeι]
      exact ⟨_, rfl⟩
    change ((s ≫ (blowup Y (pointIdeal Y y)).hom) w) = y
    rw [hs.w, Scheme.Hom.comp_apply, (mem_exceptional_iff w).mp hw,
      Scheme.fromSpecStalk_closedPoint]
  · intro hc
    have he : h q ∈ ({h p} : Set _) :=
      (hpq.map h.continuous).mem_closed hc (Set.mem_singleton _)
    exact hne (h.isEmbedding.injective (Set.mem_singleton_iff.mp he))

private theorem contractedPoints_strictSubset {X Y W : Scheme.{u}}
    (g : X ⟶ W) (b : W ⟶ Y) [IsProper g] [IsDominant g] [IsProper b]
    {y : Y} (hy : IsClosed ({y} : Set Y))
    {z : W} (hz : b z = y) (hz' : ¬ IsClosed ({z} : Set W)) :
    contractedPoints g ⊂ contractedPoints (g ≫ b) := by
  apply Set.ssubset_iff_exists.mpr
  refine ⟨fun x hx => ⟨hx.1, isClosed_image_singleton b hx.2⟩, ?_⟩
  obtain ⟨x, hx⟩ := surjective_of_proper_dominant g z
  refine ⟨x, ⟨?_, ?_⟩, fun hc => hz' (hx ▸ hc.2)⟩
  · exact fun hc => hz' (hx ▸ isClosed_image_singleton g hc)
  · simpa only [Scheme.Hom.comp_apply, hx, hz] using hy

private theorem prepend_pointBlowups {Y Z W : Scheme.{u}} {b : Z ⟶ Y} {f : W ⟶ Z}
    {m n : ℕ} (hb : PointBlowupSequence Y Set.univ Z b m)
    (hf : PointBlowupSequence Z Set.univ W f n) :
    PointBlowupSequence Y Set.univ W (f ≫ b) (m + n) := by
  induction hf with
  | nil => simpa only [Category.id_comp, Nat.add_zero] using hb
  | snoc prev p hp _ hint hnoeth hreg hdim ih =>
      simpa only [Category.assoc, Nat.add_assoc] using
        ih.snoc p hp (Set.mem_univ _) hint hnoeth hreg hdim

private theorem factor_of_ncard (m : ℕ) :
    ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
      (f : X ⟶ Y) [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint X))],
      regularSurface X → regularSurface Y → (contractedPoints f).ncard = m →
      ∃ (Z : Scheme.{u}) (b : Z ⟶ Y) (n : ℕ) (e : X ≅ Z),
        PointBlowupSequence Y Set.univ Z b n ∧ e.hom ≫ b = f := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro X Y _ _ _ _ f _ _ _ hX hY hm
      by_cases hall : ∀ y : Y, y ∈ isomorphismLocusValue f
      · have : IsIso f :=
          IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
            (P := MorphismProperty.isomorphisms Scheme) hall
        exact ⟨Y, 𝟙 Y, 0, asIso f, .nil, Category.comp_id f⟩
      · obtain ⟨y, hy⟩ := not_forall.mp hall
        obtain ⟨hyClosed, hyCodim⟩ := (exceptionalSet_finite f hX hY).2 y hy
        have hyDim : ringKrullDim (Y.presheaf.stalk y) = 2 := by
          rw [ringKrullDim_stalk_eq_coheight, hyCodim]
          rfl
        let W := (blowup Y (pointIdeal Y y)).left
        let b : W ⟶ Y := (blowup Y (pointIdeal Y y)).hom
        obtain ⟨hint, hnoeth, hreg, hdim⟩ :=
          (SchemeFoundations.BlowingUpRegularSurfacePoints.globalSurface Y hY.2 hY.1 y hyClosed).1 hyDim
        let : IsIntegral W := hint
        let : IsNoetherian W := hnoeth
        have hb : PointBlowupSequence Y Set.univ W b 1 := by
          simpa only [Category.comp_id] using
            (PointBlowupSequence.nil (X := Y) (S := Set.univ)).snoc
              y hyClosed (Set.mem_univ _) hint hnoeth hreg hdim
        obtain ⟨g, hg⟩ := factorsThroughPointBlowup f hX hY y hy
        change g ≫ b = f at hg
        have : IsProper (g ≫ b) := hg.symm ▸ inferInstanceAs (IsProper f)
        have : IsDominant (g ≫ b) := hg.symm ▸ inferInstanceAs (IsDominant f)
        have : IsIso ((g ≫ b).stalkMap (genericPoint X)) :=
          hg.symm ▸ inferInstanceAs (IsIso (f.stalkMap (genericPoint X)))
        obtain ⟨hproper, hdom, hiso⟩ := pointBlowup_lift_proper_birational hY hyClosed g
        let : IsProper g := hproper
        let : IsDominant g := hdom
        let : IsIso (g.stalkMap (genericPoint X)) := hiso
        let : IsProper b := blowup_isProper Y _
        obtain ⟨z, hz, hz'⟩ := exists_nonclosed_point_over_center hyClosed (hY.2 y) hyDim
        have hlt := contractedPoints_strictSubset g b hyClosed hz hz'
        rw [hg] at hlt
        have hcard := Set.ncard_lt_ncard hlt (contractedPoints_finite f hX hY)
        rw [hm] at hcard
        obtain ⟨T, c, n, e, hc, he⟩ :=
          ih _ hcard g hX ⟨hdim, hreg⟩ rfl
        exact ⟨T, c ≫ b, 1 + n, e, prepend_pointBlowups hb hc, by
          rw [← Category.assoc, he, hg]⟩

theorem factorsAsPointBlowups : FactorsAsPointBlowups.{u} := by
  intro X Y _ _ _ _ f _ _ _ hX hY
  exact factor_of_ncard _ f hX hY rfl

end SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps
