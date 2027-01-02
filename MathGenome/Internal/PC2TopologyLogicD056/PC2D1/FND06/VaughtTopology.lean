import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.VaughtTopology
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Vaught

namespace PC2D1.FND06.Vaught
open Set TopologicalSpace Filter
open scoped Topology symmDiff
universe u v
variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [MulAction G X] {D : Set (Set G)} {B : Set (Set X)}

set_option linter.unusedSectionVars false

private lemma monoT {U V : Set G} {A : Set X} (h : U ⊆ V) : T U A ⊆ T V A :=
  fun _ hx hm => hx (hm.mono (inter_subset_inter_right _ h))

private lemma witness {s : Set G} {P : G → Prop} (h : ¬ IsMeagre s)
    (hp : ∀ᶠ g in residual G, P g) : ∃ g ∈ s, P g := by
  by_contra! hn
  exact h (show IsMeagre s from hp.mono fun g hg hs => hn g hs hg)

private lemma typical (dc : D.Countable) (db : IsTopologicalBasis D) (x : X) (A : Set X) :
    ∀ᶠ g : G in residual G, g • x ∈ A → ∀ U : Set G, IsOpen U → g ∈ U → x ∈ T U A := by
  have aux : ∀ᶠ g : G in residual G, ∀ W ∈ D, g • x ∈ A → g ∈ W → x ∈ T W A := by
    apply (eventually_countable_ball dc).2
    intro W _
    by_cases h : IsMeagre ({g : G | g • x ∈ A} ∩ W)
    · exact (show ∀ᶠ g in residual G, g ∉ ({g : G | g • x ∈ A} ∩ W) from h).mono
        fun g hg ha hw => (hg ⟨ha, hw⟩).elim
    exact Eventually.of_forall fun _ _ _ => h
  refine aux.mono fun g hg ha U ho hu => ?_
  obtain ⟨W, hw, hgw, sub⟩ := db.exists_subset_of_mem_open hu ho
  exact monoT sub (hg W hw ha hgw)

private lemma many (dc : D.Countable) (db : IsTopologicalBasis D) (bc : B.Countable)
    (x : X) : ∀ᶠ g : G in residual G, g • x ∈ good G B := by
  apply (eventually_countable_ball bc).2
  intro A _
  refine (typical dc db x A).mono fun g hg ha U ho hu => (translate U A g x).1.mpr ?_
  exact hg ha _ ((Homeomorph.mulRight g).isOpenMap _ ho) ⟨1, hu, one_mul g⟩

private lemma openT (dc : D.Countable) (db : IsTopologicalBasis D)
    (U : Set G) (ho : IsOpen U) (A : Set X) (ha : A ∈ B) :
    @IsOpen X (generateFrom (generators D B)) (T U A) := by
  let := generateFrom (generators D B)
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨g, hg, ht⟩ := witness hx (typical dc db x A)
  obtain ⟨W, hw, hgw, sub⟩ := db.exists_subset_of_mem_open hg.2 ho
  exact ⟨T W A, monoT sub, isOpen_generateFrom_of_mem ⟨W, hw, A, ha, rfl⟩,
    ht hg.1 W (db.isOpen hw) hgw⟩

private lemma rect {U : Set G} (ho : IsOpen U) {g h : G} (hgh : g * h⁻¹ ∈ U) :
    ∃ W H : Set G, IsOpen W ∧ IsOpen H ∧ g ∈ W ∧ h ∈ H ∧
      ∀ k ∈ H, W ⊆ (· * k) '' U := by
  obtain ⟨W,H,hw,hh,hg,hk,sub⟩ := isOpen_prod_iff.mp
    (ho.preimage (continuous_fst.mul continuous_snd.inv)) g h hgh
  exact ⟨W,H,hw,hh,hg,hk, fun k hkk w hww =>
    ⟨w * k⁻¹, sub (a := (w,k)) ⟨hww,hkk⟩, inv_mul_cancel_right w k⟩⟩

private lemma action (dc : D.Countable) (db : IsTopologicalBasis D) (B : Set (Set X)) :
    @ContinuousSMul G X _ _ (generateFrom (generators D B)) := by
  let := generateFrom (generators D B)
  constructor
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U,hu,A,ha,rfl⟩
  apply isOpen_prod_iff.mpr
  intro h x hx
  have ht := (translate U A h x).1.mp hx
  obtain ⟨g, ⟨hg,u,hu',rfl⟩, hp⟩ := witness ht (typical dc db x A)
  obtain ⟨W,H,hw,hh,hw',hh',sub⟩ := rect (db.isOpen hu)
    (g := u * h) (h := h) (by simpa)
  refine ⟨H,T W A,hh,openT dc db W hw A ha,hh',hp hg W hw hw', ?_⟩
  exact fun ⟨k,y⟩ hy => (translate U A k y).1.mpr (monoT (sub k hy.1) hy.2)


private lemma patch {s U : Set G} (hs : BaireMeasurableSet s) (ho : IsOpen U)
    (hn : ¬ IsMeagre (s ∩ U)) :
    ∃ V : Set G, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ IsMeagre (sᶜ ∩ V) := by
  obtain ⟨O,hop,he⟩ := (baire_iff_open_symmDiff s).mp hs
  refine ⟨O ∩ U,hop.inter ho,?_,inter_subset_right,he.mono ?_⟩
  · by_contra h
    exact hn (he.mono fun g hg => mem_symmDiff.mpr
      (.inl ⟨hg.1,fun hg' => h ⟨g,hg',hg.2⟩⟩))
  · exact fun g hg => mem_symmDiff.mpr (.inr ⟨hg.2.1,hg.1⟩)

private lemma thick {s U : Set G} (ho : IsOpen U) (hne : U.Nonempty)
    (hm : IsMeagre (sᶜ ∩ U)) : ¬ IsMeagre (s ∩ U) := by
  intro h
  apply not_isMeagre_of_isOpen ho hne
  apply (hm.union h).mono
  intro g hg
  by_cases hs : g ∈ s
  · exact .inr ⟨hs,hg⟩
  · exact .inl ⟨hs,hg⟩

private lemma monoS {U V : Set G} {A : Set X} (h : U ⊆ V) : S V A ⊆ S U A :=
  fun _ hx ht => hx (monoT h ht)

private lemma sep [MeasurableSpace G] [BorelSpace G] (dc : D.Countable) (db : IsTopologicalBasis D) (bc : B.Countable)
    (bp : ∀ A ∈ B, ∀ x : X, MeasurableSet {g : G | g • x ∈ A})
    (dist : ∀ x y : X, x ≠ y → ∃ A ∈ B, x ∈ A ∧ y ∉ A) :
    @T1Space X (generateFrom (generators D B)) := by
  let := generateFrom (generators D B)
  apply t1Space_iff_exists_open.mpr
  intro x y hxy
  let P := fun A : Set X => {g : G | g • x ∈ A ∧ g • y ∉ A}
  have hn : ¬ IsMeagre (⋃ A ∈ B, P A) := by
    intro hm
    apply not_isMeagre_of_isOpen (isOpen_univ (X := G)) univ_nonempty
    refine hm.mono fun g _ => ?_
    obtain ⟨A,ha,hx,hy⟩ := dist _ _ ((MulAction.injective g).ne hxy)
    exact mem_biUnion ha (show g ∈ P A from ⟨hx,hy⟩)
  obtain ⟨A,ha,hp⟩ := exists_of_not_isMeagre_biUnion bc hn
  have hm : MeasurableSet (P A) := (bp A ha x).inter (bp A ha y).compl
  obtain ⟨V,ho,hv,_,he⟩ := patch hm.baireMeasurableSet isOpen_univ (by simpa using hp)
  refine ⟨T V A,openT dc db V ho A ha,?_,?_⟩
  · apply thick ho hv
    apply he.mono
    intro g hg
    exact ⟨fun h => hg.1 h.1,hg.2⟩
  · intro hy
    apply hy
    apply he.mono
    intro g hg
    exact ⟨fun h => h.2 hg.1,hg.2⟩

private lemma regular (dc : D.Countable) (db : IsTopologicalBasis D)
    (bp : ∀ A ∈ B, ∀ x : X, BaireMeasurableSet {g : G | g • x ∈ A})
    (cp : ∀ A ∈ B, Aᶜ ∈ B) (st : ∀ W ∈ D, ∀ A ∈ B, S W A ∈ B) :
    @RegularSpace X (generateFrom (generators D B)) := by
  let := generateFrom (generators D B)
  apply (regularSpace_generateFrom (s := generators D B) rfl).mpr
  rintro _ ⟨U,hu,A,ha,rfl⟩ x hx
  obtain ⟨V,hv,⟨g,hg⟩,vu,he⟩ := patch (bp A ha x) (db.isOpen hu) hx
  have hsv : x ∈ S V A := fun h => h he
  obtain ⟨O,L,ho,hl,hgo,hl1,mul⟩ := isOpen_prod_iff.mp
    (hv.preimage (continuous_fst.mul continuous_snd)) g 1 (by simpa using hg)
  obtain ⟨W,hw,hgw,wo⟩ := db.exists_subset_of_mem_open hgo ho
  obtain ⟨K,M,hk,hm,hgk,hm1,sub⟩ := rect (db.isOpen hw)
    (g := g) (h := 1) (by simpa using hgw)
  let H := L ∩ M
  have hh : IsOpen H := hl.inter hm
  have near : x ∈ T H (S W A) := by
    intro h
    apply not_isMeagre_of_isOpen hh ⟨1,hl1,hm1⟩
    apply h.mono
    intro k hkk
    refine ⟨(translate W A k x).2.mpr (monoS ?_ hsv),hkk⟩
    rintro _ ⟨w,hw',rfl⟩
    exact mul (a := (w,k)) ⟨wo hw',hkk.1⟩
  have incl : T H (S W A) ⊆ S K A := by
    intro z hz
    obtain ⟨k,⟨hz',hk'⟩,_⟩ := witness hz (Eventually.of_forall fun _ => trivial)
    exact monoS (sub k hk'.2) ((translate W A k z).2.mp hz')
  have ku : K ⊆ U := by
    intro w hw'
    obtain ⟨a,haw,rfl⟩ := sub 1 hm1 hw'
    exact vu (mul (a := (a,1)) ⟨wo haw,hl1⟩)
  have sk : S K A ⊆ T U A := by
    intro z hz
    apply monoT ku
    exact thick hk ⟨g,hgk⟩ (not_not.mp hz)
  apply disjoint_of_disjoint_of_mem (s := T K Aᶜ) (t := T H (S W A))
  · exact Set.disjoint_left.mpr fun _ h h' => incl h' h
  · exact (openT dc db K hk _ (cp A ha)).mem_nhdsSet.mpr
      fun z hz => Classical.byContradiction fun h => hz (sk h)
  · exact (openT dc db H hh _ (st W hw A ha)).mem_nhds near


private lemma imageEq (dc : D.Countable) (db : IsTopologicalBasis D) (bc : B.Countable)
    (V : Set G) (hv : IsOpen V) (A : Set X) (ha : A ∈ B) :
    image2 (fun g : G => fun x : X => g • x) V (A ∩ good G B) = T (Inv.inv '' V) A := by
  ext x
  constructor
  · rintro ⟨g,hg,y,⟨hy,hy'⟩,rfl⟩
    apply (translate _ _ g y).1.mpr
    exact hy' A ha hy _ ((Homeomorph.mulRight g).isOpenMap _
      ((Homeomorph.inv G).isOpenMap _ hv)) ⟨g⁻¹,⟨g,hg,rfl⟩,inv_mul_cancel g⟩
  · intro hx
    obtain ⟨g,⟨hg,k,hk,rfl⟩,hy⟩ := witness hx (many dc db bc x)
    exact ⟨k,hk,k⁻¹ • x,⟨hg,hy⟩,smul_inv_smul k x⟩

private lemma gd [TopologicalSpace X] (dc : D.Countable) (db : IsTopologicalBasis D)
    (bc : B.Countable) (cl : ∀ A ∈ B, IsClopen A)
    (tr : ∀ U ∈ D, ∀ A ∈ B, T U A ∈ B) : IsGδ (good G B) := by
  let E := {U ∈ D | (1 : G) ∈ U}
  have eq : good G B = ⋂ A ∈ B, ⋂ U ∈ E, (Aᶜ ∪ T U A) := by
    ext x
    simp only [mem_iInter]
    constructor
    · intro hx A ha U hu
      by_cases h : x ∈ A
      · exact .inr (hx A ha h U (db.isOpen hu.1) hu.2)
      · exact .inl h
    · intro hx A ha h U ho hu
      obtain ⟨W,hw,h1,sub⟩ := db.exists_subset_of_mem_open hu ho
      exact monoT sub ((hx A ha W ⟨hw,h1⟩).resolve_left fun hn => hn h)
  rw [eq]
  exact IsGδ.biInter bc fun A ha => IsGδ.biInter (dc.mono (show E ⊆ D from fun _ h => h.1))
    fun U hu => ((cl A ha).isClosed.isOpen_compl.union (cl _ (tr U hu.1 A ha)).isOpen).isGδ


theorem topology : Expected.topology.{u,v} := by
  intro G X grp tg topg pg mg bg mx τ px bx act ha D B dc db bc bb cl cp tr
  let Y := good G B
  have le : τ ≤ generateFrom (generators D B) := by
    apply le_generateFrom_iff_subset_isOpen.mpr
    rintro _ ⟨U,hu,A,hA,rfl⟩
    exact (cl _ (tr U hu A hA).1).isOpen
  have bp (A) (hA : A ∈ B) (x : X) : MeasurableSet {g : G | g • x ∈ A} :=
    (ha.comp (measurable_id.prodMk (measurable_const (a := x)))) (cl A hA).isOpen.measurableSet
  have ca := action dc db B
  have im := imageEq dc db bc
  refine ⟨le,openT dc db,@SecondCountableTopology.mk X (generateFrom (generators D B)) ⟨generators D B,?_,rfl⟩,sep dc db bc bp ?_,
    regular dc db (fun A h x => (bp A h x).baireMeasurableSet) cp
      (fun W hw A h => (tr W hw A h).2),ca,gd dc db bc cl
      (fun W hw A h => (tr W hw A h).1),many dc db bc,im,?_,?_,?_⟩
  · apply (dc.image2 bc (fun U A => T U A)).mono
    rintro _ ⟨U,hu,A,hA,rfl⟩
    exact ⟨U,hu,A,hA,rfl⟩
  · intro x y h
    obtain ⟨A,hA,hx,sub⟩ := bb.exists_subset_of_mem_open
      (show x ∈ ({y} : Set X)ᶜ from h) isClosed_singleton.isOpen_compl
    exact ⟨A,hA,hx,fun hy => sub hy rfl⟩
  · have c : @Continuous (G × Y) X _ (generateFrom (generators D B)) (fun p => (p.2 : X)) :=
      @Continuous.comp _ _ _ _ τ (generateFrom (generators D B)) _ _ (continuous_id_of_le le) (continuous_subtype_val.comp continuous_snd)
    exact @Continuous.comp _ _ _ _ (@instTopologicalSpaceProd G X tg (generateFrom (generators D B))) (generateFrom (generators D B)) _ _ ca.continuous_smul
      (@Continuous.prodMk G X (G × Y) tg (generateFrom (generators D B)) _ _ _ continuous_fst c)
  · intro x
    obtain ⟨g,_,hg⟩ := witness (not_isMeagre_of_isOpen isOpen_univ univ_nonempty) (many dc db bc x)
    exact ⟨(g⁻¹,⟨g • x,hg⟩),inv_smul_smul g x⟩
  · have basis := db.prod (bb.induced (Subtype.val : Y → X))
    apply (@IsTopologicalBasis.isOpenMap_iff _ X _ (generateFrom (generators D B)) _ basis _).mpr
    rintro _ ⟨V,hv,_,⟨A,hA,rfl⟩,rfl⟩
    have eq : (fun p : G × Y => p.1 • (p.2 : X)) '' (V ×ˢ (Subtype.val ⁻¹' A)) =
        image2 (fun g : G => fun x : X => g • x) V (A ∩ Y) := by
      ext x
      constructor
      · rintro ⟨⟨g,y⟩,⟨hg,hy⟩,rfl⟩
        exact ⟨g,hg,y,⟨hy,y.property⟩,rfl⟩
      · rintro ⟨g,hg,y,⟨hy,hy'⟩,rfl⟩
        exact ⟨(g,⟨y,hy'⟩),⟨hg,hy⟩,rfl⟩
    rw [eq,im V (db.isOpen hv) A hA]
    exact openT dc db _ ((Homeomorph.inv G).isOpenMap _ (db.isOpen hv)) A hA

end PC2D1.FND06.Vaught
