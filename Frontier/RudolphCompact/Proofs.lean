module

public import Frontier.RudolphCompact.Statements
public import Frontier.RudolphZZSpace.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCompact
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphSmooth Set Topology Filter
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G}

private def delta (W : FiberBundleCore X X G) (y : W.TotalSpace × W.TotalSpace) : G :=
  (show G from y.2.snd) - (show G from y.1.snd)

private lemma take (y z : W.TotalSpace) (h : W.proj y = W.proj z) :
    deck W (delta W (y,z)) y = z := by
  obtain ⟨a,g⟩ := y
  obtain ⟨b,k⟩ := z
  change a = b at h
  subst b
  change G at g k
  exact congrArg (fun j : G => (⟨a,j⟩ : W.TotalSpace)) (sub_add_cancel k g)

private lemma move (g : G) (y : W.TotalSpace) : delta W (y,deck W g y) = g := by
  exact add_sub_cancel_right g (show G from y.snd)

theorem proper : Proper_Stmt := by
  intro X G _ _ _ _ _ x π W r L hL
  let P := (L ×ˢ L) ∩ {y : W.TotalSpace × W.TotalSpace | W.proj y.1 = W.proj y.2}
  have hc : IsCompact P := (hL.prod hL).inter_right
    (isClosed_eq (r.cover.continuous.comp continuous_fst) (r.cover.continuous.comp continuous_snd))
  have hd : ContinuousOn (delta W) P := by
    intro y hy
    let g := delta W y
    obtain ⟨e,he,hp⟩ := r.cover.isLocalHomeomorph y.2
    have hge : deck W g y.1 ∈ e.source := by rw [show deck W g y.1 = y.2 from take _ _ hy.2]; exact he
    refine (continuousAt_const (y := g)).continuousWithinAt.congr_of_eventuallyEq ?_ rfl
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [((r.acts g).comp continuous_fst).continuousAt (e.open_source.mem_nhds hge),
      continuous_snd.continuousAt (e.open_source.mem_nhds he)] with z hz hz' hP
    have h : deck W g z.1 = z.2 := by
      apply e.injOn hz hz'
      rw [← hp]
      exact hP.2
    change delta W (z.1,z.2) = g
    rw [← h,move]
  apply (hc.image_of_continuousOn hd).finite_of_discrete.subset
  rintro g ⟨y,hy,hg⟩
  exact ⟨(y,deck W g y),⟨⟨hy,hg⟩,rfl⟩,move g y⟩

theorem lift : Lift_Stmt := by
  intro X G _ _ _ x π W r H h₀
  let F : C(I × W.TotalSpace,X) :=
    ⟨fun z => H (z.1,W.proj z.2),
      H.continuous.comp (continuous_fst.prodMk (r.cover.continuous.comp continuous_snd))⟩
  have z : ∀ y, F (0,y) = W.proj (ContinuousMap.id _ y) := fun y => h₀ _
  let J := r.cover.liftHomotopy F _ z
  have eq (t : I) (y : W.TotalSpace) : W.proj (J (t,y)) = H (t,W.proj y) :=
    congrFun (r.cover.liftHomotopy_lifts F _ z) (t,y)
  have start (y) : J (0,y) = y := r.cover.liftHomotopy_zero F _ z y
  have equiv (g : G) (y : W.TotalSpace) : deck W g (J (1,y)) = J (1,deck W g y) := by
    have a : Continuous (fun t => deck W g (J (t,y))) := (r.acts g).comp (by fun_prop)
    have b : Continuous (fun t => J (t,deck W g y)) := by fun_prop
    refine congrFun (r.cover.eq_of_comp_eq a b ?_ 0 ?_) 1
    · exact funext fun t => (eq t y).trans (eq t (deck W g y)).symm
    · simp only [start]
  have he : W.proj ⁻¹' range (fun y => H (1,y)) = range (fun y => J (1,y)) := by
    ext y
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb⟩ := r.onto a
      subst a
      obtain ⟨g,hg,_⟩ := r.principal (J (1,b)) y ((eq 1 b).trans ha)
      exact ⟨deck W g b,(equiv g b).symm.trans hg⟩
    · rintro ⟨a,rfl⟩
      exact ⟨W.proj a,(eq 1 a).symm⟩
  rw [he]
  let _ := r.connected
  exact isPathConnected_range (by fun_prop)

/-- A relatively bounded open choice of sheets, with overlaps allowed. -/
private lemma window [T2Space X] [RegularSpace X] (r : Regular π W)
    (K : Set X) (hk : IsCompact K) :
    ∃ U L : Set W.TotalSpace, IsOpen U ∧ IsCompact L ∧ K ⊆ W.proj '' U ∧
      U ∩ W.proj ⁻¹' K ⊆ L := by
  let P (D : Set X) := ∃ U L : Set W.TotalSpace, IsOpen U ∧ IsCompact L ∧
    D ⊆ W.proj '' U ∧ U ∩ W.proj ⁻¹' K ⊆ L
  apply hk.induction_on (p := P)
  · exact ⟨∅,∅,isOpen_empty,isCompact_empty,empty_subset _,inter_subset_left⟩
  · rintro D E hde ⟨U,L,hu,hl,he,h⟩
    exact ⟨U,L,hu,hl,hde.trans he,h⟩
  · rintro D E ⟨U,L,hu,hl,hd,h⟩ ⟨V,M,hv,hm,he,k⟩
    refine ⟨U ∪ V,L ∪ M,hu.union hv,hl.union hm,?_,?_⟩
    · rw [image_union]
      exact union_subset_union hd he
    · rw [union_inter_distrib_right]
      exact union_subset_union h k
  intro b _
  obtain ⟨y,hy⟩ := r.onto b
  obtain ⟨e,he,ep⟩ := r.cover.isLocalHomeomorph y
  have hb : b ∈ e.target := by rw [← hy,ep]; exact e.map_source he
  obtain ⟨D,hd,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset (e.open_target.mem_nhds hb)
  have hi := interior_subset.trans hsub
  refine ⟨interior D,mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr hd),
    e.symm '' interior D,e.symm '' (K ∩ D),
    e.symm.isOpen_image_of_subset_source isOpen_interior hi,
    (hk.inter_right hcl).image_of_continuousOn
      (e.continuousOn_symm.mono (inter_subset_right.trans hsub)),?_,?_⟩
  · intro a ha
    exact ⟨e.symm a,⟨a,ha,rfl⟩,by rw [ep]; exact e.right_inv (hi ha)⟩
  · rintro _ ⟨⟨a,ha,rfl⟩,h⟩
    change W.proj (e.symm a) ∈ K at h
    rw [ep,e.right_inv (hi ha)] at h
    exact ⟨a,⟨h,interior_subset ha⟩,rfl⟩

private lemma compose (a b : G) (y : W.TotalSpace) :
    deck W a (deck W b y) = deck W (a+b) y := by
  obtain ⟨x,g⟩ := y
  change G at g
  exact congrArg (fun i : G => (⟨x,i⟩ : W.TotalSpace)) (add_assoc a b g).symm

theorem generate : Generate_Stmt := by
  intro X G _ _ _ _ _ _ x π W r K hk A sub conn
  obtain ⟨U,L,hu,hl,full,small⟩ := window r K hk
  let S := {g : G | ∃ y ∈ L, deck W g y ∈ L}
  let B := AddSubgroup.closure S
  refine AddGroup.fg_def.mpr ((AddSubgroup.fg_iff _).mpr ⟨S,?_,proper r L hl⟩)
  let V (s : Set G) := ⋃ g ∈ s, deck W g ⁻¹' U
  have op (s : Set G) : IsOpen (V s) := isOpen_iUnion fun g =>
    isOpen_iUnion fun _ => hu.preimage (r.acts g)
  have meets (y : W.TotalSpace) (hy : y ∈ W.proj ⁻¹' A) : ∃ g, deck W g y ∈ U := by
    obtain ⟨v,hv,hp⟩ := full (sub hy)
    obtain ⟨g,hg,_⟩ := r.principal y v hp.symm
    exact ⟨g,hg.symm ▸ hv⟩
  have cover : W.proj ⁻¹' A ⊆ V B ∪ V (↑B)ᶜ := by
    intro y hy
    obtain ⟨g,hg⟩ := meets y hy
    by_cases h : g ∈ B
    · exact Or.inl (mem_biUnion h hg)
    · exact Or.inr (mem_biUnion (show g ∈ (↑B : Set G)ᶜ from h) hg)
  obtain ⟨y,hy⟩ := conn.1
  obtain ⟨a,ha⟩ := meets y hy
  have pos : (W.proj ⁻¹' A ∩ V B).Nonempty := by
    refine ⟨deck W a y,hy,mem_biUnion B.zero_mem ?_⟩
    change deck W 0 (deck W a y) ∈ U
    rwa [compose,zero_add]
  apply top_unique
  intro g _
  change g ∈ B
  by_contra h
  have neg : (W.proj ⁻¹' A ∩ V (↑B)ᶜ).Nonempty := by
    refine ⟨deck W (-g+a) y,hy,mem_biUnion (show g ∈ (↑B : Set G)ᶜ from h) ?_⟩
    change deck W g (deck W (-g+a) y) ∈ U
    rwa [compose,add_neg_cancel_left]
  obtain ⟨z,hz,z₁,z₂⟩ := conn.2 _ _ (op _) (op _) cover pos neg
  obtain ⟨b,hb,tb⟩ := mem_iUnion₂.mp z₁
  obtain ⟨c,hc,tc⟩ := mem_iUnion₂.mp z₂
  have rel : c - b ∈ B := by
    apply AddSubgroup.subset_closure
    refine ⟨deck W b z,small ⟨tb,sub hz⟩,?_⟩
    rw [compose,sub_add_cancel]
    exact small ⟨tc,sub hz⟩
  exact hc ((sub_add_cancel c b) ▸ B.add_mem rel hb)

theorem disk : Disk_Stmt := by
  intro k d h c x
  let _ : TopologicalSpace (Travel x) := ⊥
  let _ : DiscreteTopology (Travel x) := discreteTopology_bot _
  obtain ⟨W,r⟩ := covering k d h x (AddMonoidHom.id (Travel x)) Function.surjective_id
  obtain ⟨H,h₀,K,hk,hi⟩ := c
  refine generate r K hk _ ?_ (lift r H h₀).isConnected
  rintro _ ⟨y,rfl⟩
  exact hi y

end
end Frontier.RudolphCompact
