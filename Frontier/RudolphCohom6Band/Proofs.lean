module

public import Frontier.RudolphCohom6Band.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Band

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Frontier.RudolphCohom6Collar Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic
  Frontier.RudolphCaps5Open Frontier.RudolphCohom6Restrict Filter

/- Adapt the split deformation of Caps5Open to one section with relative and landing laws. -/
theorem retract : Retract_Stmt := by
  classical
  intro Y B _ _ _ _ e inj cl
  let m : Radial := ⟨1/3,by norm_num⟩
  have lo : RudolphBookCyclic.inner < m := by change (1:ℝ)/4 < 1/3; norm_num
  have hi : m < outerRim := by change (1:ℝ)/3 < 1/2; norm_num
  let U := (range (fun b => e (b,m)))ᶜ
  let π : I × ↥U → Y := fun p => p.2.val
  have cπ : Continuous π := by unfold π; fun_prop
  let core := π ⁻¹' remainder e
  let band := π ⁻¹' range e
  have hcore : IsClosed core := cl.preimage cπ
  have hband : IsClosed band := (isCompact_range e.continuous).isClosed.preimage cπ
  have whole : core ∪ band = univ := by
    apply Set.eq_univ_of_forall
    intro p
    by_cases h : p ∈ core
    · exact Or.inl h
    change ¬ ¬ ∃ b r, r ≠ RudolphBookCyclic.inner ∧ r ≠ outerRim ∧ e (b,r) = π p at h
    obtain ⟨b,r,_,_,eq⟩ := not_not.mp h
    exact Or.inr ⟨(b,r),eq⟩
  let inv := (e.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph
  let coord : ↥band → B × Radial := fun u => inv.symm ⟨π u.val,u.property⟩
  have ce : Continuous coord :=
    inv.symm.continuous.comp ((cπ.comp continuous_subtype_val).subtype_mk _)
  have eq (u : ↥band) : e (coord u) = π u.val :=
    congrArg Subtype.val (inv.apply_symm_apply _)
  let side : ↥band → Radial := fun u =>
    if (coord u).2 < m then RudolphBookCyclic.inner else outerRim
  have cs : Continuous side := by
    apply continuous_iff_continuousAt.mpr
    intro u
    rcases lt_trichotomy (coord u).2 m with a|a|a
    · apply (continuousAt_const (y := RudolphBookCyclic.inner)).congr_of_eventuallyEq
      filter_upwards [ce.snd.continuousAt.eventually (gt_mem_nhds a)] with v hv
      exact ite_eq_left hv
    · apply (u.val.2.property _).elim
      exact ⟨(coord u).1,by rw [← a]; exact eq u⟩
    apply (continuousAt_const (y := outerRim)).congr_of_eventuallyEq
    filter_upwards [ce.snd.continuousAt.eventually (lt_mem_nhds a)] with v hv
    exact ite_eq_right (not_lt_of_ge (le_of_lt hv))
  let move : ↥band → Y := fun u =>
    e ((coord u).1, Set.Icc.convexComb (coord u).2 (side u) u.val.1)
  have cm : Continuous move := by
    unfold move Set.Icc.convexComb
    fun_prop
  have overlap (u : ↥band) (h : u.val ∈ core) : move u = π u.val := by
    have same : side u = (coord u).2 := by
      by_cases a : (coord u).2 = RudolphBookCyclic.inner
      · unfold side
        rw [a,ite_eq_left lo]
      have b : (coord u).2 = outerRim := by
        by_contra b
        exact h ⟨_,_,a,b,eq u⟩
      unfold side
      rw [b,ite_eq_right hi.not_gt]
    unfold move
    rw [same,Set.Icc.convexComb_eq]
    exact eq u
  let moveAll : I × ↥U → Y := fun p =>
    if h : p ∈ band then move ⟨p,h⟩ else π p
  have onBand (p) (h : p ∈ band) : moveAll p = move ⟨p,h⟩ := dite_eq_left h
  have onCore : Set.EqOn moveAll π core := by
    intro p h
    by_cases b : p ∈ band
    · exact (onBand _ b).trans (overlap _ h)
    exact dite_eq_right b
  have cont : Continuous moveAll := by
    have con : ContinuousOn moveAll band := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact cm.congr (fun u => (onBand u.val u.property).symm)
    apply continuousOn_univ.mp
    rw [← whole]
    exact (cπ.continuousOn.congr onCore).union_of_isClosed con hcore hband

  refine ⟨U,(isCompact_range (e.continuous.comp (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl,
    fun x hx ⟨b,h⟩ => hx ⟨b,m,lo.ne',hi.ne,h⟩,⟨moveAll,cont⟩,?_,?_,fun x hx t => onCore
      (show (t,x) ∈ core from hx),?_⟩
  · intro x
    change moveAll (0,x) = π (0,x)
    by_cases h : (0,x) ∈ band
    · rw [onBand _ h]
      let u : ↥band := ⟨(0,x),h⟩
      change e ((coord u).1,Set.Icc.convexComb (coord u).2 (side u) 0) = _
      rw [Set.Icc.convexComb_zero]
      exact eq u
    exact dite_eq_right h
  · intro x
    change moveAll (1,x) ∈ remainder e
    by_cases h : (1,x) ∈ band
    · rw [onBand _ h]
      let u : ↥band := ⟨(1,x),h⟩
      change e ((coord u).1,Set.Icc.convexComb (coord u).2 (side u) 1) ∈ remainder e
      rw [Set.Icc.convexComb_one]
      rintro ⟨b,r,a,c,ex⟩
      have same : r = side u := congrArg Prod.snd (inj ex)
      unfold side at same
      split at same
      · exact a same
      · exact c same
    have hx : (1,x) ∈ core := ((Set.ext_iff.mp whole _).mpr (mem_univ _)).resolve_right h
    rw [onCore hx]
    exact hx
  intro x hx
  have h : (1,x) ∈ band := ((Set.ext_iff.mp whole _).mpr (mem_univ _)).resolve_left hx
  change moveAll (1,x) ∈ range e
  rw [onBand _ h]
  exact ⟨_,rfl⟩

theorem lift : Lift_Stmt := by
  intro X Y B D _ _ _ _ _ e inj cl i cov A γ joint all
  obtain ⟨U,ou,le,H,h₀,h₁,fix,land⟩ := retract e inj cl
  let V := i ⁻¹' U
  let p : C(↥V,↥U) := ⟨fun y => ⟨i y.val,y.property⟩,
    (i.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let F : C(I × ↥V,X) := ⟨fun x => H (x.1,p x.2),by fun_prop⟩
  have start (y) : F (0,y) = i (inc V y) := h₀ _
  let R := cov.liftHomotopy F (inc V) start
  have proj (t : I) (x : V) : i (R (t,x)) = H (t,p x) :=
    congrFun (cov.liftHomotopy_lifts F _ start) (t,x)
  have hR (x) : R (1,x) ∈ A := by
    change i (R (1,x)) ∈ remainder e
    rw [proj]
    exact h₁ _
  let r : C(↥V,↥A) := ⟨fun x => ⟨R (1,x),hR x⟩,
    (R.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨⟨V,ou.preimage i.continuous,preimage_mono le,cl.preimage i.continuous,r,?_,
    ⟨⟨R,cov.liftHomotopy_zero F _ start,fun _ => rfl⟩⟩,joint,?_,?_⟩⟩
  · intro x
    let u : V := ⟨x.val,le x.property⟩
    have eq : (fun t : I => R (t,u)) = (fun _ => x.val) :=
      cov.eq_of_comp_eq (by fun_prop) continuous_const
        (funext fun t => (proj t u).trans (fix (p u) x.property t)) 0
        (cov.liftHomotopy_zero F _ start u)
    exact Subtype.ext (congrFun eq 1)
  · intro x hx
    apply (all _).mp
    change i (R (1,x)) ∈ range e
    rw [proj]
    exact land _ hx
  intro b
  let j := (inc A).comp (γ b)
  obtain ⟨a,ha⟩ := descend (i.comp j) e (e.continuous.isClosedEmbedding inj).isEmbedding
    (fun z => (all (γ b z)).mpr ⟨b,z,rfl⟩)
  let m : Radial := ⟨1/3,by norm_num⟩
  have lo : RudolphBookCyclic.inner < m := by change (1:ℝ)/4 < 1/3; norm_num
  have hi : m < outerRim := by change (1:ℝ)/3 < 1/2; norm_num
  let G : C(I × Circle,X) := ⟨fun x => e ((a x.2).1,Set.Icc.convexComb (a x.2).2 m x.1),by
    unfold Set.Icc.convexComb; fun_prop⟩
  have hg (z) : G (0,z) = i (j z) := by
    change e ((a z).1,Set.Icc.convexComb (a z).2 m 0) = _
    rw [Set.Icc.convexComb_zero]
    exact DFunLike.congr_fun ha z
  let W := cov.liftHomotopy G j hg
  have ht (z) : W (1,z) ∈ Aᶜ := by
    have h : i (W (1,z)) = e ((a z).1,m) := by
      have t : i (W (1,z)) = G (1,z) := congrFun (cov.liftHomotopy_lifts G j hg) (1,z)
      rw [t]
      change e ((a z).1,Set.Icc.convexComb (a z).2 m 1) = _
      rw [Set.Icc.convexComb_one]
    exact fun hx => hx ⟨_,m,lo.ne',hi.ne,h.symm⟩
  exact ⟨⟨fun z => ⟨W (1,z),ht z⟩,
    (W.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    ⟨⟨W,cov.liftHomotopy_zero G j hg,fun _ => rfl⟩⟩⟩

end Frontier.RudolphCohom6Band
end
